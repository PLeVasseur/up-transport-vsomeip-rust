// Copyright (c) 2026 Contributors to the Eclipse Foundation
// SPDX-License-Identifier: Apache-2.0
//! Exercise native callback completion order with one deliberately suspended listener.
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;
use up_rust::{PayloadEncoding, UListener, UMessage, UMessageBuilder, UTransport, UUri};
use up_transport_vsomeip::{TransportConfig, UPTransportVsomeip};

struct OrderedListener {
    first_entered: AtomicBool,
    active: AtomicUsize,
    peak: AtomicUsize,
    completed: Mutex<Vec<u8>>,
}
#[async_trait::async_trait]
impl UListener for OrderedListener {
    async fn on_receive(&self, message: UMessage) {
        let payload = message.payload().expect("native payload");
        assert_eq!(payload.len(), 1);
        let sequence = payload[0];
        let active = self.active.fetch_add(1, Ordering::SeqCst) + 1;
        self.peak.fetch_max(active, Ordering::SeqCst);
        if sequence == 1 {
            self.first_entered.store(true, Ordering::SeqCst);
            tokio::time::sleep(Duration::from_millis(250)).await;
        }
        self.completed.lock().unwrap().push(sequence);
        self.active.fetch_sub(1, Ordering::SeqCst);
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
#[serial_test::serial]
async fn native_single_dispatcher_completes_listener_before_next_callback() {
    let directory = tempfile::tempdir().unwrap();
    let network = format!("up_callback_fifo_{}", std::process::id());
    let config = |name: &str, id: u16| {
        let path = directory.path().join(format!("{name}.json"));
        let value = serde_json::json!({
            "unicast":"127.0.0.1", "network":network,
            "applications":[{"name":name,"id":format!("0x{id:04x}"),"max_dispatchers":0}],
            "services":[{"service":"0x6a01","instance":"0x0001"}]
        });
        std::fs::write(&path, serde_json::to_vec_pretty(&value).unwrap()).unwrap();
        path
    };
    let subscriber_config = config("fifo_subscriber", 0x6a02);
    let publisher_config = config("fifo_publisher", 0x6a01);
    let topic = UUri::try_from_parts("fifo", 0x0001_6A01, 1, 0x8001).unwrap();
    let remote = String::from("fifo");
    let subscriber = UPTransportVsomeip::new_with_config_and_transport_config(
        UUri::try_from_parts("fifo", 0x0001_6A02, 1, 0).unwrap(),
        &remote,
        &subscriber_config,
        None,
        TransportConfig::new(PayloadEncoding::RAW),
    )
    .unwrap();
    let listener = Arc::new(OrderedListener {
        first_entered: AtomicBool::new(false),
        active: AtomicUsize::new(0),
        peak: AtomicUsize::new(0),
        completed: Mutex::new(Vec::new()),
    });
    subscriber
        .register_listener(&topic, None, listener.clone())
        .await
        .unwrap();
    let publisher = UPTransportVsomeip::new_with_config_and_transport_config(
        UUri::try_from_parts("fifo", 0x0001_6A01, 1, 0).unwrap(),
        &remote,
        &publisher_config,
        None,
        TransportConfig::new(PayloadEncoding::RAW),
    )
    .unwrap();
    for sequence in 1..=5u8 {
        publisher
            .send(
                UMessageBuilder::publish(topic.clone())
                    .build_with_payload(vec![sequence], PayloadEncoding::RAW)
                    .unwrap(),
            )
            .await
            .unwrap();
        if sequence == 1 {
            tokio::time::timeout(Duration::from_secs(5), async {
                while !listener.first_entered.load(Ordering::SeqCst) {
                    tokio::time::sleep(Duration::from_millis(5)).await;
                }
            })
            .await
            .expect("first real native callback");
        }
        tokio::time::sleep(Duration::from_millis(50)).await;
    }
    tokio::time::timeout(Duration::from_secs(5), async {
        while listener.completed.lock().unwrap().len() != 5 {
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
    })
    .await
    .expect("five real native callbacks");
    assert_eq!(*listener.completed.lock().unwrap(), [1, 2, 3, 4, 5]);
    assert_eq!(
        listener.peak.load(Ordering::SeqCst),
        1,
        "callbacks overlapped despite one native dispatcher"
    );
    subscriber
        .unregister_listener(&topic, None, listener.clone())
        .await
        .unwrap();
    drop(publisher);
    drop(subscriber);
}
