// Copyright (c) 2026 Contributors to the Eclipse Foundation
// SPDX-License-Identifier: Apache-2.0

//! Native transport lifecycle driven from caller-owned current-thread Tokio runtimes.
//!
//! Each scenario runs in a child copy of this test binary. A lifecycle panic in a
//! constructor can unwind into `Drop` and abort the whole process, while a transport
//! whose native application keeps running can still exit successfully. The parent
//! therefore requires the child's ordered completion markers, including release of
//! the native application after `Drop`, in addition to a successful exit status.
pub mod test_lib;

use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use test_lib::PrintingListener;
use up_rust::{PayloadEncoding, UListener, UTransport, UUri};
use up_transport_vsomeip::{TransportConfig, UPTransportVsomeip};
use vsomeip_sys::glue::{make_application_wrapper, make_runtime_wrapper};
use vsomeip_sys::vsomeip;

const SCENARIO: &str = "UP_VSOMEIP_CURRENT_THREAD_LIFECYCLE_SCENARIO";
const CONFIGURATION: &str = "UP_VSOMEIP_CURRENT_THREAD_LIFECYCLE_CONFIGURATION";
const CHILD: &str = "current_thread_lifecycle_child";
const APPLICATION: &str = "current_thread_lifecycle";
const APPLICATION_ID: u16 = 0x6b01;

const CONSTRUCTED_INSIDE: &str = "TRANSPORT_CONSTRUCTED_INSIDE_CURRENT_THREAD_RUNTIME";
const CONSTRUCTED_OUTSIDE: &str = "TRANSPORT_CONSTRUCTED_OUTSIDE_TOKIO";
const NATIVE_STARTED: &str = "NATIVE_APPLICATION_STARTED";
const LISTENER_REGISTERED: &str = "LISTENER_REGISTERED_INSIDE_CURRENT_THREAD_RUNTIME";
const LISTENER_UNREGISTERED: &str = "LISTENER_UNREGISTERED_INSIDE_CURRENT_THREAD_RUNTIME";
const DROPPED_INSIDE: &str = "TRANSPORT_DROPPED_INSIDE_CURRENT_THREAD_RUNTIME";
const DROPPED_OUTSIDE: &str = "TRANSPORT_DROPPED_OUTSIDE_TOKIO";
const NATIVE_RELEASED: &str = "NATIVE_APPLICATION_RELEASED_AFTER_DROP";
const CHILD_RETURNED: &str = "LIFECYCLE_CHILD_RETURNED_AFTER_ORDERLY_CLEANUP";

#[test]
#[serial_test::serial]
fn transport_constructed_and_dropped_inside_current_thread_runtime() {
    run_child(
        "inside",
        &[
            CONSTRUCTED_INSIDE,
            NATIVE_STARTED,
            LISTENER_REGISTERED,
            DROPPED_INSIDE,
            NATIVE_RELEASED,
            CHILD_RETURNED,
        ],
    );
}

#[test]
#[serial_test::serial]
fn transport_constructed_outside_tokio_dropped_inside_current_thread_runtime() {
    run_child(
        "drop-inside",
        &[
            CONSTRUCTED_OUTSIDE,
            NATIVE_STARTED,
            DROPPED_INSIDE,
            NATIVE_RELEASED,
            CHILD_RETURNED,
        ],
    );
}

#[test]
#[serial_test::serial]
fn listener_unregistered_inside_current_thread_runtime() {
    run_child(
        "unregister-inside",
        &[
            CONSTRUCTED_OUTSIDE,
            NATIVE_STARTED,
            LISTENER_REGISTERED,
            LISTENER_UNREGISTERED,
            DROPPED_OUTSIDE,
            NATIVE_RELEASED,
            CHILD_RETURNED,
        ],
    );
}

#[test]
#[ignore = "child process of the current-thread lifecycle regressions"]
fn current_thread_lifecycle_child() {
    // Only the parent regressions select a scenario and its isolated native configuration.
    let Some(scenario) = std::env::var_os(SCENARIO) else {
        return;
    };
    test_lib::before_test();
    let configuration =
        PathBuf::from(std::env::var_os(CONFIGURATION).expect("child native configuration"));
    match scenario.to_str().expect("UTF-8 lifecycle scenario") {
        "inside" => current_thread_runtime().block_on(async {
            let transport = transport(&configuration);
            marker(CONSTRUCTED_INSIDE);
            assert_native_application_started();
            // Leave the listener registered so that Drop must unregister it natively.
            register(&transport).await;
            drop(transport);
            marker(DROPPED_INSIDE);
        }),
        "drop-inside" => {
            let transport = transport(&configuration);
            marker(CONSTRUCTED_OUTSIDE);
            assert_native_application_started();
            current_thread_runtime().block_on(async move {
                drop(transport);
                marker(DROPPED_INSIDE);
            });
        }
        "unregister-inside" => {
            let transport = transport(&configuration);
            marker(CONSTRUCTED_OUTSIDE);
            assert_native_application_started();
            current_thread_runtime().block_on(async {
                let listener = register(&transport).await;
                transport
                    .unregister_listener(&requester(), Some(&method()), listener)
                    .await
                    .expect("unregister listener");
                marker(LISTENER_UNREGISTERED);
            });
            drop(transport);
            marker(DROPPED_OUTSIDE);
        }
        other => panic!("unknown lifecycle scenario {other}"),
    }
    await_native_application_release();
    marker(NATIVE_RELEASED);
    marker(CHILD_RETURNED);
}

fn run_child(scenario: &str, markers: &[&str]) {
    let directory = tempfile::tempdir().unwrap();
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let configuration = directory.path().join("vsomeip.json");
    let value = serde_json::json!({
        "unicast": "127.0.0.1",
        "network": format!("up_current_thread_{}_{stamp}", std::process::id()),
        "logging": {"level": "warning", "console": "true", "dlt": "false"},
        "applications": [{"name": APPLICATION, "id": format!("0x{APPLICATION_ID:04x}")}],
        "routing": APPLICATION,
        "service-discovery": {"enable": "false"}
    });
    fs::write(&configuration, serde_json::to_vec_pretty(&value).unwrap()).unwrap();
    let stdout = directory.path().join("stdout.log");
    let stderr = directory.path().join("stderr.log");
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            CHILD,
            "--exact",
            "--ignored",
            "--nocapture",
            "--test-threads=1",
        ])
        .current_dir(directory.path())
        .env(SCENARIO, scenario)
        .env(CONFIGURATION, &configuration)
        .env("VSOMEIP_CONFIGURATION", &configuration)
        .stdout(Stdio::from(File::create(&stdout).unwrap()))
        .stderr(Stdio::from(File::create(&stderr).unwrap()))
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(60);
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!(
                "{scenario} lifecycle child exceeded its deadline\n{}",
                child_output(&stdout, &stderr)
            );
        }
        thread::sleep(Duration::from_millis(10));
    };
    let reported = fs::read_to_string(&stdout).unwrap();
    let output = child_output(&stdout, &stderr);
    assert!(
        status.success(),
        "{scenario} lifecycle child failed: {status}\n{output}"
    );
    let mut remaining = reported.as_str();
    for marker in markers.iter().copied().chain(["test result: ok. 1 passed"]) {
        let Some(position) = remaining.find(marker) else {
            panic!("{scenario} lifecycle child did not report {marker} in order\n{output}");
        };
        remaining = &remaining[position + marker.len()..];
    }
    for failure in [
        "panicked",
        "Unable to shut down vsomeip application gracefully",
    ] {
        assert!(
            !output.contains(failure),
            "{scenario} lifecycle child reported {failure:?}\n{output}"
        );
    }
}

fn child_output(stdout: &Path, stderr: &Path) -> String {
    let stdout = fs::read_to_string(stdout).unwrap_or_default();
    let stderr = fs::read_to_string(stderr).unwrap_or_default();
    format!("--- child stdout ---\n{stdout}--- child stderr ---\n{stderr}")
}

fn current_thread_runtime() -> tokio::runtime::Runtime {
    tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .expect("current-thread runtime")
}

fn transport(configuration: &Path) -> UPTransportVsomeip {
    UPTransportVsomeip::new_with_config_and_transport_config(
        UUri::try_from_parts("lifecycle", 0x0001_0000 | u32::from(APPLICATION_ID), 1, 0).unwrap(),
        &String::from("lifecycle_peer"),
        configuration,
        None,
        TransportConfig::new(PayloadEncoding::RAW),
    )
    .expect("native transport")
}

fn requester() -> UUri {
    UUri::try_from_parts("lifecycle_peer", 0x0001_6B02, 1, 0).unwrap()
}

fn method() -> UUri {
    UUri::try_from_parts(
        "lifecycle",
        0x0001_0000 | u32::from(APPLICATION_ID),
        1,
        0x0001,
    )
    .unwrap()
}

async fn register(transport: &UPTransportVsomeip) -> Arc<dyn UListener> {
    // A request listener offers the local service natively without service discovery.
    let listener: Arc<dyn UListener> = Arc::new(PrintingListener);
    transport
        .register_listener(&requester(), Some(&method()), listener.clone())
        .await
        .expect("register listener");
    marker(LISTENER_REGISTERED);
    listener
}

fn marker(marker: &str) {
    println!("{marker}");
}

fn native_application_exists() -> bool {
    let runtime = make_runtime_wrapper(vsomeip::runtime::get());
    cxx::let_cxx_string!(name = APPLICATION);
    make_application_wrapper(runtime.get_pinned().get_application(&name)).is_some()
}

fn assert_native_application_started() {
    assert!(
        native_application_exists(),
        "native application {APPLICATION} was not created"
    );
    marker(NATIVE_STARTED);
}

fn await_native_application_release() {
    // Drop requests native stop; the thread running native start() then releases the application.
    let deadline = Instant::now() + Duration::from_secs(10);
    while native_application_exists() {
        assert!(
            Instant::now() < deadline,
            "native application {APPLICATION} remained alive after Drop"
        );
        thread::sleep(Duration::from_millis(10));
    }
}
