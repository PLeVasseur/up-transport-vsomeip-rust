// Copyright (c) 2026 Contributors to the Eclipse Foundation
// SPDX-License-Identifier: Apache-2.0

//! The embedding process owns signals and completes native teardown itself.
#![cfg(target_os = "linux")]

use std::{
    fs::{self, File},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    thread,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn native_sigint_returns_to_host_before_process_exit() {
    let install =
        PathBuf::from(std::env::var_os("VSOMEIP_INSTALL_PATH").expect("native installation"));
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let identity = format!("up-host-signal-{}-{stamp}", std::process::id());
    let scratch = Scratch(std::env::temp_dir().join(&identity));
    fs::create_dir(&scratch.0).unwrap();
    let binary = scratch.0.join("host-signal-ownership");
    let compiler = std::env::var_os("CXX").unwrap_or_else(|| "c++".into());
    let compiled = Command::new(compiler)
        .args(["-std=c++17", "-O0", "-Wall", "-Wextra", "-Werror"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/support/host_signal_ownership.cpp"))
        .arg("-I")
        .arg(install.join("include"))
        .arg("-L")
        .arg(install.join("lib"))
        .args(["-lvsomeip3", "-pthread", "-o"])
        .arg(&binary)
        .output()
        .unwrap();
    assert!(
        compiled.status.success(),
        "{}",
        String::from_utf8_lossy(&compiled.stderr)
    );

    let config = scratch.0.join("vsomeip.json");
    fs::write(&config, format!(
        r#"{{"unicast":"127.0.0.1","network":"{identity}","logging":{{"level":"warning","console":"true","dlt":"false"}},"applications":[{{"name":"signal_probe","id":"0x7342"}}],"routing":"signal_probe","service-discovery":{{"enable":"false"}}}}"#
    )).unwrap();
    let stdout = scratch.0.join("stdout.log");
    let stderr = scratch.0.join("stderr.log");
    let mut child = Command::new(binary)
        .env("VSOMEIP_CONFIGURATION", config)
        .env("VSOMEIP_APPLICATION_NAME", "signal_probe")
        .stdout(Stdio::from(File::create(&stdout).unwrap()))
        .stderr(Stdio::from(File::create(&stderr).unwrap()))
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("native signal ownership child exceeded its shutdown deadline");
        }
        thread::sleep(Duration::from_millis(10));
    };
    let output = fs::read_to_string(stdout).unwrap() + &fs::read_to_string(stderr).unwrap();
    assert!(status.success(), "native child failed: {status}; {output}");
    assert!(
        output.contains("NATIVE_APPLICATION_REGISTERED_BEFORE_SIGINT"),
        "{output}"
    );
    assert!(
        output.contains("HOST_MAIN_REGAINED_CONTROL_AND_JOINED_NATIVE_APPLICATION"),
        "native signal handler bypassed host teardown: {output}"
    );
}
