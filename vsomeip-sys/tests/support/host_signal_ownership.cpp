// Copyright (c) 2026 Contributors to the Eclipse Foundation
// SPDX-License-Identifier: Apache-2.0

#include <vsomeip/vsomeip.hpp>
#include <atomic>
#include <chrono>
#include <csignal>
#include <iostream>
#include <thread>
static volatile std::sig_atomic_t host_signal = 0;
static void host_handler(int) { host_signal = 1; }
int main() {
    std::signal(SIGINT, host_handler);
    auto app = vsomeip_v3::runtime::get()->create_application("signal_probe");
    if (!app || !app->init()) return 2;
    std::atomic<bool> ready{false};
    std::atomic<bool> returned{false};
    app->register_state_handler([&](vsomeip_v3::state_type_e state) {
        if (state == vsomeip_v3::state_type_e::ST_REGISTERED) ready.store(true);
    });
    std::thread worker([&] { app->start(); returned.store(true); });
    const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(5);
    while (!ready.load() && std::chrono::steady_clock::now() < deadline)
        std::this_thread::sleep_for(std::chrono::milliseconds(1));
    if (!ready.load()) { app->stop(); worker.join(); return 3; }
    std::cout << "NATIVE_APPLICATION_REGISTERED_BEFORE_SIGINT\n" << std::flush;
    std::raise(SIGINT);
    while (!host_signal && !returned.load() && std::chrono::steady_clock::now() < deadline)
        std::this_thread::sleep_for(std::chrono::milliseconds(1));
    app->stop();
    worker.join();
    app->unregister_state_handler();
    if (!host_signal) return 4;
    std::cout << "HOST_MAIN_REGAINED_CONTROL_AND_JOINED_NATIVE_APPLICATION\n" << std::flush;
    return 0;
}
