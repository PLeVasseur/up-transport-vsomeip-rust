# Public API and native callback documentation

The transport, procedural-macro and native sys packages use `missing_docs = "deny"`.
One explicit lint expectation is limited to the module containing only the
Autocxx-generated foreign declarations. Their contract follows the installed
vSomeIP C++ API and wrapper headers; handwritten Rust wrappers, modules and callback
code remain outside that scope under documentation denial. The expectation becomes
a lint failure if it is no longer needed. Public `vsomeip` and `glue` re-export
paths are preserved; the internal `ffi` alias remains private.
The transport API owns its payload-encoding convention, routing and correlation
contracts. The sys package owns native library discovery/build and Rust/C++ bridge
interfaces. The procedural macros generate fixed callback pools and identifier
lookup bookkeeping in the consuming binding module.

Incoming payload reconstruction stamps the exact configured encoding through
the SDK received-declaration API, preserving opaque reserved identities and bytes.
Outgoing relay validation compares that declaration with the configured convention;
the SDK's producer-only rules govern originating new messages separately. Payload
absence, zero-length wire interpretation and native request correlation keep their
documented contracts.
The transport's SDK dependency enables `communication`, including the core-service
protobuf conversions needed by its role code. Native library discovery and callback
ownership remain binding/sys responsibilities when the SDK dependency changes;
they are not derived from a payload-encoding identifier.

## Configure an explicit payload convention

The constructor's API example is compile-checked on the supported Rust versions.
It combines the SDK URI/encoding types with the binding's native application
configuration. Native application startup is exercised by the integration suite.

```rust
use up_rust::{PayloadEncoding, UUri};
use up_transport_vsomeip::{TransportConfig, UPTransportVsomeip, VsomeipApplicationConfig};

let local = UUri::try_from_parts("vehicle", 0x0001_1200, 1, 0).expect("valid local URI");
let peer = String::from("peer");
let application = VsomeipApplicationConfig::new("my_transport", 0x1200);
let transport = UPTransportVsomeip::new_with_transport_config(
    application, local, &peer, None, TransportConfig::new(PayloadEncoding::TEXT),
).expect("native transport configuration");
```

The peer must select the same convention; the encoding identifier is not added
to the SOME/IP wire header. This configuration does not alter client/session
correlation or the binding's zero-length payload interpretation.

Callback-pool macro inputs specify a fixed count, rather than creating arbitrary
callback symbols at runtime. Generated callbacks use the native types and handler
registries supplied by their caller. The existing registry admission and ownership
checks still govern invocation and teardown.

See the root README for the SOME/IP payload-presence/encoding convention, directed
notifications and source client-ID mapping. Native installation and bridge setup
are documented in `vsomeip-sys/README.md`; this is an owning backend contract.

## Native process lifecycle and signals

The embedding application owns process signals and orderly resource shutdown.
Bundled vSomeIP builds disable native `ENABLE_SIGNAL_HANDLING`; deployments
providing their own native library must disable it too. See the
[sys-package shutdown contract](../vsomeip-sys/README.md#host-controlled-shutdown-and-native-signals)
for the build option and the native child-process regression.

On shutdown, finish application work and drop each transport before returning
from main. The Rust transport requests native application stop during Drop.
Direct sys-package users must request stop and join the thread running native
`start()`. Keep independently retained resources alive until their owners release
them. Native process signal handling that calls `exit()` cannot provide these
Rust or cross-backend lifetime guarantees.

Transport construction and Drop are synchronous and may run on any thread,
including inside a caller's current-thread or multi-thread Tokio runtime. A
constructor returns after native application startup; Drop returns after it
unregisters remaining listeners and requests native stop. The binding drives this
work with its dedicated runtime on a helper thread, so it requires no particular
caller runtime flavor, and each engine wait keeps its internal timeout. The
calling thread blocks meanwhile; async code can use `tokio::task::spawn_blocking`
to keep its executor responsive. Async transport methods await the engine on the
caller's runtime, which must enable Tokio timers. The `current_thread_lifecycle`
integration test runs each case in a child process and requires ordered
completion markers and native application release, not only a zero exit status.
