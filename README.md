# Rust based SOME/IP Transport Library for Eclipse uProtocol&trade;

This crate implements the SOME/IP transport as specified in [uProtocol v1.6.0-alpha.7](https://github.com/eclipse-uprotocol/up-spec/tree/v1.6.0-alpha.7) based on the [COVESA vsomeip library](https://github.com/COVESA/vsomeip).

## Getting Started

Public transport, macro and sys-package APIs use `missing_docs = "deny"`. See the
[API and callback guide](docs/api-contract.md) for documentation ownership and the
links between configuration, generated callbacks and native setup.
The SDK revision in the transport manifest selects the shared message and
communication APIs. Their feature boundaries are explicit; the binding retains
its SOME/IP payload convention and request/client/session correlation described
below and in the callback guide.
The [explicit constructor example](docs/api-contract.md#configure-an-explicit-payload-convention)
shows the shared SDK types and is also compile-checked in the API documentation.

### Building the Library

To build the library, setup the environment

``` bash
source build/envsetup.sh
```

then run:

```bash
VSOMEIP_INSTALL_PATH=<path/to/where/to/install/vsomeip> cargo build
```

in the project root directory.

See `vsomeip-sys/README.md` for more details on options.

This library leverages the [uProtocol Rust Language Library](https://github.com/eclipse-uprotocol/up-rust) for data types and models specified by uProtocol.

### Payload Encoding Convention

SOME/IP carries payload bytes but no uProtocol payload-encoding identifier.
`TransportConfig` therefore defines one assumed `PayloadEncoding` for a
transport. Incoming nonempty payloads receive that identity, and outgoing
payload-bearing messages are rejected unless their declared identity matches.
Payloadless messages remain identity-free.
Received bytes use the SDK received-declaration path, preserving the exact
configured identity even for reserved values. Outgoing relay validation compares
that identity without applying producer-only origination restrictions. Ordinary
message builders still enforce those restrictions for new messages.

Use `UPTransportVsomeip::new_with_transport_config` or
`UPTransportVsomeip::new_with_config_and_transport_config` when the convention
must be explicit. The compatibility constructors use the default
`PayloadEncoding::PROTOBUF` convention.

SOME/IP has no payload-presence bit. A zero-length wire payload cannot preserve
the distinction between absent and present-empty payloads, so receive maps zero
bytes to payload absence rather than inventing an encoding declaration.

Directed Notifications use SOME/IP `REQUEST_NO_RETURN`. The destination maps to
the SOME/IP service, instance, and method, but SOME/IP exposes only the sender's
client ID rather than its original uProtocol event URI. Receive therefore
reconstructs an event source from that client ID; the original source URI is not
preserved on the wire.

### Running the Tests

To run the tests:

```bash
VSOMEIP_INSTALL_PATH=<path/to/vsomeip/install> LD_LIBRARY_PATH=$LD_LIBRARY_PATH:$VSOMEIP_INSTALL_PATH/lib cargo test
```

Breaking this down:
* Details about the environment variables can be found in `vsomeip-sys/README.md`.

The bundled native role smoke can also be run with:

```bash
scripts/native-smoke.sh --clean
```

### Using the Library

The library contains the following modules:

| Package   | [uProtocol spec](https://github.com/eclipse-uprotocol/uprotocol-spec) | Purpose |
| :-------- | :-------------------------------------------------------------------- | :------ |
| transport | [uP-L1 Specifications](https://github.com/eclipse-uprotocol/up-spec/blob/v1.6.0-alpha.7/up-l1/README.adoc) | Implementation of the `UTransport` trait used for bidirectional point-2-point communication between uEntities.

### Native shutdown ownership

The host application owns SIGINT/SIGTERM and completes native resource teardown.
Bundled builds disable native process signal handling. A supplied vSomeIP
installation must also use `ENABLE_SIGNAL_HANDLING=0`; see the
[native lifecycle guide](docs/api-contract.md#native-process-lifecycle-and-signals)
and [sys-package build contract](vsomeip-sys/README.md#host-controlled-shutdown-and-native-signals).

Transports may be constructed and dropped on any thread, including inside a
current-thread Tokio runtime. Both calls block the calling thread until native
startup, or listener teardown and the stop request, completes.
