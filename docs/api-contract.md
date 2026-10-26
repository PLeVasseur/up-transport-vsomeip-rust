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

Callback-pool macro inputs specify a fixed count, rather than creating arbitrary
callback symbols at runtime. Generated callbacks use the native types and handler
registries supplied by their caller. The existing registry admission and ownership
checks still govern invocation and teardown.

See the root README for the SOME/IP payload-presence/encoding convention, directed
notifications and source client-ID mapping. Native installation and bridge setup
are documented in `vsomeip-sys/README.md`; this is an owning backend contract.
