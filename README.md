<!-- SPDX-License-Identifier: Apache-2.0 -->
# up-transport-vsomeip-rust (proven from scratch)

SOME/IP transport for [uProtocol](https://github.com/eclipse-uprotocol) in Rust,
grown slice by slice with machine-checked evidence. This repository folds the
stack-agnostic pure-Rust SOME/IP core (`safety-core/crates/up-transport-someip-core`)
and the planned hosted `vsomeip` adapter (`qm/crates/up-transport-vsomeip`, C3+)
under a single `dual-workspace` architecture.

- **Mandatory release disclosures:**
  `PRODUCTION = NO-GO` · `SILICON_QUALIFICATION = NO-GO` · `ASIL-B = NO-GO` ·
  `QEMU_EMULATED_ONLY` · `PRODUCT_QUALIFICATION_PASS = false`.
  No qualified Ferrocene 26.11.0 build, ECU silicon evidence, or safety case
  exists yet.
- **Parked-repository boundary (`STOP-1`):** `PLeVasseur/up-transport-someip-rust`
  is permanently parked and untouched; all pure-Rust SOME/IP core development
  lives in `safety-core/crates/up-transport-someip-core` inside this repository.
- **Dependency law:** `up-transport-someip-core` depends strictly on `up-core`
  (`default-features = false`) only, with zero third-party crates and zero
  `up-wire-*` or Protobuf dependencies. Neither `up-core` nor `up-rust` ever
  depends on this repository.

## Layout

There is never a top-level `Cargo.toml` and never a `safety-bindings/` workspace.

| Path | Contents |
|---|---|
| `safety-core/` | Rust Edition 2021, MSRV 1.88, `#![no_std]`, `#![forbid(unsafe_code)]`, zero third-party dependencies, own `Cargo.lock`. Houses `up-transport-someip-core` (interim `pure-core` profile at C2; switches to `dual-workspace` when `qm/` lands in C3). |
| `qm/` | (planned for C3) `qm/` is the non-safety-critical Rust Edition 2024 `std` workspace with its own `Cargo.lock` and no formal extraction. QM denotes ISO 26262 Quality Management scope and makes no certification claim. Hosts `up-transport-vsomeip` and depends directly on `safety-core` crates through Cargo. |
| `proofs/` | Lean 4 (`v4.36.0`) refinement proofs of the Charon/Aeneas extraction of `safety-core` against the pinned read-only `UPProtocol.Spec` specification (`SPEC_PIN = 695061f8`). |
| `verification/` | Slice manifests, frozen proof obligations, G10 differential oracle adapters, and bare-metal ELF/QEMU probes for `up-verify-harness`. |

## Verification

Each slice is checked through `up-verify-harness`: git and fork guards,
workspace boundaries, `cargo fmt`, Clippy with `-D warnings`, `-F unsafe_code`,
stable tests and doctests, MSRV 1.88 all-target tests, 4-target Miri (`x86_64`,
`i686`, `s390x`, `powerpc`), Charon (`--cfg charon`) + Aeneas (`-impl-namespace`)
extraction and Lean 4 proofs (`leanchecker --fresh` and kernel axiom sweep),
G10 differential oracle with compiling production mutants, and multi-architecture
bare-metal ELF audits with `QEMU_EMULATED_ONLY` smoke runs. Crate-level
`[lints.rustdoc]` denies broken or private intra-doc links and invalid Rust
codeblocks when building docs.
