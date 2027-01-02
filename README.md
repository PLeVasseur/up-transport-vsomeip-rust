<!-- SPDX-License-Identifier: Apache-2.0 -->
# up-transport-vsomeip-rust (proven from scratch)

SOME/IP transport for [uProtocol](https://github.com/eclipse-uprotocol) in Rust,
grown slice by slice with machine-checked evidence. This repository folds the
stack-agnostic pure-Rust SOME/IP core (`safety-core/crates/up-transport-someip-core`)
and the planned hosted `vsomeip` adapter (`qm/crates/up-transport-vsomeip`)
under a single `dual-workspace` architecture.

- **Mandatory release disclosures:**
  `PRODUCTION = NO-GO` · `SILICON_QUALIFICATION = NO-GO` · `ASIL-B = NO-GO` ·
  `QEMU_EMULATED_ONLY` · `PRODUCT_QUALIFICATION_PASS = false`.
  No qualified Ferrocene 26.11.0 build, ECU silicon evidence, or safety case
  exists yet.
- **Repository boundary:** `PLeVasseur/up-transport-someip-rust`
  is inactive and untouched; all pure-Rust SOME/IP core development
  lives in `safety-core/crates/up-transport-someip-core` inside this repository.
- **Dependency law:** `up-transport-someip-core` depends strictly on `up-core`
  (`default-features = false`) only, with zero third-party crates and zero
  `up-wire-*` or Protobuf dependencies. Neither `up-core` nor `up-rust` ever
  depends on this repository.
- **Pinned `up-core` revision:** `safety-core` (along with the diagnostic lanes
  under `verification/diagnostics/`) currently pins `up-core` to
  `PLeVasseur/up-rust` commit `f6e85c30465cbfe256e5b81a282293feff104f9f`
  (`f6e85c30`), which predates the current `up-core` `Tx`/`Rx` contract
  revision and has not been bumped yet.

## Layout

There is never a top-level `Cargo.toml` and never a `safety-bindings/` workspace.

| Path | Contents |
|---|---|
| `safety-core/` | Rust Edition 2021, MSRV 1.89 (toolchain `1.100.1` in `rust-toolchain.toml`), `#![no_std]`, `#![forbid(unsafe_code)]`, zero third-party dependencies, own `Cargo.lock`, workspace `clippy.toml`. Houses `up-transport-someip-core`. |
| `qm/` | (planned) Non-safety-critical Rust Edition 2024 `std` workspace with its own `Cargo.lock` and no formal extraction. QM denotes ISO 26262 Quality Management scope and makes no certification claim. |
| `proofs/` | Lean 4 (`v4.36.0`) refinement proofs of the Charon/Aeneas extraction of `safety-core` against the live pinned `up-spec-lean4` `v0.12.1` (`SPEC_PIN.json` = `ef16835a8a83b422f54e35fefe436079d826e693`), plus the standalone `up-transport-someip-drt` Lean 4 DRT oracle (`proofs/drt/Drt.lean`, outside `UpTransportSomeipCoreAllProofs` and `defaultTargets`). |
| `verification/` | Bare-metal ELF probe (`verification/elf/probe.rs`) and `QEMU_EMULATED_ONLY` smoke harness (`verification/elf/smoke.rs`) for 5-ISA `up-elf-check` (`<= 4096 B` stack budget), plus the standalone zero-third-party-dep Rust-vs-Lean DRT diagnostic lane (`verification/diagnostics/drt/`). |

## Verification

Stock compiler and toolchain checks run in `.github/workflows/ci.yml`:
- Rust (`PLeVasseur/up-verify-harness` `rust-stock.yml`): `cargo fmt --check`,
  `cargo clippy --locked --all-targets -- -D warnings`, `cargo test --locked`,
  `cargo deny check`, `cargo doc` with `-D warnings`, and 5-ISA bare-metal
  `up-elf-check` (`thumbv7em`, `riscv32imac`, `aarch64`, `armv7r`, `armv8r`)
  with `QEMU_EMULATED_ONLY` smoke runs.
- Lean 4: `lake --no-cache --wfail build`, `SPEC_PIN.json` commit check,
  `up-lean-check proofs --non-neutral`, `nanoda_bin` kernel replay with
  `unpermitted_axiom_hard_error: true`, `lake check --from-export ... --paranoid`,
  and the standalone Rust-vs-Lean DRT oracle (`lake --no-cache --wfail build
  up-transport-someip-drt` + `UP_TRANSPORT_SOMEIP_DRT_REQUIRE=1 cargo +1.100.1 test
  --manifest-path verification/diagnostics/drt/Cargo.toml --locked -- --include-ignored`,
  660 deterministic vectors plus comparator and live-oracle negative controls).
