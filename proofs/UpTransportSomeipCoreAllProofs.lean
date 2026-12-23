-- SPDX-License-Identifier: Apache-2.0
import UpTransportSomeipCoreProofs.Common
import UpTransportSomeipCoreProofs.Ids
import UpTransportSomeipCoreProofs.Cookie
import UpTransportSomeipCoreProofs.Header
import UpTransportSomeipCoreProofs.Table
import UpTransportSomeipCoreProofs.Mapping
import UpTransportSomeipCoreProofs.Witness

/-!
# Release root for `up-transport-someip-core` C2 proofs

Imports all extracted Aeneas modules (`UpTransportSomeipCore.{Types,Funs}`), the pinned
specification (`UPProtocol.Spec.Transport.SomeIp`), all hand-written refinement proofs
(`UpTransportSomeipCoreProofs.{Common,Ids,Cookie,Header,Table,Mapping}`), and the closed
A01 witness module (`UpTransportSomeipCoreProofs.Witness`).
-/
