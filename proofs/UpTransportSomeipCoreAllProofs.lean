-- SPDX-License-Identifier: Apache-2.0
import UpTransportSomeipCoreProofs.Common
import UpTransportSomeipCoreProofs.Error
import UpTransportSomeipCoreProofs.Ids
import UpTransportSomeipCoreProofs.Cookie
import UpTransportSomeipCoreProofs.Header
import UpTransportSomeipCoreProofs.Table
import UpTransportSomeipCoreProofs.Mapping
import UpTransportSomeipCoreProofs.Witness

/-!
# Release root for `up-transport-someip-core` proofs

Imports all extracted Aeneas modules (`UpTransportSomeipCore.{Types,Funs}`), the pinned
live `v0.12.1` specification (`UPProtocol.Spec.{Transport.SomeIp, Basics.Status}`), all
hand-written refinement proofs (`UpTransportSomeipCoreProofs.{Common,Error,Ids,Cookie,Header,Table,Mapping}`),
and the closed witness module (`UpTransportSomeipCoreProofs.Witness`).
-/
