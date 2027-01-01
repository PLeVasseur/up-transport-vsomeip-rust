-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Transport.SomeIp
import UPProtocol.Spec.Basics.Status

/-!
# Executable Lean 4 DRT Oracle (`up-transport-someip-drt`)

Standalone `lake exe` target outside `UpTransportSomeipCoreAllProofs` and `defaultTargets`
(zero `IO` in proof modules). Reads deterministic test vectors on stdin and emits one verdict
line per vector computed directly from live `UPProtocol.Spec.Transport.SomeIp` and
`UPProtocol.Spec.Basics.Status` (`up-spec-lean4` `v0.12.1`).
-/

open UPProtocol UPProtocol.Transport

namespace UpTransportSomeipDrt

private def defaultEndpoint : SomeIp.Endpoint := { host := "127.0.0.1", port := 30490 }

private def bStr (b : Bool) : String := if b then "1" else "0"

private def parseToken (tokens : Array String) (idx : Nat) : Except String String :=
  match tokens[idx]? with
  | some s => .ok s
  | none => .error s!"unexpected end of tokens at index {idx}"

private def parseNat (tok : String) : Except String Nat :=
  match tok.toNat? with
  | some n => .ok n
  | none => .error s!"invalid nat: {tok}"

private def parseBool (tok : String) : Except String Bool :=
  match tok with
  | "0" => .ok false
  | "1" => .ok true
  | _ => .error s!"invalid bool: {tok}"

private def hexVal (c : Char) : Except String Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then .ok (n - 48)
  else if 97 ≤ n && n ≤ 102 then .ok (n - 87)
  else if 65 ≤ n && n ≤ 70 then .ok (n - 55)
  else .error s!"invalid hex char: {c}"

private def parseHexLoop : List Char → Bytes → Except String Bytes
  | [], acc => .ok acc.reverse
  | [_], _ => .error "odd-length hex string"
  | c1 :: c2 :: rest, acc => do
    let hi ← hexVal c1
    let lo ← hexVal c2
    parseHexLoop rest (UInt8.ofNat (hi * 16 + lo) :: acc)

private def parseHexBytes (tok : String) : Except String Bytes :=
  if tok == "-" then .ok []
  else parseHexLoop tok.toList []

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def fmtHexBytes (bs : Bytes) : String :=
  if bs.isEmpty then "-"
  else String.ofList (bs.flatMap fun b => [hexChar (b.toNat / 16), hexChar (b.toNat % 16)])

private def parseField (tok : String) : Except String SomeIp.Field := do
  match ← parseNat tok with
  | 0 => .ok .service
  | 1 => .ok .instanceId
  | 2 => .ok .major
  | 3 => .ok .method
  | 4 => .ok .event
  | n => .error s!"invalid field index: {n}"

private def fieldName : SomeIp.Field → String
  | .service => "service"
  | .instanceId => "instance"
  | .major => "major"
  | .method => "method"
  | .event => "event"

private def refusalTag (code : UCode) : Except String Nat :=
  match UPProtocol.Basics.refusal? code with
  | some r => .ok r.val.toNat
  | none => .error s!"expected non-Ok refusal code, got {repr code}"

private def isStandardMsgType (b : UInt8) : Bool :=
  ([0, 1, 2, 128, 129] : List UInt8).contains b ||
  ([32, 33, 34, 160, 161] : List UInt8).contains b

private def msgTypeName? (b : UInt8) : Option String :=
  match b.toNat with
  | 0x00 => some "req"
  | 0x01 => some "req_nr"
  | 0x02 => some "notif"
  | 0x80 => some "resp"
  | 0x81 => some "err"
  | 0x20 => some "tp_req"
  | 0x21 => some "tp_req_nr"
  | 0x22 => some "tp_notif"
  | 0xA0 => some "tp_resp"
  | 0xA1 => some "tp_err"
  | _ => none

private def fmtRow (r : Nat × Nat) : String := s!"{r.1}:{r.2}"

private def fmtRows (rs : List (Nat × Nat)) : String :=
  if rs.isEmpty then "-"
  else String.intercalate "," (rs.map fmtRow)

private def fmtFault (f : SomeIp.TableFault) : String :=
  match f.2 with
  | none => s!"{f.1.1}:{f.1.2}:none"
  | some p => s!"{f.1.1}:{f.1.2}:some:{p.1}:{p.2}"

private def fmtOptNat : Option Nat → String
  | none => "none"
  | some n => toString n

private def parseNatList (tokens : Array String) (start : Nat) : Except String (List Nat × Nat) := do
  let count ← parseNat (← parseToken tokens start)
  let mut idx := start + 1
  let mut out : List Nat := []
  for _ in [:count] do
    let v ← parseNat (← parseToken tokens idx)
    out := out ++ [v]
    idx := idx + 1
  return (out, idx)

private def parsePairList (tokens : Array String) (start : Nat) :
    Except String (List (Nat × Nat) × Nat) := do
  let count ← parseNat (← parseToken tokens start)
  let mut idx := start + 1
  let mut out : List (Nat × Nat) := []
  for _ in [:count] do
    let a ← parseNat (← parseToken tokens idx)
    let b ← parseNat (← parseToken tokens (idx + 1))
    out := out ++ [(a, b)]
    idx := idx + 2
  return (out, idx)

private def mkRouteKeyVerdict (svc maj res : Nat) (isEvent : Bool) : Except String String := do
  let oor ← refusalTag .outOfRange
  if !SomeIp.wireDomain .service svc then
    return s!"err:service:{svc}:{oor}"
  if !SomeIp.wireDomain .major maj then
    return s!"err:major:{maj}:{oor}"
  let rf : SomeIp.Field := if isEvent then .event else .method
  if !SomeIp.wireDomain rf res then
    return s!"err:{fieldName rf}:{res}:{oor}"
  return s!"ok:{svc}:{maj}:{res}"

private def decodeWireVerdict (bs : Bytes) : Except String (Except String SomeIp.Wire) := do
  let inv ← refusalTag .invalidArgument
  let oor ← refusalTag .outOfRange
  match SomeIp.parse bs with
  | none =>
    if bs.length ≥ 16 then
      throw s!"SomeIp.parse returned none for length {bs.length}"
    return .error s!"short:{bs.length}:16:{inv}"
  | some w =>
    if w.length.toNat < 8 then
      return .error s!"min_len:{w.length.toNat}:{inv}"
    if w.body.length + 8 ≥ 2 ^ 32 then
      return .error s!"overflow:{oor}"
    let expected := w.body.length + 8
    if w.length.toNat != expected then
      return .error s!"len_mismatch:{w.length.toNat}:{expected}:{inv}"
    if w.protocol != 1 then
      return .error s!"bad_proto:{w.protocol.toNat}:{inv}"
    if !SomeIp.wireDomain .major w.major.toNat then
      return .error s!"bad_major:{w.major.toNat}:{inv}"
    if !isStandardMsgType w.kind then
      return .error s!"bad_type:{w.kind.toNat}:{inv}"
    return .ok w

private def fmtWireOk (w : SomeIp.Wire) : Except String String := do
  let some mtName := msgTypeName? w.kind
    | throw s!"expected standard message type for kind={w.kind.toNat}"
  return s!"ok:{w.service.toNat}:{w.resource.toNat}:{w.length.toNat}:{w.client.toNat}:{w.session.toNat}:{w.protocol.toNat}:{w.major.toNat}:{w.kind.toNat}:{mtName}:{w.code.toNat}:{fmtHexBytes w.body}"

private def defaultContract (segment : Bool := true) : SomeIp.Contract :=
  { server := defaultEndpoint
    address := { authority := "", service := 1, instanceId := 1, major := 1, resource := 1 }
    kind := .request
    segment := segment }

private def asciiStringOfBytes? (bs : Bytes) : Option String :=
  if bs.all (fun b => decide (b.toNat < 128)) then
    some (String.ofList (bs.map fun b => Char.ofNat b.toNat))
  else
    none

/-! ## Category 1: `ids` -/

private def evalIds (tokens : Array String) : Except String String := do
  if tokens.size != 11 then
    throw s!"ids: expected 11 tokens, got {tokens.size}"
  let id := tokens[1]!
  let field ← parseField tokens[2]!
  let val ← parseNat tokens[3]!
  let svc ← parseNat tokens[4]!
  let inst ← parseNat tokens[5]!
  let maj ← parseNat tokens[6]!
  let res ← parseNat tokens[7]!
  let mtRaw ← parseNat tokens[8]!
  let rcRaw ← parseNat tokens[9]!
  let session ← parseNat tokens[10]!

  let srcOk := SomeIp.sourceDomain field val
  let wireOk := SomeIp.wireDomain field val

  let svcS := SomeIp.sourceDomain .service val
  let svcSWire := svcS && SomeIp.wireDomain .service val
  let svcW := SomeIp.wireDomain .service val
  let instOk := SomeIp.wireDomain .instanceId val
  let majOk := SomeIp.wireDomain .major maj
  let mS := SomeIp.sourceDomain .method val
  let mSWire := mS && SomeIp.wireDomain .method val
  let mW := SomeIp.wireDomain .method val
  let eS := SomeIp.sourceDomain .event val
  let eSWire := eS && SomeIp.wireDomain .event val
  let eW := SomeIp.wireDomain .event val
  let ctors := s!"{bStr svcS}:{bStr svcSWire}:{bStr svcW}:{bStr instOk}:{bStr majOk}:{bStr mS}:{bStr mSWire}:{bStr mW}:{bStr eS}:{bStr eSWire}:{bStr eW}"

  let rkMethod ← mkRouteKeyVerdict svc maj res false
  let rkEvent ← mkRouteKeyVerdict svc maj res true

  let oor ← refusalTag .outOfRange
  let imgNew ←
    if !SomeIp.sourceDomain .service svc ||
       !SomeIp.wireDomain .instanceId inst ||
       !SomeIp.wireDomain .major maj ||
       !(SomeIp.sourceDomain .method res || SomeIp.sourceDomain .event res) then
      pure "na"
    else if !SomeIp.wireDomain .service svc then
      pure s!"err:service:{svc}:{oor}"
    else if !SomeIp.wireDomain .instanceId inst then
      pure s!"err:instance:{inst}:{oor}"
    else if !SomeIp.wireDomain .major maj then
      pure s!"err:major:{maj}:{oor}"
    else
      let rf : SomeIp.Field := if res < 0x8000 then .method else .event
      if !SomeIp.wireDomain rf res then
        pure s!"err:{fieldName rf}:{res}:{oor}"
      else
        pure s!"ok:{svc}:{inst}:{maj}:{res}"

  let mtByte := UInt8.ofNat mtRaw
  let mtVerdict ←
    match msgTypeName? mtByte with
    | some name =>
      if !isStandardMsgType mtByte then
        throw s!"ids {id}: msgTypeName? accepted non-standard byte {mtRaw}"
      -- Cross-check against live SomeIp.inbound on a valid 16B header with this kind.
      let probe : SomeIp.Wire :=
        { service := 1, resource := 1, length := 8, client := 1, session := 1,
          protocol := 1, major := 1, kind := mtByte, code := 0, body := [] }
      let stg := SomeIp.inbound (defaultContract true) { server := defaultEndpoint, remote := defaultEndpoint } probe.bytes false
      if stg == .unknownType then
        throw s!"ids {id}: SomeIp.inbound classified standard kind {mtRaw} as unknownType"
      pure s!"ok:{name}:{mtRaw}"
    | none =>
      if isStandardMsgType mtByte then
        throw s!"ids {id}: msgTypeName? rejected standard byte {mtRaw}"
      let probe : SomeIp.Wire :=
        { service := 1, resource := 1, length := 8, client := 1, session := 1,
          protocol := 1, major := 1, kind := mtByte, code := 0, body := [] }
      let stg := SomeIp.inbound (defaultContract true) { server := defaultEndpoint, remote := defaultEndpoint } probe.bytes false
      if stg != .unknownType then
        throw s!"ids {id}: SomeIp.inbound did not reject unknown kind {mtRaw}"
      pure "none"

  let rcByte := UInt8.ofNat rcRaw
  let rcVerdict ←
    if rcRaw ≤ 10 then
      if SomeIp.unlisted rcByte then
        throw s!"ids {id}: standard ReturnCode {rcRaw} marked unlisted by SomeIp.unlisted"
      pure s!"std:{rcRaw}"
    else
      pure s!"other:{rcRaw}"

  let sessVerdict := if session == 0 then "zero" else s!"nonzero:{session}"
  return s!"ids {id} {bStr srcOk} {bStr wireOk} {ctors} {rkMethod} {rkEvent} {imgNew} {mtVerdict} {rcVerdict} {sessVerdict}"

/-! ## Category 2: `table` -/

private def mkDeployContractForField (f : SomeIp.Field) (val : Nat) : SomeIp.Contract :=
  match f with
  | .service =>
    { server := defaultEndpoint
      address := { authority := "", service := val, instanceId := 1, major := 1, resource := 1 }
      kind := .request }
  | .instanceId =>
    { server := defaultEndpoint
      address := { authority := "", service := 1, instanceId := val, major := 1, resource := 1 }
      kind := .request }
  | .major =>
    { server := defaultEndpoint
      address := { authority := "", service := 1, instanceId := 1, major := val, resource := 1 }
      kind := .request }
  | .method =>
    { server := defaultEndpoint
      address := { authority := "", service := 1, instanceId := 1, major := 1, resource := val }
      kind := .request }
  | .event =>
    { server := defaultEndpoint
      address := { authority := "", service := 1, instanceId := 1, major := 1, resource := val }
      kind := .publish }

private def evalTableDeploy (f : SomeIp.Field) (cap : Nat) (activeRows : List (Nat × Nat))
    (depVal : Nat) : Except String String := do
  let inv ← refusalTag .invalidArgument
  let resExh ← refusalTag .resourceExhausted
  let baseTbl : SomeIp.Table := { field := f, direct := [], exceptions := activeRows }
  let c := mkDeployContractForField f depVal
  let depTbl := SomeIp.deployed c baseTbl
  let depRows := depTbl.rows
  let faults := SomeIp.tableFaults f depRows
  match SomeIp.conflict f depRows with
  | some first =>
    if faults.isEmpty then
      throw "SomeIp.conflict returned some on empty tableFaults"
    return s!"dep_err:conflict:{fieldName f}:{fmtFault first}:{faults.length}:{inv}"
  | none =>
    if depRows.length > cap then
      return s!"dep_err:cap:{fieldName f}:{depRows.length}:{cap}:{resExh}"
    let w := SomeIp.translate depTbl false depVal
    let s := SomeIp.translate depTbl true depVal
    return s!"dep_ok:{depRows.length}:{fmtRows depRows}:{fmtOptNat w}:{fmtOptNat s}"

private def evalTable (tokens : Array String) : Except String String := do
  if tokens.size < 4 then
    throw s!"table: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let submode := tokens[2]!
  match submode with
  | "faults" =>
    let field ← parseField (← parseToken tokens 3)
    let outCap ← parseNat (← parseToken tokens 4)
    let (rows, nextIdx) ← parsePairList tokens 5
    if nextIdx != tokens.size then
      throw s!"table {id} faults: trailing tokens ({nextIdx} != {tokens.size})"
    let faults := SomeIp.tableFaults field rows
    let written := min faults.length outCap
    let shown := faults.take outCap
    let csv := if shown.isEmpty then "-" else String.intercalate "," (shown.map fmtFault)
    return s!"table {id} faults {written} {faults.length} {csv}"

  | "build" =>
    let field ← parseField (← parseToken tokens 3)
    let cap ← parseNat (← parseToken tokens 4)
    let (direct, afterDir) ← parseNatList tokens 5
    let (exceptions, afterExc) ← parsePairList tokens afterDir
    let (queries, afterQ) ← parseNatList tokens afterExc
    let hasDep ← parseBool (← parseToken tokens afterQ)
    let (depOpt, endIdx) ←
      if hasDep then
        let v ← parseNat (← parseToken tokens (afterQ + 1))
        pure (some v, afterQ + 2)
      else
        pure (none, afterQ + 1)
    if endIdx != tokens.size then
      throw s!"table {id} build: trailing tokens ({endIdx} != {tokens.size})"

    let inv ← refusalTag .invalidArgument
    let resExh ← refusalTag .resourceExhausted
    let tbl : SomeIp.Table := { field, direct, exceptions }
    let rows := tbl.rows

    if exceptions.length > cap then
      return s!"table {id} build err:cap:{fieldName field}:{exceptions.length}:{cap}:{resExh}"
    if rows.length > cap then
      return s!"table {id} build err:cap:{fieldName field}:{cap + 1}:{cap}:{resExh}"

    let faults := SomeIp.tableFaults field rows
    match SomeIp.conflict field rows with
    | some first =>
      if faults.isEmpty then
        throw s!"table {id}: conflict some on empty tableFaults"
      return s!"table {id} build err:conflict:{fieldName field}:{fmtFault first}:{faults.length}:{inv}"
    | none =>
      if !faults.isEmpty then
        throw s!"table {id}: conflict none on non-empty tableFaults"
      let fwd := queries.map (fun q => fmtOptNat (SomeIp.translate tbl false q))
      let invQ := queries.map (fun q => fmtOptNat (SomeIp.translate tbl true q))
      let fwdCsv := if fwd.isEmpty then "-" else String.intercalate "," fwd
      let invCsv := if invQ.isEmpty then "-" else String.intercalate "," invQ
      let depStr ←
        match depOpt with
        | none => pure "-"
        | some depVal => evalTableDeploy field cap rows depVal
      return s!"table {id} build ok:{rows.length}:{bStr rows.isEmpty}:{fmtRows rows} {fwdCsv} {invCsv} {depStr}"

  | other => throw s!"table {id}: unknown submode {other}"

/-! ## Category 3: `mapping` -/

private structure MapSlots where
  service : Option SomeIp.Table := none
  instanceId : Option SomeIp.Table := none
  major : Option SomeIp.Table := none
  method : Option SomeIp.Table := none
  event : Option SomeIp.Table := none

private def MapSlots.get (m : MapSlots) : SomeIp.Field → Option SomeIp.Table
  | .service => m.service
  | .instanceId => m.instanceId
  | .major => m.major
  | .method => m.method
  | .event => m.event

private def MapSlots.set (m : MapSlots) (f : SomeIp.Field) (t : SomeIp.Table) : MapSlots :=
  match f with
  | .service => { m with service := some t }
  | .instanceId => { m with instanceId := some t }
  | .major => { m with major := some t }
  | .method => { m with method := some t }
  | .event => { m with event := some t }

private def MapSlots.toList (m : MapSlots) : List SomeIp.Table :=
  [m.service, m.instanceId, m.major, m.method, m.event].filterMap id

private def MapSlots.fmtLens (m : MapSlots) : String :=
  let slotLen : Option SomeIp.Table → String
    | none => "none"
    | some t => toString t.rows.length
  s!"{slotLen m.service}:{slotLen m.instanceId}:{slotLen m.major}:{slotLen m.method}:{slotLen m.event}"

private def deployMapSlot (cap : Nat) (c : SomeIp.Contract) (slot : Option SomeIp.Table) :
    Except String (Except String (Option SomeIp.Table)) := do
  let inv ← refusalTag .invalidArgument
  let resExh ← refusalTag .resourceExhausted
  match slot with
  | none => return .ok none
  | some tbl =>
    let base : SomeIp.Table := { field := tbl.field, direct := [], exceptions := tbl.rows }
    let dep := SomeIp.deployed c base
    let rows := dep.rows
    let faults := SomeIp.tableFaults tbl.field rows
    match SomeIp.conflict tbl.field rows with
    | some first =>
      return .error s!"tbl_conflict:{fieldName tbl.field}:{fmtFault first}:{faults.length}:{inv}"
    | none =>
      if rows.length > cap then
        return .error s!"tbl_cap:{fieldName tbl.field}:{rows.length}:{cap}:{resExh}"
      return .ok (some { field := tbl.field, direct := [], exceptions := rows })

private def mapFieldFwd (m : MapSlots) (f : SomeIp.Field) (x : Nat) :
    Except String (Except String Nat) := do
  let oor ← refusalTag .outOfRange
  match m.get f with
  | some t =>
    match SomeIp.translate t false x with
    | some w => return .ok w
    | none => return .error s!"unmapped_src:{fieldName f}:{x}:{oor}"
  | none =>
    match Option.guard (SomeIp.wireDomain f) x with
    | some w => return .ok w
    | none => return .error s!"no_wire:{fieldName f}:{x}:{oor}"

private def mapFieldInv (m : MapSlots) (f : SomeIp.Field) (x : Nat) :
    Except String (Except String Nat) := do
  let oor ← refusalTag .outOfRange
  match m.get f with
  | some t =>
    match SomeIp.translate t true x with
    | some s => return .ok s
    | none => return .error s!"unmapped_wire:{fieldName f}:{x}:{oor}"
  | none =>
    match Option.guard (SomeIp.wireDomain f) x with
    | some s => return .ok s
    | none => return .error s!"no_wire:{fieldName f}:{x}:{oor}"

private def evalMapping (tokens : Array String) : Except String String := do
  if tokens.size < 10 then
    throw s!"mapping: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let cap ← parseNat (← parseToken tokens 2)
  let nTables ← parseNat (← parseToken tokens 3)
  let mut idx := 4
  let mut rawTables : List SomeIp.Table := []
  for _ in [:nTables] do
    let f ← parseField (← parseToken tokens idx)
    let (dir, afterDir) ← parseNatList tokens (idx + 1)
    let (exc, afterExc) ← parsePairList tokens afterDir
    rawTables := rawTables ++ [{ field := f, direct := dir, exceptions := exc }]
    idx := afterExc

  let authBytes ← parseHexBytes (← parseToken tokens idx)
  let svc ← parseNat (← parseToken tokens (idx + 1))
  let inst ← parseNat (← parseToken tokens (idx + 2))
  let maj ← parseNat (← parseToken tokens (idx + 3))
  let res ← parseNat (← parseToken tokens (idx + 4))
  let doDeploy ← parseBool (← parseToken tokens (idx + 5))
  let invAuthBytes ← parseHexBytes (← parseToken tokens (idx + 6))
  let hasProbe ← parseBool (← parseToken tokens (idx + 7))
  let (probeOpt, endIdx) ←
    if hasProbe then
      let pSvc ← parseNat (← parseToken tokens (idx + 8))
      let pInst ← parseNat (← parseToken tokens (idx + 9))
      let pMaj ← parseNat (← parseToken tokens (idx + 10))
      let pRes ← parseNat (← parseToken tokens (idx + 11))
      pure (some (pSvc, pInst, pMaj, pRes), idx + 12)
    else
      pure (none, idx + 8)
  if endIdx != tokens.size then
    throw s!"mapping {id}: trailing tokens ({endIdx} != {tokens.size})"

  let inv ← refusalTag .invalidArgument

  -- Install tables (validating each is conflict-free and fits cap, checking duplicate fields).
  let mut slots : MapSlots := {}
  for t in rawTables do
    if t.rows.length > cap || (SomeIp.conflict t.field t.rows).isSome then
      throw s!"mapping {id}: input table for {fieldName t.field} must be valid and fit cap={cap}"
    if (slots.get t.field).isSome then
      return s!"mapping {id} setup_err:dup_field:{fieldName t.field}:{inv}"
    slots := slots.set t.field { field := t.field, direct := [], exceptions := t.rows }

  -- Validate UUri construction against UPProtocol.Transport.Uri.valid.
  let some authStr := asciiStringOfBytes? authBytes
    | return s!"mapping {id} uuri_err:{inv}"
  let uri : Uri := { authority := authStr, service := svc, instanceId := inst, major := maj, resource := res }
  if !uri.valid then
    return s!"mapping {id} uuri_err:{inv}"

  let isMethod := 1 ≤ res && res ≤ 0x7FFF
  let isEvent := 0x8000 ≤ res && res ≤ 0xFFFE
  let contract : SomeIp.Contract :=
    { server := defaultEndpoint
      address := uri
      kind := if isMethod then .request else .publish
      tables := slots.toList }

  -- Optional deploy_for_uri.
  let (depVerdict, effSlotsOpt) ←
    if !doDeploy then
      pure ("skip", some slots)
    else if !uri.concrete then
      pure (s!"dep_err:non_concrete:{inv}", none)
    else if !isMethod && !isEvent then
      pure (s!"dep_err:invalid_res:{res}:{inv}", none)
    else
      match ← deployMapSlot cap contract slots.service with
      | .error e => pure (s!"dep_err:{e}", none)
      | .ok sSvc =>
        match ← deployMapSlot cap contract slots.instanceId with
        | .error e => pure (s!"dep_err:{e}", none)
        | .ok sInst =>
          match ← deployMapSlot cap contract slots.major with
          | .error e => pure (s!"dep_err:{e}", none)
          | .ok sMaj =>
            if isMethod then
              match ← deployMapSlot cap contract slots.method with
              | .error e => pure (s!"dep_err:{e}", none)
              | .ok sMeth =>
                let m2 : MapSlots :=
                  { service := sSvc, instanceId := sInst, major := sMaj,
                    method := sMeth, event := slots.event }
                pure (s!"dep_ok:{m2.fmtLens}", some m2)
            else
              match ← deployMapSlot cap contract slots.event with
              | .error e => pure (s!"dep_err:{e}", none)
              | .ok sEvt =>
                let m2 : MapSlots :=
                  { service := sSvc, instanceId := sInst, major := sMaj,
                    method := slots.method, event := sEvt }
                pure (s!"dep_ok:{m2.fmtLens}", some m2)

  match effSlotsOpt with
  | none =>
    return s!"mapping {id} {depVerdict} - -"
  | some effSlots =>
    -- Forward to_image.
    let (fwdVerdict, fwdImgOpt) ←
      if !uri.concrete then
        pure (s!"fwd_err:non_concrete:{inv}", none)
      else if !isMethod && !isEvent then
        pure (s!"fwd_err:invalid_res:{res}:{inv}", none)
      else
        let resField : SomeIp.Field := if isMethod then .method else .event
        match ← mapFieldFwd effSlots .service svc with
        | .error e => pure (s!"fwd_err:{e}", none)
        | .ok wSvc =>
          match ← mapFieldFwd effSlots .instanceId inst with
          | .error e => pure (s!"fwd_err:{e}", none)
          | .ok wInst =>
            match ← mapFieldFwd effSlots .major maj with
            | .error e => pure (s!"fwd_err:{e}", none)
            | .ok wMaj =>
              match ← mapFieldFwd effSlots resField res with
              | .error e => pure (s!"fwd_err:{e}", none)
              | .ok wRes =>
                -- Cross-check against live SomeIp.image when deployed (or when no deploy needed).
                if doDeploy then
                  let some specImg := SomeIp.image contract
                    | throw s!"mapping {id}: SomeIp.image returned none after deploy_for_uri succeeded"
                  if specImg.service.toNat != wSvc || specImg.instanceId.toNat != wInst ||
                     specImg.major.toNat != wMaj || specImg.resource.toNat != wRes then
                    throw s!"mapping {id}: SomeIp.image disagreed with deployed forward image"
                pure (s!"fwd_ok:{wSvc}:{wInst}:{wMaj}:{wRes}", some (wSvc, wInst, wMaj, wRes))

    -- Inverse to_uri.
    let targetImgOpt :=
      match probeOpt with
      | some p => some p
      | none => fwdImgOpt

    let invVerdict ←
      match targetImgOpt with
      | none => pure "-"
      | some (tSvc, tInst, tMaj, tRes) =>
        match asciiStringOfBytes? invAuthBytes with
        | none => pure s!"inv_auth_err:{inv}"
        | some invAuthStr =>
          if !host invAuthStr then
            pure s!"inv_auth_err:{inv}"
          else if invAuthStr == "*" then
            pure s!"inv_err:invalid_auth:{inv}"
          else
            let tIsMethod := 0 < tRes && tRes < 0x8000
            let tIsEvent := 0x8000 ≤ tRes && tRes < 0xFFFF
            if !tIsMethod && !tIsEvent then
              pure s!"inv_err:invalid_res:{tRes}:{inv}"
            else
              let tResField : SomeIp.Field := if tIsMethod then .method else .event
              match ← mapFieldInv effSlots .service tSvc with
              | .error e => pure s!"inv_err:{e}"
              | .ok sSvc =>
                match ← mapFieldInv effSlots .instanceId tInst with
                | .error e => pure s!"inv_err:{e}"
                | .ok sInst =>
                  match ← mapFieldInv effSlots .major tMaj with
                  | .error e => pure s!"inv_err:{e}"
                  | .ok sMaj =>
                    match ← mapFieldInv effSlots tResField tRes with
                    | .error e => pure s!"inv_err:{e}"
                    | .ok sRes =>
                      pure s!"inv_ok:{fmtHexBytes invAuthBytes}:{sSvc}:{sInst}:{sMaj}:{sRes}"

    return s!"mapping {id} {depVerdict} {fwdVerdict} {invVerdict}"

/-! ## Category 4: `header_build` -/

private def evalEncodeMessage (w : SomeIp.Wire) (outCap : Nat) : Except String String := do
  let inv ← refusalTag .invalidArgument
  let resExh ← refusalTag .resourceExhausted
  let oor ← refusalTag .outOfRange
  if w.body.length + 8 ≥ 2 ^ 32 then
    return s!"enc_err:overflow:{oor}"
  let expected := w.body.length + 8
  if w.length.toNat != expected then
    return s!"enc_err:len_mismatch:{w.length.toNat}:{expected}:{inv}"
  let needed := 16 + w.body.length
  if outCap < needed then
    return s!"enc_err:out_small:{needed}:{resExh}"
  let full := w.bytes
  if full.length != needed then
    throw s!"SomeIp.Wire.bytes length mismatch: {full.length} != {needed}"
  if SomeIp.parse full != some w then
    throw "SomeIp.parse failed to round-trip SomeIp.Wire.bytes"
  return s!"enc_ok:{needed}:{fmtHexBytes full}"

private def evalHeaderBuild (tokens : Array String) : Except String String := do
  if tokens.size < 4 then
    throw s!"header_build: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let submode := tokens[2]!
  let inv ← refusalTag .invalidArgument
  let oor ← refusalTag .outOfRange

  match submode with
  | "req" =>
    if tokens.size != 13 then
      throw s!"header_build {id} req: expected 13 tokens, got {tokens.size}"
    let isEventRoute ← parseBool tokens[3]!
    let svc ← parseNat tokens[4]!
    let maj ← parseNat tokens[5]!
    let res ← parseNat tokens[6]!
    let client ← parseNat tokens[7]!
    let session ← parseNat tokens[8]!
    let payload ← parseHexBytes tokens[9]!
    let lenOverride ← parseBool tokens[10]!
    let overrideVal ← parseNat tokens[11]!
    let outCap ← parseNat tokens[12]!

    if isEventRoute then
      return s!"header_build {id} req err:route_kind:method:event:{inv}"
    if session == 0 then
      return s!"header_build {id} req err:zero_req_sess:{inv}"
    if payload.length + 8 ≥ 2 ^ 32 then
      return s!"header_build {id} req err:overflow:{oor}"
    let lenVal := if lenOverride then overrideVal else payload.length + 8
    let hdrWire : SomeIp.Wire :=
      { service := UInt16.ofNat svc, resource := UInt16.ofNat res,
        length := UInt32.ofNat lenVal, client := UInt16.ofNat client,
        session := UInt16.ofNat session, protocol := 1, major := UInt8.ofNat maj,
        kind := 0x00, code := 0x00, body := [] }
    let msgWire : SomeIp.Wire := { hdrWire with body := payload }
    let encStr ← evalEncodeMessage msgWire outCap
    return s!"header_build {id} req ok:{fmtHexBytes hdrWire.bytes} {encStr}"

  | "evt" =>
    if tokens.size != 10 then
      throw s!"header_build {id} evt: expected 10 tokens, got {tokens.size}"
    let isEventRoute ← parseBool tokens[3]!
    let svc ← parseNat tokens[4]!
    let maj ← parseNat tokens[5]!
    let res ← parseNat tokens[6]!
    let session ← parseNat tokens[7]!
    let payload ← parseHexBytes tokens[8]!
    let outCap ← parseNat tokens[9]!

    if !isEventRoute then
      return s!"header_build {id} evt err:route_kind:event:method:{inv}"
    if payload.length + 8 ≥ 2 ^ 32 then
      return s!"header_build {id} evt err:overflow:{oor}"
    let hdrWire : SomeIp.Wire :=
      { service := UInt16.ofNat svc, resource := UInt16.ofNat res,
        length := UInt32.ofNat (payload.length + 8), client := 0,
        session := UInt16.ofNat session, protocol := 1, major := UInt8.ofNat maj,
        kind := 0x02, code := 0x00, body := [] }
    let msgWire : SomeIp.Wire := { hdrWire with body := payload }
    let encStr ← evalEncodeMessage msgWire outCap
    return s!"header_build {id} evt ok:{fmtHexBytes hdrWire.bytes} {encStr}"

  | "ans" =>
    if tokens.size != 12 then
      throw s!"header_build {id} ans: expected 12 tokens, got {tokens.size}"
    let reqSvc ← parseNat tokens[3]!
    let reqRes ← parseNat tokens[4]!
    let reqClient ← parseNat tokens[5]!
    let reqSession ← parseNat tokens[6]!
    let reqMaj ← parseNat tokens[7]!
    let ansKindRaw ← parseNat tokens[8]!
    let retCodeRaw ← parseNat tokens[9]!
    let payload ← parseHexBytes tokens[10]!
    let outCap ← parseNat tokens[11]!

    let reqWire : SomeIp.Wire :=
      { service := UInt16.ofNat reqSvc, resource := UInt16.ofNat reqRes,
        length := 8, client := UInt16.ofNat reqClient,
        session := UInt16.ofNat reqSession, protocol := 1, major := UInt8.ofNat reqMaj,
        kind := 0x00, code := 0x00, body := [] }
    let codeByte := UInt8.ofNat retCodeRaw
    let genWire := SomeIp.generated reqWire codeByte

    if ansKindRaw != 0x80 && ansKindRaw != 0x81 then
      return s!"header_build {id} ans err:bad_ans_type:{ansKindRaw}:{inv}"
    if ansKindRaw == 0x81 && retCodeRaw == 0 then
      -- Cross-check live SomeIp.answerSlot (`error_zero_refused`).
      let badErr : SomeIp.Wire := { genWire with kind := 0x81, code := 0, body := [] }
      if (SomeIp.answerSlot (defaultContract true) badErr).isSome then
        throw s!"header_build {id} ans: SomeIp.answerSlot accepted ERROR with return_code=0"
      return s!"header_build {id} ans err:zero_err_code:{inv}"
    if payload.length + 8 ≥ 2 ^ 32 then
      return s!"header_build {id} ans err:overflow:{oor}"
    let hdrWire : SomeIp.Wire :=
      { genWire with
        length := UInt32.ofNat (payload.length + 8),
        kind := UInt8.ofNat ansKindRaw,
        body := [] }
    let msgWire : SomeIp.Wire := { hdrWire with body := payload }
    let encStr ← evalEncodeMessage msgWire outCap
    return s!"header_build {id} ans ok:{fmtHexBytes hdrWire.bytes} {encStr}"

  | "len" =>
    if tokens.size != 4 then
      throw s!"header_build {id} len: expected 4 tokens, got {tokens.size}"
    let payloadLen ← parseNat tokens[3]!
    if payloadLen + 8 < 2 ^ 32 then
      return s!"header_build {id} len ok:{payloadLen + 8}"
    else
      return s!"header_build {id} len err:overflow:{oor}"

  | other => throw s!"header_build {id}: unknown submode {other}"

/-! ## Category 5: `header_decode` -/

private def evalHeaderDecode (tokens : Array String) : Except String String := do
  if tokens.size != 3 then
    throw s!"header_decode: expected 3 tokens, got {tokens.size}"
  let id := tokens[1]!
  let wire ← parseHexBytes tokens[2]!
  let isSdPrefix := wire.take 4 == [255, 255, 129, 0]
  let udpCtx : SomeIp.Context :=
    { server := defaultEndpoint, remote := defaultEndpoint, association := none, fromServer := false }
  let stg := SomeIp.inbound (defaultContract true) udpCtx wire false

  match ← decodeWireVerdict wire with
  | .error errTok =>
    -- Cross-check live SomeIp.inbound stage on non-SD frames.
    if !isSdPrefix then
      if errTok.startsWith "short:" || errTok.startsWith "min_len:" || errTok.startsWith "len_mismatch:" then
        if stg != .discarded then
          throw s!"header_decode {id}: expected SomeIp.inbound=.discarded for {errTok}"
      else if errTok.startsWith "bad_proto:" then
        if stg != .badProtocol then
          throw s!"header_decode {id}: expected SomeIp.inbound=.badProtocol for {errTok}"
      else if errTok.startsWith "bad_type:" then
        if stg != .unknownType then
          throw s!"header_decode {id}: expected SomeIp.inbound=.unknownType for {errTok}"
    return s!"header_decode {id} err:{errTok}"
  | .ok w =>
    if w.bytes != wire then
      throw s!"header_decode {id}: Wire.bytes did not reconstruct original wire bytes"
    if !isSdPrefix then
      match stg with
      | .discarded => throw s!"header_decode {id}: SomeIp.inbound rejected valid frame as discarded"
      | .badProtocol => throw s!"header_decode {id}: SomeIp.inbound rejected valid frame as badProtocol"
      | .unknownType => throw s!"header_decode {id}: SomeIp.inbound rejected valid frame as unknownType"
      | _ => pure ()
    let okStr ← fmtWireOk w
    return s!"header_decode {id} {okStr}"

/-! ## Category 6: `cookie` -/

private def evalCookie (tokens : Array String) : Except String String := do
  if tokens.size < 4 then
    throw s!"cookie: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let submode := tokens[2]!
  match submode with
  | "raw" =>
    if tokens.size != 7 then
      throw s!"cookie {id} raw: expected 7 tokens, got {tokens.size}"
    let isTcp ← parseBool tokens[3]!
    let connId ← parseNat tokens[4]!
    let fromServer ← parseBool tokens[5]!
    let wire ← parseHexBytes tokens[6]!
    let ctx : SomeIp.Context :=
      { server := defaultEndpoint
        remote := defaultEndpoint
        association := if isTcp then some connId else none
        fromServer }
    match ← decodeWireVerdict wire with
    | .error errTok =>
      return s!"cookie {id} raw decode_err:{errTok}"
    | .ok w =>
      let isC := SomeIp.cookie ctx w
      if isC then
        let stg := SomeIp.inbound (defaultContract true) ctx wire false
        if stg != .control then
          throw s!"cookie {id} raw: SomeIp.cookie=true but SomeIp.inbound != .control"
      return s!"cookie {id} raw ok:{bStr isC}"

  | "hdr" =>
    if tokens.size != 16 then
      throw s!"cookie {id} hdr: expected 16 tokens, got {tokens.size}"
    let isTcp ← parseBool tokens[3]!
    let connId ← parseNat tokens[4]!
    let fromServer ← parseBool tokens[5]!
    let svc ← parseNat tokens[6]!
    let res ← parseNat tokens[7]!
    let len ← parseNat tokens[8]!
    let client ← parseNat tokens[9]!
    let session ← parseNat tokens[10]!
    let proto ← parseNat tokens[11]!
    let maj ← parseNat tokens[12]!
    let kind ← parseNat tokens[13]!
    let code ← parseNat tokens[14]!
    let body ← parseHexBytes tokens[15]!
    let ctx : SomeIp.Context :=
      { server := defaultEndpoint
        remote := defaultEndpoint
        association := if isTcp then some connId else none
        fromServer }
    let w : SomeIp.Wire :=
      { service := UInt16.ofNat svc, resource := UInt16.ofNat res,
        length := UInt32.ofNat len, client := UInt16.ofNat client,
        session := UInt16.ofNat session, protocol := UInt8.ofNat proto,
        major := UInt8.ofNat maj, kind := UInt8.ofNat kind,
        code := UInt8.ofNat code, body }
    let isC := SomeIp.cookie ctx w
    return s!"cookie {id} hdr ok:{bStr isC}"

  | other => throw s!"cookie {id}: unknown submode {other}"

private def evalLine (line : String) : Except String String := do
  let tokens := (line.splitOn " ").filter (!·.isEmpty) |>.toArray
  if tokens.isEmpty then throw "empty line"
  match tokens[0]! with
  | "ids" => evalIds tokens
  | "table" => evalTable tokens
  | "mapping" => evalMapping tokens
  | "header_build" => evalHeaderBuild tokens
  | "header_decode" => evalHeaderDecode tokens
  | "cookie" => evalCookie tokens
  | tag => throw s!"unknown vector kind: {tag}"

end UpTransportSomeipDrt

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  let mut lineNo : Nat := 0
  for raw in input.splitOn "\n" do
    lineNo := lineNo + 1
    let trimmed := raw.trimAscii.toString
    if !trimmed.isEmpty then
      match UpTransportSomeipDrt.evalLine trimmed with
      | .ok out => IO.println out
      | .error msg =>
        IO.eprintln s!"DRT_ORACLE_ERROR line {lineNo}: {msg}"
        return 1
  return 0
