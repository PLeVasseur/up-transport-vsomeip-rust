-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Transport.SomeIp

/-!
# G10 differential oracle for `up-transport-someip-core` C2

Direct evaluation of the pinned `up-spec-lean4` specification (`UPProtocol.Spec.Transport.SomeIp`),
including `SomeIp.Contract`, `SomeIp.deployed`, and `SomeIp.image`.
Neither Aeneas nor any Rust model is imported.
-/

open UPProtocol UPProtocol.Transport UPProtocol.Transport.SomeIp

namespace Oracle

def nybble (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else c.toNat - 87

def parseBytes (s : String) : Bytes :=
  let rec go : List Char → Bytes
    | a :: b :: rest => UInt8.ofNat (16 * nybble a + nybble b) :: go rest
    | _ => []
  if s == "-" then [] else go s.toList

def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hexOf (xs : Bytes) : String :=
  if xs.isEmpty then "-"
  else String.ofList (xs.flatMap fun b => [hexChar (b.toNat / 16), hexChar (b.toNat % 16)])

def fieldOf : Nat → Field
  | 0 => .service
  | 1 => .instanceId
  | 2 => .major
  | 3 => .method
  | _ => .event

def u16List : Bytes → List Nat
  | a :: b :: rest => (a.toNat * 256 + b.toNat) :: u16List rest
  | _ => []

def pairList : Bytes → List (Nat × Nat)
  | a :: b :: c :: d :: rest =>
    (a.toNat * 256 + b.toNat, c.toNat * 256 + d.toNat) :: pairList rest
  | _ => []

def fmtOptNat : Option Nat → String
  | some n => toString n
  | none => "none"

def fmtFault : TableFault → String
  | ((s1, w1), none) => s!"{s1}:{w1}/none"
  | ((s1, w1), some (s2, w2)) => s!"{s1}:{w1}/{s2}:{w2}"

def opDomainBounds (fIdx val : Nat) : String :=
  let f := fieldOf fIdx
  let s := sourceDomain f val
  let w := wireDomain f val
  let br := if w then "both_valid" else if s then "source_only" else "neither"
  s!"source={s}\twire={w}\tbranch={br}"

def opTableValidate (fIdx cap : Nat) (dirHex excHex : String) : String :=
  let f := fieldOf fIdx
  let direct := u16List (parseBytes dirHex)
  let exceptions := pairList (parseBytes excHex)
  let tbl : Table := { field := f, direct := direct, exceptions := exceptions }
  let rows := tbl.rows
  let faults := tableFaults f rows
  let conf := conflict f rows
  if rows.length > cap then
    s!"status=capacity\trows={rows.length}\tfaults={faults.length}\tfirst=none\tbranch=capacity"
  else
    match conf with
    | none =>
      s!"status=ok\trows={rows.length}\tfaults=0\tfirst=none\tbranch=ok"
    | some ft =>
      let br := match ft.2 with | none => "conflict_range" | some _ => "conflict_collision"
      s!"status=conflict\trows={rows.length}\tfaults={faults.length}\tfirst={fmtFault ft}\tbranch={br}"

def opTableTranslate (fIdx s0 w0 d0 probe : Nat) : String :=
  let f := fieldOf fIdx
  let tbl : Table := { field := f, direct := [d0], exceptions := [(s0, w0)] }
  match conflict f tbl.rows with
  | some _ =>
    "fwd=none\tinv=none\trt_fwd=none\trt_inv=none\tbranch=conflict"
  | none =>
    let fwd := translate tbl false probe
    let inv := translate tbl true probe
    let rtFwd := match fwd with | some w => translate tbl true w | none => none
    let rtInv := match inv with | some s => translate tbl false s | none => none
    let br := match fwd, inv with
      | some _, some _ => "ok_both"
      | some _, none => "ok_fwd_only"
      | none, some _ => "ok_inv_only"
      | none, none => "ok_neither"
    s!"fwd={fmtOptNat fwd}\tinv={fmtOptNat inv}\trt_fwd={fmtOptNat rtFwd}\trt_inv={fmtOptNat rtInv}\tbranch={br}"

def remapTables : List Table :=
  [ { field := .service, direct := [0x1234], exceptions := [(0, 1), (0xFFFE, 2)] },
    { field := .instanceId, direct := [1], exceptions := [(0xFFFE, 7)] },
    { field := .major, direct := [1], exceptions := [(254, 0)] },
    { field := .method, direct := [0x0001], exceptions := [(0x7FFF, 0x0002)] },
    { field := .event, direct := [0x8001], exceptions := [(0x8000, 0x8002)] } ]

def opUriMap (svc inst maj res mode : Nat) : String :=
  let ep : Endpoint := { host := "127.0.0.1", port := 30490 }
  let auth := if mode == 2 then "*" else if mode == 3 then "" else "ecu.local"
  let u : Uri := { authority := auth, service := svc, instanceId := inst, major := maj, resource := res }
  let isMethod := res < 32768
  let kind : UMessageType := if isMethod then .request else .publish
  let tables := if mode == 1 || mode == 3 then remapTables else []
  let c : Contract := { server := ep, address := u, kind := kind, tables := tables }
  match image c with
  | some img =>
    let resField := if isMethod then Field.method else Field.event
    let invOf (f : Field) (w : Nat) : Option Nat :=
      match c.tables.find? (·.field == f) with
      | none => Option.guard (wireDomain f) w
      | some t => translate (deployed c t) true w
    let rt :=
      match invOf .service img.service.toNat, invOf .instanceId img.instanceId.toNat,
            invOf .major img.major.toNat, invOf resField img.resource.toNat with
      | some sb, some ib, some mb, some rb => s!"{u.authority}/{sb}/{ib}/{mb}/{rb}"
      | _, _, _, _ => "none"
    let br := if u.authority.isEmpty then
        if isMethod then "ok_local_method" else "ok_local_event"
      else if isMethod then "ok_method" else "ok_event"
    s!"img={img.service.toNat}/{img.instanceId.toNat}/{img.major.toNat}/{img.resource.toNat}\trt={rt}\tbranch={br}"
  | none =>
    let br :=
      if !u.concrete then "non_concrete"
      else if res == 0 then "invalid_resource"
      else if !tables.isEmpty then
        match tables.find? (fun t => (conflict t.field (deployed c t).rows).isSome) with
        | some t => match t.field with
          | .instanceId => "instance_conflict"
          | .major => "major_conflict"
          | _ => "deploy_conflict"
        | none => "other"
      else "no_wire_image"
    s!"img=none\trt=none\tbranch={br}"

def opHeaderEncodeDecode (bsHex : String) (outCap fixLen : Nat) : String :=
  let raw := parseBytes bsHex
  let bs := if fixLen == 1 && 16 ≤ raw.length then
      let lenField := 8 + (raw.length - 16)
      raw.take 4 ++ (little 4 lenField).reverse ++ raw.drop 8
    else raw
  match parse bs with
  | none =>
    s!"parsed=none\tenc=none\tuntouched=true\tbranch=short"
  | some w =>
    let expectedLen := 8 + w.body.length
    let hdr := s!"{w.service.toNat}:{w.resource.toNat}:{w.length.toNat}:{w.client.toNat}:{w.session.toNat}:{w.protocol.toNat}:{w.major.toNat}:{w.kind.toNat}:{w.code.toNat}"
    if w.length.toNat != expectedLen then
      s!"parsed={hdr}\tenc=none\tuntouched=true\tbranch=length_mismatch"
    else
      let enc := w.bytes
      if outCap < enc.length then
        s!"parsed={hdr}\tenc=none\tuntouched=true\tbranch=output_too_small"
      else
        let rtOk := parse enc == some w
        s!"parsed={hdr}\tenc={hexOf enc}\tuntouched={rtOk}\tbranch=ok_encode"

def cookieWire (variant : Nat) : Bytes :=
  let baseClient : Bytes :=
    [0xFF, 0xFF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x08,
     0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x01, 0x01, 0x00]
  let baseServer : Bytes :=
    [0xFF, 0xFF, 0x80, 0x00, 0x00, 0x00, 0x00, 0x08,
     0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x01, 0x02, 0x00]
  match variant with
  | 0 => baseClient
  | 1 => baseServer
  | 2 => baseClient ++ [0x42]
  | 3 => [0xFF, 0xFE, 0x00, 0x00, 0x00, 0x00, 0x00, 0x08,
          0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x01, 0x01, 0x00]
  | 4 => [0xFF, 0xFF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x09,
          0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x01, 0x01, 0x00]
  | 5 => [0xFF, 0xFF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x08,
          0xDE, 0xAC, 0xBE, 0xEF, 0x01, 0x01, 0x01, 0x00]
  | 6 => [0xFF, 0xFF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x08,
          0xDE, 0xAD, 0xBE, 0xEE, 0x01, 0x01, 0x01, 0x00]
  | 7 => [0xFF, 0xFF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x08,
          0xDE, 0xAD, 0xBE, 0xEF, 0x02, 0x01, 0x01, 0x00]
  | 8 => [0xFF, 0xFF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x08,
          0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x02, 0x01, 0x00]
  | _ => [0xFF, 0xFF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x08,
          0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x01, 0x01, 0x01]

def opMagicCookie (carrier dir variant : Nat) : String :=
  let ep : Endpoint := { host := "127.0.0.1", port := 30490 }
  let assoc : Option Nat := if carrier == 0 then none else some carrier
  let fromServer := dir == 1
  let ctx : Context := { server := ep, remote := ep, association := assoc, fromServer := fromServer }
  match parse (cookieWire variant) with
  | none => "cookie=false\tbranch=field_mismatch"
  | some w =>
    let isC := cookie ctx w
    let br :=
      if carrier == 0 then "udp_refused"
      else if isC && !fromServer then "cookie_client"
      else if isC && fromServer then "cookie_server"
      else if (variant == 0 && fromServer) || (variant == 1 && !fromServer) then "dir_mismatch"
      else "field_mismatch"
    s!"cookie={isC}\tbranch={br}"

def opWireLengthBoundary (len : Nat) : String :=
  if len + 8 < 2 ^ 32 then
    s!"len={len + 8}\tbranch=ok"
  else
    "len=overflow\tbranch=overflow"

def run : String → List String → String
  | "domain_bounds", [f, v] => opDomainBounds f.toNat! v.toNat!
  | "table_validate_and_faults", [f, cap, d, e] => opTableValidate f.toNat! cap.toNat! d e
  | "table_translate_roundtrip", [f, s0, w0, d0, p] =>
    opTableTranslate f.toNat! s0.toNat! w0.toNat! d0.toNat! p.toNat!
  | "uri_map_roundtrip", [s, i, m, r, mode] =>
    opUriMap s.toNat! i.toNat! m.toNat! r.toNat! mode.toNat!
  | "header_encode_decode", [bs, cap, fl] => opHeaderEncodeDecode bs cap.toNat! fl.toNat!
  | "magic_cookie", [c, d, v] => opMagicCookie c.toNat! d.toNat! v.toNat!
  | "wire_length_boundary", [l] => opWireLengthBoundary l.toNat!
  | _, _ => "invalid=vector\tbranch=invalid"

end Oracle

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := String.ofList (line.toList.filter (· != (Char.ofNat 10)))
  match line.splitOn "\t" with
  | cid :: op :: args => stdout.putStrLn s!"{cid}\t{op}\t{Oracle.run op args}"
  | _ => pure ()
  loop stdin stdout

def main : IO UInt32 := do
  loop (← IO.getStdin) (← IO.getStdout)
  return 0
