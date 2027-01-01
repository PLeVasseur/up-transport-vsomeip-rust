// SPDX-License-Identifier: Apache-2.0
use up_core::{AuthorityName, EntityId, UUri};
use up_transport_someip_core::{IdentifierField, IdentifierTable, UriMapping};

fn require_copy<T: Copy>(_: T) {}

fn table_not_copy() {
    let tbl = IdentifierTable::<4>::try_from_parts(IdentifierField::Method, &[1], &[]).unwrap();
    require_copy(tbl);
}

fn mapping_not_copy() {
    let mapping = UriMapping::<4>::identity();
    require_copy(mapping);
}

fn table_use_after_move() {
    let tbl = IdentifierTable::<4>::try_from_parts(IdentifierField::Method, &[1], &[]).unwrap();
    let moved = tbl;
    let _ = tbl.len();
    let _ = moved;
}

fn table_use_after_with_direct() {
    let tbl = IdentifierTable::<4>::try_from_parts(IdentifierField::Method, &[1], &[]).unwrap();
    let _updated = tbl.with_direct(2).unwrap();
    let _ = tbl.to_wire(1);
}

fn mapping_use_after_with_table() {
    let tbl = IdentifierTable::<4>::try_from_parts(IdentifierField::Method, &[1], &[]).unwrap();
    let mapping = UriMapping::<4>::identity();
    let _updated = mapping.with_table(tbl).unwrap();
    let _ = mapping.table(IdentifierField::Method);
}

fn mapping_use_after_deploy() {
    let auth = AuthorityName::from_valid_bytes(b"ecu1").unwrap();
    let uri = UUri::new(auth, EntityId::from_parts(0x1234, 1), 1, 1).unwrap();
    let mapping = UriMapping::<4>::identity();
    let _deployed = mapping.deploy_for_uri(&uri).unwrap();
    let _ = mapping.to_image(&uri);
}

fn main() {
    table_not_copy();
    mapping_not_copy();
    table_use_after_move();
    table_use_after_with_direct();
    mapping_use_after_with_table();
    mapping_use_after_deploy();
}
