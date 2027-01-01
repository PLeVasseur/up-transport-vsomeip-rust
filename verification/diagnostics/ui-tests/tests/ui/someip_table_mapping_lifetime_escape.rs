// SPDX-License-Identifier: Apache-2.0
use up_transport_someip_core::{IdentifierField, IdentifierTable, UriMapping};

fn rows_outlive_table() {
    let escaped = {
        let tbl = IdentifierTable::<4>::try_from_parts(IdentifierField::Method, &[1], &[]).unwrap();
        tbl.rows()
    };
    let _ = escaped.len();
}

fn table_ref_outlives_mapping() {
    let escaped = {
        let tbl = IdentifierTable::<4>::try_from_parts(IdentifierField::Method, &[1], &[]).unwrap();
        let mapping = UriMapping::<4>::identity().with_table(tbl).unwrap();
        mapping.table(IdentifierField::Method)
    };
    let _ = escaped;
}

fn table_rows_outlive_mapping() {
    let escaped = {
        let tbl = IdentifierTable::<4>::try_from_parts(IdentifierField::Method, &[1], &[]).unwrap();
        let mapping = UriMapping::<4>::identity().with_table(tbl).unwrap();
        mapping.table(IdentifierField::Method).unwrap().rows()
    };
    let _ = escaped.len();
}

fn move_table_while_rows_live() {
    let tbl = IdentifierTable::<4>::try_from_parts(IdentifierField::Method, &[1], &[]).unwrap();
    let rows = tbl.rows();
    let _updated = tbl.with_direct(2).unwrap();
    let _ = rows.len();
}

fn move_mapping_while_table_borrowed() {
    let m_tbl = IdentifierTable::<4>::try_from_parts(IdentifierField::Method, &[1], &[]).unwrap();
    let s_tbl = IdentifierTable::<4>::try_from_parts(IdentifierField::Service, &[1], &[]).unwrap();
    let mapping = UriMapping::<4>::identity().with_table(m_tbl).unwrap();
    let borrowed = mapping.table(IdentifierField::Method);
    let _updated = mapping.with_table(s_tbl).unwrap();
    let _ = borrowed;
}

fn main() {
    rows_outlive_table();
    table_ref_outlives_mapping();
    table_rows_outlive_mapping();
    move_table_while_rows_live();
    move_mapping_while_table_borrowed();
}
