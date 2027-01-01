// SPDX-License-Identifier: Apache-2.0
use up_transport_someip_core::cookie::is_magic_cookie;
use up_transport_someip_core::error::CodecError;
use up_transport_someip_core::header::read_be_u16;
use up_transport_someip_core::ids::ServiceId;
use up_transport_someip_core::mapping::deploy_slot;
use up_transport_someip_core::table::collect_table_faults_prefix;

fn main() {
    let _ = is_magic_cookie;
    let _: Option<CodecError> = None;
    let _ = read_be_u16(&[], 0);
    let _: Option<ServiceId> = None;
    let _ = deploy_slot::<1>(None, 1);
    let _ = collect_table_faults_prefix;
}
