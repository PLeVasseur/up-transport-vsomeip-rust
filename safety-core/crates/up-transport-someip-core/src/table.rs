// SPDX-License-Identifier: Apache-2.0
//! Const-generic identifier translation tables and traversal-order fault collection
//! (`UPProtocol.Spec.Transport.SomeIp` `Table`, `Table.rows`, `TableFault`, `tableFaults`,
//! `conflict`, `translate`, `deployed`).

use crate::error::TableError;
use crate::ids::{is_source_valid, is_wire_valid, IdentifierField};
#[cfg(not(charon))]
use core::fmt;

/// One `(source, wire)` pair inside a SOME/IP identifier translation table.
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash, PartialOrd, Ord))]
pub struct IdentifierRow {
    /// uProtocol source identifier value.
    pub source: u16,
    /// SOME/IP wire identifier value.
    pub wire: u16,
}

impl IdentifierRow {
    /// Zeroed sentinel row used for unused tail slots inside fixed arrays.
    pub const ZERO: Self = Self { source: 0, wire: 0 };

    /// Construct an identifier translation row from its `(source, wire)` pair.
    pub const fn new(source: u16, wire: u16) -> Self {
        Self { source, wire }
    }
}

/// One range fault (`second == None`) or colliding row pair (`second == Some(partner)`),
/// matching `SomeIp.TableFault`.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct TableFault {
    /// Primary offending row.
    pub first: IdentifierRow,
    /// Later colliding row, or `None` when `first` itself violates domain bounds.
    pub second: Option<IdentifierRow>,
}

/// Result of writing table faults into a caller-supplied slice.
///
/// `total` is a `u128` so even the quadratic worst case `n * (n + 1) / 2` over any 32-bit or
/// 64-bit `usize` slice length is represented exactly without saturation.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct FaultSummary {
    /// Number of faults written into `out` (`<= out.len()`).
    pub written: usize,
    /// Exact unclipped total number of faults discovered across `rows`.
    pub total: u128,
}

fn read_row_or_zero(rows: &[IdentifierRow], idx: usize) -> IdentifierRow {
    match rows.get(idx) {
        Some(&row) => row,
        None => IdentifierRow::ZERO,
    }
}

fn read_fault_or_zero(faults: &[TableFault], idx: usize) -> TableFault {
    match faults.get(idx) {
        Some(&fault) => fault,
        None => TableFault {
            first: IdentifierRow::ZERO,
            second: None,
        },
    }
}

fn write_row_array<const N: usize>(
    rows: &mut [IdentifierRow; N],
    idx: usize,
    row: IdentifierRow,
) -> bool {
    if let Some(slot) = rows.as_mut_slice().get_mut(idx) {
        *slot = row;
        true
    } else {
        false
    }
}

fn read_u16_or_zero(values: &[u16], idx: usize) -> u16 {
    match values.get(idx) {
        Some(&val) => val,
        None => 0,
    }
}

fn read_pair_or_zero(pairs: &[(u16, u16)], idx: usize) -> (u16, u16) {
    match pairs.get(idx) {
        Some(&pair) => pair,
        None => (0, 0),
    }
}

fn direct_in_rows(rows: &[IdentifierRow], start: usize, end: usize, target: u16) -> bool {
    let mut idx = start;
    while idx < end {
        if read_row_or_zero(rows, idx).source == target {
            return true;
        }
        idx = idx.wrapping_add(1);
    }
    false
}

fn record_fault(out: &mut [TableFault], written: &mut usize, total: &mut u128, fault: TableFault) {
    if *written < out.len() {
        if let Some(slot) = out.get_mut(*written) {
            *slot = fault;
            *written = (*written).wrapping_add(1);
        }
    }
    *total = (*total).wrapping_add(1);
}

fn collect_table_faults_prefix(
    field: IdentifierField,
    rows: &[IdentifierRow],
    len: usize,
    out: &mut [TableFault],
) -> FaultSummary {
    let limit = if len <= rows.len() { len } else { rows.len() };
    let mut written: usize = 0;
    let mut total: u128 = 0;
    let mut i: usize = 0;
    while i < limit {
        let row_i = read_row_or_zero(rows, i);
        if !(is_source_valid(field, row_i.source) && is_wire_valid(field, row_i.wire)) {
            record_fault(
                out,
                &mut written,
                &mut total,
                TableFault {
                    first: row_i,
                    second: None,
                },
            );
        }
        let mut j = i.wrapping_add(1);
        while j < limit {
            let row_j = read_row_or_zero(rows, j);
            if row_i.source == row_j.source || row_i.wire == row_j.wire {
                record_fault(
                    out,
                    &mut written,
                    &mut total,
                    TableFault {
                        first: row_i,
                        second: Some(row_j),
                    },
                );
            }
            j = j.wrapping_add(1);
        }
        i = i.wrapping_add(1);
    }
    FaultSummary { written, total }
}

/// Collect every range and collision fault across `rows` in exact Lean `SomeIp.tableFaults`
/// traversal order, writing up to `out.len()` witnesses into `out` and returning the exact
/// unclipped `u128` total fault count.
///
/// A range fault on row `i` never hides collisions involving row `i`.
///
/// ```
/// use up_transport_someip_core::{
///     collect_table_faults, IdentifierField, IdentifierRow, IdentifierTable, TableFault,
/// };
///
/// let table = IdentifierTable::<4>::try_from_parts(
///     IdentifierField::Method,
///     &[0x0421],
///     &[(0x7FFF, 0x7000)],
/// )?;
/// assert_eq!(table.to_wire(0x7FFF), Some(0x7000));
/// assert_eq!(table.to_source(0x7000), Some(0x7FFF));
///
/// let bad_rows = [
///     IdentifierRow::new(0x7FFF, 0x7FFF),
///     IdentifierRow::new(0x7FFF, 0x0001),
/// ];
/// let mut faults = [TableFault { first: IdentifierRow::ZERO, second: None }; 4];
/// let summary = collect_table_faults(IdentifierField::Method, &bad_rows, &mut faults);
/// assert_eq!(summary.written, 2);
/// assert_eq!(summary.total, 2);
/// assert_eq!(faults[0].second, None);
/// assert_eq!(faults[1].second, Some(bad_rows[1]));
/// # Ok::<(), up_transport_someip_core::TableError>(())
/// ```
pub fn collect_table_faults(
    field: IdentifierField,
    rows: &[IdentifierRow],
    out: &mut [TableFault],
) -> FaultSummary {
    collect_table_faults_prefix(field, rows, rows.len(), out)
}

/// Validated, conflict-free finite partial bijection for one SOME/IP identifier field
/// (`SomeIp.Table` with `conflict = none`), parameterized by caller capacity `N`.
///
/// Private fields prevent bypassing [`IdentifierTable::try_from_parts`]:
///
/// ```compile_fail,E0451
/// use up_transport_someip_core::{IdentifierField, IdentifierRow, IdentifierTable};
///
/// let _forged = IdentifierTable::<1> {
///     field: IdentifierField::Method,
///     rows: [IdentifierRow::ZERO; 1],
///     len: 0,
/// };
/// ```
#[must_use]
#[cfg_attr(not(charon), derive(Clone))]
pub struct IdentifierTable<const N: usize> {
    field: IdentifierField,
    rows: [IdentifierRow; N],
    len: usize,
}

impl<const N: usize> IdentifierTable<N> {
    /// Merge `exceptions` followed by deduplicated `direct` rows (`SomeIp.Table.rows`),
    /// enforcing capacity `<= N` during construction before scanning unbounded inputs, and
    /// validate zero range or collision faults (`SomeIp.conflict`).
    ///
    /// # Errors
    ///
    /// * [`TableError::CapacityExceeded`] when `exceptions.len() > N` (immediately, before
    ///   scanning `direct`) or when deduplicating `direct` encounters an `(N + 1)`-th distinct
    ///   row.
    /// * [`TableError::Conflict`] when any row violates domain bounds or shares a source or
    ///   wire identifier with another row, reporting the first fault in `tableFaults` order and
    ///   the exact unclipped total fault count.
    pub fn try_from_parts(
        field: IdentifierField,
        direct: &[u16],
        exceptions: &[(u16, u16)],
    ) -> Result<Self, TableError> {
        if exceptions.len() > N {
            return Err(TableError::CapacityExceeded {
                field,
                needed: exceptions.len(),
                capacity: N,
            });
        }

        let mut rows = [IdentifierRow::ZERO; N];
        let mut out_idx: usize = 0;

        let mut ex_idx: usize = 0;
        while ex_idx < exceptions.len() {
            let (source, wire) = read_pair_or_zero(exceptions, ex_idx);
            let _ = write_row_array(&mut rows, out_idx, IdentifierRow { source, wire });
            out_idx = out_idx.wrapping_add(1);
            ex_idx = ex_idx.wrapping_add(1);
        }

        let direct_start = out_idx;
        let mut dir_idx: usize = 0;
        while dir_idx < direct.len() {
            let val = read_u16_or_zero(direct, dir_idx);
            if !direct_in_rows(rows.as_slice(), direct_start, out_idx, val) {
                if out_idx >= N {
                    return Err(TableError::CapacityExceeded {
                        field,
                        needed: N.saturating_add(1),
                        capacity: N,
                    });
                }
                let _ = write_row_array(
                    &mut rows,
                    out_idx,
                    IdentifierRow {
                        source: val,
                        wire: val,
                    },
                );
                out_idx = out_idx.wrapping_add(1);
            }
            dir_idx = dir_idx.wrapping_add(1);
        }

        let mut first_buf = [TableFault {
            first: IdentifierRow::ZERO,
            second: None,
        }; 1];
        let summary =
            collect_table_faults_prefix(field, rows.as_slice(), out_idx, first_buf.as_mut_slice());
        if summary.total > 0 {
            let first_fault = read_fault_or_zero(first_buf.as_slice(), 0);
            return Err(TableError::Conflict {
                field,
                first_fault,
                total_faults: summary.total,
            });
        }

        Ok(Self {
            field,
            rows,
            len: out_idx,
        })
    }

    /// Merge one deployed direct identifier into this table (`SomeIp.deployed`), preserving any
    /// existing exception or direct row for `value` and refusing range faults, wire collisions
    /// with existing rows, or capacity overflow.
    ///
    /// # Errors
    ///
    /// * [`TableError::Conflict`] if `value` is not already mapped in this table and either lies
    ///   outside the stock wire domain for `self.field()` or collides with an existing row's wire
    ///   image.
    /// * [`TableError::CapacityExceeded`] if a conflict-free extension would exceed capacity `N`.
    pub fn with_direct(mut self, value: u16) -> Result<Self, TableError> {
        if self.to_wire(value).is_some() {
            return Ok(self);
        }
        if !(is_source_valid(self.field, value) && is_wire_valid(self.field, value)) {
            return Err(TableError::Conflict {
                field: self.field,
                first_fault: TableFault {
                    first: IdentifierRow::new(value, value),
                    second: None,
                },
                total_faults: 1,
            });
        }
        if let Some(existing_src) = self.to_source(value) {
            return Err(TableError::Conflict {
                field: self.field,
                first_fault: TableFault {
                    first: IdentifierRow::new(existing_src, value),
                    second: Some(IdentifierRow::new(value, value)),
                },
                total_faults: 1,
            });
        }
        let needed = match self.len.checked_add(1) {
            Some(n) => n,
            None => {
                return Err(TableError::CapacityExceeded {
                    field: self.field,
                    needed: self.len.saturating_add(1),
                    capacity: N,
                });
            }
        };
        if needed > N {
            return Err(TableError::CapacityExceeded {
                field: self.field,
                needed,
                capacity: N,
            });
        }
        let _ = write_row_array(&mut self.rows, self.len, IdentifierRow::new(value, value));
        self.len = needed;
        Ok(self)
    }

    /// Translate a uProtocol `source` identifier to its wire image (`SomeIp.translate false`).
    #[must_use]
    pub fn to_wire(&self, source: u16) -> Option<u16> {
        let active = self.rows();
        let mut idx: usize = 0;
        while idx < active.len() {
            let row = read_row_or_zero(active, idx);
            if row.source == source {
                return Some(row.wire);
            }
            idx = idx.wrapping_add(1);
        }
        None
    }

    /// Translate a SOME/IP `wire` identifier back to its uProtocol source (`SomeIp.translate true`).
    #[must_use]
    pub fn to_source(&self, wire: u16) -> Option<u16> {
        let active = self.rows();
        let mut idx: usize = 0;
        while idx < active.len() {
            let row = read_row_or_zero(active, idx);
            if row.wire == wire {
                return Some(row.source);
            }
            idx = idx.wrapping_add(1);
        }
        None
    }

    /// Number of declared rows in this table.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// True iff this table has zero declared rows.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The identifier field governed by this table.
    pub const fn field(&self) -> IdentifierField {
        self.field
    }

    /// Infallible slice view of the declared rows in canonical order.
    #[must_use = "borrows the validated identifier rows without side effects"]
    pub fn rows(&self) -> &[IdentifierRow] {
        match self.rows.as_slice().get(..self.len) {
            Some(slice) => slice,
            None => &[],
        }
    }
}

#[cfg(not(charon))]
impl<const N: usize> fmt::Debug for IdentifierTable<N> {
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("IdentifierTable")
            .field("field", &self.field)
            .field("rows", &self.rows())
            .finish()
    }
}

impl<const N: usize> PartialEq for IdentifierTable<N> {
    fn eq(&self, other: &Self) -> bool {
        let field_eq = self.field == other.field;
        if !field_eq || self.len != other.len {
            return false;
        }
        let lhs = self.rows();
        let rhs = other.rows();
        if lhs.len() != rhs.len() {
            return false;
        }
        let mut idx: usize = 0;
        while idx < lhs.len() {
            let row_eq = read_row_or_zero(lhs, idx) == read_row_or_zero(rhs, idx);
            if !row_eq {
                return false;
            }
            idx = idx.wrapping_add(1);
        }
        true
    }
}

impl<const N: usize> Eq for IdentifierTable<N> {}

#[cfg(all(test, not(charon)))]
mod tests {
    use super::{record_fault, IdentifierRow, TableFault};

    /// Counter-level regression test at the 32-bit `u32::MAX` (`4_294_967_295`) and `u64::MAX`
    /// boundaries, verifying exact unclipped counting past 92,682/92,683-row fault counts
    /// (`4_295_022_903`) without a quadratic runtime loop.
    #[test]
    fn record_fault_does_not_saturate_at_u32_or_u64_max() {
        let mut empty_out: [TableFault; 0] = [];
        let mut written: usize = 0;
        let mut total: u128 = u128::from(u32::MAX);
        let fault = TableFault {
            first: IdentifierRow::new(17, 23),
            second: Some(IdentifierRow::new(17, 23)),
        };

        record_fault(&mut empty_out, &mut written, &mut total, fault);
        assert_eq!(written, 0);
        assert_eq!(total, u128::from(u32::MAX).wrapping_add(1));

        // Reach exact mathematical fault count 92_683 * 92_682 / 2 = 4_295_022_903 without clipping.
        let mut boundary_total: u128 = 4_295_022_902;
        record_fault(&mut empty_out, &mut written, &mut boundary_total, fault);
        assert_eq!(boundary_total, 4_295_022_903);

        // Also stays exact past u64::MAX (needed for 64-bit usize worst case).
        let mut wide_total: u128 = u128::from(u64::MAX);
        record_fault(&mut empty_out, &mut written, &mut wide_total, fault);
        assert_eq!(wide_total, u128::from(u64::MAX).wrapping_add(1));
    }
}
