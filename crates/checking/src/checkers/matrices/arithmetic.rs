//! Adapter for the owned elimination state.
use cedar_execution::Run;
use cedar_kernel::Error;

use crate::core::matrix::{self, PointReduction};

pub(crate) use crate::core::matrix::PointMatrix;
impl PartialEq for PointMatrix {
    fn eq(&self, other: &Self) -> bool {
        self.rows == other.rows && self.columns == other.columns && self.entries == other.entries
    }
}
impl Clone for PointMatrix {
    fn clone(&self) -> Self {
        Self {
            rows: self.rows,
            columns: self.columns,
            entries: self.entries.clone(),
        }
    }
}

pub(crate) fn row_reduce(matrix: &PointMatrix, run: &Run) -> Result<PointReduction, Error> {
    Ok(matrix::row_reduce(matrix.clone(), run)?)
}
