use crate::*;

pub(crate) mod geometry;

const MATRIX: Parameter = Parameter::required("matrix", Type::Expression, "An explicit matrix.");
const AT_POINTS: &str = "matrix_at_points";
const BUILT_BY_CONSTRUCTION: &str =
    "The result is built entry by entry by construction, which records its own steps.";
const STRUCTURAL: &str = "The result rearranges the input's entries; there is nothing to prove.";

pub const OPERATIONS: &[Operation] = &[
    Operation {
        name: "exp",
        area: Area::LinearAlgebra,
        style: CallStyle::MathFunction,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "A scalar or square matrix.",
        )],
        result: Type::Expression,
        lazy: LazyForm::DeferredByDefault,
        cacheable: false,
        claim: Claim::None {
            reason: "A matrix exponential may remain a symbolic function.",
        },
        certificate: Certification::None {
            reason: "No matrix exponential checker is registered.",
        },
        documentation: "Returns the exponential of a scalar or a square matrix.",
    },
    Operation {
        name: "matrix",
        area: Area::LinearAlgebra,
        style: CallStyle::Static {
            on: Type::Expression,
        },
        parameters: &[
            Parameter::required(
                "rows",
                Type::MatrixInput,
                "An existing matrix, or rows of one common length.",
            ),
            Parameter::keyword(
                "entry_domain",
                Type::Optional(&Type::Expression),
                DefaultValue::Nothing,
                "The explicit entry ring; omitted for ordinary inference.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Construction states its own value.",
        },
        certificate: Certification::None {
            reason: "There is no claim to certify.",
        },
        documentation: "Returns an explicit matrix, optionally in a specified entry ring.",
    },
    Operation {
        name: "identity_matrix",
        area: Area::LinearAlgebra,
        style: CallStyle::Static {
            on: Type::Expression,
        },
        parameters: &[Parameter::required(
            "size",
            Type::Integer,
            "The number of rows and columns.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Construction states its own value.",
        },
        certificate: Certification::None {
            reason: "There is no claim to certify.",
        },
        documentation: "Returns the identity matrix of this size.",
    },
    Operation {
        name: "zero_matrix",
        area: Area::LinearAlgebra,
        style: CallStyle::Static {
            on: Type::Expression,
        },
        parameters: &[
            Parameter::required("rows", Type::Integer, "The number of rows."),
            Parameter::required("columns", Type::Integer, "The number of columns."),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Construction states its own value.",
        },
        certificate: Certification::None {
            reason: "There is no claim to certify.",
        },
        documentation: "Returns the matrix of zeros with this shape.",
    },
    Operation {
        name: "shape",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "matrix",
            Type::Expression,
            "A matrix-valued expression.",
        )],
        result: Type::List(&Type::Expression),
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "The shape is a build-time fact, read without computing.",
        },
        certificate: Certification::None {
            reason: "There is no claim to certify.",
        },
        documentation: "Returns the number of rows and the number of columns.",
    },
    Operation {
        name: "entry",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[
            MATRIX,
            Parameter::required("row", Type::Integer, "The row, counted from 0."),
            Parameter::required("column", Type::Integer, "The column, counted from 0."),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None { reason: STRUCTURAL },
        certificate: Certification::None {
            reason: "There is no claim to certify.",
        },
        documentation: "Returns the entry in this row and column, counted from 0.",
    },
    Operation {
        name: "transpose",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[MATRIX],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None { reason: STRUCTURAL },
        certificate: Certification::None {
            reason: "There is no claim to certify.",
        },
        documentation: "Returns the matrix with rows and columns exchanged.",
    },
    Operation {
        name: "matrix_add",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[
            MATRIX,
            Parameter::required("other", Type::Expression, "A matrix of the same shape."),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILT_BY_CONSTRUCTION,
        },
        certificate: Certification::None {
            reason: "Each entry is a constructed sum, certified by its construction steps.",
        },
        documentation: "Returns the entrywise sum of two matrices of the same shape.",
    },
    Operation {
        name: "matrix_multiply",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("matrix", Type::Expression, "A matrix or a scalar."),
            Parameter::required(
                "other",
                Type::Expression,
                "A matrix whose row count is the first matrix's column count, or a scalar.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILT_BY_CONSTRUCTION,
        },
        certificate: Certification::None {
            reason: "Each entry is a constructed sum of products, certified by its construction steps.",
        },
        documentation: "Returns the matrix product, or every entry times a scalar.",
    },
    Operation {
        name: "trace",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[MATRIX],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILT_BY_CONSTRUCTION,
        },
        certificate: Certification::None {
            reason: "The trace is a constructed sum, certified by its construction steps.",
        },
        documentation: "Returns the sum of the diagonal entries of a square matrix.",
    },
    Operation {
        name: "determinant",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[MATRIX],
        result: Type::Expression,
        lazy: LazyForm::DeferredByDefault,
        cacheable: true,
        claim: Claim::Kind {
            kind: "determinant",
            statement: "The result is the determinant of `matrix`, expanded, for every value of its symbols.",
        },
        certificate: Certification::Kind {
            kind: "determinant",
            checker: AT_POINTS,
        },
        documentation: "Returns the determinant of a square matrix.",
    },
    Operation {
        name: "inverse",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[MATRIX],
        result: Type::Matrix,
        lazy: LazyForm::DeferredByDefault,
        cacheable: true,
        claim: Claim::Kind {
            kind: "inverse",
            statement: "`matrix` times the result is the identity wherever the result is defined; a symbolic result is guarded by `determinant(matrix) ≠ 0`.",
        },
        certificate: Certification::Kind {
            kind: "inverse",
            checker: AT_POINTS,
        },
        documentation: "Returns the inverse of a square matrix, guarded by a nonzero determinant when symbolic; raises SingularMatrix when exactly singular.",
    },
    Operation {
        name: "linear_solve",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[
            MATRIX,
            Parameter::required(
                "right_side",
                Type::Expression,
                "A matrix with as many rows as `matrix`, usually one column.",
            ),
        ],
        result: Type::Matrix,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "linear_solution",
            statement: "`matrix` times the result is `right_side` wherever the result is defined, for every value of its fresh parameters, and every solution has that form.",
        },
        certificate: Certification::Kind {
            kind: "linear_solution",
            checker: AT_POINTS,
        },
        documentation: "Returns every solution of `matrix * x = right_side`, with fresh parameters for a family; raises Undefined when there is none.",
    },
    Operation {
        name: "row_reduce",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[MATRIX],
        result: Type::Matrix,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "row_reduction",
            statement: "The result is the reduced row echelon form of `matrix` over the field of its entries, wherever the result is defined.",
        },
        certificate: Certification::Kind {
            kind: "row_reduction",
            checker: AT_POINTS,
        },
        documentation: "Returns the reduced row echelon form of a matrix.",
    },
    Operation {
        name: "pivot_columns",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[MATRIX],
        result: Type::List(&Type::Integer),
        lazy: LazyForm::No,
        cacheable: true,
        claim: Claim::Kind {
            kind: "row_reduction",
            statement: "The result lists the pivot columns (from 0) of the reduced row echelon form of `matrix`.",
        },
        certificate: Certification::Kind {
            kind: "row_reduction",
            checker: AT_POINTS,
        },
        documentation: "Returns the pivot columns of the reduced row echelon form, counted from 0.",
    },
    Operation {
        name: "rank",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[MATRIX],
        result: Type::Integer,
        lazy: LazyForm::No,
        cacheable: true,
        claim: Claim::Kind {
            kind: "rank",
            statement: "The result is the rank of `matrix` over the field of its entries (for symbolic entries, the rank for all values outside a proper algebraic subset).",
        },
        certificate: Certification::Kind {
            kind: "row_reduction",
            checker: AT_POINTS,
        },
        documentation: "Returns the rank of a matrix.",
    },
    Operation {
        name: "null_space",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[MATRIX],
        result: Type::List(&Type::Expression),
        lazy: LazyForm::No,
        cacheable: true,
        claim: Claim::Kind {
            kind: "kernel_vectors",
            statement: "The result is a basis of the column vectors `v` with `matrix * v = 0`, wherever its vectors are defined.",
        },
        certificate: Certification::Kind {
            kind: "kernel_vectors",
            checker: AT_POINTS,
        },
        documentation: "Returns a basis of the null space as column vectors.",
    },
    Operation {
        name: "characteristic_polynomial",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[
            MATRIX,
            Parameter::required("variable", Type::Expression, "The polynomial's variable."),
        ],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "characteristic_polynomial",
            statement: "The result is `determinant(variable * I - matrix)`, expanded, as in Mathlib's `Matrix.charpoly`.",
        },
        certificate: Certification::Kind {
            kind: "characteristic_polynomial",
            checker: AT_POINTS,
        },
        documentation: "Returns the characteristic polynomial `det(variable * I - matrix)` of a square matrix.",
    },
    Operation {
        name: "matrix_power",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[
            MATRIX,
            Parameter::required(
                "exponent",
                Type::Integer,
                "The exponent; negative for powers of the inverse.",
            ),
        ],
        result: Type::Matrix,
        lazy: LazyForm::DeferredByDefault,
        cacheable: true,
        claim: Claim::Kind {
            kind: "matrix_power",
            statement: "The result is `matrix` multiplied by itself `exponent` times (the identity for 0; for a negative exponent the inverse of that power, guarded by `determinant(matrix) ≠ 0`), entries expanded.",
        },
        certificate: Certification::Kind {
            kind: "matrix_power",
            checker: AT_POINTS,
        },
        documentation: "Returns the integer power of a square matrix; a negative exponent inverts, guarded by a nonzero determinant.",
    },
    Operation {
        name: "echelon_form",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[MATRIX],
        result: Type::Matrix,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "echelon_form",
            statement: "The result is a row echelon form of `matrix` (each row's first nonzero entry right of the row above's, zero rows last), row-equivalent to it wherever the result is defined.",
        },
        certificate: Certification::Kind {
            kind: "echelon_form",
            checker: AT_POINTS,
        },
        documentation: "Returns a row echelon form of a matrix, fraction-free where the entries allow; not the reduced form (see row_reduce).",
    },
    Operation {
        name: "row_space",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[MATRIX],
        result: Type::List(&Type::Expression),
        lazy: LazyForm::No,
        cacheable: true,
        claim: Claim::Kind {
            kind: "row_space",
            statement: "The result is a basis of the row space of `matrix`, as `1 × n` matrices, wherever its vectors are defined.",
        },
        certificate: Certification::Kind {
            kind: "row_space",
            checker: AT_POINTS,
        },
        documentation: "Returns a basis of the row space as row vectors: the nonzero rows of echelon_form.",
    },
    Operation {
        name: "column_space",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[MATRIX],
        result: Type::List(&Type::Expression),
        lazy: LazyForm::No,
        cacheable: true,
        claim: Claim::Kind {
            kind: "column_space",
            statement: "The result is a basis of the column space of `matrix`, as `m × 1` matrices (its columns at the pivot columns), wherever its vectors are defined.",
        },
        certificate: Certification::Kind {
            kind: "column_space",
            checker: AT_POINTS,
        },
        documentation: "Returns a basis of the column space as column vectors: the matrix's columns at its pivot columns.",
    },
    Operation {
        name: "cofactor",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[
            MATRIX,
            Parameter::required("row", Type::Integer, "The row, counted from 0."),
            Parameter::required("column", Type::Integer, "The column, counted from 0."),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: true,
        claim: Claim::Kind {
            kind: "cofactor",
            statement: "The result is `(−1)^(row + column)` times the determinant of `matrix` without that row and column, expanded.",
        },
        certificate: Certification::Kind {
            kind: "cofactor",
            checker: AT_POINTS,
        },
        documentation: "Returns the cofactor of an entry of a square matrix (rows and columns count from 0).",
    },
    Operation {
        name: "cofactor_matrix",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[MATRIX],
        result: Type::Matrix,
        lazy: LazyForm::DeferredByDefault,
        cacheable: true,
        claim: Claim::Kind {
            kind: "cofactor_matrix",
            statement: "The result's entry `(i, j)` is the cofactor of entry `(i, j)` of `matrix`, expanded.",
        },
        certificate: Certification::Kind {
            kind: "cofactor_matrix",
            checker: AT_POINTS,
        },
        documentation: "Returns the matrix of cofactors of a square matrix (the transpose of its adjugate).",
    },
    Operation {
        name: "adjugate",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[MATRIX],
        result: Type::Matrix,
        lazy: LazyForm::DeferredByDefault,
        cacheable: true,
        claim: Claim::Kind {
            kind: "adjugate",
            statement: "The result is the adjugate of `matrix` (the transposed cofactor matrix, so `adjugate(matrix) · matrix = determinant(matrix) · I`), expanded.",
        },
        certificate: Certification::Kind {
            kind: "adjugate",
            checker: AT_POINTS,
        },
        documentation: "Returns the adjugate (classical adjoint) of a square matrix.",
    },
    Operation {
        name: "is_nilpotent",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[MATRIX],
        result: Type::Condition,
        lazy: LazyForm::No,
        cacheable: true,
        claim: Claim::Kind {
            kind: "is_nilpotent",
            statement: "The result holds exactly where some power of `matrix` is zero (where its characteristic polynomial is `x^n`).",
        },
        certificate: Certification::Kind {
            kind: "is_nilpotent",
            checker: AT_POINTS,
        },
        documentation: "Returns the condition that a square matrix is nilpotent: `True` or `False` for numbers, otherwise the vanishing of its characteristic coefficients.",
    },
];
