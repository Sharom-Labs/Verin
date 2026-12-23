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
    axis("row", "Returns the indexed row as a Vector."),
    axis("column", "Returns the indexed column as a Vector."),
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
        name: "norm",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("matrix", Type::Matrix, "An explicit matrix."),
            Parameter::keyword(
                "p",
                Type::Optional(&Type::Expression),
                DefaultValue::Nothing,
                "Use 1 for the maximum column sum, 2 for the spectral norm, or infinity for the maximum row sum. Omit p for the Frobenius norm.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "No matrix norm checker is registered.",
        },
        certificate: Certification::None {
            reason: "No matrix norm checker is registered.",
        },
        documentation: "Returns the Frobenius norm by default or the indicated induced norm. The spectral norm supports exact rational matrices, diagonal matrices, and matrices with a single row or column.",
    },
    Operation {
        name: "determinant",
        area: Area::LinearAlgebra,
        style: CallStyle::NamedMethod { python: "det" },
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
        name: "is_invertible",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "matrix",
            Type::Expression,
            "An explicit matrix or a matrix symbol.",
        )],
        result: Type::Truth,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "The shared determinant and condition rules decide the proposition.",
        },
        certificate: Certification::None {
            reason: "No separate invertibility checker is registered.",
        },
        documentation: "Returns True if the matrix is always invertible on its domain, False if it is never invertible, and Unknown otherwise.",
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
        result: Type::RowReduction,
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
        documentation: "Returns the reduced row echelon form and pivot columns, including parameter cases.",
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
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "rank",
            statement: "At every parameter value where `matrix` is defined, the result is its rank.",
        },
        certificate: Certification::Kind {
            kind: "row_reduction",
            checker: AT_POINTS,
        },
        documentation: "Returns the rank, as an integer or a piecewise expression when it depends on parameters.",
    },
    Operation {
        name: "null_space",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[MATRIX],
        result: Type::Subspace,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "kernel_vectors",
            statement: "The result is a basis of the column vectors `v` with `matrix * v = 0`, wherever its vectors are defined.",
        },
        certificate: Certification::Kind {
            kind: "kernel_vectors",
            checker: AT_POINTS,
        },
        documentation: "Returns the null subspace, including its basis and any parameter cases.",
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
        result: Type::Subspace,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "row_space",
            statement: "The result is a basis of the row space of `matrix`, wherever its vectors are defined.",
        },
        certificate: Certification::Kind {
            kind: "row_space",
            checker: AT_POINTS,
        },
        documentation: "Returns the row subspace, including its basis and any parameter cases.",
    },
    Operation {
        name: "column_space",
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: &[MATRIX],
        result: Type::Subspace,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "column_space",
            statement: "The result is a basis of the column space of `matrix`, formed by its columns at the pivot columns, wherever its vectors are defined.",
        },
        certificate: Certification::Kind {
            kind: "column_space",
            checker: AT_POINTS,
        },
        documentation: "Returns the column subspace, including its basis and any parameter cases.",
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
    operation_spectrum(
        "eigenvalues",
        &[SPECTRAL_MATRIX, OVER, BY, ORDERED, NEAREST, WITHIN],
        Type::MathSequence,
        "Returns the lazy exact eigenvalue sequence, counted with multiplicity.",
    ),
    operation_spectrum(
        "eigenvectors",
        &[SPECTRAL_MATRIX],
        Type::MathSequence,
        "Returns one eigenspace per distinct eigenvalue, with cases when multiplicities or bases depend on parameters.",
    ),
    operation_spectrum(
        "is_diagonalizable",
        &[SPECTRAL_MATRIX],
        Type::Truth,
        "Decides whether a square matrix has an eigenvector basis over the complex numbers. Returns unknown if the available facts and exact algorithms do not decide it.",
    ),
    operation_spectrum(
        "decomposition",
        &[
            SPECTRAL_MATRIX,
            Parameter::required(
                "kind",
                Type::Choice(&[
                    "eigen",
                    "jordan",
                    "lu",
                    "ldl",
                    "rank",
                    "qr",
                    "cholesky",
                    "smith",
                    "hermite",
                    "hessenberg",
                    "schur",
                    "polar",
                    "svd",
                ]),
                "The decomposition kind.",
            ),
            OVER,
            PIVOTING,
            FULL,
            POLAR_SIDE,
        ],
        Type::MatrixDecomposition,
        "Returns the requested exact decomposition of a rational matrix (integer entries for Smith and Hermite).",
    ),
    spectral_protocol(
        "sequence.prefix",
        "sequence[:count]",
        &[
            SEQUENCE,
            Parameter::required(
                "count",
                Type::Integer,
                "The largest number of terms requested.",
            ),
        ],
        Type::List(&Type::Expression),
        "Observes at most the requested number of terms of a mathematical sequence.",
    ),
    spectral_protocol(
        "sequence.len",
        "len(sequence)",
        &[SEQUENCE],
        Type::Integer,
        "Returns the exact length of this finite mathematical sequence.",
    ),
    operation_spectrum(
        "minimum",
        &[SEQUENCE, BY],
        Type::Expression,
        "Returns the mathematical minimum of a sequence, independently of its current ordering.",
    ),
    operation_spectrum(
        "maximum",
        &[SEQUENCE, BY],
        Type::Expression,
        "Returns the mathematical maximum of a sequence, independently of its current ordering.",
    ),
    operation_spectrum(
        "contains",
        &[
            SUBSPACE,
            Parameter::required(
                "vector",
                Type::Vector,
                "A Vector with the ambient dimension (a legacy column matrix also works).",
            ),
        ],
        Type::Condition,
        "Returns the condition that the vector belongs to this subspace or eigenspace.",
    ),
    spectral_protocol(
        "decomposition.factor",
        "decomposition.<factor>",
        &[
            DECOMPOSITION,
            Parameter::required(
                "factor",
                Type::Text,
                "The case-sensitive textbook factor letter.",
            ),
        ],
        Type::Matrix,
        "Returns the named factor of the decomposition.",
    ),
    Operation {
        claim: Claim::None { reason: STRUCTURAL },
        certificate: Certification::None { reason: STRUCTURAL },
        ..spectral_protocol(
            "decomposition.kind_of",
            "decomposition.kind",
            &[DECOMPOSITION],
            Type::Text,
            "Returns the decomposition kind without observing a case or computing a factor.",
        )
    },
    spectral_protocol(
        "decomposition.solve",
        "decomposition.solve(b)",
        &[
            DECOMPOSITION,
            Parameter::required(
                "right_side",
                Type::Matrix,
                "The right side of the original linear system.",
            ),
        ],
        Type::Matrix,
        "Solves the original system using the existing factors.",
    ),
    spectral_property(
        "eigenvalue",
        SPACE,
        Type::Expression,
        "Returns the eigenvalue of this eigenspace.",
    ),
    spectral_property(
        "algebraic_multiplicity",
        SPACE,
        Type::Expression,
        "Returns the multiplicity of the eigenvalue in the characteristic polynomial.",
    ),
    spectral_property(
        "basis",
        SUBSPACE,
        Type::List(&Type::Vector),
        "Returns the exact basis vectors.",
    ),
    spectral_property(
        "dimension",
        SUBSPACE,
        Type::Expression,
        "Returns the dimension of the subspace (the geometric multiplicity for an eigenvalue).",
    ),
    spectral_property(
        "eigenvector_matrix",
        EIGEN,
        Type::Matrix,
        "Returns the invertible eigenvector matrix V.",
    ),
    spectral_property(
        "diagonal_matrix",
        EIGEN,
        Type::Matrix,
        "Returns the diagonal matrix D in A·V = V·D.",
    ),
    spectral_protocol(
        "matrix_cases",
        "result.cases",
        &[CASE_RESULT],
        Type::List(&Type::Expression),
        "Returns the disjoint cases of a structured matrix answer.",
    ),
    spectral_protocol(
        "matrix_condition",
        "result.condition",
        &[CASE_RESULT],
        Type::Condition,
        "Returns the condition carried by a selected matrix answer.",
    ),
    spectral_protocol(
        "matrix_generic",
        "result.generic",
        &[CASE_RESULT],
        Type::Expression,
        "Returns the generic case with its conditions.",
    ),
    spectral_protocol(
        "matrix_when",
        "result.when(condition)",
        &[
            CASE_RESULT,
            Parameter::required("condition", Type::Condition, "The selecting condition."),
        ],
        Type::Expression,
        "Restricts a structured matrix answer to a condition.",
    ),
    spectral_protocol(
        "row_reduction.matrix",
        "result.matrix",
        &[ROW_REDUCTION],
        Type::Matrix,
        "Returns the reduced matrix after selecting a case.",
    ),
    spectral_protocol(
        "row_reduction.pivot_columns",
        "result.pivot_columns",
        &[ROW_REDUCTION],
        Type::List(&Type::Integer),
        "Returns the zero-based pivot columns after selecting a case.",
    ),
    spectral_protocol(
        "jordan.p",
        "decomposition.P",
        &[JORDAN],
        Type::Matrix,
        "Returns the change of basis P.",
    ),
    spectral_protocol(
        "jordan.j",
        "decomposition.J",
        &[JORDAN],
        Type::Matrix,
        "Returns the Jordan matrix J in A·P = P·J.",
    ),
];

const SPECTRAL_MATRIX: Parameter =
    Parameter::required("matrix", Type::Matrix, "A square exact rational matrix.");
const ROW_REDUCTION: Parameter =
    Parameter::required("answer", Type::RowReduction, "A row reduction.");
const CASE_RESULT: Parameter =
    Parameter::required("answer", Type::Expression, "A structured matrix answer.");
const SEQUENCE: Parameter =
    Parameter::required("sequence", Type::MathSequence, "The mathematical sequence.");
const SUBSPACE: Parameter = Parameter::required("space", Type::Subspace, "The subspace.");
const SPACE: Parameter = Parameter::required("space", Type::Eigenspace, "The eigenspace.");
const EIGEN: Parameter = Parameter::required(
    "decomposition",
    Type::EigenDecomposition,
    "The eigen decomposition.",
);
const JORDAN: Parameter = Parameter::required(
    "decomposition",
    Type::JordanDecomposition,
    "The Jordan decomposition.",
);
const DECOMPOSITION: Parameter = Parameter::required(
    "decomposition",
    Type::MatrixDecomposition,
    "A matrix decomposition.",
);
const PIVOTING: Parameter = Parameter::keyword(
    "pivoting",
    Type::Optional(&Type::Choice(&[
        "none", "partial", "full", "rook", "column",
    ])),
    DefaultValue::Nothing,
    "Selects the pivot strategy for the requested kind.",
);
const FULL: Parameter = Parameter::keyword(
    "full",
    Type::Optional(&Type::Bool),
    DefaultValue::Nothing,
    "Use full orthogonal bases for QR or SVD; the default is reduced.",
);
const POLAR_SIDE: Parameter = Parameter::keyword(
    "side",
    Type::Optional(&Type::Choice(&["right", "left"])),
    DefaultValue::Nothing,
    "For polar decomposition, use A = U·P (right, default) or A = P·U (left).",
)
.append_after_c_budget();
const OVER: Parameter = Parameter::keyword(
    "over",
    Type::Optional(&Type::SetExpression),
    DefaultValue::Nothing,
    "Use Complexes for all eigenvalues or Reals for the real ones.",
);
const BY: Parameter = Parameter::keyword(
    "by",
    Type::Optional(&Type::Choice(&[
        "value",
        "magnitude",
        "real_part",
        "imaginary_part",
    ])),
    DefaultValue::Nothing,
    "Order by value (only for real values), magnitude, real part, or imaginary part.",
);
const ORDERED: Parameter = Parameter::keyword(
    "ordered",
    Type::Optional(&Type::Choice(&["ascending", "descending"])),
    DefaultValue::Nothing,
    "Ascending by default; use descending to reverse the order.",
);
const NEAREST: Parameter = Parameter::keyword(
    "nearest",
    Type::Optional(&Type::Expression),
    DefaultValue::Nothing,
    "Order by distance to this point, without by or ordered.",
);
const WITHIN: Parameter = Parameter::keyword(
    "within",
    Type::Optional(&Type::Expression),
    DefaultValue::Nothing,
    "Retain only eigenvalues in this region, such as a real interval or a ComplexInterval rectangle.",
);

const fn operation_spectrum(
    name: &'static str,
    parameters: &'static [Parameter],
    result: Type,
    documentation: &'static str,
) -> Operation {
    Operation {
        name,
        parameters,
        result,
        documentation,
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Spectral results use exact characteristic factors and residue-field elimination; no spectral claim checker is registered.",
        },
        certificate: Certification::None {
            reason: "Spectral claim checking is not yet registered.",
        },
    }
}

const fn spectral_property(
    name: &'static str,
    parameter: Parameter,
    result: Type,
    documentation: &'static str,
) -> Operation {
    let parameters = match parameter.kind {
        Type::Subspace => &[SUBSPACE],
        Type::Eigenspace => &[SPACE] as &'static [Parameter],
        Type::EigenDecomposition => &[EIGEN],
        _ => panic!("invalid spectral property receiver"),
    };
    Operation {
        style: CallStyle::Property,
        ..operation_spectrum(name, parameters, result, documentation)
    }
}

const fn spectral_protocol(
    name: &'static str,
    python: &'static str,
    parameters: &'static [Parameter],
    result: Type,
    documentation: &'static str,
) -> Operation {
    Operation {
        style: CallStyle::Protocol { python },
        ..operation_spectrum(name, parameters, result, documentation)
    }
}

const AXIS_PARAMETERS: &[Parameter] = &[
    MATRIX,
    Parameter::required("index", Type::Integer, "The index, counted from 0."),
];

const fn axis(name: &'static str, documentation: &'static str) -> Operation {
    Operation {
        name,
        area: Area::LinearAlgebra,
        style: CallStyle::Method,
        parameters: AXIS_PARAMETERS,
        result: Type::Vector,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None { reason: STRUCTURAL },
        certificate: Certification::None { reason: STRUCTURAL },
        documentation,
    }
}
