/// The type of a parameter or result.
///
/// A small closed set: each type maps to one kernel `Value` variant, which is
/// what crosses the dispatch table. Three types refine a variant for the
/// typed bindings without changing what crosses:
///
/// - [`Type::Condition`] is an expression (`Value::Expr`) that is a
///   condition, so Python hints can say `Condition`;
/// - [`Type::Choice`] is text (`Value::Text`) restricted to exact names, so
///   Rust gets an enum and Python a `Literal`;
/// - [`Type::Optional`] is the inner type or `Value::Nothing`;
/// - [`Type::Mapping`] is a list of `[from, to]` pairs (`Value::List`s of
///   two values), so Rust gets a slice of pairs and Python a `dict`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Type {
    /// Any expression: `Value::Expr`.
    Expression,
    /// A matrix, represented by `Value::Expr`.
    Matrix,
    /// An explicit geometric value, represented by `Value::Expr`.
    Vector,
    Covector,
    Point,
    Frame,
    /// A coordinate chart owning an ordered list of scalar symbols.
    Coordinates,
    /// An oriented parametric curve.
    Curve,
    Rotation,
    RigidTransform,
    AffineTransform,
    /// Python constructor namespace for affine scaling operations.
    Scaling,
    /// A solution set with coverage and cases, represented by `Value::Expr`.
    Solution,
    /// Sets are expression handles, with more specific classes for their constructors.
    SetExpression,
    Interval,
    FiniteSet,
    ImageSet,
    SeriesExpansion,
    MathSequence,
    Subspace,
    RowReduction,
    Eigenspace,
    EigenDecomposition,
    JordanDecomposition,
    MatrixDecomposition,
    Float,
    Approximation,
    NamedConstant,
    ComplexInterval,
    /// A real interval or a complex rectangle. Both cross as expressions.
    Enclosure,
    /// Decimal text; Python also accepts a float by its printed reading.
    DecimalLiteral,
    /// A real expression, literal text, or [printed text, numerator, denominator].
    FloatInput,
    /// One indeterminate name or an ordered list of names.
    RingNames,
    /// An evaluation point or generator-to-value pairs.
    RingValues,
    /// An existing matrix expression or its rows.
    MatrixInput,
    ExpressionOrTuple,
    NoLimit,
    Rule,
    SequencePatternVariable,
    Function,
    /// An affine unit expression, with the methods that construct its values.
    OffsetScale,
    /// A quantity kind (its set crosses as `Value::Expr`).
    QuantityKind,
    /// A unit expression or an exact system identifier (`Value::Text`).
    UnitTarget,
    /// A function head or supported expression kind, represented by an expression.
    PatternMatch,
    /// An expression that is a condition: `Value::Expr`.
    Condition,
    /// An operator, represented by `Value::Expr`.
    Operator,
    /// `Value::Bool`.
    Bool,
    /// True, false, or unknown: `Value::Truth`.
    Truth,
    /// An exact integer: `Value::Integer`.
    Integer,
    /// Work units, a duration, or both. Only as a parameter.
    Budget,
    /// Function weights or an in-process callable. Only as a parameter.
    Cost,
    /// An ordered rule set or an in-process expression-to-expression callback.
    RewriteMethod,
    /// `Value::Text`.
    Text,
    /// `Value::List`, every element of the given type.
    List(&'static Type),
    /// `Value::Certificate`.
    Certificate,
    /// A result and its diagnostic report. Only as a result.
    Report,
    /// An unevaluated part, its reason, and a hint. Only as a result.
    IncompletePart,
    /// No value: `Value::Nothing`. Only as a result.
    Nothing,
    /// One of these exact names, sent as `Value::Text`. Names are full
    /// words in snake case; a misspelling never works.
    Choice(&'static [&'static str]),
    /// The inner type, or absent (`Value::Nothing`).
    Optional(&'static Type),
    /// Pairs "from: to", in the caller's order: a `Value::List` whose items
    /// are two-item `Value::List`s. Only as a parameter.
    Mapping(&'static Type, &'static Type),
}

/// The default of an option parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefaultValue {
    Bool(bool),
    Integer(i64),
    Text(&'static str),
    /// One of the parameter's choices.
    Choice(&'static str),
    /// Absent: the default of every [`Type::Optional`] parameter that has no
    /// other natural default.
    Nothing,
}

impl Type {
    /// Whether `default` is a valid default for this type.
    pub fn accepts(self, default: DefaultValue) -> bool {
        match (self, default) {
            (Type::Bool, DefaultValue::Bool(_)) => true,
            (Type::Integer, DefaultValue::Integer(_)) => true,
            (Type::Text, DefaultValue::Text(_)) => true,
            (Type::Choice(choices), DefaultValue::Choice(choice)) => choices.contains(&choice),
            (Type::Optional(_), DefaultValue::Nothing) => true,
            (Type::Optional(inner), other) => inner.accepts(other),
            _ => false,
        }
    }

    /// Whether the type is an expression (plain or a condition), which is
    /// what a lazy form can stand for.
    pub fn is_expression(self) -> bool {
        matches!(
            self,
            Type::Expression
                | Type::Matrix
                | Type::Vector
                | Type::Covector
                | Type::Point
                | Type::Frame
                | Type::Coordinates
                | Type::Curve
                | Type::Rotation
                | Type::RigidTransform
                | Type::AffineTransform
                | Type::Solution
                | Type::SetExpression
                | Type::Interval
                | Type::FiniteSet
                | Type::ImageSet
                | Type::SeriesExpansion
                | Type::MathSequence
                | Type::Subspace
                | Type::RowReduction
                | Type::Eigenspace
                | Type::EigenDecomposition
                | Type::JordanDecomposition
                | Type::MatrixDecomposition
                | Type::Float
                | Type::Approximation
                | Type::NamedConstant
                | Type::ComplexInterval
                | Type::Enclosure
                | Type::NoLimit
                | Type::SequencePatternVariable
                | Type::Function
                | Type::Rule
                | Type::Condition
                | Type::Operator
                | Type::OffsetScale
                | Type::QuantityKind
        )
    }
}
