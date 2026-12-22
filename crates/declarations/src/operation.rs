use crate::{Area, DefaultValue, Type};

/// One public operation: everything the generator needs to write the Rust
/// API, the bindings, and their documentation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Operation {
    /// The exact name, as registered with the kernel and called by the
    /// bindings: snake-case full words, optionally with dotted prefixes
    /// (`simplify`, `equal_to`, `lean.install`).
    pub name: &'static str,
    /// The crate that implements and registers it.
    pub area: Area,
    /// How the bindings present it.
    pub style: CallStyle,
    /// In the order the implementation receives them. Required parameters
    /// come first; parameters with defaults are the options.
    pub parameters: &'static [Parameter],
    pub result: Type,
    pub lazy: LazyForm,
    /// Calls may be answered from the disk cache. Only for operations whose
    /// result depends on nothing but their arguments and the result
    /// settings, and that cost more than reading a stored result (not
    /// printing, parsing, or plain construction).
    pub cacheable: bool,
    /// What the result asserts, mathematically.
    pub claim: Claim,
    /// How the claim is certified and checked.
    pub certificate: Certification,
    /// One line, ending with a period.
    pub documentation: &'static str,
}

impl Operation {
    /// The common call-control argument is separate from the operation's
    /// mathematical arguments. During migration an existing operation-specific
    /// `budget` keeps its slot until that operation moves to shared controls.
    pub fn has_call_budget(&self) -> bool {
        self.parameters
            .iter()
            .all(|parameter| parameter.name != "budget")
    }

    /// The parameters without defaults, passed directly.
    pub fn required(&self) -> impl Iterator<Item = &'static Parameter> {
        self.parameters
            .iter()
            .filter(|parameter| parameter.default.is_none())
    }

    /// The parameters with defaults, gathered into the options struct.
    pub fn options(&self) -> impl Iterator<Item = &'static Parameter> {
        self.parameters
            .iter()
            .filter(|parameter| parameter.default.is_some())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parameter {
    /// Snake-case full words.
    pub name: &'static str,
    pub kind: Type,
    /// `None` for a required parameter; `Some` makes it an option.
    pub default: Option<DefaultValue>,
    /// Default supplied only by the Python signature, not by native calls.
    pub python_default: Option<DefaultValue>,
    /// In Python, the option can only be passed by keyword.
    pub keyword_only: bool,
    /// Python collects positional arguments into this list parameter.
    pub python_variadic: bool,
    /// This option was added after the common C budget field was published.
    pub c_after_budget: bool,
    /// One line, ending with a period.
    pub documentation: &'static str,
}

impl Parameter {
    /// A required parameter.
    pub const fn required(
        name: &'static str,
        kind: Type,
        documentation: &'static str,
    ) -> Parameter {
        Parameter {
            name,
            kind,
            default: None,
            python_default: None,
            keyword_only: false,
            python_variadic: false,
            c_after_budget: false,
            documentation,
        }
    }

    /// Supplies a default only in Python: the other APIs still take this
    /// parameter directly.
    pub const fn with_python_default(mut self, value: DefaultValue) -> Self {
        self.python_default = Some(value);
        self
    }

    /// Appends a new C option after all previously published fields, without
    /// moving the common budget field. Other bindings keep declaration order.
    pub const fn append_after_c_budget(mut self) -> Self {
        self.c_after_budget = true;
        self
    }

    /// A list in Rust and C; zero or more positional arguments in Python.
    pub const fn variadic(
        name: &'static str,
        item: &'static Type,
        documentation: &'static str,
    ) -> Parameter {
        Parameter {
            python_variadic: true,
            ..Self::required(name, Type::List(item), documentation)
        }
    }

    /// A required argument passed by keyword in Python.
    pub const fn required_keyword(
        name: &'static str,
        kind: Type,
        documentation: &'static str,
    ) -> Parameter {
        Parameter {
            keyword_only: true,
            ..Self::required(name, kind, documentation)
        }
    }

    /// An option that may also be passed by position in Python.
    pub const fn option(
        name: &'static str,
        kind: Type,
        default: DefaultValue,
        documentation: &'static str,
    ) -> Parameter {
        Parameter {
            name,
            kind,
            default: Some(default),
            python_default: None,
            keyword_only: false,
            python_variadic: false,
            c_after_budget: false,
            documentation,
        }
    }

    /// An option that Python accepts only by keyword (flags, mostly).
    pub const fn keyword(
        name: &'static str,
        kind: Type,
        default: DefaultValue,
        documentation: &'static str,
    ) -> Parameter {
        Parameter {
            name,
            kind,
            default: Some(default),
            python_default: None,
            keyword_only: true,
            python_variadic: false,
            c_after_budget: false,
            documentation,
        }
    }
}

/// How the bindings present an operation. In Rust every operation is a
/// method on `Ctx`, whatever its style.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallStyle {
    /// A method on the first parameter, which must be an expression:
    /// `e.simplify()`.
    Method,
    /// A method with an approved Python spelling distinct from its wire name.
    NamedMethod { python: &'static str },
    /// A read-only property on its only argument.
    Property,
    /// Applications of the receiver with `receiver(argument)`.
    Callable,
    /// A zero-based subscript on an expression: `value[index]`.
    Index,
    /// A static method on a class, for operations with no Verin value to
    /// call a method on: `Expression.parse(text)`.
    Static { on: Type },
    /// Constructs an instance of the class in Python.
    Constructor { on: Type },
    /// Rust/C operation backing a hand-written Python protocol or member.
    Protocol { python: &'static str },
    /// A free function, allowed only for the reasons the principles list.
    Function,
    /// A free constructor with its approved Python spelling.
    NamedFunction { python: &'static str },
    /// Mathematical notation taking expressions or exact Python numbers.
    MathFunction,
    /// A nullary constructor in Rust and C, exposed as a value in Python.
    /// The Python spelling is also the registered mathematical name.
    Constant { python: &'static str },
    /// A nullary operation exposed as a class value in Python.
    ClassConstant { on: Type, python: &'static str },
}

/// Whether an operation has a lazy form (see evaluation and laziness).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LazyForm {
    /// Eager only.
    No,
    /// Eager by default; `e.op.lazy(...)` returns a pending value.
    Yes,
    /// Returns a pending value by default. Needs the same justification as
    /// the default-deferred operations listed in the design.
    DeferredByDefault,
    /// Deferred by default when the named optional parameter is supplied.
    DeferredWithOption(&'static str),
}

/// What the result asserts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Claim {
    Kind {
        /// The claim kind, snake case: `equivalence`.
        kind: &'static str,
        /// The claim in words, naming parameters in backquotes.
        statement: &'static str,
    },
    /// The result asserts nothing mathematical. The reason is required.
    None { reason: &'static str },
}

/// How a claim is certified and checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Certification {
    Kind {
        /// The certificate kind, as registered by `verin-checking`.
        kind: &'static str,
        /// The checker in `verin-checking` that confirms the claim
        /// independently of the code that produced it.
        checker: &'static str,
    },
    /// Every answer is checkable by rule: an uncertified operation states
    /// why. Required whenever the claim is `None`.
    None { reason: &'static str },
}
