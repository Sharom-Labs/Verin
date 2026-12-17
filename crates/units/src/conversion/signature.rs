//! What a conversion must keep beyond the dimension: powers of the radian
//! and the steradian (an angle is not a plain number) and the groups that
//! share a dimension (Hz is not Bq, Gy is not Sv).

use cedar_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, NodeView};

use crate::atoms::unit_of;
use crate::catalogue::Group;
use crate::dimension::Dimension;
use crate::kinds::Kind;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Signature {
    pub(crate) dimension: Dimension,
    /// Powers of rad and sr, in twelfths (like dimension exponents).
    radians: i64,
    steradians: i64,
    /// The groups of the units involved, as bits.
    groups: u8,
}

fn group_bit(group: Group) -> u8 {
    match group {
        Group::Plain => 0,
        Group::Frequency => 1,
        Group::Activity => 2,
        Group::AbsorbedDose => 4,
        Group::EquivalentDose => 8,
    }
}

impl Signature {
    pub(crate) fn of(ctx: &Ctx<'_>, e: Expr) -> Result<Signature, Error> {
        if crate::checks::dimension_of(ctx, e)?.is_none() {
            return Ok(Signature::default());
        }
        if let Some(unit) = unit_of(ctx, e)? {
            let entry = unit.entry;
            return Ok(Signature {
                dimension: entry.dimension,
                radians: i64::from(entry.radians) * 12,
                steradians: i64::from(entry.steradians) * 12,
                groups: group_bit(entry.group),
            });
        }
        Ok(match ctx.view(e)? {
            NodeView::Symbol(id) => match ctx.symbol_definition(id)?.domain {
                Some(domain) => match crate::quantities::kind_of_set(ctx, domain)? {
                    Some(kind) => Signature::of_kind(kind),
                    None => Signature::default(),
                },
                None => Signature::default(),
            },
            NodeView::Guarded { value, .. } => Signature::of(ctx, value)?,
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Add.id() => {
                let mut signature = Signature::default();
                for &argument in arguments {
                    let term = Signature::of(ctx, argument)?;
                    if signature.radians == 0 && signature.steradians == 0 {
                        signature.radians = term.radians;
                        signature.steradians = term.steradians;
                    }
                    signature.groups |= term.groups;
                }
                signature.dimension = crate::checks::dimension_of(ctx, e)?.unwrap_or_default();
                signature
            }
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Multiply.id() => {
                let mut signature = Signature::default();
                for &argument in arguments {
                    let factor = Signature::of(ctx, argument)?;
                    signature.radians += factor.radians;
                    signature.steradians += factor.steradians;
                    signature.groups |= factor.groups;
                }
                signature.dimension = crate::checks::dimension_of(ctx, e)?.unwrap_or_default();
                signature
            }
            NodeView::Call {
                function,
                arguments: [base, exponent],
            } if function == BuiltinFunction::Power.id() => {
                let base = Signature::of(ctx, *base)?;
                let (numerator, denominator) = match ctx.view(*exponent)? {
                    NodeView::Integer(value) => (value.to_i64().unwrap_or(0), 1),
                    NodeView::Rational(value) => (
                        value.numerator().to_i64().unwrap_or(0),
                        value.denominator().to_i64().unwrap_or(1),
                    ),
                    _ => (0, 1),
                };
                Signature {
                    dimension: crate::checks::dimension_of(ctx, e)?.unwrap_or_default(),
                    radians: base.radians * numerator / denominator,
                    steradians: base.steradians * numerator / denominator,
                    groups: base.groups,
                }
            }
            _ => Signature {
                dimension: crate::checks::dimension_of(ctx, e)?.unwrap_or_default(),
                ..Signature::default()
            },
        })
    }

    fn of_kind(kind: &Kind) -> Signature {
        Signature {
            dimension: kind.dimension,
            radians: i64::from(kind.radians) * 12,
            steradians: i64::from(kind.steradians) * 12,
            groups: group_bit(kind.group),
        }
    }

    /// Raises unless a value of this signature converts to `target`'s.
    pub(crate) fn require_convertible(&self, target: &Signature) -> Result<(), Error> {
        if self.dimension != target.dimension {
            return Err(refuse(format!(
                "cannot convert a quantity of dimension {} to units of dimension {}",
                self.dimension, target.dimension
            )));
        }
        if (self.radians, self.steradians) != (target.radians, target.steradians) {
            return Err(refuse(
                "cannot convert between angles (or solid angles) and plain numbers implicitly: multiply by an explicit angle, such as units.angle.cycle for 2π rad per cycle".to_string(),
            ));
        }
        if self.groups != 0 && target.groups != 0 && self.groups != target.groups {
            return Err(refuse(
                "these units share a dimension but measure different kinds (Hz and Bq, or Gy and Sv), so they do not convert into each other".to_string(),
            ));
        }
        Ok(())
    }
}

fn refuse(message: String) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "target".into(),
        },
        message,
    )
}
