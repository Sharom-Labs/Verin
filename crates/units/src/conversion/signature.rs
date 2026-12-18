//! Exact dimensions plus the information that a bare dimension cannot convey.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};

use crate::atoms::unit_of;
use crate::catalogue::Group;
use crate::checks::{dimension_of, mismatch};
use crate::dimension::Dimension;
use crate::kinds::Kind;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Signature {
    pub(crate) dimension: Dimension,
    // Angle powers are bounded exact twelfths, like the other exponents.
    pub(crate) radians: i64,
    pub(crate) steradians: i64,
    pub(crate) group: Group,
}

impl Signature {
    fn plain(dimension: Dimension) -> Self {
        Self {
            dimension,
            radians: 0,
            steradians: 0,
            group: Group::Plain,
        }
    }

    pub(crate) fn of(ctx: &Ctx<'_>, e: Expr) -> Result<Self, Error> {
        let Some(dimension) = dimension_of(ctx, e)? else {
            return Ok(Self::plain(Dimension::DIMENSIONLESS));
        };
        if let Some(unit) = unit_of(ctx, e)? {
            let entry = unit.entry;
            return Ok(Self {
                dimension,
                radians: i64::from(entry.radians) * 12,
                steradians: i64::from(entry.steradians) * 12,
                group: entry.group,
            });
        }
        if let Some((_, kind)) = crate::tag::read(ctx, e)? {
            return Ok(Self::of_kind(kind));
        }
        if let Some((value, _)) = crate::offset::display_parts(ctx, e)? {
            return Self::of(ctx, value);
        }
        match ctx.view(e)? {
            NodeView::Symbol(id) => {
                if let Some(domain) = ctx.symbol_definition(id)?.domain
                    && let Some(kind) = crate::quantities::kind_of_set(ctx, domain)?
                {
                    return Ok(Self::of_kind(kind));
                }
            }
            NodeView::Guarded { value, .. } => return Self::of(ctx, value),
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Add.id() => {
                return Self::common(ctx, arguments.iter().copied(), false);
            }
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Piecewise.id() => {
                return Self::common(ctx, arguments.iter().step_by(2).copied(), true);
            }
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Multiply.id() => {
                return Self::product(ctx, arguments, dimension);
            }
            NodeView::Call {
                function,
                arguments: [base, exponent],
            } if function == BuiltinFunction::Power.id() => {
                return Self::power(ctx, *base, *exponent, dimension);
            }
            NodeView::Call {
                function,
                arguments: [value],
            } if crate::checks::keeps_dimension(ctx, function) => {
                return Self::of(ctx, *value);
            }
            _ => {}
        }
        Ok(Self::plain(dimension))
    }

    pub(crate) fn product(
        ctx: &Ctx<'_>,
        arguments: &[Expr],
        dimension: Dimension,
    ) -> Result<Self, Error> {
        let mut result = Self::plain(dimension);
        let mut non_scalar = 0;
        for &argument in arguments {
            let factor = Self::of(ctx, argument)?;
            result.radians += factor.radians;
            result.steradians += factor.steradians;
            if factor != Self::plain(Dimension::DIMENSIONLESS) {
                non_scalar += 1;
                result.group = factor.group;
            }
        }
        if non_scalar != 1 {
            result.group = Group::Plain;
        }
        result.bounded()
    }

    pub(crate) fn power(
        ctx: &Ctx<'_>,
        base: Expr,
        exponent: Expr,
        dimension: Dimension,
    ) -> Result<Self, Error> {
        let base = Self::of(ctx, base)?;
        let mut result = Self::plain(dimension);
        if base.radians == 0 && base.steradians == 0 {
            return Ok(result);
        }
        let rational = match ctx.view(exponent)? {
            NodeView::Integer(value) => value.to_i64().map(|n| (n, 1)),
            NodeView::Rational(value) => {
                value.numerator().to_i64().zip(value.denominator().to_i64())
            }
            _ => None,
        };
        let scale = |value: i64| {
            rational
                .and_then(|(n, d)| value.checked_mul(n).filter(|v| v % d == 0).map(|v| v / d))
                .ok_or_else(|| {
                    mismatch("angle powers must have exact exponents in twelfths".into())
                })
        };
        result.radians = scale(base.radians)?;
        result.steradians = scale(base.steradians)?;
        result.bounded()
    }

    fn bounded(self) -> Result<Self, Error> {
        if (-255..=255).contains(&self.radians) && (-255..=255).contains(&self.steradians) {
            Ok(self)
        } else {
            Err(mismatch(
                "angle powers beyond ±21 are not supported yet".into(),
            ))
        }
    }

    pub(crate) fn common(
        ctx: &Ctx<'_>,
        arguments: impl IntoIterator<Item = Expr>,
        zero_fits: bool,
    ) -> Result<Self, Error> {
        let mut common: Option<Self> = None;
        for argument in arguments {
            if zero_fits && crate::checks::is_zero(ctx, argument)? {
                continue;
            }
            let term = Self::of(ctx, argument)?;
            if let Some(existing) = common.as_mut() {
                existing.require_compatible(&term)?;
                if existing.dimension == Dimension::base(4) {
                    // An absolute reading plus a change is an absolute reading.
                    if term.group == Group::Plain {
                        existing.group = Group::Plain;
                    }
                } else if existing.group == Group::Plain {
                    existing.group = term.group;
                }
            } else {
                common = Some(term);
            }
        }
        Ok(common.unwrap_or_else(|| Self::plain(Dimension::DIMENSIONLESS)))
    }

    pub(crate) fn of_kind(kind: &Kind) -> Self {
        Self {
            dimension: kind.dimension,
            radians: i64::from(kind.radians) * 12,
            steradians: i64::from(kind.steradians) * 12,
            group: kind.group,
        }
    }

    pub(crate) fn require_compatible(&self, other: &Self) -> Result<(), Error> {
        if self.dimension != other.dimension {
            return Err(mismatch(format!(
                "quantities have different dimensions: {} and {}",
                self.dimension, other.dimension
            )));
        }
        if (self.radians, self.steradians) != (other.radians, other.steradians) {
            return Err(mismatch("angles (or solid angles) and plain numbers are different kinds: use an explicit angle, such as units.angle.cycle for 2π rad per cycle".into()));
        }
        if self.group != Group::Plain && other.group != Group::Plain && self.group != other.group {
            return Err(mismatch(
                "these quantities share a dimension but measure different kinds".into(),
            ));
        }
        Ok(())
    }
}
