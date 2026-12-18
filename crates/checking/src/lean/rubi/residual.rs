//! A residual solved by Cedar's algebraic algorithms is a witness, not an
//! OSR theorem. Prove its derivative directly using the calculus rules.

use cedar_kernel::{BuiltinFunction as B, Error, Expr, NodeView};

use super::{Domain, Real, T, unsupported};

pub(super) fn differentiate(terms: &mut Real<'_, '_>, value: Expr) -> Result<String, Error> {
    if let NodeView::Guarded { value, .. } = terms.ctx.view(value)? {
        return differentiate(terms, value);
    }
    if value == terms.variable {
        return Ok(format!("hasDerivAt_id {T}"));
    }
    if let Ok(constant) = terms.value(value, "", &mut Domain::default()) {
        return Ok(format!("hasDerivAt_const {T} {constant}"));
    }
    let NodeView::Call {
        function,
        arguments,
    } = terms.ctx.view(value)?
    else {
        return Err(unsupported("a residual without a real calculus proof"));
    };
    let is = |b: B| b.id() == function;
    if is(B::Add) || is(B::Multiply) {
        let op = if is(B::Add) { "add" } else { "mul" };
        let mut proofs = arguments.iter().map(|&e| differentiate(terms, e));
        let Some(first) = proofs.next() else {
            return Err(unsupported("empty residual expression"));
        };
        return proofs.try_fold(first?, |p, q| Ok(format!("({p}).{op} ({})", q?)));
    }
    if let &[base, power] = arguments
        && is(B::Power)
        && let NodeView::Integer(n) = terms.ctx.view(power)?
    {
        let at = terms.value(base, T, &mut Domain::default())?;
        let base = differentiate(terms, base)?;
        return Ok(if n.is_negative() {
            format!(
                "(hasDerivAt_zpow ({n} : ℤ) {at} (by left; cedar_osr_conditions)).comp {T} ({base})"
            )
        } else {
            format!("({base}).pow ({n} : ℕ)")
        });
    }
    if let &[base, power] = arguments
        && is(B::Power)
    {
        let inner = differentiate(terms, base)?;
        let at = terms.value(power, "", &mut Domain::default())?;
        return Ok(
            if let NodeView::Rational(q) = terms.ctx.view(power)?
                && q.numerator().to_i64() == Some(1)
                && q.denominator().to_i64() == Some(2)
            {
                format!("({inner}).sqrt (by cedar_osr_conditions)")
            } else {
                format!("({inner}).rpow_const (p := {at}) (by left; cedar_osr_conditions)")
            },
        );
    }
    if let &[arg] = arguments {
        if is(B::Magnitude) {
            let inner = differentiate(terms, arg)?;
            return Ok(format!(
                "(hasDerivAt_abs (by cedar_osr_conditions)).comp {T} ({inner})"
            ));
        }
        let name = terms
            .ctx
            .registry()
            .function_descriptor(function)
            .map_or("", |d| d.name.as_str());
        let lemma = match name {
            "exp" => "exp",
            "sin" => "sin",
            "cos" => "cos",
            "sinh" => "sinh",
            "cosh" => "cosh",
            "arctan" => "arctan",
            "sqrt" => "sqrt (by cedar_osr_conditions)",
            "log" => {
                if let NodeView::Call {
                    function,
                    arguments: &[inner],
                } = terms.ctx.view(arg)?
                    && function == B::Magnitude.id()
                {
                    let inner = differentiate(terms, inner)?;
                    return Ok(format!(
                        "Cedar.Rules.antiderivativeLogAbs ({inner}) (by cedar_osr_conditions)"
                    ));
                }
                if let NodeView::Call {
                    function,
                    arguments: [_],
                    ..
                } = terms.ctx.view(arg)?
                    && terms.ctx.registry().function("cosh") == Some(function)
                {
                    "log ((Real.cosh_pos _).ne')"
                } else {
                    "log (by cedar_osr_conditions)"
                }
            }
            _ => {
                return Err(unsupported(format!(
                    "no calculus lemma for '{name}' in a residual"
                )));
            }
        };
        let inner = differentiate(terms, arg)?;
        return Ok(format!("({inner}).{lemma}"));
    }
    Err(unsupported("a residual without a real calculus proof"))
}
