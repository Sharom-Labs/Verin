//! Shared exact operations for the public bindings.

use verin_kernel::{
    Ctx, Error, ErrorKind, Integer, NodeView, RegistrationError, RegistryBuilder, Truth, Value,
};

use crate::{NumberTheoryError, Primality, chinese_remainder, factor_u64, integers, primality};

pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation("is_prime", is_prime)?;
    builder.operation("next_prime", next_prime)?;
    builder.operation("prime_factors", prime_factors)?;
    builder.operation("euler_totient", euler_totient)?;
    builder.operation("divisor_sum", divisor_sum)?;
    builder.operation("chinese_remainder", remainder)
}

fn invalid(parameter: &str, message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}

fn integer(ctx: &Ctx<'_>, value: &Value, parameter: &str) -> Result<Integer, Error> {
    match value {
        Value::Integer(n) => Ok(n.clone()),
        Value::Expr(expr) => match ctx.view(*expr)? {
            NodeView::Integer(n) => Ok(n.clone()),
            _ => Err(invalid(parameter, "expected an exact integer")),
        },
        _ => Err(invalid(parameter, "expected an exact integer")),
    }
}

fn unary(ctx: &Ctx<'_>, args: &[Value]) -> Result<Integer, Error> {
    let [n] = args else {
        return Err(invalid("n", "expected one exact integer"));
    };
    ctx.check()?;
    integer(ctx, n, "n")
}

fn proven_primality(ctx: &Ctx<'_>, n: &Integer) -> Result<Primality, Error> {
    let result = primality(n, ctx.run())?;
    if result != Primality::ProbablePrime {
        return Ok(result);
    }
    let p = n.bit_length();
    if p > 256 || n != &integers::power_of_two(p).subtract(&Integer::ONE) {
        return Ok(result);
    }
    if !crate::is_prime_u64(p) {
        return Ok(Primality::NotPrime);
    }
    // Lucas–Lehmer is a deterministic primality criterion for Mersenne
    // numbers with prime exponent. No probable-prime verdict is promoted
    // without the separate test.
    let two = Integer::from_i64(2);
    let mut residue = Integer::from_i64(4);
    for _ in 0..p - 2 {
        ctx.check()?;
        let square = residue.multiply(&residue, ctx.run())?;
        residue = integers::modulo(&square.subtract(&two), n, ctx.run())?;
    }
    Ok(if residue.is_zero() {
        Primality::Prime
    } else {
        Primality::NotPrime
    })
}

fn is_prime(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let n = unary(ctx, args)?;
    Ok(Value::Truth(match proven_primality(ctx, &n)? {
        Primality::Prime => Truth::True,
        Primality::NotPrime => Truth::False,
        Primality::ProbablePrime => Truth::Unknown,
    }))
}

fn next_prime(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let n = unary(ctx, args)?;
    let two = Integer::from_i64(2);
    if n < two {
        return Ok(Value::Integer(two));
    }
    let mut candidate = n.add(&Integer::ONE);
    if integers::is_even(&candidate) {
        candidate = candidate.add(&Integer::ONE);
    }
    loop {
        ctx.check()?;
        match proven_primality(ctx, &candidate)? {
            Primality::Prime => return Ok(Value::Integer(candidate)),
            Primality::NotPrime => candidate = candidate.add(&two),
            Primality::ProbablePrime => {
                return Err(Error::new(
                    ErrorKind::InsufficientEvidence,
                    "the first candidate not proved composite is probably prime",
                ));
            }
        }
    }
}

fn number_error(error: NumberTheoryError, parameter: &str) -> Error {
    match error {
        NumberTheoryError::Interrupted(stop) => stop.into(),
        other => invalid(parameter, &other.to_string()),
    }
}

fn factors(ctx: &Ctx<'_>, args: &[Value]) -> Result<(u64, crate::U64Factorization), Error> {
    let n = unary(ctx, args)?;
    if n.signum() <= 0 {
        return Err(invalid("n", "expected a positive integer"));
    }
    let n = integers::to_u64(&n).ok_or_else(|| {
        Error::new(
            ErrorKind::InsufficientEvidence,
            "certified factorization is only supported for positive integers below 2^64",
        )
    })?;
    Ok((
        n,
        factor_u64(n, ctx.run()).map_err(|e| number_error(e, "n"))?,
    ))
}

fn prime_factors(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (_, factors) = factors(ctx, args)?;
    Ok(Value::List(
        factors
            .factors()
            .iter()
            .map(|&(p, k)| {
                Value::List(vec![
                    Value::Integer(Integer::from_u64(p)),
                    Value::Integer(Integer::from_u64(u64::from(k))),
                ])
            })
            .collect(),
    ))
}

fn euler_totient(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (n, factors) = factors(ctx, args)?;
    let mut result = n;
    for &(p, _) in factors.factors() {
        result -= result / p;
    }
    Ok(Value::Integer(Integer::from_u64(result)))
}

fn divisor_sum(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (_, factors) = factors(ctx, args)?;
    let mut result = Integer::ONE;
    for &(p, k) in factors.factors() {
        let p = Integer::from_u64(p);
        let mut sum = Integer::ONE;
        for _ in 0..k {
            ctx.check()?;
            sum = sum.multiply(&p, ctx.run())?.add(&Integer::ONE);
        }
        result = result.multiply(&sum, ctx.run())?;
    }
    Ok(Value::Integer(result))
}

fn remainder(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::List(residues), Value::List(moduli)] = args else {
        return Err(invalid("moduli", "expected two lists of integers"));
    };
    let read = |values: &[Value], parameter| {
        values
            .iter()
            .map(|v| {
                ctx.check()?;
                integer(ctx, v, parameter)
            })
            .collect::<Result<Vec<_>, Error>>()
    };
    let moduli = read(moduli, "moduli")?;
    if moduli.iter().any(|m| m.signum() <= 0) {
        return Err(invalid("moduli", "every modulus must be positive"));
    }
    let residues = read(residues, "residues")?;
    let result =
        chinese_remainder(&residues, &moduli, ctx.run()).map_err(|e| number_error(e, "moduli"))?;
    match result {
        Some((residue, _)) => Ok(Value::Integer(residue)),
        None => Err(Error::new(
            ErrorKind::Undefined { condition: None },
            "the congruences are inconsistent",
        )),
    }
}
