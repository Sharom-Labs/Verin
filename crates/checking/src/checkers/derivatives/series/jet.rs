//! Independent sparse jets. A key is t^v (log t)^k times a monomial in
//! parameters. `end` is strict: the missing tail is O(|t|^end |log t|^N)
//! for some finite N. In particular we must compute *past* a claimed
//! order before comparing its log degree. Never infer precision from the
//! last nonzero coefficient, even after complete cancellation.
use crate::checkers::gaussian::{Gaussian as G, PowerResult};
use std::collections::BTreeMap;
use verin_execution::{Interrupt, Run};
use verin_kernel::{Error, Integer, Rational as Q};

pub(super) enum Stop {
    Unsupported,
    Error(Error),
}
use Stop::Unsupported;
impl From<Error> for Stop {
    fn from(e: Error) -> Self {
        Self::Error(e)
    }
}
impl From<Interrupt> for Stop {
    fn from(e: Interrupt) -> Self {
        Self::Error(e.into())
    }
}
impl From<verin_arithmetic::ArithmeticError> for Stop {
    fn from(e: verin_arithmetic::ArithmeticError) -> Self {
        Self::Error(e.into())
    }
}
pub(super) type Check<T> = Result<T, Stop>;
pub(super) fn int(i: i64) -> Q {
    Q::from_integer(Integer::from_i64(i))
}

#[derive(Clone, Ord, PartialOrd, Eq, PartialEq)]
pub(super) struct Key {
    pub power: Q,
    pub log: u32,
    pub parameters: Vec<u64>,
}
impl Key {
    pub fn new(power: Q) -> Self {
        Self {
            power,
            log: 0,
            parameters: vec![],
        }
    }
}
#[derive(Clone)]
pub(super) struct Jet {
    pub terms: BTreeMap<Key, G>,
    pub end: Q,
}

pub(super) enum Outer {
    Exp,
    Sin,
    Cos,
    Log,
    Binomial(Q),
}

impl Jet {
    pub fn empty(end: Q) -> Self {
        Self {
            terms: BTreeMap::new(),
            end,
        }
    }
    pub fn single(end: &Q, key: Key, value: G) -> Self {
        let mut j = Self::empty(end.clone());
        if key.power < *end && !value.is_zero() {
            j.terms.insert(key, value);
        }
        j
    }
    pub fn constant(end: &Q, value: G) -> Self {
        Self::single(end, Key::new(Q::ZERO), value)
    }
    pub fn valuation(&self) -> &Q {
        self.terms.keys().next().map_or(&self.end, |k| &k.power)
    }
    pub fn insert(&mut self, key: Key, mut c: G, run: &Run) -> Check<()> {
        if key.power >= self.end {
            return Ok(());
        }
        if let Some(prev) = self.terms.remove(&key) {
            c = c.add(&prev, run)?;
        }
        if !c.is_zero() {
            self.terms.insert(key, c);
        }
        if self.terms.len() > 1024 {
            return Err(Unsupported);
        }
        Ok(())
    }
    fn truncate(&mut self, end: &Q) {
        if *end < self.end {
            self.end = end.clone();
            self.terms.split_off(&Key::new(end.clone()));
        }
    }
    pub fn add(&mut self, b: &Self, run: &Run) -> Check<()> {
        self.truncate(&b.end);
        for (k, v) in &b.terms {
            self.insert(k.clone(), v.clone(), run)?;
        }
        Ok(())
    }
    pub fn mul(&self, b: &Self, cap: &Q, run: &Run) -> Check<Self> {
        let end = self
            .end
            .add(b.valuation(), run)?
            .min(b.end.add(self.valuation(), run)?)
            .min(cap.clone());
        let mut out = Self::empty(end);
        if self.terms.len() * b.terms.len() > 32768 {
            return Err(Unsupported);
        }
        for (k, u) in &self.terms {
            for (l, v) in &b.terms {
                let power = k.power.add(&l.power, run)?;
                if power >= out.end {
                    break;
                }
                if k.parameters.len() + l.parameters.len() > 64 || k.log + l.log > 128 {
                    return Err(Unsupported);
                }
                let mut parameters = k.parameters.clone();
                parameters.extend(&l.parameters);
                parameters.sort_unstable();
                out.insert(
                    Key {
                        power,
                        log: k.log + l.log,
                        parameters,
                    },
                    u.multiply(v, run)?,
                    run,
                )?;
            }
        }
        Ok(out)
    }
    pub fn shift(&self, by: &Q, c: &G, run: &Run) -> Check<Self> {
        let mut out = Self::empty(self.end.add(by, run)?);
        for (k, v) in &self.terms {
            let mut key = k.clone();
            key.power = key.power.add(by, run)?;
            out.insert(key, c.multiply(v, run)?, run)?;
        }
        Ok(out)
    }
    // Compose the scalar Maclaurin polynomial directly in the truncated
    // algebra, not by the producer's differential recurrences.
    pub fn compose(&self, outer: Outer, run: &Run) -> Check<Self> {
        if self.valuation().signum() <= 0 {
            return Err(Unsupported);
        }
        let mut sum = Self::empty(self.end.clone());
        let mut power = Self::constant(&self.end, G::ONE);
        let mut weight = G::ONE;
        for n in 0..=128 {
            if power.terms.is_empty() {
                return Ok(sum);
            }
            let scalar = match &outer {
                Outer::Log if n == 0 => G::ZERO,
                Outer::Log => {
                    G::from_i64(if n % 2 == 0 { -1 } else { 1 }).divide(&G::from_i64(n), run)?
                }
                Outer::Sin if n % 2 == 0 => G::ZERO,
                Outer::Cos if n % 2 == 1 => G::ZERO,
                Outer::Sin | Outer::Cos if n % 4 >= 2 => weight.negate(),
                _ => weight.clone(),
            };
            if !scalar.is_zero() {
                sum.add(&power.shift(&Q::ZERO, &scalar, run)?, run)?;
            }
            power = power.mul(self, &self.end, run)?;
            if let Outer::Binomial(p) = &outer {
                weight = weight.multiply(&G::real(p.subtract(&int(n), run)?), run)?;
            }
            weight = weight.divide(&G::from_i64(n + 1), run)?;
        }
        Err(Unsupported)
    }
    // exp(q log(t) + r) = t^q exp(r) on the principal branch. A
    // nonconstant coefficient of log(t) cannot become a fixed valuation.
    pub fn exponential(mut self, run: &Run) -> Check<Self> {
        let mut log = Key::new(Q::ZERO);
        log.log = 1;
        let Some(c) = self.terms.remove(&log) else {
            return self.compose(Outer::Exp, run);
        };
        if !c.is_real() {
            return Err(Unsupported);
        }
        self.compose(Outer::Exp, run)?.shift(&c.real, &G::ONE, run)
    }
    // Extract c*t^v. For a two-sided principal split with v=1 the
    // remaining unit must be analytic and real on the real axis.
    pub fn unit(
        &self,
        p: Option<&Q>,
        positive_path: bool,
        real_analytic: bool,
        run: &Run,
    ) -> Check<Self> {
        let v = self.valuation();
        let c = self.terms.get(&Key::new(v.clone())).ok_or(Unsupported)?;
        let branch = p.is_none_or(|p| !p.is_integer());
        if branch
            && (!c.is_real()
                || c.real.signum() <= 0
                || (!positive_path && !v.is_zero() && !(v == &Q::ONE && real_analytic)))
        {
            return Err(Unsupported);
        }
        let mut r = self.shift(&v.negate(), &c.reciprocal(run)?, run)?;
        r.terms.remove(&Key::new(Q::ZERO));
        if let Some(p) = p {
            let PowerResult::Value(s) = c.power(&G::real(p.clone()), run)? else {
                return Err(Unsupported);
            };
            r.compose(Outer::Binomial(p.clone()), run)?
                .shift(&v.multiply(p, run)?, &s, run)
        } else {
            if c != &G::ONE {
                return Err(Unsupported);
            }
            let mut out = r.compose(Outer::Log, run)?;
            let mut k = Key::new(Q::ZERO);
            k.log = 1;
            out.insert(k, G::real(v.clone()), run)?;
            Ok(out)
        }
    }
}
