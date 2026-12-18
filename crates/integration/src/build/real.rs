//! LogToReal over the real algebraic numbers. Work with conjugate roots
//! in Verin order (negative imaginary part, then positive). Take exact
//! projections before applying the polynomial Euclidean algorithm: in
//! particular, a zero leading coefficient must be recognized as zero.
use super::{Builder, arctangent};
use crate::{field::Field, polynomial::Polynomial};
use verin_kernel::{Ctx, Error, Expr, NodeView, Value};

struct RealAlgebraics<'a, 'c, 'w> {
    b: &'a Builder<'c, 'w>,
    zero: Expr,
    one: Expr,
}

impl RealAlgebraics<'_, '_, '_> {
    fn reduce(&self, x: Expr) -> Result<Expr, Error> {
        let ctx = self.b.ctx;
        if matches!(ctx.view(x)?, NodeView::Integer(_) | NodeView::Rational(_)) {
            return Ok(x);
        }
        match ctx.call_named("to_root", &[Value::Expr(x)])? {
            Value::Expr(r) => Ok(r),
            _ => Err(crate::internal("to_root did not return an expression")),
        }
    }
    /// (z + conjugate(z))/2 and (z - conjugate(z))/(2i).
    fn split(&self, z: Expr, bar: Expr) -> Result<(Expr, Expr), Error> {
        let b = self.b;
        let two = b.integer(2)?;
        let re = self.reduce(b.divide(b.add(&[z, bar])?, two)?)?;
        let diff = b.add(&[z, self.negate(&bar)?])?;
        let i = b.square_root(b.integer(-1)?)?;
        let im = self.reduce(b.divide(diff, b.multiply(&[two, i])?)?)?;
        Ok((re, im))
    }
}
impl Field for RealAlgebraics<'_, '_, '_> {
    type Element = Expr;
    fn ctx(&self) -> &Ctx<'_> {
        self.b.ctx
    }
    fn zero(&self) -> Expr {
        self.zero
    }
    fn one(&self) -> Expr {
        self.one
    }
    fn integer(&self, n: i64) -> Result<Expr, Error> {
        self.b.integer(n)
    }
    fn is_zero(&self, x: &Expr) -> bool {
        *x == self.zero
    }
    // Products and inverses of nonzero field elements cannot vanish.
    // Only sums and differences require algebraic cancellation tests.
    fn add(&self, a: &Expr, b: &Expr) -> Result<Expr, Error> {
        self.reduce(self.b.add(&[*a, *b])?)
    }
    fn subtract(&self, a: &Expr, b: &Expr) -> Result<Expr, Error> {
        self.add(a, &self.negate(b)?)
    }
    fn multiply(&self, a: &Expr, b: &Expr) -> Result<Expr, Error> {
        self.b.multiply(&[*a, *b])
    }
    fn negate(&self, a: &Expr) -> Result<Expr, Error> {
        self.b.multiply(&[self.integer(-1)?, *a])
    }
    fn inverse(&self, a: &Expr) -> Result<Expr, Error> {
        self.b.divide(self.one, *a)
    }
}

/// For α=u+iv, s(α,x)=A+iB the real contribution is
/// u log(A²+B²) + v LogToAtan(A,B). The two monic gcds divide the
/// square-free denominator and are coprime, so A and B have no common
/// zero. LogToAtan introduces no poles on the real line.
pub(super) fn pair(
    b: &Builder<'_, '_>,
    alpha: Expr,
    bar: Expr,
    s: &[Vec<Expr>],
) -> Result<Expr, Error> {
    let k = RealAlgebraics {
        b,
        zero: b.integer(0)?,
        one: b.integer(1)?,
    };
    let (u, v) = k.split(alpha, bar)?;
    let mut re = vec![];
    let mut im = vec![];
    for c in s {
        let (r, i) = k.split(b.polynomial_at(c, alpha)?, b.polynomial_at(c, bar)?)?;
        re.push(r);
        im.push(i);
    }
    let log = if k.is_zero(&u) {
        k.zero
    } else {
        let square = |c: &[Expr]| b.ctx.power(b.polynomial_at(c, b.variable)?, b.integer(2)?);
        let norm = b.add(&[square(&re)?, square(&im)?])?;
        b.multiply(&[u, b.logarithm(norm, false)?])?
    };
    let a = Polynomial::new(&k, re);
    let d = Polynomial::new(&k, im);
    // Most Trager gcds are linear and B is a nonzero constant. The
    // first Euclidean remainder is then known without any field work.
    let pairs = if d.degree() == Some(0) {
        vec![(a, d)]
    } else {
        arctangent::log_to_arctangent(&k, &a, &d)?
    };
    let angles = arctangent::sum(b, &pairs, |c| Ok(*c))?;
    b.add(&[log, b.multiply(&[v, angles])?])
}
