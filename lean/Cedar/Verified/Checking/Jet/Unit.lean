module
public import Cedar.Verified.Checking.Jet.Decode
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Filter Topology Asymptotics Aeneas Std Result
open cedar_checking.core.jet cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Jet
open Returned Identity Derivative
variable {α : Type} {s : Scale α} {a b c r : Sparse} {x y : Mono} {run : Poly.Exec} {k l : Usize}

variable {e : Germ} {j : ℤ} {D : α → Prop} {f : F α} {c : ℂ} {u p v w : Gaussian}

/-- log of the unit f/(c*z^j) via log(1-u). -/
abbrev unitLog (u : Gaussian) (e : Germ) := Germ.Compose true
  (.Add (lit (coeff 1#i64)) (scale u e))

theorem normalized (a : Reads s j e D f) (nz : c ≠ 0) (hu : denote u = -c⁻¹)
    (h : regular s (unitLog u e)) :
    Tendsto (fun x => f x / (s.z x ^ j * c)) s.atPoint (𝓝 1) ∧
    ∀ᶠ x in s.atPoint, D x ∧ f x ≠ 0 ∧
      value s (unitLog u e) x = Complex.log (f x / (s.z x ^ j * c)) := by
  have read := a h.1.2.2
  have eq : (fun x => 1 - value s (.Add (lit (coeff 1#i64)) (scale u e)) x) =ᶠ[s.atPoint]
      fun x => f x / (s.z x ^ j * c) := by
    filter_upwards [read,s.punctured] with x hx nx
    simp [hx.2,shifted,value,term_scalar,coeff_val,hu]
    have := zpow_ne_zero j nx
    field_simp
  have t := (h.2.const_sub 1).congr' eq
  rw [sub_zero] at t
  refine ⟨t,?_⟩
  filter_upwards [read,eq,t.eventually (eventually_ne_nhds one_ne_zero)] with x hx ex ne
  exact ⟨hx.1,left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using ne : f x * (s.z x ^ j * c)⁻¹ ≠ 0),
    congrArg Complex.log ex⟩

/-- No branch condition on integral powers. Even if the scalar is negative
    or the path crosses a cut, only the *unit* logarithm was evaluated. -/
theorem Reads.integral (a : Reads s j e D f) (nz : c ≠ 0) (hu : denote u = -c⁻¹)
    (n : ℤ) (hp : denote p = n) (hw : denote w = c ^ n) :
    Reads s (j*n) (scale w (.Compose false (scale p (unitLog u e))))
      (fun x => D x ∧ f x ≠ 0) (f ^ n) := by
  intro h
  filter_upwards [(normalized a nz hu h.2.1.2).2,s.punctured] with x hx ne
  have nx := zpow_ne_zero j ne
  have nd := mul_ne_zero nx nz
  refine ⟨⟨hx.1,hx.2.1⟩,?_⟩
  simp only [shifted,Pi.mul_apply,Pi.pow_apply,value_scale,hw]
  rw [value,value_scale,hp]
  change f x ^ n = s.z x ^ (j*n) * (c ^ n * Complex.exp ((n:ℂ) * value s (unitLog u e) x))
  rw [hx.2.2,Complex.exp_int_mul,Complex.exp_log (div_ne_zero hx.2.1 nd),zpow_mul,
    ← mul_assoc,← mul_zpow,← mul_zpow,mul_div_cancel₀ _ nd]

/-- Split obligations on the local chart. The two-sided constructor
    below checks the delicate case using the original real polynomial,
    not a finite prefix of a proposed jet. -/
def Split (s : Scale α) (j : ℤ) (f : F α) (v : ℂ) :=
  Tendsto (fun x => f x / s.z x ^ j) s.atPoint (𝓝 1) →
    ∀ᶠ x in s.atPoint, Complex.log (f x) = v * s.L x + Complex.log (f x / s.z x ^ j)

theorem Split.zero (s : Scale α) (f : F α) : Split s 0 f 0 := by
  intro _; simp

theorem Split.ray (pos : ∀ᶠ x in s.atPoint, ∃ r : ℝ, 0 < r ∧ s.z x ^ j = ↑r ∧ ↑(Real.log r) = c * s.L x) :
    Split s j f c := by
  intro t
  filter_upwards [pos,t.eventually (eventually_ne_nhds one_ne_zero)] with x hx ne
  obtain ⟨r,hr,er,el⟩ := hx
  rw [er] at ne ⊢
  have h := Complex.log_ofReal_mul hr ne
  rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'),el] at h

open scoped ComplexConjugate in
theorem Split.twoSided {s : Scale ℂ} {f : ℂ → ℂ} (q : s.atPoint = 𝓝[≠] 0)
    (pow : ∀ x, s.z x ^ j = x) (log : s.L = Complex.log)
    (real : ∀ z, f (conj z) = conj (f z)) (smooth : HasStrictDerivAt f (deriv f 0) 0) :
    Split s j f 1 := by
  simp only [Split,q,pow,log,one_mul]
  exact fun t => (simple_log real smooth t).mono fun _ hx => hx.2

theorem split_ok (a : Reads s j e D f) (hu : denote u = -1) (h : regular s (unitLog u e))
    (split : Split s j f c) : ∀ᶠ x in s.atPoint, D x ∧ f x ≠ 0 ∧
      Complex.log (f x) = c * s.L x + value s (unitLog u e) x := by
  have h' := normalized a one_ne_zero (u := u) (by simpa using hu) h
  simp only [mul_one] at h'
  filter_upwards [h'.2,split h'.1] with x hx ex
  exact ⟨hx.1,hx.2.1,by rw [ex,hx.2.2]⟩

theorem Reads.log (a : Reads s j e D f) (hu : denote u = -1) (split : Split s j f (denote v)) :
    Reads s 0 (.Add (.Leaf ⟨0#usize,1#usize,0#usize,v⟩) (unitLog u e))
      (fun x => D x ∧ f x ≠ 0) (Complex.log ∘ f) := by
  intro h
  filter_upwards [split_ok a hu h.2 split] with x hx
  refine ⟨⟨hx.1,hx.2.1⟩,?_⟩
  rw [shifted,value,value]; simp [term,weight,hx.2.2]

/-- Fractional powers use one lattice equation for the new exponent.
    A separate split condition is essential even for a square root. -/
theorem Reads.fractional (a : Reads s j e D f) (hu : denote u = -1) (split : Split s j f c)
    (hw : denote w = 1) (i : ℤ)
    (tick : ∀ᶠ x in s.atPoint, s.z x ^ i = Complex.exp (c * s.L x * denote p)) :
    Reads s i (scale w (.Compose false (scale p (unitLog u e))))
      (fun x => D x ∧ f x ≠ 0) (fun x => f x ^ denote p) := by
  intro h
  filter_upwards [split_ok a hu h.2.1.2 split,tick] with x hx tx
  refine ⟨⟨hx.1,hx.2.1⟩,?_⟩
  simp only [shifted,Pi.mul_apply,Pi.pow_apply,value_scale,hw,one_mul]
  rw [value,value_scale,Complex.cpow_def_of_ne_zero hx.2.1,hx.2.2,add_mul,Complex.exp_add,tx]
  simp [outer,mul_comm (denote p)]

theorem Reads.generalPower (a : Reads s j e D f) (b : Reads s (-j) d B (Complex.log ∘ g))
    (nz : ∀ᶠ x in s.atPoint, g x ≠ 0) :
    Reads s 0 (.Compose false (.Mul d e)) (fun x => B x ∧ D x) (fun x => g x ^ f x) := by
  have r := b.mul a
  rw [neg_add_cancel] at r
  intro h
  filter_upwards [r.exp h,nz] with x hx n
  exact ⟨hx.1,by rw [Complex.cpow_def_of_ne_zero n];exact hx.2⟩

/-- The tangent lowering checks the cosine as a unit before inversion. -/
theorem Reads.tan {d : Germ} (a : Reads s 0 e D (Complex.sin ∘ f))
    (b : Reads s 0 d D (Complex.cos ∘ f)) (hu : denote u = -1) :
    Reads s 0 (.Mul e (.Compose false (scale u (unitLog u d))))
      (fun x => D x ∧ Complex.cos (f x) ≠ 0) (Complex.tan ∘ f) := by
  intro h
  filter_upwards [a h.1,(normalized b one_ne_zero (u := u) (by simpa using hu) h.2.1.2).2] with x hx hy
  have hz : Complex.cos (f x) ≠ 0 := hy.2.1
  have eq : value s (unitLog u d) x = Complex.log (Complex.cos (f x)) := by simpa using hy.2.2
  refine ⟨⟨hx.1,hz⟩,?_⟩
  simp [shifted] at hx
  rw [shifted,value,value,value_scale]
  simp [Complex.tan_eq_sin_div_cos,hx.2,outer,hu,eq,Complex.exp_neg,Complex.exp_log hz,div_eq_mul_inv]

/-- Tick arithmetic behind the adapter's exact denominator check. -/
theorem tick {t : F α} {q : Filter α} {r : ℝ} (ht : Tendsto t q (𝓝[≠] 0)) (hr : 0 < r)
    (a : ℂ) (i : ℤ) (ex : (r:ℂ) * i = c * denote p) :
    let s := chart ht hr a
    ∀ᶠ x in q, s.z x ^ i = Complex.exp (c * s.L x * denote p) := by
  filter_upwards [ht.eventually self_mem_nhdsWithin] with x hx
  change (t x ^ (r:ℂ)) ^ i = Complex.exp (c * Complex.log (t x) * denote p)
  rw [← Complex.cpow_mul_int,ex,Complex.cpow_def_of_ne_zero hx]; congr 1; ring

theorem ray {t : F α} {q : Filter α} {r : ℝ} (ht : Tendsto t q (𝓝[≠] 0)) (hr : 0 < r)
    (a : ℂ) (pos : ∀ᶠ x in q, ∃ y : ℝ, 0 < y ∧ t x = ↑y) (j : ℤ) :
    Split (chart ht hr a) j f ((r:ℂ) * j) := by
  apply Split.ray
  filter_upwards [pos] with x hx
  obtain ⟨y,hy,ey⟩ := hx
  refine ⟨y ^ (r * (j:ℝ)),Real.rpow_pos_of_pos hy _,?_,?_⟩
  · change (t x ^ (r:ℂ)) ^ j = _
    rw [ey,← Complex.cpow_mul_int,Complex.ofReal_cpow hy.le,Complex.ofReal_mul,Complex.ofReal_intCast]
  · change _ = _ * Complex.log (t x)
    rw [ey,Real.log_rpow hy,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_log hy.le]
