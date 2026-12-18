module
public import Cedar.Extracted.Checking.Gaussian
public import Cedar.Verified.Poly.Bounds
public import Cedar.Rules.Powers
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer rational
open cedar_checking.core.gaussian
namespace Cedar.Verified.Checking

open Poly (Exec QB qPlus qMinus qTimes)

/-- Interpret the two rational coordinates in Mathlib's complex field. -/
def denote (z : Gaussian) : ℂ := ⟨ratValue z.real, ratValue z.imaginary⟩
def Bounded (n : Nat) (z : Gaussian) := QB n z.real ∧ QB n z.imaginary

def exactResult (n : Nat) (value : ℂ) (out : core.result.Result Gaussian error.ArithmeticError) :=
  ∃ z, out = .Ok z ∧ Bounded n z ∧ denote z = value

private theorem grow {n m : Nat} {z : Gaussian} (h : Bounded n z) (le : n ≤ m) : Bounded m z :=
  ⟨Poly.qGrow h.1 le, Poly.qGrow h.2 le⟩

private theorem isZero (r : Rational) (h : Normal r) :
    Rational.is_zero r = ok (decide (ratValue r = 0)) := by
  simp [Rational.is_zero,zero_eq _ h.num,h.zero_iff]

private theorem qDiv {n m : Nat} {x y : Rational} (hx : QB n x) (hy : QB m y)
    (nz : ratValue y ≠ 0) (run : Exec) (hr : ready (some run)) (cap : workspace (n+m)) :
    Rational.divide x y run ⦃ out => ∃ z, out = .Ok z ∧ QB (n+m) z ∧ ratValue z = ratValue x / ratValue y ⦄ := by
  unfold Rational.divide
  apply spec_bind (reciprocal_spec y hy.1 nz)
  rintro _ ⟨v,rfl,⟨hv,ev⟩,lv⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  apply spec_bind (qTimes hx (show QB m v from ⟨hv,lv.trans hy.2⟩) run hr cap)
  rintro _ ⟨z,rfl,hz,ez⟩
  simp only [bind_ok,spec_ok]
  exact ⟨z,rfl,hz,by rw [ez,ev,div_eq_mul_inv]⟩

private def zeroQ : Rational := ⟨⟨.Small 0#i64⟩,⟨.Small 1#i64⟩⟩
private theorem zeroQ_b {n : Nat} (h : 1 ≤ n) : QB n zeroQ :=
  ⟨zero_normal.1, by simpa [zeroQ,width,limbs]⟩
private theorem zeroQ_v : ratValue zeroQ = 0 := zero_normal.2

private theorem real_test (z : Gaussian) (h : Normal z.imaginary) :
    Gaussian.is_real z = ok (decide (ratValue z.imaginary = 0)) := by
  simp [Gaussian.is_real,isZero _ h]

private theorem conjDiv (z : ℂ) (nz : z ≠ 0) :
    (⟨z.re / (z.re*z.re + z.im*z.im), -z.im / (z.re*z.re + z.im*z.im)⟩ : ℂ) = z⁻¹ := by
  have pos : 0 < z.re*z.re + z.im*z.im := by
    by_contra! h
    have a : z.re = 0 := by nlinarith [sq_nonneg z.im]
    have b : z.im = 0 := by nlinarith [sq_nonneg z.re]
    exact nz (Complex.ext a b)
  apply eq_inv_of_mul_eq_one_left
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.one_re]
    calc
      _ = (z.re*z.re + z.im*z.im) / (z.re*z.re + z.im*z.im) := by ring
      _ = 1 := div_self pos.ne'
  · simp only [Complex.mul_im,Complex.one_im]; ring

private theorem norm_ne (z : Gaussian) (nz : denote z ≠ 0) :
    ratValue z.real * ratValue z.real + ratValue z.imaginary * ratValue z.imaginary ≠ 0 := by
  intro h
  have a : ratValue z.real = 0 := by nlinarith [sq_nonneg (ratValue z.imaginary)]
  have b : ratValue z.imaginary = 0 := by nlinarith [sq_nonneg (ratValue z.real)]
  apply nz
  apply Complex.ext <;> simp [denote,a,b]

private theorem real_mk (r : Rational) : Gaussian.impl.real r = ok ⟨r,zeroQ⟩ := by
  simp [Gaussian.impl.real,zero,zeroQ,Rational.from_integer,Integer.ZERO,Integer.ONE,Integer.small]

/-- The real-only fast path and the two-coordinate path implement the same sum. -/
theorem add_spec (x y : Gaussian) {n m : Nat} (hx : Bounded n x) (hy : Bounded m y)
    (run : Exec) (hr : ready (some run)) (cap : workspace (n+m+1)) :
    Gaussian.add x y run ⦃ exactResult (n+m+1) (denote x + denote y) ⦄ := by
  simp only [Gaussian.add,real_test _ hx.2.1,real_test _ hy.2.1,bind_ok,decide_eq_true_eq]
  split
  · rename_i h
    split
    · rename_i k
      apply spec_bind (qPlus hx.1 hy.1 run hr cap)
      rintro _ ⟨r,rfl,hb,e⟩
      simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,real_mk,spec_ok]
      refine ⟨_,rfl,⟨hb,zeroQ_b (by omega)⟩,?_⟩
      apply Complex.ext <;> simp [denote,e,zeroQ_v,h,k]
    · apply spec_bind (qPlus hx.1 hy.1 run hr cap)
      rintro _ ⟨r,rfl,hb,e⟩
      simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      apply spec_bind (qPlus hx.2 hy.2 run hr cap)
      rintro _ ⟨i,rfl,hi,f⟩
      simp only [bind_ok,spec_ok]
      exact ⟨_,rfl,⟨hb,hi⟩,by apply Complex.ext <;> simp [denote,e,f]⟩
  · apply spec_bind (qPlus hx.1 hy.1 run hr cap)
    rintro _ ⟨r,rfl,hb,e⟩
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind (qPlus hx.2 hy.2 run hr cap)
    rintro _ ⟨i,rfl,hi,f⟩
    simp only [bind_ok,spec_ok]
    exact ⟨_,rfl,⟨hb,hi⟩,by apply Complex.ext <;> simp [denote,e,f]⟩

/-- Multiplication uses the signed cross terms, including in the complex case. -/
theorem multiply_spec (x y : Gaussian) {n m : Nat} (hx : Bounded n x) (hy : Bounded m y)
    (run : Exec) (hr : ready (some run)) (cap : workspace (2*(n+m)+1)) :
    Gaussian.multiply x y run ⦃ exactResult (2*(n+m)+1) (denote x * denote y) ⦄ := by
  have small : workspace (n+m) := cap.down (by omega)
  simp only [Gaussian.multiply,real_test _ hx.2.1,real_test _ hy.2.1,bind_ok,decide_eq_true_eq]
  (split <;> try split)
  · rename_i h k
    apply spec_bind (qTimes hx.1 hy.1 run hr small)
    rintro _ ⟨r,rfl,hb,e⟩
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,real_mk,spec_ok]
    refine ⟨_,rfl,⟨Poly.qGrow hb (by omega),zeroQ_b (by omega)⟩,?_⟩
    apply Complex.ext <;> simp [denote,Complex.mul_re,Complex.mul_im,e,zeroQ_v,h,k]
  all_goals
    apply spec_bind (qTimes hx.1 hy.1 run hr small)
    rintro _ ⟨a,rfl,ha,ea⟩
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind (qTimes hx.2 hy.2 run hr small)
    rintro _ ⟨b,rfl,hb,eb⟩
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind (qMinus ha hb run hr (cap.down (by omega)))
    rintro _ ⟨r,rfl,hR,eR⟩
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind (qTimes hx.1 hy.2 run hr small)
    rintro _ ⟨c,rfl,hc,ec⟩
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind (qTimes hx.2 hy.1 run hr small)
    rintro _ ⟨d,rfl,hd,ed⟩
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind (qPlus hc hd run hr (cap.down (by omega)))
    rintro _ ⟨i,rfl,hI,eI⟩
    simp only [bind_ok,spec_ok]
    exact ⟨_,rfl,⟨Poly.qGrow hR (by omega), Poly.qGrow hI (by omega)⟩,by apply Complex.ext <;> simp [denote,Complex.mul_re,Complex.mul_im,eR,eI,ea,eb,ec,ed]⟩

/-- The reciprocal is the conjugate divided by the positive squared norm. -/
theorem reciprocal_spec (x : Gaussian) {n : Nat} (hx : Bounded n x) (nz : denote x ≠ 0)
    (run : Exec) (hr : ready (some run)) (cap : workspace (5*n+1)) :
    Gaussian.reciprocal x run ⦃ exactResult (5*n+1) (denote x)⁻¹ ⦄ := by
  unfold Gaussian.reciprocal
  apply spec_bind (qTimes hx.1 hx.1 run hr (cap.down (by omega)))
  rintro _ ⟨a,rfl,ha,ea⟩
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (qTimes hx.2 hx.2 run hr (cap.down (by omega)))
  rintro _ ⟨b,rfl,hb,eb⟩
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (qPlus ha hb run hr (cap.down (by omega)))
  rintro _ ⟨s,rfl,hs,es⟩
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  have nzs : ratValue s ≠ 0 := by rw [es,ea,eb]; exact norm_ne x nz
  apply spec_bind (qDiv hx.1 hs nzs run hr (cap.down (by omega)))
  rintro _ ⟨r,rfl,hR,eR⟩
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (rational_negate_spec _ hx.2.1)
  rintro t ⟨⟨ht,et⟩,lt⟩
  apply spec_bind (qDiv (show QB n t from ⟨ht, lt.trans hx.2.2⟩) hs nzs run hr (cap.down (by omega)))
  rintro _ ⟨i,rfl,hI,eI⟩
  simp only [bind_ok,spec_ok]
  refine ⟨_,rfl,⟨Poly.qGrow hR (by omega),Poly.qGrow hI (by omega)⟩,?_⟩
  rw [← conjDiv _ nz]
  apply Complex.ext <;> simp [denote,eR,eI,et,es,ea,eb]

/-- Division on nonzero divisors, including the direct rational fast path. -/
theorem divide_spec (x y : Gaussian) {n m : Nat} (hx : Bounded n x) (hy : Bounded m y)
    (nz : denote y ≠ 0) (run : Exec) (hr : ready (some run))
    (cap : workspace (2*(n+(5*m+1))+1)) :
    Gaussian.divide x y run ⦃ exactResult (2*(n+(5*m+1))+1) (denote x / denote y) ⦄ := by
  simp only [Gaussian.divide,real_test _ hx.2.1,real_test _ hy.2.1,bind_ok,decide_eq_true_eq]
  (split <;> try split)
  · rename_i h k
    have nzR : ratValue y.real ≠ 0 := by

      intro e; apply nz; apply Complex.ext <;> simp [denote,e,k]
    apply spec_bind (qDiv hx.1 hy.1 nzR run hr (cap.down (by omega)))
    rintro _ ⟨r,rfl,hb,e⟩
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,real_mk,spec_ok]
    refine ⟨_,rfl,⟨Poly.qGrow hb (by omega),zeroQ_b (by omega)⟩,?_⟩
    have rx : denote x = (ratValue x.real : ℂ) := by apply Complex.ext <;> simp [denote,h]
    have ry : denote y = (ratValue y.real : ℂ) := by apply Complex.ext <;> simp [denote,k]
    rw [rx,ry,← Rat.cast_div]
    apply Complex.ext <;> simp [denote,e,zeroQ_v]
  all_goals
    apply spec_bind (reciprocal_spec y hy nz run hr (cap.down (by omega)))
    rintro _ ⟨v,rfl,hv,ev⟩
    simpa only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,ev,← div_eq_mul_inv] using
      multiply_spec x v hx hv run hr cap

/-- On the negative real axis the principal square root is the positive
imaginary one. This is not a signed real root. -/
theorem negative_branch (s : ℝ) (hs : 0 < s) (p : ℤ) :
    (-(s^2 : ℝ) : ℂ) ^ ((p : ℂ) / 2) = (⟨0,s⟩ : ℂ) ^ p := by
  rw [div_eq_mul_inv,Complex.cpow_int_mul]
  congr 1
  have hc : ‖-((s^2 : ℝ) : ℂ)‖ = s^2 := by simp
  apply Complex.ext
  · rw [Complex.cpow_inv_two_re,hc]
    change √((s^2 + -(s^2)) / 2) = 0
    simp
  · rw [Complex.cpow_inv_two_im_eq_sqrt (show 0 ≤ (-((s^2 : ℝ) : ℂ)).im by rw [Complex.neg_im,Complex.ofReal_im,neg_zero]),hc]
    change √((s^2 - -(s^2)) / 2) = s
    rw [show (s ^ 2 - -(s ^ 2)) / 2 = s^2 by ring, Real.sqrt_sq hs.le]

private def oneQ : Rational := ⟨⟨.Small 1#i64⟩,⟨.Small 1#i64⟩⟩
private def gOne : Gaussian := ⟨oneQ, zeroQ⟩
private def gZero : Gaussian := ⟨zeroQ, zeroQ⟩
private theorem oneQ_v : ratValue oneQ = 1 := by simp [oneQ,ratValue,value]
private theorem oneQ_b : QB 1 oneQ :=
  ⟨(from_integer_normal ⟨.Small 1#i64⟩ trivial).1, by simp [oneQ,width,limbs]⟩
private theorem one_mk : Gaussian.ONE = ok gOne := by
  simp [Gaussian.ONE,gOne,oneQ,zeroQ,Rational.ONE,rat_zero,Integer.ONE,Integer.small]
private theorem zero_mk : Gaussian.ZERO = ok gZero := by simp [Gaussian.ZERO,gZero,zeroQ,rat_zero]
private theorem gOne_v : denote gOne = 1 := by apply Complex.ext <;> simp [denote,gOne,zeroQ_v,oneQ_v]
private theorem gZero_v : denote gZero = 0 := by apply Complex.ext <;> simp [denote,gZero,zeroQ_v]
private theorem gOne_b : Bounded 1 gOne := ⟨oneQ_b,zeroQ_b (by decide)⟩
private theorem gZero_b : Bounded 1 gZero := ⟨zeroQ_b (by decide),zeroQ_b (by decide)⟩

private theorem zero_test (x : Gaussian) (hx : Bounded m x) :
    Gaussian.is_zero x = ok (decide (denote x = 0)) := by
  have eq : denote x = 0 ↔ ratValue x.real = 0 ∧ ratValue x.imaginary = 0 := by
    constructor
    · intro h
      constructor
      · exact_mod_cast (show (ratValue x.real : ℝ) = 0 from congrArg Complex.re h)
      · exact_mod_cast (show (ratValue x.imaginary : ℝ) = 0 from congrArg Complex.im h)
    · rintro ⟨a,b⟩; apply Complex.ext <;> simp [denote,a,b]
  by_cases h : ratValue x.real = 0 <;> simp [Gaussian.is_zero,isZero _ hx.1.1,isZero _ hx.2.1,eq,h]

def powerWidth (m k : Nat) := (2*m+2)*2^k - (2*m+1)

private theorem powerWidth_step (m k : Nat) : powerWidth m (k+1) = 2*(powerWidth m k + m)+1 := by
  have h : 1 ≤ (2:Nat)^k := Nat.one_le_pow _ _ (by decide)
  have le : 2*m+2 ≤ (2*m+2)*2^k := Nat.le_mul_of_pos_right _ (by omega)
  unfold powerWidth
  rw [pow_succ,←mul_assoc,mul_comm _ 2]
  omega

private theorem powerWidth_mono (m : Nat) : Monotone (powerWidth m) := by
  apply monotone_nat_of_le_succ
  intro k; rw [powerWidth_step]; omega

private theorem nat_power (x : Gaussian) {m : Nat} (hx : Bounded m x) (k : U64)
    (run : Exec) (hr : ready (some run)) (cap : workspace (powerWidth m k.val)) :
    Gaussian.natural_power x k run ⦃ exactResult (powerWidth m k.val) (denote x ^ k.val) ⦄ := by
  simp only [Gaussian.natural_power,one_mk,bind_ok,Gaussian.natural_power_loop]
  apply loop.spec_decr_nat (fun (j,_) => j.val) (fun (j,z) =>
    j.val ≤ k.val ∧ Bounded (powerWidth m (k.val-j.val)) z ∧ denote z = denote x ^ (k.val-j.val))
  · rintro ⟨j,z⟩ ⟨le,hz,ez⟩
    simp only [Gaussian.natural_power_loop.body]
    split
    · have jp : 0 < j.val := by scalar_tac
      have room : workspace (2*(powerWidth m (k.val-j.val)+m)+1) := by
        rw [← powerWidth_step]; exact cap.down (powerWidth_mono _ (by omega))
      apply spec_bind (multiply_spec z x hz hx run hr room)
      rintro _ ⟨w,rfl,hw,ew⟩
      simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨j',hj'⟩
      have eq : k.val-j'.val = k.val-j.val+1 := by omega
      refine ⟨by omega,by rwa [eq,powerWidth_step],by rw [ew,ez,eq,pow_succ],by omega⟩
    · have jz : j.val = 0 := by scalar_tac
      simp only [spec_ok]
      exact ⟨z,rfl,by simpa [jz] using hz,by simpa [jz] using ez⟩
  · simp [powerWidth,gOne_b,gOne_v]

/-- Values must equal the principal complex power and must belong to its
Cedar domain. An undefined result asserts the complement of that domain;
a decline asserts neither a value nor a domain fact. -/
def powerResult (x a : ℂ) (out : core.result.Result PowerResult error.ArithmeticError) : Prop :=
  match out with
  | .Ok (.Value z) => Normal z.real ∧ Normal z.imaginary ∧ Cedar.Rules.PowerDefined x a ∧ denote z = x ^ a
  | .Ok .Undefined => ¬ Cedar.Rules.PowerDefined x a
  | .Ok .NotExact => True
  | .Err _ => False

private theorem one_power (x : ℂ) : powerResult x 0 (.Ok (.Value gOne)) := by
  exact ⟨gOne_b.1.1,gOne_b.2.1,Or.inr (Or.inl rfl),by simp [gOne_v,Complex.cpow_zero]⟩

private theorem zero_power (a : ℂ) (ha : 0 < a.re) : powerResult 0 a (.Ok (.Value gZero)) :=
  ⟨gZero_b.1.1,gZero_b.2.1,Or.inr (Or.inr ha),gZero_v.trans (Cedar.Rules.baseZero a ha).symm⟩

def powerSize (m : Nat) (p : I64) :=
  powerWidth (5*m+1) p.val.natAbs

private theorem powerWidth_le {m n : Nat} (h : m ≤ n) (k : Nat) : powerWidth m k ≤ powerWidth n k := by
  induction k with
  | zero => simp [powerWidth]
  | succ k ih => rw [powerWidth_step,powerWidth_step]; omega

/-- Signed powers use the reciprocal only for a nonzero base. -/
theorem integer_power_spec (x : Gaussian) {m : Nat} (hx : Bounded m x) (p : I64)
    (run : Exec) (hr : ready (some run)) (cap : workspace (powerSize m p)) :
    Gaussian.integer_power x p run ⦃ powerResult (denote x) (p.val : ℂ) ⦄ := by
  have pzero : p = 0#i64 ↔ p.val = 0 := by scalar_tac
  have re : (p.val : ℂ).re = (p.val : ℝ) := Complex.intCast_re _
  simp only [Gaussian.integer_power,pzero,zero_test x hx,bind_ok,decide_eq_true_eq]
  split
  · rename_i e
    simpa [one_mk,e] using one_power (denote x)
  rename_i pne
  split
  · rename_i zx
    rw [zx]
    split
    · rename_i hp
      simp only [zero_mk,bind_ok,spec_ok]
      apply zero_power
      rw [re]; exact_mod_cast (show 0 < p.val by scalar_tac)
    · rename_i hp
      simp only [spec_ok,powerResult,Cedar.Rules.PowerDefined,ne_eq,not_true_eq_false,false_or]
      rw [re]
      exact not_or.mpr ⟨by exact_mod_cast pne,by exact_mod_cast (show ¬ 0 < p.val by scalar_tac)⟩
  rename_i xnz
  simp only [LARGEST_EXPONENT]
  have negLim : (-. (64#i64)) ⦃ t => t = (-64)#i64 ⦄ := by
    step as ⟨t,ht⟩
    apply IScalar.eq_of_val_eq
    scalar_tac
  apply spec_bind negLim
  rintro _ rfl
  split
  · simp [powerResult]
  rename_i low
  split
  · simp [powerResult]
  split
  · rename_i hp
    have pneg : p.val < 0 := by scalar_tac
    have pn : 0 < p.val.natAbs := by omega
    have room : workspace (5*m+1) := cap.down (by
      unfold powerSize
      calc
        5*m+1 ≤ powerWidth (5*m+1) 1 := by rw [powerWidth_step]; simp [powerWidth]; omega
        _ ≤ _ := powerWidth_mono _ pn)
    apply spec_bind (reciprocal_spec x hx xnz run hr room)
    rintro _ ⟨r,rfl,br,er⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    step as ⟨q,hq⟩
    apply spec_bind (IScalar.hcast_inBounds_spec .U64 q (by scalar_tac))
    intro j hj
    have je : j.val = p.val.natAbs := by omega
    apply spec_bind (nat_power r br j run hr (by simpa [powerSize,je] using cap))
    rintro _ ⟨v,rfl,hv,ev⟩
    simp only [bind_ok,spec_ok,powerResult]
    refine ⟨hv.1.1,hv.2.1,Or.inl xnz,?_⟩
    rw [ev,er,inv_pow,Complex.cpow_intCast,show p.val = -(j.val : ℤ) by omega,zpow_neg,zpow_natCast]
  · rename_i hp
    apply spec_bind (IScalar.hcast_inBounds_spec .U64 p (by scalar_tac))
    intro j hj
    have je : j.val = p.val.natAbs := by
      have : 0 ≤ p.val := by scalar_tac
      omega
    have room : workspace (powerWidth m j.val) := by
      rw [je]; exact cap.down (powerWidth_le (by omega) _)
    apply spec_bind (nat_power x hx j run hr room)
    rintro _ ⟨v,rfl,hv,ev⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,spec_ok,powerResult]
    refine ⟨hv.1.1,hv.2.1,Or.inl xnz,?_⟩
    rw [ev,Complex.cpow_intCast,show p.val = (j.val : ℤ) by omega,zpow_natCast]

private theorem ratAbs (x : Rational) (hx : Normal x) :
    Rational.abs x ⦃ r => represents |ratValue x| r ⦄ := by
  have hsign : value x.numerator < 0 ↔ ratValue x < 0 := by
    rw [ratValue,div_lt_iff₀ (show (0:ℚ) < value x.denominator by exact_mod_cast hx.pos),zero_mul]
    exact_mod_cast (Iff.rfl : value x.numerator < 0 ↔ value x.numerator < 0)
  simp only [Rational.abs,Integer.abs,negative_eq _ hx.num,bind_ok,decide_eq_true_eq,hsign]
  split
  · rename_i h
    apply spec_mono (rational_negate_spec x hx)
    intro r ⟨hr,_⟩
    simpa [abs_of_neg h] using hr
  · rename_i h
    cases x
    simp [integer_clone,abs_of_nonneg (le_of_not_gt h),represents,hx]

private theorem ratClone (x : Rational) : Rational.Insts.CoreCloneClone.clone x = ok x := by
  cases x; simp [Rational.Insts.CoreCloneClone.clone,integer_clone]

private theorem ratNeg (x : Rational) (hx : Normal x) :
    Integer.is_negative x.numerator = ok (decide (ratValue x < 0)) := by
  have h : ratValue x < 0 ↔ value x.numerator < 0 := by
    rw [ratValue,div_lt_iff₀ (show (0:ℚ) < value x.denominator by exact_mod_cast hx.pos),zero_mul]
    exact_mod_cast (Iff.rfl : value x.numerator < 0 ↔ value x.numerator < 0)
  simp only [negative_eq _ hx.num,h]

private theorem real_cast (x : Gaussian) (h : ratValue x.imaginary = 0) :
    denote x = (ratValue x.real : ℂ) := by apply Complex.ext <;> simp [denote,h]

private theorem ratio_ne (p q : I64) (hp : p.val ≠ 0) (hq : 0 < q.val) :
    (p.val : ℂ) / (q.val : ℂ) ≠ 0 :=
  div_ne_zero (by exact_mod_cast hp) (by exact_mod_cast hq.ne')

private theorem ratio_re (p q : I64) : ((p.val : ℂ) / (q.val : ℂ)).re = (p.val : ℝ) / (q.val : ℝ) := by
  rw [← Complex.ofReal_intCast,← Complex.ofReal_intCast,← Complex.ofReal_div,Complex.ofReal_re]

private theorem checkedBranch (x : Gaussian) (r : Rational) (q : I64) (p : I64)
    (hx : ratValue x.imaginary = 0) (hr : 0 < ratValue r)
    (qgt : 1 < q.val) (neg : Bool) (hn : neg = true ↔ ratValue x.real < 0)
    (cut : neg = true → q.val = 2) (root : ratValue r ^ q.val.toNat = |ratValue x.real|) :
    (if neg then denote ⟨zeroQ,r⟩ else denote ⟨r,zeroQ⟩) ^ (p.val : ℂ) =
      denote x ^ ((p.val : ℂ) / (q.val : ℂ)) := by
  rw [real_cast x hx]
  cases neg
  · have pos : 0 ≤ ratValue x.real := le_of_not_gt (by simpa using hn.symm)
    rw [abs_of_nonneg pos] at root
    have e := Cedar.Rules.rationalRoot (ratValue x.real) (ratValue r) p.val q.val.toNat (by omega) hr root
    rw [Rat.cast_zpow] at e
    have qeq : (q.val.toNat : ℂ) = (q.val : ℂ) := by exact_mod_cast (show (q.val.toNat : ℤ) = q.val by omega)
    simpa [qeq,real_cast (⟨r,zeroQ⟩ : Gaussian) zeroQ_v,Complex.cpow_intCast] using e.symm
  · have qeq := cut rfl
    have hneg := hn.mp rfl
    rw [qeq,abs_of_neg hneg] at root
    norm_num at root
    have eR : (ratValue x.real : ℝ) = -(ratValue r : ℝ)^2 := by exact_mod_cast (eq_neg_of_add_eq_zero_left (by linarith : ratValue x.real + ratValue r ^ 2 = 0))
    have den : denote (⟨zeroQ,r⟩ : Gaussian) = ⟨0,(ratValue r : ℝ)⟩ := by apply Complex.ext <;> simp [denote,zeroQ_v]
    rw [qeq,← Complex.ofReal_ratCast,eR]
    simpa [den,Complex.cpow_intCast] using (negative_branch (ratValue r) (by exact_mod_cast hr) p.val).symm

private theorem valid_root_spec (x : Gaussian) (hx : Normal x.real) (q : I64)
    (qp : 0 ≤ q.val) (r : Rational) {s : Nat} (br : QB s r) (run : Exec)
    (hr : ready (some run)) (cap : workspace (powerWidth (max s 1) q.val.toNat)) :
    Gaussian.valid_root x q r run ⦃ out => ∃ b, out = .Ok b ∧
      (b = true ↔ 0 < ratValue r ∧ ratValue r ^ q.val.toNat = |ratValue x.real|) ⦄ := by
  simp only [Gaussian.valid_root,isZero _ br.1,Rational.impl.numerator,ratNeg _ br.1,
    bind_ok,decide_eq_true_eq]
  split
  · rename_i e
    simp only [spec_ok]
    exact ⟨false,rfl,by simp [e]⟩
  rename_i rnz
  split
  · rename_i rn
    simp only [spec_ok]
    exact ⟨false,rfl,by simp [_root_.not_lt.mpr rn.le]⟩
  rename_i rnonneg
  have rpos : 0 < ratValue r := _root_.lt_of_le_of_ne (le_of_not_gt rnonneg) (Ne.symm rnz)
  simp only [ratClone,real_mk,bind_ok]
  apply spec_bind (IScalar.hcast_inBounds_spec .U64 q (by scalar_tac))
  intro k hk
  have ke : k.val = q.val.toNat := by omega
  have rB : Bounded (max s 1) ⟨r,zeroQ⟩ :=
    ⟨Poly.qGrow br (Nat.le_max_left _ _),zeroQ_b (Nat.le_max_right _ _)⟩
  apply spec_bind (nat_power _ rB k run hr (by simpa [ke] using cap))
  rintro _ ⟨w,rfl,hw,ew⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  apply spec_bind (ratAbs x.real hx)
  rintro a ⟨ha,ea⟩
  apply spec_bind (rational_eq_spec w.real a hw.1.1 ha)
  intro b hb
  have e : (ratValue w.real : ℝ) = (denote (⟨r,zeroQ⟩ : Gaussian) ^ k.val).re := congrArg Complex.re ew
  rw [real_cast (⟨r,zeroQ⟩ : Gaussian) zeroQ_v,← Rat.cast_pow,Complex.ratCast_re,ke] at e
  have v : ratValue w.real = ratValue r ^ q.val.toNat := by
    exact_mod_cast (show (ratValue w.real : ℝ) = (ratValue r ^ q.val.toNat : ℚ) from e)
  simp only [spec_ok]
  exact ⟨b,rfl,by simp [hb,v,ea,rpos]⟩

private theorem use_branch (base x : Gaussian) (a : ℂ) (p : I64) {n : Nat}
    (hb : Bounded n base) (bnz : denote base ≠ 0) (xnz : denote x ≠ 0)
    (branch : denote base ^ (p.val : ℂ) = denote x ^ a) (run : Exec)
    (hr : ready (some run)) (room : workspace (powerSize n p)) :
    Gaussian.integer_power base p run ⦃ powerResult (denote x) a ⦄ := by
  apply spec_mono (integer_power_spec base hb p run hr room)
  intro out h
  cases out with
  | Err => exact h
  | Ok v =>
    cases v with
    | Undefined => exact False.elim (h (Or.inl bnz))
    | NotExact => trivial
    | Value v => exact ⟨h.1,h.2.1,Or.inl xnz,h.2.2.2.trans branch⟩

private theorem real_power_spec (x : Gaussian) {m s : Nat} (hx : Bounded m x) (p q : I64)
    (candidate : Option Rational) (hc : ∀ r ∈ candidate, QB s r) (run : Exec)
    (hr : ready (some run)) (room : workspace (powerSize (max m (max s 1)) p))
    (rootRoom : 1 < q.val → workspace (powerWidth (max s 1) q.val.toNat))
    (xreal : ratValue x.imaginary = 0) (xnz : denote x ≠ 0) (qgt : 1 < q.val) :
    Gaussian.real_power x p q candidate run ⦃ powerResult (denote x) ((p.val : ℂ) / (q.val : ℂ)) ⦄ := by
  have branchRoom : workspace (powerSize (max s 1) p) :=
    room.down (powerWidth_le (by have := Nat.le_max_right m (max s 1); omega) _)
  have qtwo : (q != 2#i64) = true ↔ q.val ≠ 2 := by scalar_tac
  simp only [Gaussian.real_power,Rational.impl.numerator,ratNeg _ hx.1.1,bind_ok,decide_eq_true_eq,qtwo]
  by_cases hneg : ratValue x.real < 0 <;> simp only [hneg,ite_true,ite_false]
  all_goals
    try (have hap : ratValue x.real < 0 := hneg;
         by_cases hq : q.val = 2 <;> simp only [Ne,hq,not_true_eq_false,not_false_eq_true,ite_false,ite_true,spec_ok,powerResult])
  all_goals
    cases candidate with
    | none => simp [powerResult]
    | some r =>
      have rb : QB s r := hc r (by simp)
      apply spec_bind (valid_root_spec x hx.1.1 q (by omega) r rb run hr (rootRoom qgt))
      rintro _ ⟨b,rfl,hb⟩
      cases b
      · simp [powerResult,core.result.Result.Insts.CoreOpsTry.branch]
      · have ⟨rp,root⟩ := hb.mp rfl
        have rB : Bounded (max s 1) ⟨r,zeroQ⟩ := ⟨Poly.qGrow rb (Nat.le_max_left _ _),zeroQ_b (Nat.le_max_right _ _)⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,ite_true]
        first
        | have negative : ratValue x.real < 0 := hneg
          have qt : q.val = 2 := hq
          simp only [rat_zero,bind_ok]
          have branch := checkedBranch x r q p xreal rp qgt true (by simp [negative]) (fun _ => qt) root
          have rnz : denote (⟨zeroQ,r⟩ : Gaussian) ≠ 0 := by
            intro h
            have e : (ratValue r : ℝ) = 0 := congrArg Complex.im h
            exact rp.ne' (by exact_mod_cast e)
          simpa only [qt,zeroQ] using use_branch _ x _ p ⟨rB.2,rB.1⟩ rnz xnz branch run hr branchRoom
        | have negative : ¬ratValue x.real < 0 := hneg
          simp only [real_mk,bind_ok]
          have branch := checkedBranch x r q p xreal rp qgt false (by simp [negative]) (by simp) root
          have rnz : denote (⟨r,zeroQ⟩ : Gaussian) ≠ 0 := by
            intro h
            have e : (ratValue r : ℝ) = 0 := congrArg Complex.re h
            exact rp.ne' (by exact_mod_cast e)
          exact use_branch _ x _ p rB rnz xnz branch run hr branchRoom

set_option maxHeartbeats 3000000 in
/-- The native search is an untrusted proposal. Every accepted proposal must
pass the magnitude check and produce the principal branch. -/
theorem power_spec (x : Gaussian) {m s : Nat} (hx : Bounded m x) (p q : I64)
    (candidate : Option Rational) (hc : ∀ r ∈ candidate, QB s r) (run : Exec)
    (hr : ready (some run)) (room : workspace (powerSize (max m (max s 1)) p))
    (rootRoom : 1 < q.val → workspace (powerWidth (max s 1) q.val.toNat)) :
    Gaussian.power_with_root x p q candidate run ⦃ powerResult (denote x) ((p.val : ℂ) / (q.val : ℂ)) ⦄ := by
  have pzero : p = 0#i64 ↔ p.val = 0 := by scalar_tac
  have qone : q = 1#i64 ↔ q.val = 1 := by scalar_tac
  have room_mono (n : Nat) (le : n ≤ max m (max s 1)) : workspace (powerSize n p) :=
    room.down (powerWidth_le (by omega) _)
  have go : Gaussian.integer_power x p run ⦃ powerResult (denote x) (p.val : ℂ) ⦄ :=
    integer_power_spec x hx p run hr (room_mono m (Nat.le_max_left _ _))
  simp (config := {maxSteps := 50000}) only [Gaussian.power_with_root,pzero,qone,zero_test x hx,real_test x hx.2.1,
    bind_ok,decide_eq_true_eq]
  split
  · simp [powerResult]
  rename_i qpos
  have qp : 0 < q.val := by scalar_tac
  split
  · rename_i q1
    simpa [q1] using go
  rename_i qne
  have qgt : 1 < q.val := by omega
  split
  · rename_i p0
    simpa [p0] using go
  rename_i pne
  split
  · rename_i xzero
    rw [xzero]
    split
    · rename_i ppos
      simp only [zero_mk,bind_ok,spec_ok]
      exact zero_power _ (by rw [ratio_re]; exact div_pos (by exact_mod_cast (show 0 < p.val by scalar_tac)) (by exact_mod_cast qp))
    · rename_i pnonpos
      simp only [spec_ok,powerResult,Cedar.Rules.PowerDefined,ne_eq,not_true_eq_false,false_or]
      exact not_or.mpr ⟨ratio_ne p q pne qp,by
        rw [ratio_re,div_pos_iff_of_pos_right (by exact_mod_cast qp)]
        exact_mod_cast (show ¬ 0 < p.val by scalar_tac)⟩
  rename_i xnz
  split
  · rename_i xreal
    split
    · simp [powerResult]
    · exact real_power_spec x hx p q candidate hc run hr room rootRoom xreal xnz qgt
  · simp [powerResult]
