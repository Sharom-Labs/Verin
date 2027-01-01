module
public import Verin.Rules.SeriesBranches
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Ordinary analytic jets. `n` is the first omitted power. The estimates
hold along any approach to the centre, including the punctured disk and
both real half-lines. All recurrences below are identities of normalized
coefficients; in particular the weighted convolutions only use a finite
prefix, not the tail of a formal infinite product. -/
public section
namespace Verin.Rules
open Filter Topology Asymptotics Complex

noncomputable def seriesCoeff (f : ℂ → ℂ) (a : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f a / n.factorial

noncomputable def cauchy (u v : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n+1), u i * v (n-i)

noncomputable def weighted (u : ℕ → ℂ) (n : ℕ) : ℂ := (n+1:ℂ) * u (n+1)

/-- The offset may itself be a local parameter on a one-sided path. -/
def SeriesBound (f : ℂ → ℂ) (a : ℂ) (u : ℕ → ℂ) (n : ℕ) : Prop :=
  (fun t => f (a+t) - ∑ k ∈ Finset.range n, t^k * u k) =O[𝓝 (0:ℂ)] fun t => ‖t‖^n

variable {f g : ℂ → ℂ} {a : ℂ}

theorem seriesRemainder (h : AnalyticAt ℂ f a) (n : ℕ) :
    SeriesBound f a (seriesCoeff f a) n := by
  simpa only [SeriesBound,seriesCoeff,FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff,FormalMultilinearSeries.coeff_ofScalars,
    smul_eq_mul] using h.hasFPowerSeriesAt.isBigO_sub_partialSum_pow n

theorem seriesAlong {u : ℕ → ℂ} {n : ℕ} (h : SeriesBound f a u n)
    {ι : Type*} {l : Filter ι} {t : ι → ℂ} (ht : Tendsto t l (𝓝 0)) :
    (fun x => f (a+t x) - ∑ k ∈ Finset.range n, (t x)^k * u k) =O[l] fun x => ‖t x‖^n :=
  IsBigO.comp_tendsto h ht

lemma seriesCoeffProduct (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    seriesCoeff (f*g) a = cauchy (seriesCoeff f a) (seriesCoeff g a) := by
  funext n
  unfold seriesCoeff cauchy
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have eq : (n.choose i:ℂ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have nz (k : ℕ) : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [nz n, nz i, nz (n-i)]
  linear_combination (iteratedDeriv i f a * iteratedDeriv (n-i) g a) * eq

theorem seriesCauchyProduct (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) (n : ℕ) :
    SeriesBound (f*g) a (cauchy (seriesCoeff f a) (seriesCoeff g a)) n := by
  rw [← seriesCoeffProduct hf hg]; exact seriesRemainder (hf.mul hg) n

lemma seriesCoeffDerivative (f : ℂ → ℂ) (a : ℂ) : seriesCoeff (deriv f) a = weighted (seriesCoeff f a) := by
  funext n
  simp only [seriesCoeff,weighted,iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  have h : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

lemma seriesCoeffCongr (h : f =ᶠ[𝓝 a] g) : seriesCoeff f a = seriesCoeff g a := by
  funext n; simp only [seriesCoeff,h.iteratedDeriv_eq n]

private lemma scaled (p : ℂ) (f : ℂ → ℂ) (a : ℂ) :
    seriesCoeff (fun z => p * f z) a = fun n => p * seriesCoeff f a n := by
  funext n; simp only [seriesCoeff,iteratedDeriv_const_mul_field,mul_div_assoc]

theorem seriesExp (h : AnalyticAt ℂ f a) (n : ℕ) :
    SeriesBound (exp ∘ f) a (seriesCoeff (exp ∘ f) a) n ∧
    weighted (seriesCoeff (exp ∘ f) a) = cauchy (seriesCoeff (exp ∘ f) a) (weighted (seriesCoeff f a)) := by
  refine ⟨seriesRemainder h.cexp n,?_⟩
  rw [← seriesCoeffDerivative,← seriesCoeffDerivative,← seriesCoeffProduct h.cexp h.deriv]
  apply seriesCoeffCongr
  filter_upwards [h.eventually_analyticAt] with z hz using hz.differentiableAt.hasDerivAt.cexp.deriv

theorem seriesLogOnePlus {r : ℂ → ℂ} (h : AnalyticAt ℂ r a) (zero : r a = 0) (n : ℕ) :
    let w := fun z => 1 + r z
    SeriesBound (log ∘ w) a (seriesCoeff (log ∘ w) a) n ∧
    cauchy (seriesCoeff w a) (weighted (seriesCoeff (log ∘ w) a)) = weighted (seriesCoeff r a) := by
  intro w
  have hw : AnalyticAt ℂ w a := analyticAt_const.add h
  have cut : w a ∈ slitPlane := by simp [w,zero]
  have hl : AnalyticAt ℂ (log ∘ w) a := hw.clog cut
  refine ⟨seriesRemainder hl n,?_⟩
  rw [← seriesCoeffDerivative,← seriesCoeffDerivative,← seriesCoeffProduct hw hl.deriv]
  apply seriesCoeffCongr
  filter_upwards [h.eventually_analyticAt,hw.continuousAt.eventually (isOpen_slitPlane.mem_nhds cut)] with z hz cz
  have d : HasDerivAt w (deriv r z) z := hz.differentiableAt.hasDerivAt.const_add 1
  change w z * deriv (fun t => log (w t)) z = deriv r z
  have e : deriv (fun t => log (w t)) z = deriv r z / w z := (d.clog cz).deriv
  rw [e]; field_simp [slitPlane_ne_zero cz]

theorem seriesSinCos (h : AnalyticAt ℂ f a) (n : ℕ) :
    let s := seriesCoeff (sin ∘ f) a
    let c := seriesCoeff (cos ∘ f) a
    let d := weighted (seriesCoeff f a)
    SeriesBound (sin ∘ f) a s n ∧ SeriesBound (cos ∘ f) a c n ∧
    weighted s = cauchy c d ∧ weighted c = fun k => -cauchy s d k := by
  have hs := Complex.analyticAt_sin.comp h
  have hc := Complex.analyticAt_cos.comp h
  refine ⟨seriesRemainder hs n,seriesRemainder hc n,?_,?_⟩
  · rw [← seriesCoeffDerivative,← seriesCoeffDerivative,← seriesCoeffProduct hc h.deriv]
    apply seriesCoeffCongr
    filter_upwards [h.eventually_analyticAt] with z hz using hz.differentiableAt.hasDerivAt.csin.deriv
  · rw [← seriesCoeffDerivative,← seriesCoeffDerivative,← seriesCoeffProduct hs h.deriv]
    have e : deriv (cos ∘ f) =ᶠ[𝓝 a] -((sin ∘ f)*deriv f) := by
      filter_upwards [h.eventually_analyticAt] with z hz
      simpa only [neg_mul,Pi.neg_apply,Pi.mul_apply,Function.comp_def] using hz.differentiableAt.hasDerivAt.ccos.deriv
    rw [seriesCoeffCongr e]; funext k; simp [seriesCoeff,iteratedDeriv_neg,neg_div]

/-- Miller's triangular recurrence in convolution form: f y' = p y f'.
The multiplier of y[k+1] is (k+1) f(a), nonzero by the slit hypothesis. -/
theorem seriesPowerRecurrence (h : AnalyticAt ℂ f a) (cut : f a ∈ slitPlane) (p : ℂ) (n : ℕ) :
    let y := fun z => f z ^ p
    SeriesBound y a (seriesCoeff y a) n ∧
    cauchy (seriesCoeff f a) (weighted (seriesCoeff y a)) =
      fun k => p * cauchy (seriesCoeff y a) (weighted (seriesCoeff f a)) k := by
  intro y
  have hy : AnalyticAt ℂ y a := h.cpow analyticAt_const cut
  refine ⟨seriesRemainder hy n,?_⟩
  rw [← seriesCoeffDerivative,← seriesCoeffDerivative,← seriesCoeffProduct h hy.deriv,← seriesCoeffProduct hy h.deriv,← scaled]
  apply seriesCoeffCongr
  filter_upwards [h.eventually_analyticAt,h.continuousAt.eventually (isOpen_slitPlane.mem_nhds cut)] with z hz cz
  have d : HasDerivAt y (p * f z^(p-1) * deriv f z) z := hz.differentiableAt.hasDerivAt.cpow_const cz
  have e := cpow_add (p-1) 1 (slitPlane_ne_zero cz)
  rw [sub_add_cancel,cpow_one] at e
  simp only [Pi.mul_apply,d.deriv]
  change _ = p * (f z ^ p * deriv f z)
  rw [e]; ring

/-- Any power on a fixed branch `L·(f/f(a))^p`, with `L` the value at the
centre. `f a` need not be off the cut: that only matters for which branch is
the principal one. -/
theorem seriesBranchPowerRecurrence (h : AnalyticAt ℂ f a) (nonzero : f a ≠ 0) (p L : ℂ) (n : ℕ) :
    let y := fun z => L * (f z / f a) ^ p
    y a = L ∧ SeriesBound y a (seriesCoeff y a) n ∧
    cauchy (seriesCoeff f a) (weighted (seriesCoeff y a)) =
      fun k => p * cauchy (seriesCoeff y a) (weighted (seriesCoeff f a)) k := by
  intro y
  have unit : f a / f a ∈ slitPlane := by rw [div_self nonzero]; exact one_mem_slitPlane
  have hg : AnalyticAt ℂ (fun z => f z / f a) a := h.fun_div analyticAt_const nonzero
  have hy : AnalyticAt ℂ y a := analyticAt_const.fun_mul (hg.cpow analyticAt_const unit)
  refine ⟨?_,seriesRemainder hy n,?_⟩
  · change L * (f a / f a) ^ p = L
    rw [div_self nonzero,one_cpow,mul_one]
  rw [← seriesCoeffDerivative,← seriesCoeffDerivative,← seriesCoeffProduct h hy.deriv,← seriesCoeffProduct hy h.deriv,← scaled]
  apply seriesCoeffCongr
  filter_upwards [h.eventually_analyticAt,hg.continuousAt.eventually (isOpen_slitPlane.mem_nhds unit)] with z hz cz
  have d : HasDerivAt y (L * (p * (f z / f a)^(p-1) * (deriv f z / f a))) z :=
    ((hz.differentiableAt.hasDerivAt.div_const (f a)).cpow_const cz).const_mul L
  have e := cpow_add (p-1) 1 (slitPlane_ne_zero cz)
  rw [sub_add_cancel,cpow_one] at e
  simp only [Pi.mul_apply,d.deriv]
  change _ = p * (L * (f z / f a) ^ p * deriv f z)
  rw [e]; ring

/-- The same for an integer power, where the leading coefficient may be any
nonzero number, also a negative one. -/
theorem seriesIntegerPowerRecurrence (h : AnalyticAt ℂ f a) (nonzero : f a ≠ 0) (m : ℤ) (n : ℕ) :
    let y := fun z => f z ^ m
    SeriesBound y a (seriesCoeff y a) n ∧
    cauchy (seriesCoeff f a) (weighted (seriesCoeff y a)) =
      fun k => (m : ℂ) * cauchy (seriesCoeff y a) (weighted (seriesCoeff f a)) k := by
  intro y
  have hy : AnalyticAt ℂ y a := h.fun_zpow nonzero
  refine ⟨seriesRemainder hy n,?_⟩
  rw [← seriesCoeffDerivative,← seriesCoeffDerivative,← seriesCoeffProduct h hy.deriv,← seriesCoeffProduct hy h.deriv,← scaled]
  apply seriesCoeffCongr
  filter_upwards [h.eventually_analyticAt,h.continuousAt.eventually_ne nonzero] with z hz cz
  have d : HasDerivAt y ((m : ℂ) * f z^(m-1) * deriv f z) z :=
    (hasDerivAt_zpow m (f z) (Or.inl cz)).comp z hz.differentiableAt.hasDerivAt
  have e := zpow_add_one₀ cz (m-1)
  rw [sub_add_cancel] at e
  simp only [Pi.mul_apply,d.deriv]
  change _ = (m : ℂ) * (f z ^ m * deriv f z)
  rw [e]; ring
