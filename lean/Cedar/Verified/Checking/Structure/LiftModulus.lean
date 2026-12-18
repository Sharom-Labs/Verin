module
public import Cedar.Verified.Checking.Structure.Mignotte
public import Cedar.Verified.Poly.Dense
public import Cedar.Verified.Signed
public import Cedar.Verified.Checking.Arithmetic
public import Cedar.Verified.Poly.PowerIndex
import all Cedar.Extracted.Checking.Gaussian

@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Aeneas Std Result WP Polynomial Cedar.Verified.Poly cedar_arithmetic integer
open Cedar.Verified.Returned cedar_checking.core.irreducible.bound

private theorem passedFlow {A B E : Type} {x : Result (core.result.Result A E)}
    {k : core.result.Result A E → Result B} {b : B} (h : Std.bind x k = ok b)
    (bad : ∀ e, k (.Err e) ≠ ok b) : ∃ a, x = ok (.Ok a) ∧ k (.Ok a) = ok b := by
  obtain ⟨r,hr,checked⟩ := splitBind h
  cases r with
  | Err e => exact (bad e checked).elim
  | Ok a => exact ⟨a,hr,checked⟩

private theorem integer_abs (x : Integer) (hx : valid x) :
    Integer.abs x ⦃ y => valid y ∧ value y = ((value x).natAbs : ℤ) ⦄ := by
  unfold Integer.abs
  apply spec_bind (Cedar.Verified.negative x hx)
  intro neg truth
  cases neg
  · simp only [Bool.false_eq_true, ite_false, integer_clone, spec_ok]
    exact ⟨hx, by simpa [signed] using truth.symm⟩
  · simp only [ite_true]
    apply spec_mono (negate_spec x hx)
    intro out result
    refine ⟨result.1,?_⟩
    have eq : -((value x).natAbs : ℤ) = value x := by simpa [signed] using truth
    omega

private theorem sum_dense_range (xs : List Integer) :
    (∑ i ∈ Finset.range xs.length, ((dense value xs).coeff i).natAbs) =
      (xs.map fun x => (value x).natAbs).sum := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    simp only [List.length_append,List.length_singleton, List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,add_zero,Finset.sum_range_succ]
    rw [inside _ _ _ (by simp)]
    simp only [List.getElem_append_right (i := xs.length) le_rfl,Nat.sub_self,List.getElem_cons_zero]
    rw [← ih]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have lt := Finset.mem_range.mp hi
    rw [inside _ _ _ lt,inside _ _ _ (by simp; omega),List.getElem_append_left lt]

/-- The dense coefficient loop sums exactly the ℓ¹ norm, regardless of
whether the supplied coefficient vector stores trailing zeros. -/
theorem dense_coefficient_norm (xs : List Integer) :
    coefficientL1 (dense value xs) = (xs.map fun x => (value x).natAbs).sum := by
  rw [← sum_dense_range]
  unfold coefficientL1 Polynomial.sum
  apply Finset.sum_subset
  · intro i mem
    have nz := mem_support_iff.mp mem
    exact Finset.mem_range.mpr (by by_contra! ge; exact nz (outside _ _ _ ge))
  · intro i _ outside
    simp [notMem_support_iff.mp outside]

def prefixNorm (xs : List Integer) (i : ℕ) : ℤ :=
  ((xs.take i).map fun x => ((value x).natAbs : ℤ)).sum

private theorem prefixNorm_succ (xs : List Integer) (i : ℕ) (h : i < xs.length) :
    prefixNorm xs (i+1) = prefixNorm xs i + ((value xs[i]).natAbs : ℤ) := by
  unfold prefixNorm
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp only [Option.toList_some,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]

/-- Successful norm accumulation sums the absolute integer coefficients. -/
theorem coefficient_norm_sound (xs : Aeneas.Std.Slice Integer) (fit : Fits valid xs.val)
    (space : ∀ n x, ∀ h : n < xs.val.length, valid x →
      value x = prefixNorm xs.val n → room x ∧
        ∀ a, valid a → value a = ((value xs.val[n]).natAbs : ℤ) → room a)
    {out : Integer} (accepted : coefficient_norm xs = ok out) :
    valid out ∧ value out = (coefficientL1 (dense value xs.val) : ℤ) := by
  have space' (n : ℕ) (h : n < xs.val.length) (x : Integer) (vx : valid x)
      (ex : value x = prefixNorm xs.val n) := space n x h vx ex
  simp only [coefficient_norm,Integer.ZERO,Integer.small,bind_ok] at accepted
  unfold coefficient_norm_loop at accepted
  let Inv := fun (s : Integer × Usize) => valid s.1 ∧ value s.1 = prefixNorm xs.val s.2.val
  refine loopOk (fun s => coefficient_norm_loop.body xs s.1 s.2)
    (fun s z => z = out → Inv s → valid out ∧ value out = ↑(coefficientL1 (dense value xs.val)))
    ?_ ?_ (z0,0#usize) out accepted rfl ?_
  · rintro ⟨n,i⟩ r done rfl ⟨hn,en⟩
    unfold coefficient_norm_loop.body at done
    by_cases live : i < xs.len
    · simp only [live,ite_true] at done
      obtain ⟨a,_,done⟩ := splitBind done
      obtain ⟨b,_,done⟩ := splitBind done
      obtain ⟨c,_,done⟩ := splitBind done
      obtain ⟨j,_,done⟩ := splitBind done
      simp at done
    · have len : xs.val.length ≤ i.val := by scalar_tac
      simp only [live,ite_false,ok.injEq,ControlFlow.done.injEq] at done
      subst n
      refine ⟨hn,?_⟩
      rw [en,prefixNorm,List.take_of_length_le len,dense_coefficient_norm]
      simp [Nat.cast_list_sum,Function.comp_def,Int.natCast_natAbs]
  · rintro ⟨n,i⟩ ⟨next,j⟩ z step ih eq ⟨hn,en⟩
    unfold coefficient_norm_loop.body at step
    by_cases live : i < xs.len
    · have hi : i.val < xs.val.length := by scalar_tac
      simp only [live,ite_true] at step
      obtain ⟨x,hx,step⟩ := splitBind step
      unfold Aeneas.Std.Slice.index_usize at hx
      rw [Aeneas.Std.Slice.getElem?_Usize_eq,List.getElem?_eq_getElem hi] at hx
      have xeq : x = xs.val[i.val] := by simpa using hx.symm
      subst x
      obtain ⟨a,ha,step⟩ := splitBind step
      obtain ⟨va,ea⟩ := post (integer_abs _ (fit _ hi)) ha
      obtain ⟨b,hb,step⟩ := splitBind step
      obtain ⟨rn,ra⟩ := space' i.val hi n hn en
      obtain ⟨vb,eb⟩ := post (integer_add_spec n a hn va rn (ra a va ea)) hb
      obtain ⟨k,hk,step⟩ := splitBind step
      have hsame : b = next ∧ k = j := by simpa using step
      rcases hsame with ⟨rfl,rfl⟩
      have add := UScalar.add_equiv i 1#usize
      rw [hk] at add
      have advance : k.val = i.val+1 := add.2.1
      exact ih eq ⟨vb,by rw [advance,prefixNorm_succ _ _ hi,eb,en,ea]⟩
    · simp [live] at step
  · simp [Inv,z0,prefixNorm,valid,value]

private theorem integer_le {x y : Integer} (hx : valid x) (hy : valid y) :
    core.cmp.PartialOrd.le.trait_default Integer.Insts.CoreCmpPartialOrdInteger x y
      ⦃ le => le = decide (value x ≤ value y) ⦄ := by
  simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
    core.cmp.PartialOrd.le_body,Integer.Insts.CoreCmpPartialOrdInteger.partial_cmp]
  have h := cmp_spec x y hx hy
  cases e : Integer.Insts.CoreCmpOrd.cmp x y <;> simp [e] at h
  simp [h,compare_lt_iff_lt,_root_.le_iff_lt_or_eq]

private theorem doubling_loop_sound {norm out : Integer} {n : Usize} (hn : valid norm)
    (space : ∀ x k, valid x → 2^k * value x = 2^n.val * value norm → room x)
    (checked : bound_loop norm n = ok out) : valid out ∧ value out = 2^n.val * value norm := by
  unfold bound_loop at checked
  let Inv := fun (s : Integer × Usize) => valid s.1 ∧ 2^s.2.val * value s.1 = 2^n.val * value norm
  apply loopOk (fun s => bound_loop.body s.1 s.2)
    (fun s r => r = out → Inv s → valid out ∧ value out = 2^n.val * value norm)
    _ _ (norm,n) out checked rfl ⟨hn,rfl⟩
  · rintro ⟨x,k⟩ r h rfl ⟨hx,relation⟩
    unfold bound_loop.body at h
    by_cases live : k > 0#usize
    · simp only [live,ite_true] at h
      obtain ⟨y,_,h⟩ := splitBind h
      obtain ⟨j,_,h⟩ := splitBind h
      simp at h
    · have k0 : k.val = 0 := by scalar_tac
      simp only [live,ite_false,ok.injEq,ControlFlow.done.injEq] at h
      subst x
      exact ⟨hx,by simpa [k0] using relation⟩
  · rintro ⟨x,k⟩ ⟨y,j⟩ r h ih eq ⟨hx,relation⟩
    unfold bound_loop.body at h
    by_cases live : k > 0#usize
    · simp only [live,ite_true] at h
      obtain ⟨next,hn,h⟩ := splitBind h
      obtain ⟨l,hl,h⟩ := splitBind h
      have hsame : next = y ∧ l = j := by simpa using h
      rcases hsame with ⟨rfl,rfl⟩
      have rx := space x k.val hx relation
      obtain ⟨vy,ey⟩ := post (integer_add_spec x x hx hx rx rx) hn
      have sub := UScalar.sub_equiv k 1#usize
      rw [hl] at sub
      have succ : k.val = l.val+1 := sub.2.1
      apply ih eq ⟨vy,?_⟩
      rw [← relation,ey,succ,pow_succ]
      ring
    · simp [live] at h

private theorem lift_loop_sound {p : ℕ} {prime target start out : Integer}
    (vp : valid prime) (ep : value prime = (p : ℤ)) (vt : valid target)
    (run : Exec) (hr : ready (some run))
    (room : ∀ x, valid x → (∃ k : ℕ, 0 < k ∧ value x = (p : ℤ)^k) →
      value x ≤ value target → limbs x + limbs prime < Usize.max)
    (vs : valid start) (initial : ∃ k : ℕ, 0 < k ∧ value start = (p : ℤ)^k)
    (checked : lift_modulus_loop run prime target start = ok (.Ok (some out))) :
    valid out ∧ (∃ k : ℕ, 0 < k ∧ value out = (p : ℤ)^k) ∧ value target < value out := by
  unfold lift_modulus_loop at checked
  let Inv := fun (x : Integer) => valid x ∧ ∃ k : ℕ, 0 < k ∧ value x = (p : ℤ)^k
  refine loopOk (lift_modulus_loop.body run prime target)
    (fun x r => r = .Ok (some out) → Inv x → valid out ∧ (∃ k : ℕ, 0 < k ∧ value out = (p : ℤ)^k) ∧ value target < value out)
    ?_ ?_ start (.Ok (some out)) checked rfl ⟨vs,initial⟩
  · intro x r h rfl vx
    unfold lift_modulus_loop.body at h
    obtain ⟨le,hle,h⟩ := splitBind h
    have cmp := post (integer_le vx.1 vt) hle
    cases le
    · simp only [Bool.false_eq_true,ite_false,ok.injEq,ControlFlow.done.injEq,
        core.result.Result.Ok.injEq,Option.some.injEq] at h
      subst x
      exact ⟨vx.1,vx.2,by simpa using cmp.symm⟩
    · simp only [ite_true,core.result.Result.Insts.CoreOpsTry.branch] at h
      obtain ⟨res,_,h⟩ := splitBind h
      cases res <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        cedar_arithmetic.error.ArithmeticError.Insts.CoreConvertFromInterrupt.from] at h
  · intro x y r h ih eq vx
    unfold lift_modulus_loop.body at h
    obtain ⟨le,hle,h⟩ := splitBind h
    have cmp := post (integer_le vx.1 vt) hle
    cases le
    · simp at h
    · have le : value x ≤ value target := by simpa using cmp.symm
      simp only [ite_true,core.result.Result.Insts.CoreOpsTry.branch] at h
      obtain ⟨z,hz,h⟩ := passedFlow h (by simp
        [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
         cedar_arithmetic.error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
      have same : z = y := by simpa using h
      subst z
      obtain ⟨w,ew,vw,pw⟩ := post (Cedar.Verified.multiply_spec x prime vx.1 vp run hr (room x vx.1 vx.2 le)) hz
      cases ew
      obtain ⟨k,hk,kx⟩ := vx.2
      exact ih eq ⟨vw,k+1,by omega,by rw [pw,kx,ep,pow_succ]⟩

/-- The extracted computation returns a positive prime power above twice
    the scaled coefficient norm. It never assumes the exponent chosen by
    the witness producer. -/
theorem lift_modulus_sound (xs : Aeneas.Std.Slice Integer) (fit : Fits valid xs.val)
    (p : U64) (half : Usize) (run : Exec) (hr : ready (some run))
    (normSpace : ∀ n x, ∀ h : n < xs.val.length, valid x →
      value x = prefixNorm xs.val n → room x ∧
        ∀ a, valid a → value a = ((value xs.val[n]).natAbs : ℤ) → room a)
    (boundSpace : ∀ x k, valid x →
      2^k * value x = 2 * (2^half.val * (coefficientL1 (dense value xs.val) : ℤ)) → room x)
    (powSpace : ∀ x prime, valid x → valid prime → value prime = (p.val : ℤ) →
      (∃ k : ℕ, 0 < k ∧ value x = (p.val : ℤ)^k) →
      value x ≤ 2 * (2^half.val * (coefficientL1 (dense value xs.val) : ℤ)) →
      limbs x + limbs prime < Usize.max)
    {out : Integer} (accepted : lift_modulus xs p half run = ok (.Ok (some out))) :
    valid out ∧ ∃ k : ℕ, 0 < k ∧ value out = (↑(p.val^k) : ℤ) ∧
      2 * (2^half.val * coefficientL1 (dense value xs.val)) < p.val^k := by
  unfold lift_modulus at accepted
  by_cases small : p < 2#u64
  · simp [small] at accepted
  simp only [small,ite_false,integer_clone] at accepted
  obtain ⟨prime,hp,accepted⟩ := splitBind accepted
  obtain ⟨norm,hn,accepted⟩ := splitBind accepted
  obtain ⟨target,ht,accepted⟩ := splitBind accepted
  simp only [bind_ok] at accepted
  obtain ⟨vp,ep⟩ := post (zIndex p) hp
  obtain ⟨vn,en⟩ := coefficient_norm_sound xs fit normSpace hn
  unfold bound at ht
  obtain ⟨twice,hw,ht⟩ := splitBind ht
  have rn : room norm := boundSpace norm (half.val+1) vn (by rw [en,pow_succ]; ring)
  obtain ⟨vw,ew⟩ := post (integer_add_spec norm norm vn vn rn rn) hw
  obtain ⟨vt,et⟩ := doubling_loop_sound vw (fun x k vx h => boundSpace x k vx (by rw [h,ew,en]; ring)) ht
  have targetValue : value target = 2 * (2^half.val * (coefficientL1 (dense value xs.val) : ℤ)) := by
    rw [et,ew,en]; ring
  obtain ⟨validOut,⟨k,hk,ek⟩,big⟩ := lift_loop_sound vp.1 ep vt run hr
    (fun x vx isPower le => powSpace x prime vx vp.1 ep isPower (targetValue ▸ le))
    vp.1 ⟨1,by decide,by simpa using ep⟩ accepted
  refine ⟨validOut,k,hk,by exact_mod_cast ek,?_⟩
  rw [targetValue,ek] at big
  exact_mod_cast big

end Cedar.Verified.Checking.Structure
