module
public import Verin.Verified.Checking.Structure.FiniteField
public import Verin.Verified.Checking.Arithmetic
import all Verin.Extracted.Checking.Gaussian

@[expose] public noncomputable section
namespace Verin.Verified.Checking.Structure
open Aeneas Std Result Polynomial Verin.Verified.Returned

private theorem congruence_trans {R : Type} [CommRing R] {f a b c : R[X]}
    (first : f ∣ a-b) (second : f ∣ b-c) : f ∣ a-c := by
  simpa only [sub_add_sub_cancel] using dvd_add first second

open verin_checking.core.irreducible.frobenius

/-- Contracts for successful returns of the two arithmetic operations.
Witness generation cannot supply a power or irreducibility assertion. -/
structure FrobeniusSpec {P E A R : Type} [CommRing R] (ops : Frobenius A P E) (a : A)
    (f : R[X]) where
  valid : P → Prop
  value : P → R[X]
  product_ok : ∀ l r z, valid l → valid r → ops.product a l r = ok (.Ok (some z)) →
    valid z ∧ f ∣ value l * value r - value z
  difference_ok : ∀ r x, valid r → valid x → ops.coprime_difference a r x = ok (.Ok true) →
    IsCoprime f (value r - value x)

private theorem power_sound {P E A R : Type} [CommRing R] {ops : Frobenius A P E} {a : A}
    {f : R[X]} (spec : FrobeniusSpec ops a f) (acc base : P) (k : U64) {out : P}
    (ha : spec.valid acc) (hb : spec.valid base)
    (accepted : power_loop ops a acc base k = ok (.Ok (some out))) :
    spec.valid out ∧ f ∣ spec.value acc * spec.value base ^ k.val - spec.value out := by
  unfold power_loop at accepted
  rw [loop] at accepted
  conv at accepted => lhs; arg 1; dsimp only; unfold power_loop.body
  by_cases positive : k > 0#u64
  · have nz : (2#u64 : U64).val ≠ 0 := by decide
    simp only [positive,ite_true,Std.bind_assoc] at accepted
    obtain ⟨bit,ebit,accepted⟩ := splitBind accepted
    have vbit := post (UScalar.rem_spec k nz) ebit
    obtain ⟨q,eq,vq⟩ := UScalar.div_spec k nz
    change bit.val = k.val % 2 at vbit
    change q.val = k.val / 2 at vq
    have kp : 0 < k.val := by scalar_tac
    have smaller : q.val < k.val := by omega
    have next (acc' : P) (hacc : spec.valid acc') (odd : Bool)
        (digit : k.val = 2*q.val + if odd then 1 else 0)
        (accStep : f ∣ spec.value acc * (if odd then spec.value base else 1) - spec.value acc')
        (rest : Std.bind
          ((if q > 0#u64 then (do
            let r ← ops.product a base base
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | .Continue val => match val with
              | none => ok (ControlFlow.done (core.result.Result.Ok none))
              | some sq => ok (ControlFlow.cont (acc',sq,q))
            | .Break residual => do
              let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Option P) (core.convert.FromSame E) residual
              ok (ControlFlow.done e))
          else ok (ControlFlow.cont (acc',base,q))) :
            Result (ControlFlow (P × P × U64) (core.result.Result (Option P) E)))
          (fun step => match step with
            | .done x => ok x
            | .cont s => loop (fun z => power_loop.body ops a z.1 z.2.1 z.2.2) s) = ok (core.result.Result.Ok (some out))) :
        spec.valid out ∧ f ∣ spec.value acc * spec.value base ^ k.val - spec.value out := by
      by_cases qpos : q > 0#u64
      · simp only [qpos,ite_true,Std.bind_assoc,core.result.Result.Insts.CoreOpsTry.branch] at rest
        obtain ⟨res,hr,rest⟩ := splitBind rest
        cases res with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
        | Ok opt =>
          cases opt with
          | none => simp at rest
          | some sq =>
            simp only [bind_ok] at rest
            obtain ⟨hs,hprod⟩ := spec.product_ok _ _ _ hb hb hr
            obtain ⟨valid,congruent⟩ := power_sound spec acc' sq q hacc hs rest
            exact ⟨valid,congruence_trans (frobenius_binary_step digit hprod accStep) congruent⟩
      · simp only [qpos,ite_false,bind_ok] at rest
        obtain ⟨valid,congruent⟩ := power_sound spec acc' base q hacc hb rest
        have zero : q.val = 0 := by
          change ¬0 < q.val at qpos
          omega
        have step := frobenius_binary_step digit (show f ∣ spec.value base*spec.value base -
          (spec.value base*spec.value base) by simp) accStep
        simp only [zero,pow_zero,mul_one] at step congruent
        exact ⟨valid,congruence_trans step congruent⟩
    by_cases odd : bit ≠ 0#u64
    · have branch : (bit != 0#u64) = true := by simpa using odd
      simp only [branch,ite_true,Std.bind_assoc,core.result.Result.Insts.CoreOpsTry.branch] at accepted
      obtain ⟨res,hr,accepted⟩ := splitBind accepted
      cases res with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
      | Ok opt =>
        cases opt with
        | none => simp at accepted
        | some acc' =>
          have bit1 : bit.val = 1 := by
            have ne : bit.val ≠ 0 := fun e => odd (UScalar.eq_of_val_eq e)
            omega
          obtain ⟨hacc,step⟩ := spec.product_ok _ _ _ ha hb hr
          simp only [eq,bind_ok] at accepted
          exact next acc' hacc true (by simp only [ite_true]; omega) (by simpa using step)
            (by
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at accepted ⊢
              convert accepted using 2 <;> first | rfl | (funext t; cases t <;> rfl))
    · have same : bit = 0#u64 := not_not.mp odd
      have branch : (bit != 0#u64) = false := by simp [same]
      simp only [branch,Bool.false_eq_true,ite_false,eq,bind_ok] at accepted
      have bit0 : bit.val = 0 := congrArg UScalar.val same
      exact next acc ha false (by simp only [Bool.false_eq_true,ite_false]; omega) (by simp)
        (by
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at accepted ⊢
          convert accepted using 2 <;> first | rfl | (funext t; cases t <;> rfl))
  · simp only [positive,ite_false,bind_ok,ok.injEq] at accepted
    have zero : k.val = 0 := by scalar_tac
    have same : acc = out := by simpa using accepted
    subst out
    exact ⟨ha,by simp [zero]⟩
termination_by k.val

private theorem accepts_prefix {P E A K : Type} [Field K] [Finite K]
    {ops : Frobenius A P E} {a : A} {f : K[X]} (spec : FrobeniusSpec ops a f)
    (clone : core.clone.Clone P) (clone_ok : ∀ w, clone.clone w = ok w)
    {one x : P} (ho : spec.valid one) (eo : spec.value one = 1)
    (hx : spec.valid x) (ex : spec.value x = X) {p : U64} (ep : p.val = Nat.card K)
    (tests : Usize) (current : P) (valid : spec.valid current) (i : ℕ)
    (invariant : FrobeniusPrefix f (spec.value current) i)
    (accepted : accepts_loop clone ops a one x p tests current = ok (.Ok true)) :
    ∃ finish, FrobeniusPrefix f finish (i + tests.val) := by
  unfold accepts_loop at accepted
  rw [loop] at accepted
  conv at accepted => lhs; arg 1; dsimp only; unfold accepts_loop.body
  by_cases live : tests > 0#usize
  · simp only [live,ite_true,clone_ok,bind_ok,Std.bind_assoc,
      core.result.Result.Insts.CoreOpsTry.branch] at accepted
    obtain ⟨step,hstep,accepted⟩ := splitBind accepted
    cases step with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
    | Ok opt =>
      cases opt with
      | none => simp at accepted
      | some next =>
        simp only [bind_ok,Std.bind_assoc] at accepted
        obtain ⟨unit,hunit,accepted⟩ := splitBind accepted
        cases unit with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
        | Ok yes =>
          cases yes with
          | false => simp at accepted
          | true =>
            simp only [bind_ok,ite_true,Std.bind_assoc] at accepted
            obtain ⟨left,hleft,accepted⟩ := splitBind accepted
            -- The reassociated continuation is already a call of the loop.
            have sub := UScalar.sub_equiv tests 1#usize
            rw [hleft] at sub
            have subValue : tests.val = left.val + 1 := sub.2.1
            have less : left.val < tests.val := by omega
            obtain ⟨vn,pow⟩ := power_sound spec one current p ho valid hstep
            rw [eo,one_mul,ep] at pow
            have coprime := spec.difference_ok next x vn hx hunit
            rw [ex] at coprime
            have successor := frobenius_prefix_extend invariant pow coprime
            obtain ⟨finish,passes⟩ := accepts_prefix spec clone clone_ok ho eo hx ex ep left next vn
              (i+1) successor accepted
            have count : i+1+left.val = i+tests.val := by omega
            exact ⟨finish,count ▸ passes⟩
  · have zero : tests.val = 0 := by scalar_tac
    exact ⟨_,by simpa only [zero,add_zero] using invariant⟩
termination_by tests.val

/-- An accepting extracted replay proves finite-field irreducibility.
The producer may choose any reductions and Bézout witnesses. -/
theorem frobenius_accepts_sound {P E A K : Type} [Field K] [Finite K]
    {ops : Frobenius A P E} {a : A} {f : K[X]} (spec : FrobeniusSpec ops a f)
    (clone : core.clone.Clone P) (clone_ok : ∀ w, clone.clone w = ok w)
    {one x : P} (ho : spec.valid one) (eo : spec.value one = 1)
    (hx : spec.valid x) (ex : spec.value x = X) {p : U64} (ep : p.val = Nat.card K)
    {tests : Usize} (degree : 0 < f.natDegree) (count : tests.val = f.natDegree / 2)
    (accepted : accepts clone ops a one x p tests = ok (.Ok true)) : Irreducible f := by
  unfold accepts at accepted
  simp only [clone_ok,bind_ok] at accepted
  have start : FrobeniusPrefix f (spec.value x) 0 := by rw [ex]; exact frobenius_prefix_start f
  obtain ⟨finish,passes⟩ := accepts_prefix spec clone clone_ok ho eo hx ex ep tests x hx 0 start accepted
  exact frobenius_prefix_irreducible degree (by simpa only [zero_add,count] using passes)

end Verin.Verified.Checking.Structure
