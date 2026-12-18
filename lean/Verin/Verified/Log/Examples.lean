module
public import Verin.Verified.Log.Inclusion
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Log
open Enclosure Exp Real

/-- This is an equality with a successful output, not a conditional specification. -/
theorem exact_unit (cache plan) (p : U64) (run : Exec) :
    logarithm.logarithm cache plan ⟨one,zero⟩ p run = ok (.Ok ⟨zero,zero⟩) ∧ Holds (log 1) ⟨zero,zero⟩ := by
  refine ⟨?_,by rw [log_one]; exact origin_input.toHolds⟩
  have h := cmp_pos one zero one_bd zero_bound (by simp) (by simp)
  cases e : dyadic.Dyadic.Insts.CoreCmpOrd.cmp one zero <;> simp [e] at h
  have eq := cmp_pos one one one_bd one_bd (by simp) (by simp)
  cases f : dyadic.Dyadic.Insts.CoreCmpOrd.cmp one one <;> simp [f] at eq
  have le : core.cmp.impls.PartialOrdShared.le dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic one zero = ok false := by
    change core.cmp.PartialOrd.le.trait_default dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic one zero = _
    simp [core.cmp.PartialOrd.le.trait_default,core.cmp.PartialOrd.le.default,core.cmp.PartialOrd.le_body,
      dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic.partial_cmp,e,h,compare_lt_iff_lt]
  simp only [logarithm.logarithm,ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok,le]
  simp [logarithm.exact_one,ball.Ball.impl.midpoint,
    ball.Ball.is_exact,Enclosure.is_zero zero_bound,Enclosure.one_eq,f,eq,balls.exact,ball.Ball.from_dyadic]

/-- Every member of [1/2, 3/2], including both endpoints. -/
theorem interval_example {cache plan run} (env : Environment cache plan run) (hr : ready (some run))
    (x : ℝ) (hx : x ∈ Set.Icc (1/2:ℝ) (3/2)) :
    logarithm.logarithm cache plan ⟨one,⟨⟨.Small 1#i64⟩,(-1)#i64⟩⟩ 64#u64 run
      ⦃ success (Holds (log x)) ⦄ :=
  inclusion env hr (narrow_input x hx).toWindow (by norm_num [real,value,unit]) _
end Verin.Verified.Log
