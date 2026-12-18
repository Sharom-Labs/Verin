module
public import Verin.Verified.Multiply
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer
namespace Verin.Verified

/-- Floor, not truncating or Euclidean, division: the remainder is in
    [0,b) for positive b, and (b,0] for negative b. -/
def floorLaw (a b q r : Int) : Prop :=
  q*b + r = a ∧ ((0 ≤ r ∧ r < b) ∨ (b < r ∧ r ≤ 0))

def quotient (a b : Int) (out : core.result.Result (Integer × Integer) error.ArithmeticError) :=
  ∃ q r, out = .Ok (q,r) ∧ valid q ∧ valid r ∧ floorLaw a b (value q) (value r)

theorem is_zero_small (a : I64) : Integer.is_zero ⟨.Small a⟩ = ok (decide (a.val = 0)) := by
  simp only [Integer.is_zero]; split <;> simp
  · rfl
  · exact fun h => ‹a = 0#i64 → False› (IScalar.eq_of_val_eq (j := 0#i64) h)

@[step] theorem divide_zero (x : Integer) (run : verin_execution.run.Run) :
    arithmetic.Integer.divide_floor x ⟨.Small 0#i64⟩ run
      ⦃ r => r = .Err .DivisionByZero ⦄ := by
  simp [arithmetic.Integer.divide_floor,is_zero_small]

@[step] theorem divide_small_spec (a b : I64) (hb : b.val ≠ 0) (run : verin_execution.run.Run) :
    arithmetic.Integer.divide_floor ⟨.Small a⟩ ⟨.Small b⟩ run ⦃ quotient a.val b.val ⦄ := by
  simp [arithmetic.Integer.divide_floor,is_zero_small,hb]
  step as ⟨x,hx⟩
  step as ⟨y,hy⟩
  step as ⟨d,hd⟩
  step as ⟨r,hr⟩
  have xe : x.val = a.val := by scalar_tac
  have ye : y.val = b.val := by scalar_tac
  rw [xe,ye] at hd hr
  have e : d.val*b.val + r.val = a.val := by rw [hd,hr,Int.tdiv_mul_add_tmod]
  have db : d.val.natAbs ≤ a.val.natAbs := by rw [hd,Int.natAbs_tdiv]; exact Nat.div_le_self _ _
  have rb : r.val.natAbs < b.val.natAbs := by
    rw [hr,Int.natAbs_tmod]; exact Nat.mod_lt _ (by omega)
  have adj : (if r.val = 0 then ok (d,r) else if r.val < 0 ↔ y.val < 0 then ok (d,r)
      else do let q ← d - 1#i128
              let m ← r + y
              ok (q,m)) ⦃ p => floorLaw a.val b.val p.1.val p.2.val ⦄ := by
    split
    · simp only [spec_ok,floorLaw]; exact ⟨e,by omega⟩
    split
    · simp only [spec_ok,floorLaw]; exact ⟨e,by omega⟩
    step as ⟨q,hq⟩
    step as ⟨m,hm⟩
    constructor
    · rw [hq,hm,ye,← e]; ring
    · omega
  apply spec_bind adj
  rintro ⟨q,m⟩ law
  apply spec_bind (from_i128_spec q)
  rintro u ⟨hu,eu⟩
  apply spec_bind (from_i128_spec m)
  rintro v ⟨hv,ev⟩
  simp only [spec_ok]
  exact ⟨u,v,rfl,hu,hv,by rw [eu,ev]; exact law⟩

example (run : verin_execution.run.Run) :
    arithmetic.Integer.divide_floor ⟨.Small 7#i64⟩ ⟨.Small (-3)#i64⟩ run
      ⦃ quotient 7 (-3) ⦄ := divide_small_spec _ _ (by decide) run

example (run : verin_execution.run.Run) : arithmetic.Integer.divide_floor big ⟨.Small 0#i64⟩ run
    ⦃ r => r = .Err .DivisionByZero ⦄ := divide_zero _ run

end Verin.Verified
