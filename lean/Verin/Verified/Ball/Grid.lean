module
public import Verin.Verified.Ball.Normalize
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

noncomputable def orient (b : Bool) (x : ℝ) := if b then -x else x

theorem cast_signed (b : Bool) (n : Nat) : (signed b n : ℝ) = orient b n := by
  cases b <;> simp [signed,orient]

theorem sign_abs (z : ℤ) : orient (decide (z < 0)) z.natAbs = z := by
  simp [orient]; split
  · rw [abs_of_neg (by exact_mod_cast (show z < 0 by assumption)),neg_neg]
  · rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ z by omega))]

/-- An exact input, a truncated quotient/root with a positive fractional
    tail, or a far addend represented by an odd midpoint between two
    adjacent even integers. No rounding boundary may be crossed. -/
structure Input (m : ℤ) (e : ℤ) (sticky : Bool) (p : Nat) (x : ℝ) : Prop where
  data : ∃ δ : ℝ, x = orient (decide (m < 0)) (m.natAbs + δ) * unit e ∧
    ((sticky = false ∧ δ = 0) ∨
      (2^p ≤ m.natAbs ∧ ((sticky = true ∧ 0 < δ ∧ δ < 1) ∨
       (sticky = false ∧ -1 < δ ∧ δ < 1 ∧ m.natAbs%2 = 1 ∧ 2^(p+1) ≤ m.natAbs))))

theorem exact_input (m e : ℤ) (p : Nat) : Input m e false p (m * unit e) :=
  ⟨0,by simp only [add_zero,sign_abs],.inl ⟨rfl,rfl⟩⟩

theorem Input.short {m e sticky p x} (h : Input m e sticky p x) (lt : m.natAbs < 2^p) :
    x = m * unit e := by
  obtain ⟨δ,rfl,hδ⟩ := h.data
  rcases hδ with ⟨_,rfl⟩|⟨ge,_⟩
  · simp only [add_zero,sign_abs]
  · omega

def choose (mode : Rounding) (neg half rest odd : Bool) : Bool :=
  match mode with
  | .Nearest => half && (rest || odd)
  | .TowardZero => false
  | .TowardPositiveInfinity => (half || rest) && !neg
  | .TowardNegativeInfinity => (half || rest) && neg

def direction (neg up inexact : Bool) : Ordering :=
  if inexact then if up != neg then .gt else .lt else .eq

structure Grid (n p s : Nat) (e : ℤ) (neg half rest : Bool) (x : ℝ) : Prop where
  bound : 2^p ≤ 2*(n / 2^s)
  small : n / 2^s < 2^p
  data : ∃ r : ℝ, x = orient neg ((n / 2^s : Nat)*unit (e+s) + r) ∧
    0 ≤ r ∧ r < unit (e+s) ∧ ((half || rest) = true ↔ 0 < r) ∧
    (half = true ↔ unit (e+s) ≤ 2*r) ∧ (half = true → (rest = true ↔ unit (e+s) < 2*r))

theorem low_tail {n k : Nat} {δ : ℝ} {sticky : Bool}
    (h : (sticky = false ∧ δ = 0) ∨ (sticky = true ∧ 0 < δ ∧ δ < 1) ∨
        (sticky = false ∧ -1 < δ ∧ δ < 1 ∧ n%2 = 1 ∧ 0 < k)) :
    0 ≤ (n%2^k : Nat) + δ ∧ (n%2^k : Nat) + δ < (2:ℝ)^k ∧
    (0 < (n%2^k : Nat) + δ ↔ sticky = true ∨ n%2^k ≠ 0) := by
  have lo : (0:ℝ) ≤ (n%2^k : Nat) := by positivity
  have hi : ((n%2^k : Nat) : ℝ)+1 ≤ 2^k := by exact_mod_cast Nat.mod_lt n (Nat.two_pow_pos k)
  rcases h with ⟨rfl,rfl⟩|⟨rfl,a,b⟩|⟨rfl,a,b,c,d⟩
  · simp; constructor
    · linarith
    · omega
  · simp; constructor <;> first | linarith | constructor <;> linarith
  · have nz : n%2^k ≠ 0 := by
      have := Nat.mod_mod_of_dvd n (show 2 ∣ 2^k from dvd_pow_self _ (by omega)); omega
    have pos : (1:ℝ) ≤ (n%2^k : Nat) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz
    simp [nz]; constructor <;> first | linarith | constructor <;> linarith

theorem grid_bounds {n p s : Nat} (len : Span n (p+s)) (pos : 0 < p) :
    2^p ≤ 2*(n / 2^s) ∧ n / 2^s < 2^p := by
  constructor
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have lo : 2^(j+s) ≤ n := by
      have h := len.2; rw [show j.succ+s = j+s+1 by omega,pow_succ] at h; omega
    rw [pow_add] at lo
    have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mpr lo
    rw [pow_succ]; omega
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add]; exact len.1

theorem grid {m e sticky p x} {k : Nat} (inp : Input m e sticky p x)
    (len : Span m.natAbs (p+(k+1))) (pos : 0 < p) (half rest : Bool)
    (hh : half = true ↔ m.natAbs/2^k%2 = 1)
    (hr : rest = true ↔ sticky = true ∨ m.natAbs%2^k ≠ 0) :
    Grid m.natAbs p (k+1) e (decide (m < 0)) half rest x := by
  obtain ⟨lo,hi⟩ := grid_bounds len pos
  refine ⟨lo,hi,?_⟩
  obtain ⟨δ,ex,hδ⟩ := inp.data
  have tail := low_tail (n := m.natAbs) (k := k) (δ := δ) (sticky := sticky) (by
    rcases hδ with h|⟨_,h|⟨a,b,c,d,f⟩⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨a,b,c,d,by by_contra! z; have l := len.1; rw [Nat.eq_zero_of_le_zero z] at l; exact (Nat.not_lt_of_le f) l⟩))
  let t := ((m.natAbs%2^k : Nat) : ℝ) + δ
  let u := unit e
  let v := (2:ℝ)^k
  have a : 0 ≤ t*u := mul_nonneg tail.1 (unit_pos _).le
  have b : t*u < v*u := mul_lt_mul_of_pos_right tail.2.1 (unit_pos _)
  have c : rest = true ↔ 0 < t*u := by rw [hr,← tail.2.2]; exact (mul_pos_iff_of_pos_right (unit_pos e)).symm
  have pow : unit (e+↑(k+1)) = v*u*2 := by rw [unit_add,unit_nat,pow_succ]; unfold u v; ring
  let j := m.natAbs / 2^k % 2
  have eq : (m.natAbs:ℝ)+δ = (↑(m.natAbs/2^(k+1) : Nat):ℝ)*(v*2)+j*v+t := by
    have de : m.natAbs = (m.natAbs/2^(k+1))*(2^k*2)+j*2^k+m.natAbs%2^k := by
      rw [pow_succ,← Nat.div_div_eq_div_mul, Nat.mul_comm (2^k),← Nat.mul_assoc,← Nat.add_mul]
      unfold j; rw [Nat.div_add_mod',Nat.div_add_mod']
    have dr := congrArg (fun n : Nat => (n:ℝ)) de
    push_cast at dr
    unfold t v; linarith
  refine ⟨(j*v+t)*u,?_,?_⟩
  · rw [ex,eq,pow]; unfold u orient; split <;> ring
  rw [pow,add_mul]
  by_cases h : half = true
  · have je : j = 1 := hh.mp h
    simp only [je,Nat.cast_one,one_mul,h,Bool.true_or,true_iff,c]
    refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
    intro _; constructor <;> intro <;> linarith
  · have je : j = 0 := by have hj : j ≠ 1 := fun he => h (hh.mpr he); unfold j at *; omega
    simp only [je,Nat.cast_zero,zero_mul,zero_add,Bool.eq_false_iff.mpr h,Bool.false_or,c,
      Bool.false_eq_true,false_iff,IsEmpty.forall_iff, and_true]
    exact ⟨a,by linarith,trivial,by linarith⟩

end Verin.Verified.Enclosure
