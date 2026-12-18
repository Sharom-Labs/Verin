module
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! A strict power cutoff permits an unspecified finite log weight. At the
    claimed order itself this is NOT enough: use `weight` instead. -/
@[expose] public noncomputable section
open Filter Topology Asymptotics
namespace Verin.Verified.Checking.Jet
variable {α : Type}
structure Scale (α : Type) where
  atPoint : Filter α
  z : α → ℂ
  L : α → ℂ
  param : ℂ
  punctured : ∀ᶠ x in atPoint, z x ≠ 0
  large : ∀ᶠ x in atPoint, 1 ≤ ‖L x‖
  slow : ∀ n : ℕ, Tendsto (z * L ^ n) atPoint (𝓝 0)

abbrev F (α : Type) := α → ℂ
def weight (s : Scale α) (k l : ℕ) : F α := s.z ^ k * s.L ^ l
def Tail (s : Scale α) (k : ℕ) (f : F α) := ∃ l, f =O[s.atPoint] weight s k l
variable {s : Scale α} {i j k l m n : ℕ} {f g h : F α}

theorem Scale.small (s : Scale α) : Tendsto s.z s.atPoint (𝓝 0) := by simpa using s.slow 0

theorem Scale.compare (s : Scale α) (a : i ≤ k) (b : l ≤ j) :
    weight s k l =O[s.atPoint] weight s i j := by
  apply IsBigO.of_bound'
  filter_upwards [s.large,s.small.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 by simp))] with x hx hz
  simp only [weight,Pi.mul_apply,Pi.pow_apply,norm_mul,norm_pow]
  exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hz.le a)
    (pow_le_pow_right₀ hx b) (by positivity) (by positivity)

theorem Scale.gain (s : Scale α) (k l n : ℕ) :
    weight s (k+1) l =O[s.atPoint] weight s k n := by
  have a := (isBigO_refl (s.z^k) s.atPoint).mul ((s.slow l).isBigO_one ℂ)
  refine IsBigO.trans ?_ (s.compare (i := k) (k := k) le_rfl (Nat.zero_le n))
  simp only [weight,pow_succ,mul_assoc,pow_zero,mul_one]; simpa only [mul_one] using! a

theorem Tail.zero (s : Scale α) (k : ℕ) : Tail s k 0 := ⟨0,isBigO_zero _ _⟩

theorem Tail.relax (a : Tail s k f) (le : i ≤ k) : Tail s i f := by
  obtain ⟨l,h⟩ := a; exact ⟨l,h.trans (s.compare le le_rfl)⟩

theorem Tail.sharp (a : Tail s (k+1) f) (l : ℕ) : f =O[s.atPoint] weight s k l := by
  obtain ⟨_,h⟩ := a; exact h.trans (s.gain ..)

theorem Tail.vanish (a : Tail s 1 f) : Tendsto f s.atPoint (𝓝 0) := by
  obtain ⟨l,h⟩ := a; exact h.trans_tendsto (by simpa [weight] using s.slow l)

theorem Tail.add (a : Tail s k f) (b : Tail s k g) : Tail s k (f+g) := by
  obtain ⟨i,u⟩ := a; obtain ⟨j,v⟩ := b
  exact ⟨max i j,(u.trans (s.compare le_rfl (le_max_left ..))).add (v.trans (s.compare le_rfl (le_max_right ..)))⟩

theorem Tail.neg (a : Tail s k f) : Tail s k (-f) := by
  obtain ⟨i,u⟩ := a; exact ⟨i,u.neg_left⟩

theorem Tail.sub (a : Tail s k f) (b : Tail s k g) : Tail s k (f-g) := by
  rw [sub_eq_add_neg]; exact a.add b.neg

theorem Tail.mul (a : Tail s i f) (b : Tail s j g) : Tail s (i+j) (f*g) := by
  obtain ⟨l,u⟩ := a; obtain ⟨n,v⟩ := b
  refine ⟨l+n,(u.mul v).congr (fun _ => rfl) ?_⟩
  intro x; simp only [weight,Pi.mul_apply,Pi.pow_apply,pow_add]; ring

theorem Tail.const (s : Scale α) (c : ℂ) : Tail s 0 (fun _ => c) := by
  refine ⟨0,?_⟩; simp only [weight,pow_zero,mul_one]; exact (tendsto_const_nhds (x := c) (f := s.atPoint)).isBigO_one ℂ

theorem Tail.pow (a : Tail s 1 f) (k : ℕ) : Tail s k (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact Tail.const _ 1
  | succ k ih => rw [pow_succ]; exact ih.mul a

theorem Tail.cancel (a : Tail s (i+j) (f * s.z ^ j)) : Tail s i f := by
  obtain ⟨l,u⟩ := a
  obtain ⟨c,hc⟩ := isBigO_iff.mp u
  refine ⟨l,IsBigO.of_bound c ?_⟩
  filter_upwards [hc,s.punctured] with x hx ne
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr ne) j)
  simp only [weight,Pi.mul_apply,Pi.pow_apply,norm_mul,norm_pow,pow_add] at hx ⊢
  exact hx.trans_eq (by ring)

theorem Tail.trans (a : Tail s k (f-g)) (b : Tail s k (g-h)) : Tail s k (f-h) := by
  simpa using a.add b
