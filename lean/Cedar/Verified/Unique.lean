module
public import Cedar.Verified.RatOrder
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer rational
namespace Cedar.Verified

theorem mag_unique {xs ys : List U64} (nx : normalized xs) (ny : normalized ys)
    (e : mag xs = mag ys) : xs = ys := by
  have len : xs.length = ys.length := by
    rcases Nat.lt_trichotomy xs.length ys.length with lt|eq|gt
    · exact False.elim ((shorter lt ny).ne e)
    · exact eq
    · exact False.elim ((shorter gt nx).ne e.symm)
  have prefix_eq (n : Nat) (h : n ≤ xs.length) (eq : low xs n = low ys n) :
      ∀ i, i < n → ∀ (hi : i < xs.length) (hj : i < ys.length), xs[i] = ys[i] := by
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      have inb : n < ys.length := by omega
      have same : xs[n].val = ys[n].val := by
        rcases Nat.lt_trichotomy xs[n].val ys[n].val with lt|same|gt
        · exact False.elim ((digit_lt h inb lt).ne eq)
        · exact same
        · exact False.elim ((digit_lt inb h gt).ne eq.symm)
      intro i hi hx hy
      by_cases last : i = n
      · subst i; exact UScalar.eq_of_val_eq same
      rw [low_succ _ _ h,low_succ _ _ inb,same] at eq
      exact ih (by omega) (by omega) i (by omega) hx hy
  apply List.ext_getElem len
  exact fun i hi hj => prefix_eq _ le_rfl (by unfold mag at e; rwa [← len] at e) _ hi hi hj

theorem integer_unique {a b : Integer} (ha : valid a) (hb : valid b) (eq : value a = value b) : a = b := by
  rcases a with ⟨x | ⟨s,v⟩⟩ <;> rcases b with ⟨y | ⟨t,w⟩⟩
  · exact congrArg (fun z => (⟨.Small z⟩ : Integer)) (IScalar.eq_of_val_eq eq)
  · cases t <;> simp [value,valid] at hb eq <;> scalar_tac
  · cases s <;> simp [value,valid] at ha eq <;> scalar_tac
  · have ve : v = w := by
      apply alloc.vec.Vec.ext; apply mag_unique ha.1 hb.1
      have := congrArg Int.natAbs eq
      cases s <;> cases t <;> simpa [value] using this
    subst w; cases s <;> cases t <;> simp [value,valid] at ha hb eq ⊢ <;> omega

theorem rat_unique {x y : Rational} (hx : Normal x) (hy : Normal y) (e : ratValue x = ratValue y) : x = y := by
  have cross : value x.numerator * value y.denominator = value y.numerator * value x.denominator := by
    have := cross_lt x y hx hy; have := cross_lt y x hy hx
    rw [e] at *; simp at *; omega
  have dx : value x.denominator ∣ value y.denominator :=
    hx.cop.symm.dvd_of_dvd_mul_left (by rw [cross]; exact dvd_mul_left _ _)
  have dy : value y.denominator ∣ value x.denominator :=
    hy.cop.symm.dvd_of_dvd_mul_left (by rw [← cross]; exact dvd_mul_left _ _)
  have den := Int.le_antisymm (Int.le_of_dvd hy.pos dx) (Int.le_of_dvd hx.pos dy)
  rw [den] at cross
  have num := mul_right_cancel₀ hy.pos.ne' cross
  have d := integer_unique hx.den hy.den den
  have n := integer_unique hx.num hy.num num
  cases x; cases y; simp_all

theorem zero_canonical {x : Rational} (hx : Normal x) (zero : ratValue x = 0) :
    x = ⟨⟨.Small 0#i64⟩,⟨.Small 1#i64⟩⟩ := rat_unique hx zero_normal.1 (zero.trans zero_normal.2.symm)

@[step] theorem rational_eq_spec (x y : Rational) (hx : Normal x) (hy : Normal y) :
    Rational.Insts.CoreCmpPartialEqRational.eq x y ⦃ b => b = true ↔ ratValue x = ratValue y ⦄ := by
  have eq : ratValue x = ratValue y ↔ x = y := ⟨rat_unique hx hy,fun h => by rw [h]⟩
  rw [eq]; unfold Rational.Insts.CoreCmpPartialEqRational.eq
  apply spec_bind (integer_equal x.numerator y.numerator)
  intro b hb
  split
  · rename_i h
    have en := hb.mp h
    apply spec_mono (integer_equal x.denominator y.denominator)
    intro t ht; rw [ht]; cases x; cases y; simp_all
  · simp only [spec_ok]; constructor
    · intro h; contradiction
    · rintro rfl; simp_all

example : Rational.Insts.CoreCmpPartialEqRational.eq half third ⦃ b => b = false ⦄ := by
  apply spec_mono (rational_eq_spec _ _ half_normal third_normal)
  intro b h; norm_num [ratValue,half,third,value] at h; exact h

end Cedar.Verified
