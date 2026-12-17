module
public import Cedar.Verified.Rational
@[expose] public section
namespace Cedar.Verified

variable {a b c d g h i j k l n m s : ℤ}

theorem cofactor_pos (p : 0 < b) (gpos : 0 < g) (e : i*g = b) : 0 < i := by
  by_contra! bad
  have := Int.mul_nonpos_of_nonpos_of_nonneg bad gpos.le; omega

theorem cancelled (gp : 0 < g) (gg : g = Int.gcd a b) (ea : i*g = a) (eb : j*g = b) :
    IsCoprime i j := by
  rw [← ea,← eb,Int.gcd_mul_right] at gg
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  apply Nat.eq_of_mul_eq_mul_right (show 0 < g.natAbs by omega)
  rw [one_mul]; omega

theorem fraction_cancel (gp : 0 < g) (ea : i*g = a) (eb : j*g = b) :
    (i : ℚ) / j = (a : ℚ) / b := by
  have nz : (g : ℚ) ≠ 0 := by exact_mod_cast gp.ne'
  rw [← ea,← eb,Int.cast_mul,Int.cast_mul,mul_div_mul_right _ _ nz]

theorem cross_cancel (ab : IsCoprime a b) (cd : IsCoprime c d)
    (bp : 0 < b) (dp : 0 < d) (gp : 0 < g) (hp : 0 < h)
    (gg : g = Int.gcd a d) (hh : h = Int.gcd c b)
    (ea : i*g = a) (ec : j*h = c) (eb : k*h = b) (ed : l*g = d) :
    0 < k*l ∧ IsCoprime (i*j) (k*l) ∧
    ((i*j : ℤ) : ℚ) / ((k*l : ℤ) : ℚ) = ((a : ℚ)/b) * ((c : ℚ)/d) := by
  have ik : IsCoprime i k := by rw [← ea,← eb] at ab; exact ab.of_mul_left_left.of_mul_right_left
  have jl : IsCoprime j l := by rw [← ec,← ed] at cd; exact cd.of_mul_left_left.of_mul_right_left
  refine ⟨Int.mul_pos (cofactor_pos bp hp eb) (cofactor_pos dp gp ed),
    (ik.mul_right (cancelled gp gg ea ed)).mul_left ((cancelled hp hh ec eb).mul_right jl),?_⟩
  rw [Int.cast_mul,Int.cast_mul,mul_comm (k : ℚ),← div_mul_div_comm,fraction_cancel gp ea ed,
    fraction_cancel hp ec eb,div_mul_div_comm,div_mul_div_comm,mul_comm (d : ℚ)]

theorem sum_fraction (gp : 0 < g) (eb : i*g = b) (ed : j*g = d) (es : s = a*j+c*i)
    (bp : 0 < b) (dp : 0 < d) : (s : ℚ) / ((i*d : ℤ) : ℚ) = (a : ℚ)/b + (c : ℚ)/d := by
  have in0 : (i : ℚ) ≠ 0 := by exact_mod_cast (cofactor_pos bp gp eb).ne'
  have jn0 : (j : ℚ) ≠ 0 := by exact_mod_cast (cofactor_pos dp gp ed).ne'
  have gn0 : (g : ℚ) ≠ 0 := by exact_mod_cast gp.ne'
  rw [es,← eb,← ed]; push_cast; field_simp

/-- Henrici addition: only the common part g can divide the sum.
    This also covers the coprime-denominator branch with g = h = 1. -/
theorem sum_cancel (ab : IsCoprime a b) (cd : IsCoprime c d)
    (bp : 0 < b) (dp : 0 < d) (gp : 0 < g) (hp : 0 < h)
    (gg : g = Int.gcd b d) (hh : h = Int.gcd s g)
    (eb : i*g = b) (ed : j*g = d) (es : s = a*j+c*i) (en : n*h = s) (em : m*h = d) :
    0 < i*m ∧ IsCoprime n (i*m) ∧
    (n : ℚ) / ((i*m : ℤ) : ℚ) = (a : ℚ)/b + (c : ℚ)/d := by
  have ij := cancelled gp gg eb ed
  have ai : IsCoprime a i := by rw [← eb] at ab; exact ab.of_mul_right_left
  have cj : IsCoprime c j := by rw [← ed] at cd; exact cd.of_mul_right_left
  have si : IsCoprime s i := by
    rw [es,mul_comm c]; exact (ai.mul_left ij.symm).add_mul_left_left c
  have sj : IsCoprime s j := by
    rw [es,add_comm,mul_comm a]; exact (cj.mul_left ij).add_mul_left_left a
  rw [← en] at si sj
  have dv : h ∣ g := by rw [hh]; exact Int.gcd_dvd_right _ _
  obtain ⟨k,ek⟩ := dv
  have nk := cancelled hp hh en (show k*h = g by rw [mul_comm,← ek])
  have mk : m = j*k := by
    apply mul_right_cancel₀ hp.ne'
    rw [em,← ed,ek]; ring
  refine ⟨Int.mul_pos (cofactor_pos bp gp eb) (cofactor_pos dp hp em),?_,?_⟩
  · rw [mk]; exact si.of_mul_left_left.mul_right (sj.of_mul_left_left.mul_right nk)
  · exact (fraction_cancel hp en (show i*m*h = i*d by rw [mul_assoc,em])).trans (sum_fraction gp eb ed es bp dp)

end Cedar.Verified
