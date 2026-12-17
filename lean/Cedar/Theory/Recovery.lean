module
public import Cedar.Theory.Point
@[expose] public section
namespace Cedar.Theory
open MvPolynomial
variable {σ : Type}
-- Group the last variable into the coefficients of the remaining monomials.
abbrev P (σ : Type) := MvPolynomial σ (Polynomial ℤ)
noncomputable abbrev atPoint (x : ℤ) := map (σ := σ) (Polynomial.evalRingHom x)

def Primitive (a : P σ) := ∀ c : ℤ, C (Polynomial.C c) ∣ a → IsUnit c

theorem constant_divisor {a : MvPolynomial σ ℤ} {c : ℤ} (m : MonomialOrder σ)
    (hc : c ≠ 0) (dv : a ∣ C c) : a = C (m.leadingCoeff a) ∧ m.leadingCoeff a ∣ c := by
  obtain ⟨b,eq⟩ := dv
  have hn : a*b ≠ 0 := by rw [← eq]; simpa
  have e := congrArg m.degree eq
  rw [m.degree_C,m.degree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at e
  have h := congrArg m.leadingCoeff eq
  rw [m.leadingCoeff_C,m.leadingCoeff_mul] at h
  exact ⟨m.eq_C_of_degree_eq_zero (by ext i; have t := DFunLike.congr_fun e i; simp at t ⊢; omega),_,h⟩

theorem missing_unit {a h : P σ} {x c : ℤ} (m : MonomialOrder σ) (ha : a ≠ 0)
    (prim : Primitive a) (far : Far (m.leadingCoeff a) x) (dv : h ∣ a) (hc : c ≠ 0)
    (size : 2*|c| ≤ x) (image : atPoint x h ∣ C c) : IsUnit h := by
  obtain ⟨e,_⟩ := constant_divisor m hc image
  have ld : m.leadingCoeff h ∣ m.leadingCoeff a := by
    obtain ⟨u,rfl⟩ := dv; rw [m.leadingCoeff_mul]; exact dvd_mul_right _ _
  have nz : (m.leadingCoeff h).eval x ≠ 0 := by
    intro z
    have l := m.leadingCoeff_ne_zero_iff.mpr ha
    by_cases deg : (m.leadingCoeff h).natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero deg,Polynomial.eval_C] at z
      exact (ne_zero_of_dvd_ne_zero l ld) ((Polynomial.eq_C_of_natDegree_eq_zero deg).trans
        (by rw [z,Polynomial.C_0]))
    have b := large_factor l far ld deg
    rw [z] at b; simp at b; have : (0:ℝ) ≤ x := by exact_mod_cast (show 0 ≤ x by have := abs_nonneg c; linarith)
    linarith
  have keep : m.degree h = 0 := by
    by_contra ne
    have t := congrArg (fun f : MvPolynomial σ ℤ => f.coeff (m.degree h)) e
    simp only [atPoint,coeff_map,coeff_C_of_ne_zero ne] at t
    exact nz t
  have eh := m.eq_C_of_degree_eq_zero keep
  rw [eh,map_C] at image
  have le : (m.leadingCoeff h).eval x ∣ c := by
    obtain ⟨b,hb⟩ := image
    exact ⟨constantCoeff b,by simpa using congrArg constantCoeff hb⟩
  have l := small_factor (m.leadingCoeff_ne_zero_iff.mpr ha) far ld hc le size
  have u := prim ((m.leadingCoeff h).eval x) (by rw [← l,← eh]; exact dv)
  rw [eh,l]; exact (u.map Polynomial.C).map C

structure Greatest {R : Type} [CommRing R] (a b g : R) : Prop where
  left : g ∣ a
  right : g ∣ b
  greatest : ∀ d, d ∣ a → d ∣ b → d ∣ g

variable {a b g G : P σ} {x c : ℤ} {γ A : MvPolynomial σ ℤ}

theorem accepted (m : MonomialOrder σ) (ha : a ≠ 0) (prim : Primitive a)
    (far : Far (m.leadingCoeff a) x) (trueGcd : Greatest a b g)
    (left : G ∣ a) (right : G ∣ b) (hc : c ≠ 0) (size : 2*|c| ≤ x)
    (image : atPoint x G ≠ 0) (dvd : atPoint x g ∣ C c * atPoint x G) : Greatest a b G := by
  obtain ⟨h,eh⟩ := trueGcd.greatest G left right
  rw [eh,map_mul,mul_comm (C c)] at dvd
  have hu := missing_unit m ha prim far ((dvd_of_mul_left_dvd (eh ▸ trueGcd.left : G*h ∣ a))) hc size
    ((mul_dvd_mul_iff_left image).mp dvd)
  refine ⟨left,right,fun d da db => (trueGcd.greatest d da db).trans ?_⟩
  rw [eh]; exact (associated_mul_unit_right _ _ hu).symm.dvd

/-- The primitive part G of the balanced reconstruction has image γ / c. -/
theorem digits (m : MonomialOrder σ) (prim : Primitive a) (far : Far (m.leadingCoeff a) x)
    (trueGcd : Greatest a b g) (images : Greatest (atPoint x a) (atPoint x b) γ)
    (nonzero : atPoint x a ≠ 0) (left : G ∣ a) (right : G ∣ b)
    (recover : γ = C c * atPoint x G) (size : 2*|c| ≤ x) : Greatest a b G := by
  have nz := ne_zero_of_dvd_ne_zero nonzero images.left
  rw [recover] at nz
  apply accepted m (by intro z; simp [z] at nonzero) prim far trueGcd left right
    (by intro z; simp [z] at nz) size (right_ne_zero_of_mul nz)
  rw [← recover]; exact images.greatest _ (map_dvd _ trueGcd.left) (map_dvd _ trueGcd.right)

theorem Greatest.swap {R : Type} [CommRing R] {u v w : R} (h : Greatest u v w) : Greatest v u w :=
  ⟨h.right,h.left,fun d x y => h.greatest d y x⟩

/-- The point can be chosen using the smaller bound, independently of the
    side from which the cofactor was reconstructed. -/
theorem either_side (m : MonomialOrder σ) (pa : Primitive a) (pb : Primitive b)
    (far : Far (m.leadingCoeff a) x ∨ Far (m.leadingCoeff b) x)
    (t : Greatest a b g) (im : Greatest (atPoint x a) (atPoint x b) γ)
    (nz : atPoint x a ≠ 0) (nb : atPoint x b ≠ 0) (left : G ∣ a) (right : G ∣ b)
    (recover : γ = C c * atPoint x G) (size : 2*|c| ≤ x) : Greatest a b G := by
  rcases far with fa|fb
  · exact digits m pa fa t im nz left right recover size
  · exact (digits m pb fb t.swap im.swap nb right left recover size).swap

/-- The magnitude of the discarded content is bounded by any nonzero digit. -/
theorem balanced_content {H : P σ} (nz : H ≠ 0) (factor : H = C (Polynomial.C c) * G)
    (balanced : ∀ d i, 2 * |(H.coeff d).coeff i| ≤ x) : 2 * |c| ≤ x := by
  obtain ⟨d,i,ne⟩ : ∃ d i, (H.coeff d).coeff i ≠ 0 := by
    by_contra! z; apply nz; ext d i; simp [z]
  have dv : c ∣ (H.coeff d).coeff i := by
    rw [factor,coeff_C_mul,Polynomial.coeff_C_mul]; exact dvd_mul_right _ _
  have l := Int.le_of_dvd (abs_pos.mpr ne) (by simpa using dv : |c| ∣ |(H.coeff d).coeff i|)
  exact (mul_le_mul_of_nonneg_left l (by decide : (0:ℤ) ≤ 2)).trans (balanced d i)

theorem balanced_recovery (m : MonomialOrder σ) (pa : Primitive a) (pb : Primitive b)
    (far : Far (m.leadingCoeff a) x ∨ Far (m.leadingCoeff b) x)
    (t : Greatest a b g) (im : Greatest (atPoint x a) (atPoint x b) γ)
    (na : atPoint x a ≠ 0) (nb : atPoint x b ≠ 0) (left : G ∣ a) (right : G ∣ b)
    (H : P σ) (recover : atPoint x H = γ) (factor : H = C (Polynomial.C c) * G)
    (balanced : ∀ d i, 2 * |(H.coeff d).coeff i| ≤ x) : Greatest a b G := by
  have nz : H ≠ 0 := by
    intro z; apply ne_zero_of_dvd_ne_zero na im.left; rw [← recover,z,map_zero]
  apply either_side m pa pb far t im na nb left right (c := c) _ (balanced_content nz factor balanced)
  rw [← recover,factor,map_mul,map_C]; simp

/-- Cancel the nonzero image cofactor A in a(ξ) = G(ξ) A = γ A. -/
theorem cofactor (m : MonomialOrder σ) (pa : Primitive a) (pb : Primitive b)
    (far : Far (m.leadingCoeff a) x ∨ Far (m.leadingCoeff b) x)
    (t : Greatest a b g) (im : Greatest (atPoint x a) (atPoint x b) γ)
    (na : atPoint x a ≠ 0) (nb : atPoint x b ≠ 0) (right : G ∣ b) (H : P σ) (left : a = G*H)
    (recover : atPoint x H = A) (image : atPoint x a = γ*A) (size : 2 ≤ x) : Greatest a b G := by
  have e := congrArg (atPoint x) left
  rw [map_mul,recover,image] at e
  have nz := na; rw [image] at nz
  have eq := mul_right_cancel₀ (right_ne_zero_of_mul nz) e
  exact either_side m pa pb far t im na nb ⟨H,left⟩ right (c := 1) (by simpa) (by simpa)
end Cedar.Theory
