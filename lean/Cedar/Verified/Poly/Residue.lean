module
public import Cedar.Verified.Poly.Divide
public import Mathlib.Data.ZMod.Basic
@[expose] public section
open Aeneas Std Result WP Polynomial cedar_polynomials univariate.modular cedar_number_theory.modular
namespace Cedar.Verified.Poly

abbrev MP := ModularPolynomial
abbrev M := Modulus
abbrev modulus (m : M) := m.value.val

def reduced (m : M) (x : U64) := x.val < modulus m

def residue (m : M) (x : U64) : ZMod (modulus m) := x.val
noncomputable def mVal (m : M) (x : MP) := dense (residue m) x.coefficients.val

def mRep (m : M) (p : (ZMod (modulus m))[X]) (x : MP) := x.modulus = m ∧
  Fits (reduced m) x.coefficients.val ∧ trimmed (residue m) x.coefficients.val ∧ mVal m x = p

theorem narrow (x : U128) (h : x.val < 2^64) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h

theorem modAdd (m : M) (x y : U64) (hx : reduced m x) (hy : reduced m y) :
    Modulus.add m x y ⦃ z => reduced m z ∧ residue m z = residue m x + residue m y ⦄ := by
  unfold reduced modulus at *
  unfold Modulus.add
  step as ⟨u,hu⟩; step as ⟨v,hv⟩; step as ⟨s,hs⟩; step as ⟨p,hp⟩
  split
  · step as ⟨q,hq⟩; step as ⟨r,hr⟩
    have e : r.val + modulus m = x.val + y.val := by unfold modulus; scalar_tac
    have lt : r.val < m.value.val := by scalar_tac
    simp only [residue,narrow r (by scalar_tac)]
    refine ⟨lt,?_⟩
    have h := congrArg (fun i : Nat => (i : ZMod (modulus m))) e
    simpa [ZMod.natCast_self] using h
  · simp only [spec_ok,residue,narrow s (by scalar_tac)]
    exact ⟨by scalar_tac,by rw [show s.val = x.val+y.val by scalar_tac,Nat.cast_add]⟩

theorem residue_zero (m : M) (x : U64) (h : reduced m x) : residue m x = 0 ↔ x = 0#u64 := by
  constructor
  · intro e; apply UScalar.eq_of_val_eq
    have v : (residue m x).val = x.val := ZMod.val_natCast_of_lt h
    rw [e,ZMod.val_zero] at v; exact v.symm
  · rintro rfl; simp [residue]

theorem mScan (m : M) (v : Vec U64) (h : Fits (reduced m) v.val) :
    univariate.modular.normalized_length v.deref ⦃ Cut (residue m) v.val ⦄ := by
  have hv : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  have hf : Fits (reduced m) v.deref.val := by rwa [hv]
  rw [← hv]
  simpa only [univariate.modular.normalized_length,univariate.modular.normalized_length_loop,
    univariate.modular.normalized_length_loop.body,bind_ok,decide_eq_true_eq] using scan (residue m) (fun x => ok (decide (x = 0#u64))) v.deref
    (fun i hi => by simp [residue_zero _ _ (hf i hi)])

theorem mRaw (m : M) (v : Vec U64) (h : Fits (reduced m) v.val) (t : trimmed (residue m) v.val) :
    ModularPolynomial.from_normalized m v ⦃ mRep m (dense (residue m) v.val) ⦄ := by
  unfold ModularPolynomial.from_normalized; dsimp only
  apply spec_bind (mScan m v h)
  intro n cut; rw [show n = v.len from UScalar.eq_of_val_eq (cut.full t)]; simp [massert]
  exact ⟨rfl,h,t,rfl⟩

theorem mCoeff (m : M) (pos : 0 < modulus m) (x : MP) (hx : Fits (reduced m) x.coefficients.val) (i : Usize) :
    ModularPolynomial.coefficient x i ⦃ a => reduced m a ∧ residue m a = (mVal m x).coeff i.val ⦄ := by
  unfold ModularPolynomial.coefficient; dsimp only; split
  · have lt : i.val < x.coefficients.val.length := by scalar_tac
    step as ⟨a,ha⟩; subst a; exact ⟨hx _ lt,(inside _ _ _ lt).symm⟩
  · have le : x.coefficients.val.length ≤ i.val := by scalar_tac
    simp only [spec_ok]; exact ⟨pos,by simp [mVal,outside _ _ _ le,residue]⟩

end Cedar.Verified.Poly
