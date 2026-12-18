module
public import Verin.Verified.Poly.Accumulation
@[expose] public section
open Aeneas Std Result WP Polynomial verin_polynomials univariate.modular verin_number_theory.modular
namespace Verin.Verified.Poly

theorem checkInterval : arithmetic.PRODUCTS_PER_CHECK ⦃ x => x.val = 65536 ⦄ := by
  unfold arithmetic.PRODUCTS_PER_CHECK
  have := System.Platform.numBits_eq
  step as ⟨x,hx⟩ <;> simp_all <;> try omega
  rw [Nat.mod_eq_of_lt (by rw [Usize.size_def,Usize.numBits_eq]; rcases System.Platform.numBits_eq with h|h <;> simp [h])]

theorem firstIndex (i : Usize) (v : Vec U64) : (if i > v.len then i - v.len else ok 0#usize)
    ⦃ j => j.val = i.val-v.val.length ⦄ := by
  split
  · step as ⟨j,hj⟩; scalar_tac
  · simp; scalar_tac

theorem lastIndex (k : Usize) (v : Vec U64) (p : 0 < v.val.length) :
    (if k < v.len then ok k else v.len - 1#usize) ⦃ j => j.val+1 = min (k.val+1) v.val.length ⦄ := by
  split
  · simp; scalar_tac
  · step as ⟨j,hj⟩; scalar_tac

set_option maxHeartbeats 700000 in
theorem modLoop (m : M) (x y : Vec U64) (pos : 0 < modulus m) (px : 0 < x.val.length)
    (sz : x.val.length+65536 ≤ Usize.max) (run : Exec) (hr : ready (some run))
    (w : U128) (ew : w.val = modulus m) (l : Usize) (el : l.val = x.val.length+y.val.length-1) :
    arithmetic.ModularPolynomial.multiply_loop0 m x y run w l (alloc.vec.Vec.with_capacity U64 l) 0#usize 0#usize
      ⦃ success (mRep m (dense (residue m) x.val * dense (residue m) y.val)) ⦄ := by
  have check : verin_arithmetic.verin_execution.run.Run.check run = ok (.Ok ()) := hr
  unfold arithmetic.ModularPolynomial.multiply_loop0
  apply loop.spec_decr_nat (fun (_,_,k) => l.val-k.val) (fun (v,c,k) => k.val ≤ l.val ∧ c.val < 65536 ∧
    Builds (reduced m) (residue m) (dense (residue m) x.val * dense (residue m) y.val) v.val k.val)
  · rintro ⟨v,c,k⟩ ⟨le,hc,b⟩
    have := b.size
    simp only [arithmetic.ModularPolynomial.multiply_loop0.body]
    split
    · have lt : k.val < l.val := by scalar_tac
      step as ⟨i,hi⟩
      apply spec_bind (firstIndex i y); intro j hj
      apply spec_bind (lastIndex k x px); intro last hl
      apply spec_bind (diagonalLoop x y m pos w ew c k j last hc sz (by omega) hl)
      rintro ⟨c',s⟩ hs
      have pw : 0 < w.val := by omega
      step as ⟨u,hu⟩
      have ub : u.val < modulus m := by rw [hu,ew]; exact Nat.mod_lt _ pos
      step as ⟨a,ha⟩
      have ea : a.val = u.val := by rw [ha,narrow _ (by unfold modulus at ub; scalar_tac)]
      have next := b.push (a := a) (by unfold reduced; omega) (by
        unfold residue; rw [ea,hu,ew,ZMod.natCast_mod]; exact hs)
      step as ⟨v',hv⟩
      apply spec_bind checkInterval; intro interval ei
      simp [check,core.result.Result.Insts.CoreOpsTry.branch]
      split <;> step as ⟨k',hk⟩
      all_goals exact ⟨by omega,by scalar_tac,by rw [hv,hk]; exact next,by omega⟩
    · have eq : k.val = l.val := by scalar_tac
      have e := b.finish (by intro i hi; exact productOutside _ _ _ i (by omega))
      apply spec_bind (mScan m v b.2.1); intro d cut
      apply spec_bind (shrink _ _ core.clone.CloneU64 0#u64 rfl v b.2.1 d cut)
      rintro u ⟨hu,t,eu⟩
      apply spec_bind (mRaw m u hu t); intro z hz
      simp only [spec_ok]; exact ⟨z,rfl,by rw [eu,e] at hz; exact hz⟩
  · exact ⟨Nat.zero_le _,by decide,start _ _ _⟩

theorem mMultiply (x y : MP) (m : M) (pos : 0 < modulus m) (ex : x.modulus = m) (ey : y.modulus = m)
    (sz : x.coefficients.val.length+65536 ≤ Usize.max)
    (sum : x.coefficients.val.length+y.coefficients.val.length ≤ Usize.max) (run : Exec) (hr : ready (some run)) :
    arithmetic.ModularPolynomial.multiply x y run ⦃ success (mRep m (mVal m x * mVal m y)) ⦄ := by
  have check : verin_arithmetic.verin_execution.run.Run.check run = ok (.Ok ()) := hr
  simp [arithmetic.ModularPolynomial.multiply,arithmetic.ModularPolynomial.check_modulus,
    Modulus.Insts.CoreCmpPartialEqModulus.eq,ex,ey,core.result.Result.Insts.CoreOpsTry.branch,
    alloc.vec.Vec.is_empty,check,Modulus.impl.value,lift]
  split
  · rename_i e; simp [ModularPolynomial.zero,success,mRep,mVal,Fits,trimmed,e,dense,part]
  split
  · rename_i e; simp [ModularPolynomial.zero,success,mRep,mVal,Fits,trimmed,e,dense,part]
  rename_i nx ny
  have px := List.length_pos_iff.mpr nx
  step as ⟨u,hu⟩; step as ⟨l,hl⟩
  exact modLoop m _ _ pos px sz run hr _ (widen _) l (by scalar_tac)

end Verin.Verified.Poly
