module
public import Verin.Verified.Poly.Diagonal
@[expose] public section
open Aeneas Std Result WP Polynomial verin_polynomials univariate.modular
namespace Verin.Verified.Poly

theorem accumulateMod (m : M) (w s p : U128) (pos : 0 < modulus m) (ew : w.val = modulus m)
    (hp : p.val+2^64 ≤ U128.max) :
    (do let t ← core.num.U128.MAX - p
        let u ← if s > t then s % w else ok s
        u + p) ⦃ z => (z.val : ZMod (modulus m)) = (s.val : ZMod (modulus m)) + p.val ⦄ := by
  rw [← ew]; exact accumulate w s p (by omega) (by rw [ew]; unfold modulus; scalar_tac) hp

set_option maxHeartbeats 600000 in
theorem diagonalLoop (x y : Vec U64) (m : M) (pos : 0 < modulus m) (w : U128) (ew : w.val = modulus m)
    (c k first last : Usize) (hc : c.val < 65536) (sz : x.val.length+65536 ≤ Usize.max)
    (lo : first.val = k.val+1-y.val.length) (hi : last.val+1 = min (k.val+1) x.val.length) :
    arithmetic.ModularPolynomial.multiply_loop0_loop0 x y w c k first last 0#u128
      ⦃ out => (out.2.val : ZMod (modulus m)) = (dense (residue m) x.val * dense (residue m) y.val).coeff k.val ⦄ := by
  unfold arithmetic.ModularPolynomial.multiply_loop0_loop0
  apply loop.spec_decr_nat (fun (_,i,_) => last.val+1-i.val) (fun (count,i,s) =>
    count.val < 65536+i.val ∧ first.val ≤ i.val ∧
      (s.val : ZMod (modulus m)) = diagonal (residue m) x.val y.val k.val i.val)
  · rintro ⟨count,i,s⟩ ⟨bound,le,e⟩
    simp only [arithmetic.ModularPolynomial.multiply_loop0_loop0.body]
    split
    · have lt : i.val ≤ last.val := by scalar_tac
      have ia : i.val < x.val.length := by omega
      have ib : k.val-i.val < y.val.length := by omega
      step as ⟨a,ha⟩
      step as ⟨u,hu⟩
      step as ⟨j,hj⟩
      step as ⟨b,hb⟩
      step as ⟨v,hv⟩
      have room : u.val*v.val+2^64 ≤ U128.max := by rw [hu,hv,widen,widen]; exact accRoom a b
      step as ⟨p,hp⟩
      rw [← Aeneas.Std.bind_assoc (x := core.num.U128.MAX - p), ← Aeneas.Std.bind_assoc,Aeneas.Std.bind_assoc (x := core.num.U128.MAX - p)]
      apply spec_bind (accumulateMod m w s p pos ew (by omega))
      intro t et
      step as ⟨l,hl⟩; step as ⟨d,hd⟩
      refine ⟨by omega,by omega,?_,by omega⟩
      rw [hl,diagonal_step _ _ _ _ _ ia (by omega) ib,et,e,hp,hu,hv,widen,widen,Nat.cast_mul]
      simp [residue,ha,hb,hj]
    · simp only [spec_ok]; exact e.trans (diagonal_end _ _ _ _ _ (by scalar_tac))
  · dsimp only; exact ⟨by omega,le_rfl,by rw [lo,diagonal_start]; simp⟩

end Verin.Verified.Poly
