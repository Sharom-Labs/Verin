module
public import Cedar.Verified.Poly.Invariant
@[expose] public section
open Aeneas Std Result WP Polynomial cedar_polynomials.univariate
namespace Cedar.Verified.Poly

theorem zLoop (r q : Vec Z) (l : Usize) (b : ZP) (y : Z) (run : Exec) (hr : ready (some run))
    {n m d : Nat} (fr : Fits (ZB n) r.val) (eq : q.val = List.replicate l.val z0)
    (fb : Fits (ZB m) b.coefficients.val) (hy : ZB m y) (ey : value y = (zVal b).coeff d) (unit : value y = 1 ∨ value y = -1)
    (lb : b.coefficients.val.length = d+1) (db : (zVal b).degree = d) (lr : r.val.length = l.val+d)
    (cap : workspace (allowance n m l.val)) :
    integer.division.long_division_loop z0 b false run y r q l
    ⦃ success (DividesWith zValid zVal (C (1 : ℤ)^l.val * dense value r.val) (zVal b)) ⦄ := by
  unfold integer.division.long_division_loop
  apply loop.spec_decr_nat (fun (_,_,i) => i.val) (fun (u,v,i) =>
    Inv ZB value (dense value r.val) (zVal b) (1 : ℤ) n m d l.val i.val u v)
  · rintro ⟨u,v,i⟩ h; dsimp only at h
    simp only [integer.division.long_division_loop.body]
    split
    · step as ⟨j,hj⟩
      have e : i.val = j.val+1 := by omega
      rw [e] at h
      have := h.time; have := h.lr; have := h.lq
      simp [lift,alloc.vec.Vec.deref_mut]
      apply spec_bind (zEliminate u.slice v.slice j b y run hr h.fr h.fq fb hy ey unit lb
        (by change _ < u.val.length; omega) (by change _ < v.val.length; omega) (h.room cap) h.stage)
      rintro ⟨_,s,t⟩ ⟨rfl,ls,lt,hs,ht,st⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      exact ⟨h.advance (u := s) (v := t) ls lt hs ht (by simpa using st),by omega⟩
    · have e : i.val = 0 := by scalar_tac
      rw [e] at h
      apply spec_bind (zscan_vec u (zFits h.fr))
      intro len cut
      apply spec_bind (shrink value valid cedar_arithmetic.integer.Integer.Insts.CoreCloneClone z0 (integer_clone _) u (zFits h.fr) len cut)
      rintro w ⟨hw,tw,ew⟩
      apply spec_bind (zNew v (zFits h.fq))
      intro x hx
      apply spec_bind (zRaw w hw tw)
      intro a ha
      rw [ew] at ha
      simp only [spec_ok]; exact ⟨(x,a),rfl,h.finish db hx ha⟩
  · exact initial (fun _ h => zGrow h (by omega)) z0 (zNil _) rfl lr fr eq

theorem qLoop (r q : Vec Q) (l : Usize) (b : QP) (y : Q) (run : Exec) (hr : ready (some run))
    {n m d : Nat} (fr : Fits (QB n) r.val) (eq : q.val = List.replicate l.val q0)
    (fb : Fits (QB m) b.coefficients.val) (hy : QB m y) (ey : ratValue y * (qVal b).coeff d = 1)
    (lb : b.coefficients.val.length = d+1) (db : (qVal b).degree = d) (lr : r.val.length = l.val+d)
    (cap : workspace (allowance n m l.val)) :
    rational.division.RationalPolynomial.divide_with_remainder_loop q0 b run y r q l
    ⦃ success (DividesWith qValid qVal (C (1 : ℚ)^l.val * dense ratValue r.val) (qVal b)) ⦄ := by
  unfold rational.division.RationalPolynomial.divide_with_remainder_loop
  apply loop.spec_decr_nat (fun (_,_,i) => i.val) (fun (u,v,i) =>
    Inv QB ratValue (dense ratValue r.val) (qVal b) (1 : ℚ) n m d l.val i.val u v)
  · rintro ⟨u,v,i⟩ h; dsimp only at h
    simp only [rational.division.RationalPolynomial.divide_with_remainder_loop.body]
    split
    · step as ⟨j,hj⟩
      have e : i.val = j.val+1 := by omega
      rw [e] at h
      have := h.time; have := h.lr; have := h.lq
      simp [lift,alloc.vec.Vec.deref_mut]
      apply spec_bind (qEliminate u.slice v.slice j b y run hr h.fr h.fq fb hy ey lb
        (by change _ < u.val.length; omega) (by change _ < v.val.length; omega) (h.room cap) h.stage)
      rintro ⟨_,s,t⟩ ⟨rfl,ls,lt,hs,ht,st⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      exact ⟨h.advance (u := s) (v := t) ls lt hs ht (by simpa using st),by omega⟩
    · have e : i.val = 0 := by scalar_tac
      rw [e] at h
      apply spec_bind (qscan_vec u (qFits h.fr))
      intro len cut
      apply spec_bind (shrink ratValue Normal cedar_arithmetic.rational.Rational.Insts.CoreCloneClone q0 (qclone _) u (qFits h.fr) len cut)
      rintro w ⟨hw,tw,ew⟩
      apply spec_bind (qNew v (qFits h.fq))
      intro x hx
      apply spec_bind (qRaw w hw tw)
      intro a ha
      rw [ew] at ha
      simp only [spec_ok]; exact ⟨(x,a),rfl,h.finish db hx ha⟩
  · exact initial (fun _ h => qGrow h (by omega)) q0 (qNil (by omega)) zero_normal.2 lr fr eq

theorem pseudoLoop (r q : Vec Z) (l : Usize) (b : ZP) (y : Z) (run : Exec) (hr : ready (some run))
    {n m d : Nat} (fr : Fits (ZB n) r.val) (eq : q.val = List.replicate l.val z0)
    (fb : Fits (ZB m) b.coefficients.val) (hy : ZB m y) (ey : value y = (zVal b).coeff d)
    (lb : b.coefficients.val.length = d+1) (db : (zVal b).degree = d) (lr : r.val.length = l.val+d)
    (cap : workspace (allowance n m l.val)) :
    integer.division.IntegerPolynomial.pseudo_divide_loop b run y r q l
    ⦃ success (DividesWith zValid zVal (C (value y)^l.val * dense value r.val) (zVal b)) ⦄ := by
  unfold integer.division.IntegerPolynomial.pseudo_divide_loop
  apply loop.spec_decr_nat (fun (_,_,i) => i.val) (fun (u,v,i) =>
    Inv ZB value (dense value r.val) (zVal b) (value y) n m d l.val i.val u v)
  · rintro ⟨u,v,i⟩ h; dsimp only at h
    simp only [integer.division.IntegerPolynomial.pseudo_divide_loop.body]
    split
    · step as ⟨j,hj⟩
      have e : i.val = j.val+1 := by omega
      rw [e] at h
      have := h.time; have := h.lr; have := h.lq
      simp [lift,alloc.vec.Vec.deref_mut]
      apply spec_bind (zPseudoStep u.slice v.slice j b y run hr h.fr h.fq fb hy ey lb
        (by change _ < u.val.length; omega) (by change _ < v.val.length; omega) (h.room cap) h.stage)
      rintro ⟨_,s,t⟩ ⟨rfl,ls,lt,hs,ht,st⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      exact ⟨h.advance (u := s) (v := t) ls lt hs ht (by simpa using st),by omega⟩
    · have e : i.val = 0 := by scalar_tac
      rw [e] at h
      apply spec_bind (zNew v (zFits h.fq))
      intro x hx
      apply spec_bind (zNew u (zFits h.fr))
      intro a ha

      simp only [spec_ok]; exact ⟨(x,a),rfl,h.finish db hx ha⟩
  · exact initial (fun _ h => zGrow h (by omega)) z0 (zNil _) rfl lr fr eq

end Cedar.Verified.Poly
