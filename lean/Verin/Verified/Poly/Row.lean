module
public import Verin.Verified.Poly.Unary
@[expose] public section
open Aeneas Std Result WP Polynomial verin_polynomials.univariate
namespace Verin.Verified.Poly

theorem zRow (t : Buf Z) (o : Usize) (a : Z) (r : Buf Z) (run : Exec) (hr : ready (some run))
    {k n m : Nat} (ht : Fits (ZB k) t.val) (ha : ZB n a) (hrw : Fits (ZB m) r.val)
    (cap : workspace (k+(n+m)+1)) (sz : o.val+r.val.length ≤ t.val.length) :
    integer.rows.add_scaled_row t o a r run ⦃ out => out.1 = .Ok () ∧ out.2.val.length = t.val.length ∧
      Fits (ZB (k+(n+m)+1)) out.2.val ∧ dense value out.2.val =
        dense value t.val + C (value a) * X^o.val * dense value r.val ⦄ := by
  unfold integer.rows.add_scaled_row integer.rows.add_scaled_row_loop
  apply loop.spec_decr_nat (fun (_,j) => r.val.length-j.val) (fun (s,j) =>
    j.val ≤ r.val.length ∧ s.val.length = t.val.length ∧ Fits (ZB (k+(n+m)+1)) s.val ∧
    (∀ i, ∀ hi : i < s.val.length, o.val+j.val ≤ i → ZB k s.val[i]) ∧
    dense value s.val = dense value t.val + C (value a) * X^o.val * part value r.val j.val)
  · rintro ⟨s,j⟩ ⟨le,len,h,rest,e⟩
    simp only [integer.rows.add_scaled_row_loop.body]
    split
    · have lt : j.val < r.val.length := by scalar_tac
      step as ⟨b,hb⟩; subst b
      apply spec_bind (zTimes ha (hrw _ lt) run hr (cap.down (by omega)))
      rintro _ ⟨p,rfl,hp,ep⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨i,hi⟩
      step as ⟨x,hx⟩; subst x
      apply spec_bind (zPlus (rest i.val (by omega) (by omega)) hp cap)
      rintro y ⟨hy,ey⟩
      step as ⟨old,back,hold,hback⟩
      subst old back
      step as ⟨w,hw⟩; step as ⟨l,hl⟩
      have ew : w.val = s.val.set i.val y := by simp [hw]
      rw [ew,hl]
      refine ⟨by omega,by simp [len],h.set _ hy,?_,?_,by omega⟩
      · intro d hd ge; rw [List.getElem_set_ne (by omega)]; exact rest _ _ (by omega)
      · rw [dense_set _ _ _ _ (by omega),ey,ep,e,add_sub_cancel_left,hi,part,pow_add]
        simp [atD,lt]; ring
    · have eq : j.val = r.val.length := by scalar_tac
      simp only [spec_ok]; exact ⟨trivial,len,h,by rwa [eq] at e⟩
  · exact ⟨Nat.zero_le _,rfl,ht.mono (fun _ h => zGrow h (by omega)),fun i hi _ => ht i hi,by simp [part]⟩

theorem qRow (t : Buf Q) (o : Usize) (a : Q) (r : Buf Q) (run : Exec) (hr : ready (some run))
    {k n m : Nat} (ht : Fits (QB k) t.val) (ha : QB n a) (hrw : Fits (QB m) r.val)
    (cap : workspace (k+(n+m)+1)) (sz : o.val+r.val.length ≤ t.val.length) :
    rational.rows.add_scaled_row t o a r run ⦃ out => out.1 = .Ok () ∧ out.2.val.length = t.val.length ∧
      Fits (QB (k+(n+m)+1)) out.2.val ∧ dense ratValue out.2.val =
        dense ratValue t.val + C (ratValue a) * X^o.val * dense ratValue r.val ⦄ := by
  unfold rational.rows.add_scaled_row rational.rows.add_scaled_row_loop
  apply loop.spec_decr_nat (fun (_,j) => r.val.length-j.val) (fun (s,j) =>
    j.val ≤ r.val.length ∧ s.val.length = t.val.length ∧ Fits (QB (k+(n+m)+1)) s.val ∧
    (∀ i, ∀ hi : i < s.val.length, o.val+j.val ≤ i → QB k s.val[i]) ∧
    dense ratValue s.val = dense ratValue t.val + C (ratValue a) * X^o.val * part ratValue r.val j.val)
  · rintro ⟨s,j⟩ ⟨le,len,h,rest,e⟩
    simp only [rational.rows.add_scaled_row_loop.body]
    split
    · have lt : j.val < r.val.length := by scalar_tac
      step as ⟨b,hb⟩; subst b
      apply spec_bind (qTimes ha (hrw _ lt) run hr (cap.down (by omega)))
      rintro _ ⟨p,rfl,hp,ep⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨i,hi⟩
      step as ⟨x,hx⟩; subst x
      apply spec_bind (qPlus (rest i.val (by omega) (by omega)) hp run hr cap)
      rintro _ ⟨y,rfl,hy,ey⟩
      step as ⟨old,back,hold,hback⟩
      subst old back
      step as ⟨w,hw⟩; step as ⟨l,hl⟩
      have ew : w.val = s.val.set i.val y := by simp [hw]
      rw [ew,hl]
      refine ⟨by omega,by simp [len],h.set _ hy,?_,?_,by omega⟩
      · intro d hd ge; rw [List.getElem_set_ne (by omega)]; exact rest _ _ (by omega)
      · rw [dense_set _ _ _ _ (by omega),ey,ep,e,add_sub_cancel_left,hi,part,pow_add]
        simp [atD,lt]; ring
    · have eq : j.val = r.val.length := by scalar_tac
      simp only [spec_ok]; exact ⟨trivial,len,h,by rwa [eq] at e⟩
  · exact ⟨Nat.zero_le _,rfl,ht.mono (fun _ h => qGrow h (by omega)),fun i hi _ => ht i hi,by simp [part]⟩

end Verin.Verified.Poly
