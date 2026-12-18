module
public import Verin.Verified.Poly.Derivative
@[expose] public section
open Aeneas Std Result WP Polynomial verin_polynomials.univariate
namespace Verin.Verified.Poly

theorem zSubRow (t : Buf Z) (o : Usize) (a : Z) (r : Buf Z) (d : Usize) (run : Exec) (hr : ready (some run))
    {k n m : Nat} (ht : Fits (ZB k) t.val) (ha : ZB n a) (hrw : Fits (ZB m) r.val)
    (cap : workspace (k+(n+m)+1)) (hd : d.val ≤ r.val.length) (sz : o.val+d.val ≤ t.val.length) :
    integer.rows.subtract_scaled_row t o a r d run ⦃ out => out.1 = .Ok () ∧ out.2.val.length = t.val.length ∧
      Fits (ZB (k+(n+m)+1)) out.2.val ∧ dense value out.2.val =
        dense value t.val - C (value a) * X^o.val * part value r.val d.val ⦄ := by
  unfold integer.rows.subtract_scaled_row integer.rows.subtract_scaled_row_loop
  apply loop.spec_decr_nat (fun (_,j) => r.val.length-j.val) (fun (s,j) =>
    j.val ≤ d.val ∧ s.val.length = t.val.length ∧ Fits (ZB (k+(n+m)+1)) s.val ∧
    (∀ i, ∀ hi : i < s.val.length, o.val+j.val ≤ i → ZB k s.val[i]) ∧
    dense value s.val = dense value t.val - C (value a) * X^o.val * part value r.val j.val)
  · rintro ⟨s,j⟩ ⟨le,len,h,rest,e⟩
    simp only [integer.rows.subtract_scaled_row_loop.body]
    split
    · have jd : j.val < d.val := by scalar_tac
      have lt : j.val < r.val.length := by omega
      step as ⟨b,hb⟩; subst b
      apply spec_bind (zTimes ha (hrw _ lt) run hr (cap.down (by omega)))
      rintro _ ⟨p,rfl,hp,ep⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨i,hi⟩
      step as ⟨x,hx⟩; subst x
      apply spec_bind (zMinus (rest i.val (by omega) (by omega)) hp cap)
      rintro y ⟨hy,ey⟩
      step as ⟨old,back,hold,hback⟩
      subst old back
      step as ⟨w,hw⟩; step as ⟨l,hl⟩
      have ew : w.val = s.val.set i.val y := by simp [hw]
      rw [ew,hl]
      refine ⟨by omega,by simp [len],h.set _ hy,?_,?_,by omega⟩
      · intro d hd ge; rw [List.getElem_set_ne (by omega)]; exact rest _ _ (by omega)
      · rw [dense_set _ _ _ _ (by omega),ey,ep,e,show ∀ x y : ℤ, x-y-x = -y by intros; ring,hi,part,pow_add]
        simp [atD,lt]; ring
    · have eq : j.val = d.val := by scalar_tac
      simp only [spec_ok]; exact ⟨trivial,len,h,by rwa [eq] at e⟩
  · exact ⟨Nat.zero_le _,rfl,ht.mono (fun _ h => zGrow h (by omega)),fun i hi _ => ht i hi,by simp [part]⟩

theorem qSubRow (t : Buf Q) (o : Usize) (a : Q) (r : Buf Q) (d : Usize) (run : Exec) (hr : ready (some run))
    {k n m : Nat} (ht : Fits (QB k) t.val) (ha : QB n a) (hrw : Fits (QB m) r.val)
    (cap : workspace (k+(n+m)+1)) (hd : d.val ≤ r.val.length) (sz : o.val+d.val ≤ t.val.length) :
    rational.rows.subtract_scaled_row t o a r d run ⦃ out => out.1 = .Ok () ∧ out.2.val.length = t.val.length ∧
      Fits (QB (k+(n+m)+1)) out.2.val ∧ dense ratValue out.2.val =
        dense ratValue t.val - C (ratValue a) * X^o.val * part ratValue r.val d.val ⦄ := by
  unfold rational.rows.subtract_scaled_row rational.rows.subtract_scaled_row_loop
  apply loop.spec_decr_nat (fun (_,j) => r.val.length-j.val) (fun (s,j) =>
    j.val ≤ d.val ∧ s.val.length = t.val.length ∧ Fits (QB (k+(n+m)+1)) s.val ∧
    (∀ i, ∀ hi : i < s.val.length, o.val+j.val ≤ i → QB k s.val[i]) ∧
    dense ratValue s.val = dense ratValue t.val - C (ratValue a) * X^o.val * part ratValue r.val j.val)
  · rintro ⟨s,j⟩ ⟨le,len,h,rest,e⟩
    simp only [rational.rows.subtract_scaled_row_loop.body]
    split
    · have jd : j.val < d.val := by scalar_tac
      have lt : j.val < r.val.length := by omega
      step as ⟨b,hb⟩; subst b
      apply spec_bind (qTimes ha (hrw _ lt) run hr (cap.down (by omega)))
      rintro _ ⟨p,rfl,hp,ep⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨i,hi⟩
      step as ⟨x,hx⟩; subst x
      apply spec_bind (qMinus (rest i.val (by omega) (by omega)) hp run hr cap)
      rintro _ ⟨y,rfl,hy,ey⟩
      step as ⟨old,back,hold,hback⟩
      subst old back
      step as ⟨w,hw⟩; step as ⟨l,hl⟩
      have ew : w.val = s.val.set i.val y := by simp [hw]
      rw [ew,hl]
      refine ⟨by omega,by simp [len],h.set _ hy,?_,?_,by omega⟩
      · intro d hd ge; rw [List.getElem_set_ne (by omega)]; exact rest _ _ (by omega)
      · rw [dense_set _ _ _ _ (by omega),ey,ep,e,show ∀ x y : ℚ, x-y-x = -y by intros; ring,hi,part,pow_add]
        simp [atD,lt]; ring
    · have eq : j.val = d.val := by scalar_tac
      simp only [spec_ok]; exact ⟨trivial,len,h,by rwa [eq] at e⟩
  · exact ⟨Nat.zero_le _,rfl,ht.mono (fun _ h => qGrow h (by omega)),fun i hi _ => ht i hi,by simp [part]⟩


theorem scalePrefix (t : Buf Z) (d : Usize) (a : Z) (run : Exec) (hr : ready (some run))
    {k m : Nat} (ht : Fits (ZB k) t.val) (ha : ZB m a) (cap : workspace (k+m)) (sz : d.val ≤ t.val.length) :
    integer.rows.scale_prefix t d a run ⦃ out => out.1 = .Ok () ∧ out.2.val.length = t.val.length ∧
      Fits (ZB (k+m)) out.2.val ∧ dense value out.2.val =
        dense value t.val + (C (value a)-1) * part value t.val d.val ⦄ := by
  unfold integer.rows.scale_prefix integer.rows.scale_prefix_loop
  apply loop.spec_decr_nat (fun (_,j) => d.val-j.val) (fun (s,j) =>
    j.val ≤ d.val ∧ s.val.length = t.val.length ∧ Fits (ZB (k+m)) s.val ∧
    (∀ i, ∀ hi : i < s.val.length, ∀ hi' : i < t.val.length, j.val ≤ i → s.val[i] = t.val[i]) ∧
    dense value s.val = dense value t.val + (C (value a)-1) * part value t.val j.val)
  · rintro ⟨s,j⟩ ⟨le,len,h,rest,e⟩
    simp only [integer.rows.scale_prefix_loop.body]
    split
    · have lt : j.val < d.val := by scalar_tac
      step as ⟨b,hb⟩; rw [rest _ _ (by omega) le_rfl] at hb; subst b
      apply spec_bind (zTimes (ht _ (by omega)) ha run hr cap)
      rintro _ ⟨p,rfl,hp,ep⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨old,back,hold,hback⟩; subst old back
      step as ⟨w,hw⟩; step as ⟨l,hl⟩
      have ew : w.val = s.val.set j.val p := by simp [hw]
      rw [ew,hl]
      refine ⟨by omega,by simp [len],h.set _ hp,?_,?_,by omega⟩
      · intro i hi hi' ge; rw [List.getElem_set_ne (by omega)]; exact rest _ _ _ (by omega)
      · rw [dense_set _ _ _ _ (by omega),ep,e,part,rest _ _ (by omega) le_rfl]
        simp [atD,show j.val < t.val.length by omega]; ring
    · have eq : j.val = d.val := by scalar_tac
      simp only [spec_ok]; exact ⟨trivial,len,h,by rwa [eq] at e⟩
  · exact ⟨Nat.zero_le _,rfl,ht.mono (fun _ h => zGrow h (by omega)),fun _ _ _ _ => rfl,by simp [part]⟩

end Verin.Verified.Poly
