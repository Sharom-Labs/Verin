module
public import Verin.Verified.Atan.Alternating
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Atan
open Enclosure Exp Real Trig inverse_tangent

set_option maxHeartbeats 1600000 in
theorem alt_loop (p q : M) (buf : Words) (w n : U64) (neg : Bool) (run : Exec) (hr : ready (some run))
    (small : w.val ≤ limit) (ln : n.val ≤ 2*limit) (l : count p = (w.val+4)/64+1) (lq : count q = count p)
    {z : ℝ} (hz : |z| ≤ 1/4) (ep : (number p:ℝ) = 2^w.val*|z|) (hn : neg = decide (z < 0))
    (eq : number q = number p * number p / 2^w.val)
    (tailBound : |2^w.val*atanSum |z| n.val-2^w.val*(arctan |z|)| ≤ 1) :
    alternating_sum p q buf w n neg run ⦃ success (fun v => Approx w.val (arctan z) v.2.val v.1 ∧ v.2.val ≤ 8*limit+1) ⦄ := by
  have lim := limit_eq; have sp := space
  have sq : (number p:ℝ)*number p/2^w.val = 2^w.val*|z|^2 := by rw [ep]; field_simp
  have hq := floor_error (number p*number p) (2^w.val) (by positivity)
  rw [← eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sq] at hq
  have lo : (number q:ℝ) ≤ 2^w.val*|z|^2 := by
    rw [← sq,le_div_iff₀ (by positivity),eq]; exact_mod_cast Nat.div_mul_le_self _ _
  unfold alternating_sum alternating_sum_loop
  apply spec_bind (Exp.width w (by omega)); intro m hm
  apply spec_bind (empty m); rintro u ⟨lu,eu⟩
  apply spec_bind (init m); rintro sum ⟨ls,es⟩
  apply loop.spec_decr_nat (fun (_,_,_,_,j) => n.val-j.val) (fun (a,_,b,c,j) =>
    j.val ≤ n.val ∧ count a = count p ∧ count b = count p ∧ Sized (count p) c ∧
    |(number a:ℝ)-2^w.val*|z|^(2*j.val+1)| ≤ 3 ∧ |orientZ neg (difference c)-2^w.val*atanSum |z| j.val| ≤ 4*j.val)
  · rintro ⟨a,f,b,c,j⟩ ⟨le,la,lb,lc,ea,ec⟩; simp only [alternating_sum_loop.body]; split
    · have lt : j.val < n.val := by scalar_tac
      simp only [check_ok run hr,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,limbs.Magnitude.divide_from]
      step as ⟨i,hi⟩; step as ⟨d,hd⟩
      apply spec_bind (assign b a (by omega)); intro y ey; subst y
      apply spec_bind (divide_spec a d (by omega)); rintro t ⟨lt',et⟩
      step as ⟨g,hg⟩
      mut_ok (Exp.accumulate c t (decide (g = 1#u64) != neg) lc (by omega)) with v hv
      apply spec_bind (multiply_shift_spec a q w f (by omega) (by omega)); rintro ⟨r,y,buf'⟩ hy
      cases r with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok _ =>
        obtain ⟨ly,ey⟩ := hy rfl; simp only at ly ey; simp
        step as ⟨k,hk⟩
        refine ⟨by omega,by omega,by omega,hv.1,?_,?_,by omega⟩ <;> rw [hk]
        · exact Log.next_power (abs_nonneg _) hz hq lo ea ey
        · apply next_alt ec ea; rw [hv.2,et,hd,hi,show decide (g = 1#u64) = decide (j.val%2=1) by scalar_tac]
    · have ej : j.val = n.val := by scalar_tac
      rw [ej] at ec
      apply spec_bind (total c lc (by omega)); rintro v ⟨hv,ev,_⟩
      step as ⟨i,hi⟩; step as ⟨e,he⟩
      simp only [success_ok]; refine ⟨⟨hv,?_⟩,by omega⟩
      rw [ev,he,hi]; push_cast; exact result_alt ec tailBound hn
  · rw [hm,← l] at ls; simp [ep,atanSum,lu,hm,l,es,orientZ]; simpa [l] using ls

theorem alternating_spec (z : Integer) (hz : valid z) (w : U64) (hw : w.val ≤ limit) (pw : 8 ≤ w.val)
    (small : |Exp.reduced z w.val| ≤ 1/4) (run : Exec) (hr : ready (some run)) :
    alternating z w run
    ⦃ success (fun v => Approx w.val (arctan (Exp.reduced z w.val)) v.2.val v.1 ∧ v.2.val ≤ 8*limit+1) ⦄ := by
  have lim := limit_eq; have sp := space
  simp only [alternating,zero_eq _ hz,bind_ok,decide_eq_true_eq]
  split
  · rename_i eq; simp [Integer.ZERO,Integer.small]; exact ⟨trivial,by unfold Exp.reduced; rw [eq]; simp [value]⟩
  have fit : (value z).natAbs < 2^(w.val-1) := by
    have u := small; rw [Exp.reduced,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^w.val),div_le_iff₀ (by positivity)] at u
    rw [show w.val = w.val-1+1 by omega,pow_succ] at u
    have t : ((value z).natAbs:ℝ) < 2^(w.val-1) := by
      rw [Nat.cast_natAbs,Int.cast_abs]; linarith [show (0:ℝ)<2^(w.val-1) by positivity]
    exact_mod_cast t
  have sz := bits_le hz fit
  have len : fixed.bits z ⦃ b => Span (value z).natAbs b.val ⦄ := length _ hz (by unfold workspace; omega)
  cases e : fixed.bits z <;> simp [e] at len
  rename_i b; have lt := len.le fit
  simp only [bind_ok]; step as ⟨d,hd⟩; step as ⟨i,hi⟩; step as ⟨j,hj⟩; step as ⟨n,hn⟩
  have ns : n.val ≤ 2*limit := by have := Nat.div_le_self i.val d.val; omega
  have st : w.val+1 ≤ d.val*(2*n.val+1) := by rw [hn,hj,hi]; exact Log.stop (by omega)
  have tailBound  := tail_alt (abs_nonneg _) small (b := d.val) (by
    rw [hd]; simpa using small_u (x := z) (w := w.val) (s := 0) len.1 (by omega)) st
  apply spec_bind (Exp.width w (by omega)); intro m hm
  take_ok (from_int z hz (has_room (by omega)) m) with a ha
  simp only [limbs.Magnitude.Insts.CoreCloneClone.clone,Aeneas.Std.bind_assoc]
  apply spec_bind (clone_spec _); rintro v rfl; simp only [bind_ok]
  have la := ha.1
  apply spec_bind (multiply_shift_spec a a w _ rfl (by omega)); rintro ⟨r,q,p⟩ h; cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok _ =>
    obtain ⟨lq,eq⟩ := h rfl; simp only at lq eq
    simp [negative_eq z hz]
    apply alt_loop a q p w n _ run hr hw ns (by omega) lq small _ _ eq tailBound
    · simp [Exp.reduced,abs_div,ha.2]; field_simp
    · simp [Exp.reduced,div_lt_iff₀ (by positivity : (0:ℝ)<2^w.val)]
end Verin.Verified.Atan
