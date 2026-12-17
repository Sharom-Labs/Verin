module
public import Cedar.Verified.Trig.Reduction
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Trig
open Enclosure Exp Real

theorem zero_both : Both 0 (⟨.Small 0#i64⟩,⟨.Small 1#i64⟩,0#u64,0#u64) := by
  constructor <;> refine ⟨by decide,trivial,by decide,by simp [value]⟩

set_option maxHeartbeats 2400000 in
theorem point_spec {cache plan pick run} (env : Environment cache plan pick run) (hr : ready (some run))
    (m : D) (hm : Bounded m) (p : U64) :
    trigonometric.point cache plan pick m p run ⦃ success (Both (real m)) ⦄ := by
  have lim := limit_eq; have sp := space
  simp only [trigonometric.point,Enclosure.is_zero hm,bind_ok,decide_eq_true_eq,dyadic.Dyadic.impl.exponent]
  split
  · rename_i eq; rw [eq]; simp [Integer.ZERO,Integer.ONE,Integer.small,zero_both]
  split
  · simp
  have he : m.exponent.val ≤ 62 := by scalar_tac
  rename_i nz _
  have top_ok : balls.top m ⦃ _ => True ⦄ := by
    simp only [balls.top,Enclosure.is_zero hm,bind_ok,decide_eq_true_eq,nz,ite_false,
      dyadic.Dyadic.impl.exponent,dyadic.Dyadic.impl.mantissa]
    apply spec_bind (length _ hm.mant hm.cap); intro n hn
    have sn := hn.le hm.fit
    apply spec_bind (UScalar.hcast_inBounds_spec .I64 n (by scalar_tac)); intro j hj
    step as ⟨v,hv⟩
  apply spec_bind top_ok; intro i _; split
  · simp
  apply spec_bind (env.tuning m i p); rintro ⟨w,s⟩ _; simp
  split
  · simp
  split
  · simp
  split
  · simp
  have pw : 0 < w.val := by scalar_tac
  have hw : w.val ≤ 1048576 := by scalar_tac
  have hs : s.val ≤ 65 := by scalar_tac
  step as ⟨f,hf⟩; step as ⟨j,hj⟩
  take_ok (cached env j (by omega)) with l hl
  apply spec_bind (from_dyadic m hm f (by omega) (by omega)); intro x hx
  take_ok (env.proposal m i x l) with k _hk
  simp only [Integer.from_i64,Integer.small,bind_ok]
  let a : Integer := ⟨.Small k⟩
  have ka : limbs a ≤ 1 := by simp [limbs,a]; split <;> omega
  have ll := bits_le hl.good (hl.size (by norm_num))
  apply spec_bind (multiply_spec l a hl.good trivial run hr (by omega))
  rintro _ ⟨y,rfl,hy,ey⟩; simp only [bind_ok]
  have ly := product_limbs hy ey; have lx := hx.small
  apply spec_bind (integer_subtract_spec x y hx.good hy (has_room (by omega)) (has_room (by omega)))
  rintro r ⟨hr',er⟩; have cap := sub_cap lx (by omega : limbs y ≤ 3*limit) hr' er
  rw [ey,show value a = k.val by rfl] at er
  step as ⟨u,hu⟩
  apply spec_bind (truncation r hr' (has_room (by have := cap.1; omega)) u); rintro z ⟨hz,ez⟩
  have lz := limbs_mono (y := r) hz (by rw [ez]; unfold signed; split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast] <;> exact Nat.div_le_self _ _)
  have len : fixed.bits z ⦃ b => Span (value z).natAbs b.val ⦄ := length _ hz (cap.down lz)
  cases eq : fixed.bits z <;> simp [eq] at len
  rename_i b; simp only [bind_ok]; split
  · simp
  have le : b.val ≤ w.val := by scalar_tac
  apply spec_bind (perturb k); intro d hd
  have dk : k.val.natAbs ≤ 2^63 := by scalar_tac
  step as ⟨v,hv⟩; rw [Nat.shiftRight_eq_div_pow] at hv
  have sv := Nat.div_le_self d.val (2^s.val)
  step as ⟨delta,hdelta⟩
  rw [hj] at hl
  have fineBound := fine hx (by omega) hl er hd
  rw [hf] at fineBound
  rw [show u.val = s.val by omega] at ez
  have close := coarse fineBound ez
  take_ok (evaluate z hz (has_room (by have := cap.1; omega)) w (by omega) b eq len.1 le run hr) with result ht
  obtain ⟨sinVal,cosVal,error⟩ := result; simp only at ht; simp
  step as ⟨g,hg⟩; step as ⟨err,herr⟩; step as ⟨up,hup⟩; split
  · simp
  have upper : up.val = 2^64-1 := by rw [hup]; rfl
  apply spec_bind (rotate ht k); rintro ⟨t,c⟩ htc
  apply spec_bind (UScalar.cast_inBounds_spec .U64 err (by scalar_tac)); intro out hout
  simp only [spec_ok,success_ok]; exact restore hw htc close (by scalar_tac)
end Cedar.Verified.Trig
