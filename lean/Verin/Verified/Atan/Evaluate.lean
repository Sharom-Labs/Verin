module
public import Verin.Verified.Atan.Sum
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Atan
open Enclosure Exp Real

open constants

theorem rate (r : U64) (h : 2 ≤ r.val) :
    (if r >= 128#u64 then ok 7#u64 else if r >= 64#u64 then ok 6#u64 else
     if r >= 32#u64 then ok 5#u64 else if r >= 16#u64 then ok 4#u64 else
     if r >= 8#u64 then ok 3#u64 else if r >= 4#u64 then ok 2#u64 else ok 1#u64)
    ⦃ b => 0 < b.val ∧ 2^b.val ≤ r.val ⦄ := by
  repeat' first | split | (rw [spec_ok]; norm_num; scalar_tac)

set_option maxHeartbeats 1600000 in
theorem evaluate (p q w : U64) (hp : 0 < p.val) (sp : p.val ≤ 7) (pq : p.val ≤ q.val) (sq : q.val ≤ 16)
    (sw : w.val ≤ limit+32) (run : Exec) (hr : ready (some run)) :
    euler_inverse_tangent p q w run ⦃ success (fun z => Approx w.val (arctan (p.val/q.val)) z.2.val z.1 ∧
      z.2.val ≤ 4*limit+1) ⦄ := by
  have lim := limit_eq; have cap := space
  have pp := Nat.mul_le_mul sp sp; have qq := Nat.mul_le_mul sq sq; have prod := Nat.mul_le_mul sp sq
  have pos := Nat.mul_pos hp hp; have le := Nat.mul_le_mul pq pq
  unfold euler_inverse_tangent
  step as ⟨i,hi⟩; step as ⟨j,hj⟩; step as ⟨d,hd⟩; step as ⟨r,er⟩
  have lr : 2 ≤ r.val := by rw [er,Nat.le_div_iff_mul_le (by omega)]; omega
  apply spec_bind (rate r lr); rintro b ⟨pb,hb⟩
  rw [er,Nat.le_div_iff_mul_le (by omega)] at hb
  step as ⟨s,hs⟩; step as ⟨t,ht⟩; have tt := Nat.div_le_self s.val b.val; step as ⟨n,hn⟩; step as ⟨v,hv⟩
  apply spec_bind (Exp.width v (by omega)); intro l hl
  step as ⟨m,hm⟩; apply spec_bind (unsigned m); rintro a ⟨ha,la,ea,_⟩
  unfold fixed.shift_left; apply spec_bind (left a ha w (by omega)); rintro u ⟨hu,eu⟩
  have sz := shift_size hu eu
  take_ok (from_int u hu (has_room (by omega)) l) with z hz
  apply spec_bind (divide_spec z d (by omega)); rintro c ⟨lc,ec⟩
  apply spec_bind (empty l); rintro f ⟨lf,ef⟩
  have sn : n.val ≤ 2*limit := by have := Nat.div_le_self s.val b.val; omega
  obtain ⟨first,hy⟩ := initial (p := p.val) (q := q.val) (by omega) w.val
  have h : y (p.val/q.val) = (p.val:ℝ)*p.val/d.val := by rw [hd,hi,hj]; push_cast; exact hy
  have qp : 0 < q.val := by omega
  have dp : 0 < d.val := by omega
  apply euler_loop p d n c f run hr sp (by omega) (by omega) (by rw [hd,hi,hj]; nlinarith) h sn (by rw [lc,hz.1,lf]) _ ef
  · apply tail_bound (by positivity) (by rw [div_le_one (by positivity)]; exact_mod_cast pq) (b := b.val)
    · rw [hn,ht]; have := Nat.lt_mul_div_succ s.val pb; omega
    rw [h,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,mul_comm]; rw [hi] at hb; exact_mod_cast hb
  · rw [ec,hz.2,eu,ea,hm,hd,hi,hj,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow]; exact first
end Verin.Verified.Atan
