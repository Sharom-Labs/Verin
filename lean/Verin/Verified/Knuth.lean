module
public import Verin.Verified.KnuthStep
@[expose] public section
open Aeneas Std Result WP verin_arithmetic magnitude.division
namespace Verin.Verified

theorem knuth_loop (a b : Nat) (run : Run) (hr : ready run) (shift : U64) (lt : shift.val < 64)
    (d r : Words) (l : Usize) (q : Words) (v w : U128) (every i : Usize)
    (len : d.val.length = l.val) (two : 2 ≤ l.val) (fit : i.val+l.val = r.val.length)
    (top : v.val = digitAt d.val (l.val-1)) (next : w.val = digitAt d.val (l.val-2))
    (high : 2^63 ≤ v.val) (small : mag r.val < mag d.val * weight i.val)
    (ed : mag d.val = b*2^shift.val) (er : mag r.val = a*2^shift.val)
    (zero : q.val = List.replicate i.val 0#u64) :
    divide_loop0 run shift d r l q v w every i ⦃ divided a b ⦄ := by
  unfold divide_loop0
  apply loop.spec_decr_nat (fun (_,_,j) => j.val) (fun (u,c,j) =>
    j.val+l.val ≤ u.val.length ∧ j.val ≤ c.val.length ∧ untouched c j.val ∧
    mag u.val < mag d.val*weight j.val ∧ mag c.val * mag d.val + mag u.val = a*2^shift.val)
  · rintro ⟨u,c,j⟩ ⟨room,bound,untouched',le,e⟩
    by_cases pos : 0 < j.val
    · apply spec_mono (knuth_step run hr shift d l v w every u c j pos len two room top next high le bound untouched')
      rintro _ ⟨z,m,k,rfl,eq,lz,lm,hz,lt',em⟩
      exact ⟨⟨by omega,by omega,hz,lt',em.trans e⟩,by change k.val < j.val; omega⟩
    · have eq : j.val = 0 := by omega
      simp only [divide_loop0.body,ite_eq_right (show ¬j > 0#usize by scalar_tac)]
      apply spec_bind (trim_all c)
      rintro y ⟨ny,ey⟩
      apply spec_bind (trim_all u)
      rintro z ⟨_,ez⟩
      apply spec_bind (denormalize z.deref shift lt)
      rintro t ⟨nt,et⟩
      simp [alloc.vec.Vec.deref,ez] at et
      rw [eq,show weight 0 = 1 by rfl,Nat.mul_one,ed] at le
      rw [ed,← Nat.mul_assoc] at e
      simp only [spec_ok]
      refine ⟨y,t,rfl,ny,nt,by rw [et,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; exact le,?_⟩
      rw [Nat.mul_comm (mag c.val * b)] at e
      rw [ey,et,← Nat.mul_add_div (Nat.two_pow_pos _),e,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · simp [zero,fit,untouched,zero_mag,er]; simp [er] at small; assumption

theorem padded (r : Words) (n : Usize) (room : n.val < Usize.max)
    (size : r.val.length = n.val ∨ r.val.length = n.val+1 ∧ weight n.val ≤ mag r.val) :
    (if r.len = n then r.push 0#u64 else ok r) ⦃ u => u.val.length = n.val+1 ∧ mag u.val = mag r.val ⦄ := by
  split
  · step as ⟨u,hu⟩
    simp [hu,mag_push]; scalar_tac
  · simp only [spec_ok]; exact ⟨by scalar_tac,trivial⟩

set_option maxHeartbeats 600000 in
theorem divide_all (a b : View) (ha : normalized a.val) (hb : normalized b.val)
    (pos : 0 < mag b.val) (sa : a.val.length < Usize.max) (sb : b.val.length < Usize.max)
    (run : Run) (hr : ready run) : divide a b run ⦃ divided (mag a.val) (mag b.val) ⦄ := by
  by_cases short : mag a.val < mag b.val ∨ b.val.length = 1
  · exact divide_short a b ha hb pos short run
  have two : 2 ≤ b.val.length := by
    by_contra! he; simp [mag,show b.val.length = 0 by omega,low] at pos
  have le := length_bound hb (show mag b.val < weight a.val.length by have := mag_bound a.val; omega)
  unfold divide
  apply spec_bind (magnitude_compare_spec a b ha hb)
  intro o ho
  have ne : o ≠ .lt := by rw [ho,Ne,compare_lt_iff_lt]; omega
  have no : magnitude.is_less o = ok false := by cases o <;> simp_all [magnitude.is_less]
  simp [no,show b.val.length ≠ 1 by omega]
  step as ⟨i,hi⟩
  step as ⟨x,hx⟩
  have ie : i.val = b.val.length-1 := hi
  have xp : 0 < x.val := by
    simp [normalized] at hb
    rw [hx]; specialize hb (by omega); scalar_tac
  apply spec_bind (leading x xp)
  rintro k ⟨lt,lo,up⟩
  step as ⟨s,hs⟩
  have sk : s.val = k.val := by scalar_tac
  have xe : digitAt b.val (b.val.length-1) = x.val := by simp [digitAt,← ie,show i.val < b.val.length by omega,hx]
  apply spec_bind (normalize_left b s (by omega) sb)
  rintro d ⟨ed,sd⟩
  obtain ⟨ld,high⟩ := normalize_top b.val d.val s.val (by omega) (by omega) ed sd
    (by rwa [xe,sk]) (by rwa [xe,sk])
  apply spec_bind (normalize_left a s (by omega) sa)
  rintro r ⟨er,sr⟩
  apply spec_bind (padded r a.len sa sr)
  rintro u ⟨lu,eu⟩
  have len : u.val.length = a.val.length + 1 := lu
  step as ⟨n,hn⟩
  unfold magnitude.zeroed
  apply spec_bind (alloc.vec.from_elem_global_spec _ _ _ rfl)
  rintro q ⟨hq,_⟩
  step as ⟨j,hj⟩
  step as ⟨y,hy⟩
  step as ⟨v,hv⟩
  step as ⟨m,hm⟩
  step as ⟨z,hz⟩
  step as ⟨w,hw⟩
  unfold PRODUCTS_PER_CHECK
  step as ⟨t,ht⟩
  have bt := Nat.div_le_self 16384 d.val.length
  step as ⟨every,he⟩
  have top : v.val = digitAt d.val (d.val.length-1) := by
    have jj : j.val = d.val.length-1 := hj
    simp [digitAt,← jj,show j.val < d.val.length by omega]; scalar_tac
  have next : w.val = digitAt d.val (d.val.length-2) := by
    have mm : m.val = d.val.length-2 := hm
    simp [digitAt,← mm,show m.val < d.val.length by omega]; scalar_tac
  have fit : n.val+d.val.length = a.val.length+1 := by scalar_tac
  apply knuth_loop _ _ run hr s (by omega) d u d.len q v w every n rfl (by scalar_tac)
    (by scalar_tac) top next (by rwa [top,ld]) _ ed (eu.trans er) (by simpa using hq)
  have lower := mag_lower hb (by omega)
  change weight (b.val.length-1) ≤ mag b.val at lower
  have mul := Nat.mul_le_mul_right (weight n.val) lower
  rw [← weight_add,show b.val.length-1+n.val = a.val.length by omega] at mul
  rw [eu,er,ed,Nat.mul_right_comm (mag b.val)]
  exact Nat.mul_lt_mul_of_pos_right ((mag_bound _).trans_le mul) (Nat.two_pow_pos _)

end Verin.Verified
