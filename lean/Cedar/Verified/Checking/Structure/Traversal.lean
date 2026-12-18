module
public import Cedar.Verified.Checking.Arithmetic
import all Cedar.Extracted.Checking.Gaussian

@[expose] public section
namespace Cedar.Verified.Checking.Structure
open Aeneas Std Result Cedar.Verified.Returned
open cedar_checking.core.irreducible.traversal
/-- Arithmetic promised by the recombination adapter. `value` records
residues, not exact lifted coefficient values; `excluded` carries the
centered and nondivisibility conclusions of a successful extension. -/
structure RecombinationSpec (P E S : Type) [Monoid S] {A : Type}
    (ops : Recombination A P E) (a : A) where
  valid : P → Prop
  degree : P → ℕ
  value : P → S
  excluded : P → Prop
  degree_ok : ∀ p, valid p → ∀ i, ops.degree a p = ok i → i.val = degree p
  extend_ok : ∀ p q c, valid p → valid q → ops.extend_and_exclude a p q = ok (.Ok (some c)) →
    valid c ∧ degree c = degree p + degree q ∧ value c = value p * value q ∧ excluded c

/-- The degree budget applies to the entire selection; all sub-prefixes
fit because the measured degrees are natural numbers. -/
private theorem head_fits {P : Type} (degree : P → ℕ) {p q : P} {rest : List P} {half : ℕ}
    (small : degree p + ((q::rest).map degree).sum ≤ half) :
    degree p ≤ half ∧ degree q ≤ half-degree p := by
  simp only [List.map_cons,List.sum_cons] at small
  omega

private theorem drop_at {P : Type} {xs : Aeneas.Std.Slice P} {i j : Usize} {p : P}
    (get : xs.index_usize i = ok p) (next : j.val = i.val+1) :
    xs.val.drop i.val = p :: xs.val.drop j.val := by
  unfold Aeneas.Std.Slice.index_usize at get
  rw [Aeneas.Std.Slice.getElem?_Usize_eq] at get
  split at get
  · simp at get
  · rename_i v hv
    simp only [ok.injEq] at get
    subst v
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hv
    rw [List.drop_eq_getElem_cons lt,eq,next]

private theorem advance {P E A : Type} {ops : Recombination A P E} {a : A}
    {parts : Aeneas.Std.Slice P} {p : P} {half degree i : Usize} (lt : i < parts.len)
    (passed : excludes_loop ops a parts p half degree i = ok (.Ok true)) :
    ∃ (q : P) (w j : Usize),
      parts.index_usize i = ok q ∧ ops.degree a q = ok w ∧ j.val = i.val+1 ∧
      excludes_loop ops a parts p half degree j = ok (.Ok true) ∧
      (degree.val + w.val ≤ half.val → ∃ c,
        ops.extend_and_exclude a p q = ok (.Ok (some c)) ∧
        excludes ops a parts c half j = ok (.Ok true)) := by
  unfold excludes_loop at passed
  rw [loop] at passed
  conv at passed => lhs; arg 1; rw [excludes_loop.body]
  simp only [lt,ite_true,Std.bind_assoc,core.result.Result.Insts.CoreOpsTry.branch] at passed
  obtain ⟨check,_,h⟩ := splitBind passed
  cases check with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok _ =>
    simp only [bind_ok,Std.bind_assoc] at h
    obtain ⟨q,hq,h⟩ := splitBind h
    obtain ⟨w,hw,h⟩ := splitBind h
    have continuation (j : Usize)
        (hj : (i + 1#usize : Result Usize) = ok j)
        (rest : loop (fun k => excludes_loop.body ops a parts p half degree k) j = ok (.Ok true))
        (selected : degree.val + w.val ≤ half.val → ∃ c,
          ops.extend_and_exclude a p q = ok (.Ok (some c)) ∧
          excludes ops a parts c half j = ok (.Ok true)) :
        ∃ (q : P) (w j : Usize), parts.index_usize i = ok q ∧ ops.degree a q = ok w ∧
          j.val = i.val+1 ∧ excludes_loop ops a parts p half degree j = ok (.Ok true) ∧
          (degree.val + w.val ≤ half.val → ∃ c,
            ops.extend_and_exclude a p q = ok (.Ok (some c)) ∧
            excludes ops a parts c half j = ok (.Ok true)) := by
      have add := UScalar.add_equiv i 1#usize
      rw [hj] at add
      exact ⟨q,w,j,hq,hw,add.2.1,by unfold excludes_loop; exact rest,selected⟩
    by_cases low : degree ≤ half
    · simp only [low,ite_true,Std.bind_assoc] at h
      obtain ⟨room,hroom,h⟩ := splitBind h
      have slots : room.val = half.val-degree.val := by
        have sub := UScalar.sub_equiv half degree
        rw [hroom] at sub
        have := sub.2.1; omega
      by_cases fit : w ≤ room
      · simp only [fit,ite_true,Std.bind_assoc] at h
        obtain ⟨extended,he,h⟩ := splitBind h
        cases extended with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        | Ok next =>
          cases next with
          | none => simp at h
          | some c =>
            simp only [bind_ok,Std.bind_assoc] at h
            obtain ⟨j,hj,h⟩ := splitBind h
            obtain ⟨res,hres,h⟩ := splitBind h
            cases res with
            | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
            | Ok yes =>
              cases yes
              · simp at h
              · simp only [ite_true,bind_ok] at h
                exact continuation j hj h (fun _ => ⟨c,he,hres⟩)
      · simp only [fit,ite_false,Std.bind_assoc] at h
        obtain ⟨j,hj,h⟩ := splitBind h
        simp only [bind_ok] at h
        have gt : room.val < w.val := by scalar_tac
        exact continuation j hj h (fun small => by omega)
    · simp only [low,ite_false,Std.bind_assoc] at h
      obtain ⟨j,hj,h⟩ := splitBind h
      simp only [bind_ok] at h
      have gt : half.val < degree.val := by scalar_tac
      exact continuation j hj h (fun small => by omega)

private theorem subset_loop {P E A S : Type} [Monoid S] {ops : Recombination A P E} {a : A}
    (spec : RecombinationSpec P E S ops a) (parts : Aeneas.Std.Slice P)
    (valid : ∀ p ∈ parts.val, spec.valid p) (half : Usize)
    (p : P) (vp : spec.valid p) (degree i : Usize) (deg : degree.val = spec.degree p)
    (accepted : excludes_loop ops a parts p half degree i = ok (.Ok true))
    (selection : List P) (sub : selection.Sublist (parts.val.drop i.val)) (nonempty : selection ≠ [])
    (small : spec.degree p + (selection.map spec.degree).sum ≤ half.val) :
    ∃ c, spec.excluded c ∧ spec.value c = spec.value p * (selection.map spec.value).prod := by
  by_cases live : i < parts.len
  · obtain ⟨q,w,j,hq,hw,step,remaining,chosen⟩ := advance live accepted
    have hqv : spec.valid q := by
      apply valid q
      have mem : q ∈ parts.val.drop i.val := by rw [drop_at hq step]; simp
      exact List.mem_of_mem_drop mem
    have head := spec.degree_ok q hqv w hw
    rw [drop_at hq step] at sub
    rcases List.sublist_cons_iff.mp sub with skip | ⟨tail,rfl,keep⟩
    · exact subset_loop spec parts valid half p vp degree j deg remaining selection skip nonempty small
    · obtain ⟨lo,fit⟩ := head_fits spec.degree small
      obtain ⟨c,hc,recurse⟩ := chosen (by omega)
      obtain ⟨vc,dc,cv,excluded⟩ := spec.extend_ok p q c vp hqv hc
      cases tail with
      | nil => exact ⟨c,excluded,by simp [cv]⟩
      | cons x xs =>
        unfold excludes at recurse
        obtain ⟨cd,hcd,recurse⟩ := splitBind recurse
        have d := spec.degree_ok c vc cd hcd
        have fits : spec.degree c + ((x::xs).map spec.degree).sum ≤ half.val := by
          simp only [List.map_cons,List.sum_cons] at small ⊢
          omega
        obtain ⟨out,why,eq⟩ := subset_loop spec parts valid half c vc cd j d recurse
          (x::xs) keep (List.cons_ne_nil _ _) fits
        exact ⟨out,why,by simpa [cv,mul_assoc] using eq⟩
  · have ge : parts.val.length ≤ i.val := by scalar_tac
    rw [List.drop_eq_nil_of_le ge] at sub
    exact (nonempty (List.sublist_nil.mp sub)).elim
termination_by parts.val.length - i.val

decreasing_by
  all_goals have ilt : i.val < parts.val.length := by scalar_tac
  all_goals omega

/-- A successful traversal covers every nonempty ordered subset whose
sum of degrees fits. Occurrences in the input list are not deduplicated. -/
theorem excludes_coverage {P E A S : Type} [Monoid S] {ops : Recombination A P E} {a : A}
    (spec : RecombinationSpec P E S ops a) (parts : Aeneas.Std.Slice P)
    (valid : ∀ p ∈ parts.val, spec.valid p) (half : Usize) {p : P} (vp : spec.valid p)
    (accepted : excludes ops a parts p half 0#usize = ok (.Ok true))
    {selection : List P} (sub : selection.Sublist parts.val) (nonempty : selection ≠ [])
    (small : spec.degree p + (selection.map spec.degree).sum ≤ half.val) :
    ∃ c, spec.excluded c ∧ spec.value c = spec.value p * (selection.map spec.value).prod := by
  unfold excludes at accepted
  obtain ⟨d,hd,h⟩ := splitBind accepted
  exact subset_loop spec parts valid half p vp d 0#usize (spec.degree_ok p vp d hd) h selection
    (by simpa using sub) nonempty small

end Cedar.Verified.Checking.Structure
