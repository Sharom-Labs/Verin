module
public import Cedar.Verified.Checking.Units.Read
import all Aeneas.Std.Core.Cmp

/-! Exact normalized monomial equality for the extracted units checker. -/
@[expose] public noncomputable section
open Aeneas Std Result WP cedar_arithmetic rational
open cedar_checking.core.units
open scoped BigOperators
namespace Cedar.Verified.Checking.Units
open Poly (Exec)
open Returned
open Cedar.Verified.Checking.Dense (plus pushOk vecRead)

private theorem zeroes {width pos : Usize} {xs zs : alloc.vec.Vec Rational}
    (len : xs.val.length = pos.val) (zeros : ∀ x ∈ xs.val, represents 0 x)
    (h : read_loop width xs pos = ok zs) :
    zs.val.length = max pos.val width.val ∧ ∀ x ∈ zs.val, represents 0 x := by
  unfold read_loop at h
  refine loopOk (fun s : alloc.vec.Vec Rational × Usize => read_loop.body width s.1 s.2)
    (fun s t => t = zs → s.1.val.length = s.2.val → (∀ x ∈ s.1.val, represents 0 x) →
      zs.val.length = max s.2.val width.val ∧ ∀ x ∈ zs.val, represents 0 x)
    ?_ ?_ (xs,pos) zs h rfl len zeros
  · rintro ⟨xs,i⟩ _ hd rfl len zeros
    simp only [read_loop.body] at hd
    split at hd
    · obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      simp at hd
    · rename_i hn
      simp at hd; cases hd
      exact ⟨by rw [len,max_eq_left (by scalar_tac)],zeros⟩
  · rintro ⟨xs,i⟩ ⟨ys,j⟩ _ hc ih rfl len zeros
    simp only [read_loop.body] at hc
    split at hc
    case isFalse => simp at hc
    rename_i bound
    obtain ⟨q,hq,hc⟩ := splitBind hc
    obtain ⟨ys,hy,hc⟩ := splitBind hc
    obtain ⟨j,hj,hc⟩ := splitBind hc
    simp at hc; obtain ⟨rfl,rfl⟩ := hc
    have jp := plus hj
    have e : max j.val width.val = max i.val width.val := by scalar_tac
    obtain ⟨l,z⟩ := ih rfl (by simp [pushOk hy,len,jp]) (by
      intro x hx
      rw [pushOk hy,List.mem_append,List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact zeros _ hx
      · exact post rational_zero_spec hq)
    exact ⟨l.trans e,z⟩

private theorem readOk {nodes : Aeneas.Std.Slice Node} {axis val} (table : Table nodes axis val)
    {root width : Usize} {run : Exec} {m : Monomial}
    (h : cedar_checking.core.units.read nodes root width run = ok (.Ok (some m))) :
    Defined nodes val root.val ∧ WellFormed axis m ∧ m.exponents.val.length = width.val ∧
      eval axis m = val root.val := by
  simp only [cedar_checking.core.units.read,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨q,hq,h⟩ := splitBind h
  obtain ⟨zs,hz,h⟩ := splitBind h
  have oq := post rational_one_spec hq
  obtain ⟨len,zero⟩ := zeroes (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity]) hz
  simp only [show (0#usize).val = 0 by decide,zero_max] at len
  obtain ⟨⟨r,a⟩,ha,h⟩ := splitBind h
  cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok b =>
    cases b <;> simp at h
    subst m
    have zp : ∀ i < zs.val.length, expAt zs.val i = 0 := by
      intro i hi
      simpa [expAt,hi] using (zero _ (List.getElem_mem (h := hi))).2
    have init : WellFormed axis ⟨q,zs⟩ := ⟨oq.1,fun x hx => (zero x hx).1,
      fun i hi => .inr (by rw [zp i hi])⟩
    obtain ⟨d,_,good,len',value⟩ := accumulateOk table oq.1 init ha
    have ei : eval axis ⟨q,zs⟩ = 1 := by
      unfold eval
      simp only [oq.2,Rat.cast_one,one_mul]
      apply Finset.prod_eq_one
      intro i hi
      rw [zp i (Finset.mem_range.mp hi),pow_zero]
    exact ⟨d,good,len'.trans len,by simpa [ei,oq.2] using value⟩

private theorem compared {a b : alloc.vec.Vec Rational} {width pos : Usize} {same : Bool}
    (la : a.val.length = width.val) (lb : b.val.length = width.val)
    (na : ∀ x ∈ a.val, Normal x) (nb : ∀ x ∈ b.val, Normal x)
    (h : equivalent_loop width a b pos same = ok true) :
    same = true ∧ ∀ j, pos.val ≤ j → j < width.val → expAt a.val j = expAt b.val j := by
  unfold equivalent_loop at h
  refine loopOk (fun s : Usize × Bool => equivalent_loop.body width a b s.1 s.2)
    (fun s t => t = true → s.2 = true ∧ ∀ j, s.1.val ≤ j → j < width.val → expAt a.val j = expAt b.val j)
    ?_ ?_ (pos,same) true h rfl
  · rintro ⟨i,s⟩ _ hd rfl
    simp only [equivalent_loop.body] at hd
    split at hd
    · split at hd
      · obtain ⟨_,_,hd⟩ := splitBind hd
        obtain ⟨_,_,hd⟩ := splitBind hd
        obtain ⟨_,_,hd⟩ := splitBind hd
        obtain ⟨_,_,hd⟩ := splitBind hd; simp at hd
      · simp_all
    · rename_i hn
      simp at hd
      exact ⟨hd,fun j hj jw => by exfalso; scalar_tac⟩
  · rintro ⟨i,s⟩ ⟨k,t⟩ _ hc ih rfl
    simp only [equivalent_loop.body] at hc
    split at hc
    case isFalse => simp at hc
    rename_i lt
    split at hc
    case isFalse => simp at hc
    rename_i st
    have ai : i.val < a.val.length := by simpa [la] using lt
    have bi : i.val < b.val.length := by simpa [lb] using lt
    rw [vecRead _ _ ai,bind_ok,vecRead _ _ bi,bind_ok] at hc
    obtain ⟨e,he,hc⟩ := splitBind hc
    obtain ⟨j,hj,hc⟩ := splitBind hc
    simp at hc; obtain ⟨rfl,rfl⟩ := hc
    obtain ⟨et,rest⟩ := ih rfl
    have eq := (post (rational_eq_spec _ _ (na _ (List.getElem_mem _)) (nb _ (List.getElem_mem _))) he).mp et
    have js : j.val = i.val + 1 := by simpa using plus hj
    dsimp at rest
    refine ⟨st,fun j ij jw => ?_⟩
    dsimp at ij
    by_cases e : j = i.val
    · subst j; simpa [expAt,ai,bi] using eq
    · exact rest _ (by omega) jw

/-- `Some true` certifies equality and definedness for every valuation
    satisfying the shared table, including the catalogue scale equations. -/
theorem units_sound {nodes : Aeneas.Std.Slice Node} {axis val} (table : Table nodes axis val)
    (left right width : Usize) (run : Exec)
    (h : equivalent nodes left right width run = ok (.Ok (some true))) :
    Defined nodes val left.val ∧ Defined nodes val right.val ∧ val left.val = val right.val := by
  simp only [equivalent,core.result.Result.Insts.CoreOpsTry.branch] at h
  split at h
  · simp at h
  split at h
  · simp at h
  obtain ⟨r,hr,h⟩ := splitBind h
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  rename_i a
  cases a with
  | none => simp at h
  | some a =>
    obtain ⟨r,hr',h⟩ := splitBind h
    cases r <;> simp at h
    rename_i b
    cases b with
    | none => simp at h
    | some b =>
      obtain ⟨dl,na,la,ea⟩ := readOk table hr
      obtain ⟨dr,nb,lb,eb⟩ := readOk table hr'
      refine ⟨dl,dr,?_⟩
      simp only [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default] at h
      obtain ⟨e,he,h⟩ := splitBind h
      cases e <;> simp at h
      obtain ⟨bEq, hbEq, he⟩ := splitBind he
      have bt : bEq = true := by cases bEq <;> simp_all
      have eq := (post (rational_eq_spec _ _ na.1 nb.1) hbEq).mp bt
      obtain ⟨_, hs, h⟩ := splitBind h
      simp at h
      subst h
      obtain ⟨_,same⟩ := compared la lb na.2.1 nb.2.1 hs
      rw [← ea,← eb,eval,eval,eq,la,lb]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [same _ (Nat.zero_le _) (Finset.mem_range.mp hi)]

end Cedar.Verified.Checking.Units
