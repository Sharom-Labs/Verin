module
public import Cedar.Verified.Poly.DivisionSuffix
public import Cedar.Verified.Poly.Degree
import all Cedar.Verified.Poly.Merge

/-! The two auxiliary division loops, shared by definitional equality
    between the integer and rational extractions. -/
@[expose] public section
namespace Cedar.Verified.Poly.Multivariate
open Aeneas Std Result ControlFlow Returned cedar_polynomials
variable {T P : Type}

abbrev rows (v : Vec (Vec T)) := v.val.map alloc.vec.Vec.val

theorem pushed {v w : Vec T} {x : T} (h : v.push x = ok w) : w.val = v.val ++ [x] := pushOk h

theorem rowPush (v : Vec (Vec T)) (i : Usize) (lt : i.val < v.val.length) {x y : Vec T}
    {back : Vec T → Vec (Vec T)} {t : T}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Vec T)) v i = ok (x,back))
    (hp : x.push t = ok y) : rows (back y) = (rows v).modify i.val (· ++ [t]) := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  obtain ⟨rfl,rfl⟩ := post (alloc.vec.Vec.index_mut_usize_spec v i lt) h
  unfold rows
  rw [alloc.vec.Vec.set_val_eq]
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_map,List.getElem_set,List.getElem_modify]
    split
    · subst j; exact pushed hp
    · rfl

def initStep (size : Usize) (p : Vec (Vec T) × Usize) :
    Result (ControlFlow (Vec (Vec T) × Usize) (Vec (Vec T))) := do
  if p.2 < size then
    let v ← p.1.push (alloc.vec.Vec.new T)
    let j ← p.2 + 1#usize
    ok (.cont (v,j))
  else ok (.done p.1)

theorem initRows (size : Usize) {v : Vec (Vec T)}
    (h : loop (initStep size) (alloc.vec.Vec.with_capacity _ size,0#usize) = ok v) :
    rows v = List.replicate size.val [] := by
  refine loopOk (initStep size) (fun p out => p.2.val ≤ size.val →
    rows p.1 = List.replicate p.2.val [] → rows out = List.replicate size.val []) ?_ ?_ _ _ h
      (by simp) (by simp [rows,alloc.vec.Vec.with_capacity])
  · rintro ⟨vs,i⟩ out eq le inv
    simp only [initStep] at eq
    split at eq
    · obtain ⟨_,_,eq⟩ := splitBind eq
      obtain ⟨_,_,eq⟩ := splitBind eq
      simp at eq
    · simp at eq; subst out; exact (show i.val = size.val by scalar_tac) ▸ inv
  · rintro ⟨vs,i⟩ p out eq ih le inv
    simp only [initStep] at eq
    split at eq
    · obtain ⟨w,hw,eq⟩ := splitBind eq
      obtain ⟨j,hj,eq⟩ := splitBind eq
      simp at eq; subst p
      have e := UScalar.add_equiv i 1#usize
      rw [hj] at e
      have jv : j.val = i.val+1 := e.2.1
      apply ih (by scalar_tac)
      change rows w = List.replicate j.val []
      change rows vs = List.replicate i.val [] at inv
      simp [rows,pushed hw,jv,List.replicate_succ',← inv]
    · simp at eq

def finishStep (wrap : Vec T → Result P) (p : Vec (Vec T) × Vec P × Usize) :
    Result (ControlFlow (Vec (Vec T) × Vec P × Usize) (Vec P)) := do
  let v := p.1 let acc := p.2.1 let i := p.2.2
  if i < v.len then
    let (x,back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Vec T)) v i
    let (u,y) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault T) x
    let q ← wrap u
    let a ← acc.push q
    let j ← i + 1#usize
    ok (.cont (back y,a,j))
  else ok (.done acc)

theorem finishRows (wrap : Vec T → Result P) (make : Vec T → P) (e : ∀ v, wrap v = ok (make v))
    (size : Usize) (v : Vec (Vec T)) {out : Vec P}
    (h : loop (finishStep wrap) (v,alloc.vec.Vec.with_capacity _ size,0#usize) = ok out) :
    out.val = v.val.map make := by
  suffices ∀ p z, loop (finishStep wrap) p = ok z →
      z.val = p.2.1.val ++ (p.1.val.drop p.2.2.val).map make by
    simpa [alloc.vec.Vec.with_capacity] using this _ _ h
  apply loopOk
  · rintro ⟨w,a,i⟩ z eq
    simp only [finishStep] at eq
    split at eq
    · obtain ⟨⟨x,b⟩,_,eq⟩ := splitBind eq
      simp [core.mem.take,alloc.vec.Vec.Insts.CoreDefaultDefault.default,e] at eq
      obtain ⟨_,_,eq⟩ := splitBind eq
      obtain ⟨_,_,eq⟩ := splitBind eq
      simp at eq
    · simp at eq; subst z; simp [List.drop_eq_nil_of_le (show w.val.length ≤ i.val by scalar_tac)]
  · rintro ⟨w,a,i⟩ p z eq ih
    simp only [finishStep] at eq
    split at eq
    · have lt : i.val < w.val.length := by scalar_tac
      obtain ⟨⟨x,b⟩,hx,eq⟩ := splitBind eq
      rw [alloc.vec.Vec.index_mut_slice_index] at hx
      obtain ⟨rfl,rfl⟩ := post (alloc.vec.Vec.index_mut_usize_spec w i lt) hx
      simp [core.mem.take,alloc.vec.Vec.Insts.CoreDefaultDefault.default,e] at eq
      obtain ⟨u,hu,eq⟩ := splitBind eq
      obtain ⟨j,hj,eq⟩ := splitBind eq
      simp at eq; subst p
      have a1 := UScalar.add_equiv i 1#usize
      rw [hj] at a1
      have jv : j.val = i.val+1 := a1.2.1
      simp only [ih,pushed hu,jv,alloc.vec.Vec.set_val_eq]
      rw [List.drop_set_of_lt (by omega),List.drop_eq_getElem_cons lt]
      simp only [List.map_cons,List.append_assoc,List.cons_append,List.nil_append]
    · simp at eq

end Cedar.Verified.Poly.Multivariate
