module
public import Verin.Verified.Checking.Bareiss.Elimination
import Verin.Verified.Checking.Storage

/-! Symbolic coefficient rows use the same Sylvester convention as the
    point checker: coefficients in descending order, first input first,
    and the selected coefficient in the final column. -/
@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.bareiss verin_checking.core.identity
namespace Verin.Verified.Checking.Bareiss
open Identity Returned
open Poly (Exec)
open Poly.Multivariate (sliceGet)
open Poly.Multivariate (Order)
open Verin.Verified.Checking.Dense (plus times pushOk)

variable {n m l k : ℕ} {o : Order} {run : Exec}

abbrev Coefficients := Aeneas.Std.Slice GaussianPolynomial

def Reads (o : Order) (s : Coefficients) (p : Fin m → GPoly n) : Prop :=
  ∃ e : s.val.length = m, ∀ i : Fin m,
    Represents n o (s.val.get ⟨i.val, by rw [e]; exact i.isLt⟩) (p i)

def shifted (p : Fin m → GPoly n) (shift col : ℕ) : GPoly n :=
  if h : shift ≤ col ∧ col - shift < m then p ⟨m - 1 - (col - shift), by omega⟩ else 0

def grid (f : Fin m → GPoly n) (g : Fin l → GPoly n)
    (power width first k : ℕ) : SquareOver n k := fun i j =>
  let c := if j.val + 1 = k then width - 1 - power else j.val
  if i.val < first then shifted f i.val c else shifted g (i.val - first) c

def sylvesterValue (f : Fin m → GPoly n) (g : Fin l → GPoly n) (j power : ℕ) : GPoly n :=
  if m = 0 ∨ l = 0 then 0 else
    (grid f g power (m - 1 + (l - 1) - j) (l - 1 - j) (m - 1 + (l - 1) - j - j)).det

private theorem coefficientOk {f : Coefficients} {F : Fin m → GPoly n} (hf : Reads o f F)
    {shift col : Usize} {zero x : GaussianPolynomial} (hz : Represents n o zero 0)
    (h : coefficient f shift col zero = ok x) : Represents n o x (shifted F shift.val col.val) := by
  obtain ⟨len, read⟩ := hf
  simp only [coefficient] at h
  split at h
  · rename_i le
    obtain ⟨d,hd,h⟩ := splitBind h
    have ed := subNat hd
    split at h
    · rename_i inside
      obtain ⟨last,hl,h⟩ := splitBind h
      obtain ⟨j,hj,h⟩ := splitBind h
      have el : last.val = m - 1 := by simpa [Aeneas.Std.Slice.length,len] using subNat hl
      have ej : j.val = m - 1 - (col.val - shift.val) := by rw [subNat hj,el,ed]
      have eb : col.val - shift.val < m := by simpa [Aeneas.Std.Slice.length,len,ed] using inside
      have bound : j.val < m := by omega
      have hs : j.val < f.val.length := len.symm ▸ bound
      rw [sliceGet f _ hs] at h; simp at h; subst x
      rw [shifted, dite_eq_left (And.intro (show shift.val ≤ col.val from le) eb)]
      have idx : (⟨m - 1 - (col.val - shift.val), by omega⟩ : Fin m) = ⟨j.val,bound⟩ := Fin.ext ej.symm
      rw [idx]
      exact read ⟨j.val,bound⟩
    · rename_i outside
      simp at h; subst x
      have eb : ¬ col.val - shift.val < m := by simpa [Aeneas.Std.Slice.length,len,ed] using outside
      simpa [shifted,eb] using hz
  · rename_i outside
    simp at h; subst x
    simpa [shifted,show ¬shift.val ≤ col.val from outside] using hz

set_option maxHeartbeats 1200000 in
private theorem gridOk {f g : Coefficients} {F : Fin m → GPoly n} {G : Fin l → GPoly n}
    (hf : Reads o f F) (hg : Reads o g G) {zero : GaussianPolynomial} (hz : Represents n o zero 0)
    {power width size first : Usize} {entries : alloc.vec.Vec GaussianPolynomial}
    {count : Usize} (hc : (size * size : Result Usize) = ok count)
    (h : sylvester_loop0 f g power zero width size first
      (alloc.vec.Vec.with_capacity GaussianPolynomial count) 0#usize = ok entries) :
    Stores o ⟨size,entries⟩ (grid F G power.val width.val first.val size.val) := by
  let M := grid F G power.val width.val first.val size.val
  let Inv (p : alloc.vec.Vec GaussianPolynomial × Usize) :=
    p.2.val ≤ count.val ∧ Filled o p.1.val p.2.val M
  have ec := times hc
  unfold sylvester_loop0 at h
  refine loopOk (fun p => sylvester_loop0.body f g power zero width size first p.1 p.2)
    (fun p out => out = entries → Inv p → _) ?_ ?_ _ _ h rfl ?_
  · rintro ⟨xs,t⟩ _ hd rfl ⟨le,data⟩
    simp only [sylvester_loop0.body,hc,bind_ok] at hd
    split at hd
    · obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd; simp at hd
    · rename_i stop
      simp at hd; subst xs
      have e : t.val = size.val * size.val := by dsimp at le; scalar_tac
      exact ⟨rfl, e ▸ data⟩
  · rintro ⟨xs,t⟩ ⟨ys,u⟩ _ hs ih rfl ⟨le,data⟩
    simp only [sylvester_loop0.body,hc,bind_ok,pairClone] at hs
    split at hs
    · rename_i live
      have sz : size.val ≠ 0 := by intro e; rw [e,Nat.zero_mul] at ec; scalar_tac
      obtain ⟨i,di,ei⟩ := UScalar.div_spec t sz
      rw [di,bind_ok] at hs
      obtain ⟨j,dj,hs⟩ := splitBind hs
      have ej := post (UScalar.rem_spec t sz) dj
      obtain ⟨following,hnext,hs⟩ := splitBind hs
      obtain ⟨col,hcol,hs⟩ := splitBind hs
      have bound : t.val < size.val * size.val := by rw [← ec]; exact live
      let I : Fin size.val := ⟨i.val, by rw [ei]; exact (Nat.div_lt_iff_lt_mul (by omega)).2 bound⟩
      let J : Fin size.val := ⟨j.val, by rw [ej]; exact Nat.mod_lt _ (by omega)⟩
      have position : I.val * size.val + J.val = t.val := by
        dsimp [I,J]; rw [ei,ej]; simpa [mul_comm,add_comm] using Nat.mod_add_div t.val size.val
      have ec' : col.val = if J.val + 1 = size.val then width.val - 1 - power.val else J.val := by
        have nxt := plus hnext
        split at hcol
        · rename_i last
          obtain ⟨w,hw,hcol⟩ := splitBind hcol
          have e : J.val + 1 = size.val := nxt.symm.trans (congrArg UScalar.val last)
          rw [subNat hcol,subNat hw,ite_eq_left e]; rfl
        · rename_i notLast
          simp at hcol; subst col
          have e : J.val + 1 ≠ size.val := fun eq => notLast (UScalar.eq_of_val_eq (nxt.trans eq))
          rw [ite_eq_right e]
      obtain ⟨x,hx,hs⟩ := splitBind hs
      obtain ⟨w,hw,hs⟩ := splitBind hs
      obtain ⟨v,hv,hs⟩ := splitBind hs
      simp at hs; obtain ⟨rfl,rfl⟩ := hs
      have valid : Represents n o x (M I J) := by
        dsimp [M,grid,I]
        rw [← ec']
        split at hx
        · rename_i top
          rw [ite_eq_left (show i.val < first.val from top)]; exact coefficientOk hf hz hx
        · rename_i bottom
          obtain ⟨r,hr,hx⟩ := splitBind hx
          rw [ite_eq_right (show ¬i.val < first.val from bottom),← subNat hr]; exact coefficientOk hg hz hx
      have next := plus hv
      exact ih rfl ⟨by dsimp; scalar_tac, by dsimp; rw [next]; exact filled_push data hw position valid⟩
    · simp at hs
  · exact ⟨by simp,by simp [Filled,alloc.vec.Vec.with_capacity]⟩

set_option maxHeartbeats 1200000 in
/-- Exact resultant (`j = power = 0`) or one coefficient of the selected
    subresultant. The adapter need only supply the common ring and true
    coefficients. -/
theorem sylvester_spec {f g : Coefficients} {F : Fin m → GPoly n} {G : Fin l → GPoly n}
    (hf : Reads o f F) (hg : Reads o g G) {zero one : GaussianPolynomial}
    (hz : Represents n o zero 0) (ho : Represents n o one 1) {j power : Usize} {x : Signed}
    (h : sylvester f g j power zero one run = ok (.Ok (some x))) :
    Valid n o x.magnitude ∧ signed n x = sylvesterValue F G j.val power.val := by
  have fl : f.val.length = m := by obtain ⟨e,_⟩ := hf; exact e
  have gl : g.val.length = l := by obtain ⟨e,_⟩ := hg; exact e
  simp only [sylvester,core.slice.Slice.is_empty,Aeneas.Std.Slice.length,fl,gl,bind_ok,decide_eq_true_eq,pairClone] at h
  unfold sylvesterValue
  by_cases nonemptyF : m = 0
  · rw [ite_eq_left nonemptyF] at h
    split at h <;> try simp at h
    split at h <;> simp at h
    subst x; simpa [signed,nonemptyF,Represents] using hz
  rw [ite_eq_right nonemptyF] at h
  by_cases nonemptyG : l = 0
  · rw [ite_eq_left nonemptyG] at h
    split at h <;> try simp at h
    split at h <;> simp at h
    subst x; simpa [signed,nonemptyG,Represents] using hz
  rw [ite_eq_right nonemptyG] at h
  rw [ite_eq_right (not_or_intro nonemptyF nonemptyG)]
  obtain ⟨p,hp,h⟩ := splitBind h
  obtain ⟨q,hq,h⟩ := splitBind h
  have ep : p.val = m - 1 := by simpa [Aeneas.Std.Slice.length,fl] using subNat hp
  have eq : q.val = l - 1 := by simpa [Aeneas.Std.Slice.length,gl] using subNat hq
  split at h <;> simp at h
  split at h <;> try simp at h
  split at h <;> try simp at h
  split at h <;> try simp at h
  split at h
  case' isFalse => split at h <;> try simp at h
  all_goals
    split at h <;> try simp at h
    obtain ⟨s,hs,h⟩ := splitBind h
    obtain ⟨width,hw,h⟩ := splitBind h
    obtain ⟨size,hd,h⟩ := splitBind h
    split at h <;> try simp at h
    obtain ⟨first,hf',h⟩ := splitBind h
    obtain ⟨count,hc,h⟩ := splitBind h
    obtain ⟨entries,he,h⟩ := splitBind h
    have layout := gridOk hf hg hz hc he
    have correct := determinant_spec layout ho h
    rwa [show width.val = m - 1 + (l - 1) - j.val by rw [subNat hw,plus hs,ep,eq],
      show first.val = l - 1 - j.val by rw [subNat hf',eq],
      show size.val = m - 1 + (l - 1) - j.val - j.val by rw [subNat hd,subNat hw,plus hs,ep,eq]] at correct

/-- The symbolic discriminant satisfies the signed resultant identity,
    with a nonzero leading coefficient. No rational-function division is
    involved: the quotient itself lies in the Gaussian polynomial ring. -/
theorem discriminant_spec {r x : Signed} {l : GaussianPolynomial} {d : Usize}
    (hr : Valid n o r.magnitude) (hl : Valid n o l)
    (h : discriminant_value r l d run = ok (.Ok (some x))) :
    Valid n o x.magnitude ∧ poly n l ≠ 0 ∧
      signed n x * poly n l =
        if (d.val * (d.val - 1) / 2) % 2 = 1 then -signed n r else signed n r := by
  simp only [discriminant_value,core.result.Result.Insts.CoreOpsTry.branch] at h
  split at h <;> simp at h
  split at h <;> try simp at h
  pair_return q,hq from h
  obtain ⟨i,hi,h⟩ := splitBind h
  obtain ⟨p,hp,h⟩ := splitBind h
  obtain ⟨v,hv,h⟩ := splitBind h
  obtain ⟨k,hk,h⟩ := splitBind h
  have two : (2#usize : Usize).val ≠ 0 := by decide
  obtain ⟨w,hw,ev⟩ := UScalar.div_spec p two
  rw [hv] at hw; simp at hw; subst w
  have modulus := post (UScalar.rem_spec v two) hk
  have parity : k.val = (d.val * (d.val - 1) / 2) % 2 := by
    rw [modulus,ev,times hp,subNat hi]; rfl
  obtain ⟨valid,nz,division⟩ := divideExact hr hl hq
  by_cases odd : k = 1#usize
  · rw [ite_eq_left odd] at h
    simp at h; subst x
    have ep : (d.val * (d.val - 1) / 2) % 2 = 1 := parity.symm.trans (congrArg UScalar.val odd)
    refine ⟨valid,nz,?_⟩
    rw [ite_eq_left ep]
    cases e : r.negative <;> simp [signed,e,division]; exact neg_mul (poly n q) (poly n l)
  · rw [ite_eq_right odd] at h
    simp at h; subst x
    have ep : (d.val * (d.val - 1) / 2) % 2 ≠ 1 := by
      intro e; exact odd (UScalar.eq_of_val_eq (parity.trans e))
    refine ⟨valid,nz,?_⟩
    rw [ite_eq_right ep]
    cases e : r.negative <;> simp [signed,e,division]; exact neg_mul (poly n q) (poly n l)

end Verin.Verified.Checking.Bareiss
