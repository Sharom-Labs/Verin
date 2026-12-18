module
public import Cedar.Verified.Checking.Units.Monomial
import all Cedar.Verified.Checking.Gaussian

/-! Soundness of the extracted reader. The adapter supplies the table:
    catalogue units expand to positive rational scales and axis powers;
    expressions and sign facts are reflected in its valuation hypotheses. -/
@[expose] public noncomputable section
open Aeneas Std Result WP cedar_arithmetic integer rational
open cedar_checking.core.units
namespace Cedar.Verified.Checking.Units
open Poly (Exec)
open Returned
open Cedar.Rules (PowerDefined)

/-- All valuations sharing a table obey these hypotheses. In particular this
    does not assume that a power in the table is defined. -/
structure Table (nodes : Aeneas.Std.Slice Node) (axis val : ℕ → ℂ) : Prop where
  nonnegative : ∀ (i : ℕ) (n : Node), nodes.val[i]? = some n → n.nonnegative = true → Nonnegative (val i)
  nonzero : ∀ (i : ℕ) (n : Node), nodes.val[i]? = some n → n.nonzero = true → val i ≠ 0
  kind : ∀ (i : ℕ) (n : Node), nodes.val[i]? = some n → match n.kind with
    | .Number x => Normal x ∧ val i = (ratValue x : ℂ)
    | .Atom a => val i = axis a.val
    | .Product l r => val i = val l.val * val r.val
    | .Power x q => Normal q ∧ val i = pow (val x.val) (ratValue q)

/-- Reading must check that each source power has a value, not just that
    the totalized Mathlib powers satisfy an algebraic identity. -/
inductive Defined (nodes : Aeneas.Std.Slice Node) (val : ℕ → ℂ) : ℕ → Prop
  | number {i n x} : nodes.val[i]? = some n → n.kind = .Number x → Defined nodes val i
  | atom {i n a} : nodes.val[i]? = some n → n.kind = .Atom a → Defined nodes val i
  | product {i n l r} : nodes.val[i]? = some n → n.kind = .Product l r →
      Defined nodes val l.val → Defined nodes val r.val → Defined nodes val i
  | power {i n b q} : nodes.val[i]? = some n → n.kind = .Power b q →
      Defined nodes val b.val → PowerDefined (val b.val) (ratValue q : ℂ) → Defined nodes val i

private theorem sliceRead {α : Type} (nodes : Aeneas.Std.Slice α) (i : Usize) (h : i.val < nodes.val.length) :
    Aeneas.Std.Slice.index_usize nodes i = ok nodes.val[i.val] := by
  simp [Aeneas.Std.Slice.index_usize, Aeneas.Std.Slice.getElem?_Usize_eq, h]

private theorem signDomain {nodes : Aeneas.Std.Slice Node} {axis val} (table : Table nodes axis val) {i n}
    (hn : nodes.val[i]? = some n) {p : Rational} (hp : Normal p) (h : domain p n = ok true) :
    val i ≠ 0 ∨ 0 ≤ ratValue p := by
  unfold domain at h
  obtain ⟨s,hs,h⟩ := splitBind h
  split at h
  · right; apply le_of_not_gt
    intro neg
    have := (negativeOfRat hp hs).mpr neg
    scalar_tac
  · exact .inl (table.nonzero _ _ hn (by simpa using h))

private theorem prodBranch {nodes : Aeneas.Std.Slice Node} {axis val} (table : Table nodes axis val) {i j l r}
    (hl : nodes.val[i]? = some l) (hr : nodes.val[j]? = some r) {p : Rational} (hp : Normal p)
    (h : product_branch p l r = ok true) :
    (∃ z : ℤ, ratValue p = z) ∨ Nonnegative (val i) ∧ Nonnegative (val j) := by
  simp only [product_branch,is_integer_eq _ hp,bind_ok,decide_eq_true_eq] at h
  split at h
  · rename_i e; exact .inl (integral hp e)
  · split at h
    · rename_i e; exact .inr ⟨table.nonnegative _ _ hl e,table.nonnegative _ _ hr (by simpa using h)⟩
    · simp at h

private theorem powerBranch {nodes : Aeneas.Std.Slice Node} {axis val} (table : Table nodes axis val) {i n}
    (hn : nodes.val[i]? = some n) {p : Rational} (hp : Normal p) (h : power_branch p n = ok true) :
    (∃ z : ℤ, ratValue p = z) ∨ Nonnegative (val i) := by
  simp only [power_branch,is_integer_eq _ hp,bind_ok,decide_eq_true_eq] at h
  split at h
  · rename_i e; exact .inl (integral hp e)
  · exact .inr (table.nonnegative _ _ hn (by simpa using h))

private theorem readBounds {nodes : Aeneas.Std.Slice Node} {i : Usize} (h : ¬ i ≥ nodes.len) :
    i.val < nodes.val.length := by scalar_tac

set_option maxHeartbeats 1200000 in
theorem accumulateOk {nodes : Aeneas.Std.Slice Node} {axis val} (table : Table nodes axis val)
    {root fuel : Usize} {p : Rational} {m out : Monomial} {run : Exec}
    (hp : Normal p) (hm : WellFormed axis m)
    (h : cedar_checking.core.units.accumulate nodes root p fuel m run = ok (.Ok true, out)) :
    Defined nodes val root.val ∧ PowerDefined (val root.val) (ratValue p : ℂ) ∧
      WellFormed axis out ∧ out.exponents.val.length = m.exponents.val.length ∧
      eval axis out = eval axis m * pow (val root.val) (ratValue p) := by
  generalize fuelEq : fuel.val = k
  induction k using Nat.strong_induction_on generalizing fuel root p m out with
  | ind k ih =>
    rw [cedar_checking.core.units.accumulate.eq_def] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i bound
    have rootLt := readBounds bound
    rw [sliceRead _ _ rootLt,bind_ok] at h
    let n := nodes.val[root.val]
    have atRoot : nodes.val[root.val]? = some n := by simp [n,rootLt]
    obtain ⟨d,hd,h⟩ := splitBind h
    cases d
    · simp at h
    simp only [ite_true] at h
    rw [show nodes.val[root.val].kind = n.kind from rfl] at h
    have pd := signDomain table atRoot hp hd
    have dom := power_domain _ _ pd
    have nk := table.kind _ _ atRoot
    cases e : n.kind with
    | Number x =>
      rw [e] at nk
      simp only [e] at h
      obtain ⟨good,len,ev⟩ := scaleOk hm nk.1 hp h
      exact ⟨.number atRoot e,dom,good,len,by rw [ev,nk.2]⟩
    | Atom i =>
      rw [e] at nk
      simp only [e] at h
      split at h
      · simp at h
      rename_i bound
      have hi : i.val < m.exponents.val.length := by scalar_tac
      obtain ⟨⟨r,w⟩,hr,h⟩ := splitBind h
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      subst out
      rw [nk] at pd
      obtain ⟨good,len,ev⟩ := axisOk hm hi hp pd hr
      exact ⟨.atom atRoot e,dom,good,len,by rw [ev,nk]⟩
    | Product l r =>
      rw [e] at nk
      simp only [e] at h
      split at h
      · simp at h
      rename_i lb
      split at h
      · simp at h
      rename_i rb
      have li := readBounds lb
      have ri := readBounds rb
      rw [sliceRead _ _ li,bind_ok,sliceRead _ _ ri,bind_ok] at h
      obtain ⟨b,hb,h⟩ := splitBind h
      cases b
      · simp at h
      simp only [ite_true] at h
      obtain ⟨j,hj,h⟩ := splitBind h
      have smaller : j.val < k := by
        have eq := UScalar.sub_equiv fuel 1#usize
        rw [hj] at eq
        have := eq.2.1
        scalar_tac
      obtain ⟨⟨s,w⟩,hw,h⟩ := splitBind h
      cases s <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      rename_i yes
      cases yes
      · simp at h
      simp only [ite_true] at h
      obtain ⟨dl,_,ml,el,vl⟩ := ih _ smaller hp hm hw rfl
      obtain ⟨dr,_,mr,er,vr⟩ := ih _ smaller hp ml h rfl
      have dist := prodBranch table (i := l.val) (j := r.val) (by simp [li]) (by simp [ri]) hp hb
      have ev := pow_product [val l.val,val r.val] (ratValue p) (dist.imp_right (by simp))
      refine ⟨.product atRoot e dl dr,dom,mr,er.trans el,?_⟩
      simp only [List.prod_cons,List.prod_nil,mul_one,List.map_cons,List.map_nil] at ev
      rw [vr,vl,nk,ev,mul_assoc]
    | Power b q =>
      rw [e] at nk
      simp only [e] at h
      split at h
      · simp at h
      rename_i bound
      have bi := readBounds bound
      rw [sliceRead _ _ bi,bind_ok] at h
      obtain ⟨bp,hbp,h⟩ := splitBind h
      cases bp
      · simp at h
      simp only [ite_true] at h
      obtain ⟨bq,hbq,h⟩ := splitBind h
      cases bq
      · simp at h
      simp only [ite_true] at h
      obtain ⟨r,hr,h⟩ := splitBind h
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        error.ArithmeticError.Insts.CoreConvertFromInterrupt.from] at h
      rename_i pq
      obtain ⟨j,hj,h⟩ := splitBind h
      have smaller : j.val < k := by
        have eq := UScalar.sub_equiv fuel 1#usize
        rw [hj] at eq
        have := eq.2.1
        scalar_tac
      obtain ⟨np,ep⟩ := qProductHolds run _ _ pq nk.1 hp hr
      obtain ⟨db,_,good,len,ev⟩ := ih _ smaller np hm h rfl
      have tower := pow_tower (val b.val) (ratValue q) (ratValue p) (powerBranch table (i := b.val) (by simp [bi]) hp hbp)
      exact ⟨.power atRoot e db (power_domain _ _ (signDomain table (i := b.val) (by simp [bi]) nk.1 hbq)),
        dom,good,len,by rw [ev,ep,nk.2,tower]⟩

end Cedar.Verified.Checking.Units
