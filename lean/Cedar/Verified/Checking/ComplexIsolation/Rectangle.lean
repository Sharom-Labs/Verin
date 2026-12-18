module
public import Cedar.Verified.Checking.ComplexIsolation.Jet
import all Cedar.Verified.Checking.Gaussian
import all Cedar.Extracted.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result WP Polynomial cedar_arithmetic rational integer
open cedar_checking.core.gaussian cedar_checking.core.solutions
namespace Cedar.Verified.Checking.ComplexIsolation
open Returned Isolation
open cedar_checking.core.isolation.complex
variable {run : Poly.Exec} {env : Environment} {lits : Claim.LitTable}

def Region (a : Rectangle) : Set ℂ := {z | In a.re z.re ∧ In a.im z.im}
def Interior (a : Rectangle) : Set ℂ := {z |
    (val a.re.lo < z.re ∧ z.re < val a.re.hi) ∧ (val a.im.lo < z.im ∧ z.im < val a.im.hi)}
def NormalRectangle (a : Rectangle) := NormalBox a.re ∧ NormalBox a.im
def Width (a : Rectangle) : ℝ := (val a.re.hi - val a.re.lo) + (val a.im.hi - val a.im.lo)

theorem interior_subset (a : Rectangle) : Interior a ⊆ Region a := by
  intro z ⟨⟨l,r⟩,b,t⟩; exact ⟨⟨l.le,r.le⟩,b.le,t.le⟩

theorem fits_sound {x r : Rational} {a : Box} (nx : Normal x) (nr : Normal r) (na : NormalBox a)
    (h : fits x r a run = ok (.Ok true)) : val a.lo < val x-val r ∧ val x+val r < val a.hi := by
  simp only [fits,core.result.Result.Insts.CoreOpsTry.branch] at h
  rational_return l,hl from h
  rational_return u,hu from h
  pair_return b,hb from h
  cases b <;> simp at h
  obtain ⟨nl,el⟩ := qDifferenceHolds run _ _ l nx nr hl
  obtain ⟨nu,eu⟩ := qSumHolds run _ _ u nx nr hu
  have left := (less_sound na.1 nl hb).mp rfl
  have right := (less_sound nu na.2 h).mp rfl
  exact ⟨by simpa [val,el] using left,by simpa [val,eu] using right⟩

def Margin (a : Rectangle) (c : ℂ) (r : ℝ) : Prop :=
  (val a.re.lo < c.re-r ∧ c.re+r < val a.re.hi) ∧ (val a.im.lo < c.im-r ∧ c.im+r < val a.im.hi)

theorem inner_disk {a : Rectangle} {c : ℂ} {r : ℝ} (h : Margin a c r) :
    Metric.closedBall c r ⊆ Interior a := by
  intro z hz
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  have re := (Complex.abs_re_le_norm (z-c)).trans hz
  have im := (Complex.abs_im_le_norm (z-c)).trans hz
  rw [Complex.sub_re,abs_le] at re
  rw [Complex.sub_im,abs_le] at im
  rcases h with ⟨⟨lo,hi⟩,bot,top⟩
  exact ⟨⟨by linarith [re.1],by linarith [re.2]⟩,by linarith [im.1],by linarith [im.2]⟩

theorem outer_disk {a : Rectangle} {c : ℂ} (hc : c ∈ Region a) :
    Region a ⊆ Metric.closedBall c (Width a) := by
  intro z hz
  rw [Metric.mem_closedBall,dist_eq_norm]
  apply (norm_le_taxicab _).trans
  have re : |z.re-c.re| ≤ val a.re.hi-val a.re.lo := abs_le.mpr ⟨by linarith [hz.1.1,hc.1.2],by linarith [hz.1.2,hc.1.1]⟩
  have im : |z.im-c.im| ≤ val a.im.hi-val a.im.lo := abs_le.mpr ⟨by linarith [hz.2.1,hc.2.2],by linarith [hz.2.2,hc.2.1]⟩
  simpa [taxicab,Width] using add_le_add re im

 structure Singleton (p : ℂ[X]) (a : Rectangle) : Prop where
  unique : ∃! z, z ∈ Region a ∧ p.IsRoot z
  strict : ∀ z ∈ Region a, p.IsRoot z → z ∈ Interior a

set_option maxHeartbeats 1600000 in
theorem isolate_sound {p : Coeffs} {a : Rectangle} {hint : Newton}
    (table : Table env lits) (na : NormalRectangle a) (nc : Canonical hint.center)
    (nr : Normal hint.radius) (ns : Canonical hint.step)
    (h : isolate p a hint lits run = ok (.Ok true)) : Singleton (Solutions.polynomial env p) a := by
  simp only [isolate,rat_zero,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,one_mk] at h
  pair_return pos,hpos from h
  cases pos <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h
  · simp at h
  pair_return re,hre from h
  cases re <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h
  · simp at h
  pair_return im,him from h
  cases im <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h
  · simp at h
  have rpos : 0 < val hint.radius := by
    have h := (less_sound zero_normal.1 nr hpos).mp rfl
    change val zeroQ < _ at h
    simpa [val,zeroQ_v] using h
  have margin : Margin a (denote hint.center) (val hint.radius) :=
    ⟨fits_sound nc.1 nr na.1 hre,fits_sound nc.2 nr na.2 him⟩
  have cc := interior_subset a (inner_disk margin (Metric.mem_closedBall_self rpos.le))
  have width_nonneg : 0 ≤ Width a := add_nonneg (sub_nonneg.mpr (cc.1.1.trans cc.1.2)) (sub_nonneg.mpr (cc.2.1.trans cc.2.2))
  rational_return w,hw from h
  rational_return t,ht from h
  rational_return R,hR from h
  rational_return twice,htwice from h
  pair_return cn,hcn from h
  pair_return j,hj from h
  obtain ⟨nw,ew⟩ := qDifferenceHolds run _ _ w na.1.2 na.1.1 hw
  obtain ⟨nt,et⟩ := qDifferenceHolds run _ _ t na.2.2 na.2.1 ht
  obtain ⟨nR,eR⟩ := qSumHolds run _ _ R nw nt hR
  obtain ⟨ntwice,etwice⟩ := qSumHolds run _ _ twice nR nR htwice
  have size : val twice = Width a + Width a := by simp [val,Width,etwice,eR,ew,et]
  obtain ⟨nb,eb⟩ := norm_sound nc hcn
  have jet := horner_sound table nc nb ntwice width_nonneg (by rw [eb]; exact norm_le_taxicab _) size hj
  pair_return sd,hsd from h
  pair_return lin,hlin from h
  pair_return l,hl from h
  pair_return n,hn from h
  rational_return err,herr from h
  rational_return defect,hdefect from h
  rational_return dbl,hdbl from h
  simp only [Rational.ONE,Integer.ONE,Integer.small,bind_ok] at h
  pair_return bounded,hbound from h
  cases bounded <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h
  · simp at h
  pair_return sv,hsv from h
  pair_return drift,hdrift from h
  rational_return dd,hdd from h
  obtain ⟨nsd,esd⟩ := mulOk ns jet.slope run hsd
  obtain ⟨nlin,elin⟩ := sub_sound (show Canonical gOne from ⟨oneQ_b.1,zero_normal.1⟩) nsd hlin
  obtain ⟨nl,el⟩ := norm_sound nlin hl
  obtain ⟨nn,en⟩ := norm_sound ns hn
  obtain ⟨ne,ee⟩ := qProductHolds run _ _ err nn jet.error herr
  obtain ⟨nd,ed⟩ := qSumHolds run _ _ defect nl ne hdefect
  obtain ⟨ndbl,edbl⟩ := qSumHolds run _ _ dbl nd nd hdbl
  have dbl_eq : val dbl = val defect + val defect := by simp [val,edbl]
  have lt1 := (less_sound ndbl oneQ_b.1 hbound).mp rfl
  change val dbl < val oneQ at lt1
  have defeq : val defect = taxicab (1-denote hint.step * denote j.slope) + taxicab (denote hint.step)*val j.error := by
    simp [val,ed,el,ee,en,elin,esd,gOne_v]
  have rate : ‖1-denote hint.step*denote j.slope‖ + ‖denote hint.step‖*val j.error < 1/2 := by
    have one : val oneQ = 1 := by simp [val,oneQ_v]
    have le := add_le_add (norm_le_taxicab (1-denote hint.step*denote j.slope))
      (mul_le_mul_of_nonneg_right (norm_le_taxicab (denote hint.step)) jet.positive)
    linarith
  obtain ⟨nsv,esv⟩ := mulOk ns jet.value run hsv
  obtain ⟨ndrift,edrift⟩ := norm_sound nsv hdrift
  obtain ⟨ndd,edd⟩ := qSumHolds run _ _ dd ndrift ndrift hdd
  have lt := (less_sound ndd nr h).mp rfl
  have eq : val dd = val drift + val drift := by simp [val,edd]
  have le := norm_le_taxicab (denote hint.step * (Solutions.polynomial env p).eval (denote hint.center))
  rw [← jet.atCenter,← esv,← edrift] at le
  have driftlt : ‖denote hint.step * (Solutions.polynomial env p).eval (denote hint.center)‖ < val hint.radius/2 := by
    rw [← jet.atCenter,← esv]; linarith
  obtain ⟨one,strict⟩ := isolate_of_defect rpos (inner_disk margin) (interior_subset a) (outer_disk cc) jet.defect rate driftlt
  exact ⟨one,strict⟩

end Cedar.Verified.Checking.ComplexIsolation
