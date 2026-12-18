module
public import Verin.Verified.Checking.Reading.Interface
import Verin.Verified.Checking.Storage

/-! Certificate checking over the Stage 3 polynomial interface. The laws
are hypotheses, quantified over returning calls, not axioms for the Rust
implementation. Instantiating them for the polynomial representation is the
separate Stage 3a obligation. -/
@[expose] public noncomputable section
open Aeneas Std Result WP verin_checking.core.algebra
namespace Verin.Verified.Checking.Algebra
open Returned Reading
open Poly (Exec)

structure CertificateSpec {A P : Type} (ops : CertificateAlgebra A P) (a : A)
    (env : Environment) (eval : P → ℂ) where
  reading : AlgebraSpec ops.readingReadingAlgebraInst a env eval
  equal : ∀ {p q}, reading.valid p → reading.valid q →
    ops.equal a p q = ok true → eval p = eval q

private theorem degree_bound {orders : Aeneas.Std.Slice U64} {d : U64}
    (h : degree orders = ok d) : ∀ k ∈ orders.val, k.val ≤ d.val := by
  unfold degree degree_loop at h
  let Inv (p : U64 × Usize) := p.2.val ≤ orders.val.length ∧
    ∀ (k : ℕ) (hk : k < orders.val.length), k < p.2.val → orders.val[k].val ≤ p.1.val
  refine loopOk (fun p => degree_loop.body orders p.1 p.2)
    (fun p out => out = d → Inv p → _) ?_ ?_ _ _ h rfl ?_
  · rintro ⟨v,i⟩ _ hd rfl ⟨bound, good⟩
    simp only [degree_loop.body] at hd
    split at hd
    · obtain ⟨x, _, hd⟩ := splitBind hd
      obtain ⟨_, _, hd⟩ := splitBind hd
      obtain ⟨_, _, hd⟩ := splitBind hd
      simp at hd
    · rename_i stop
      simp at hd; subst v
      intro k hk
      obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp hk
      have eql : i.val = orders.val.length := by dsimp at bound; scalar_tac
      exact good _ hi' (by dsimp; omega)
  · rintro ⟨v,i⟩ ⟨out,j⟩ _ hs ih rfl ⟨bound, good⟩
    simp only [degree_loop.body] at hs
    split at hs
    · rename_i more
      have ib : i.val < orders.val.length := by scalar_tac
      have idx : Aeneas.Std.Slice.index_usize orders i = ok orders.val[i.val] := by
        simp [Aeneas.Std.Slice.index_usize, Aeneas.Std.Slice.getElem?_Usize_eq, ib]
      simp only [idx, bind_ok] at hs
      obtain ⟨w, hw, hs⟩ := splitBind hs
      obtain ⟨ts, ht, hs⟩ := splitBind hs
      simp at hs; obtain ⟨rfl, rfl⟩ := hs
      have js := Dense.plus ht
      apply ih rfl
      refine ⟨by dsimp; scalar_tac, ?_⟩
      intro k hk earlier
      dsimp at earlier ⊢
      have max₁ : v.val ≤ w.val := by
        split at hw
        · simp_all; scalar_tac
        · simp_all
      have max₂ : orders.val[i.val].val ≤ w.val := by split at hw <;> simp_all
      by_cases ke : k = i.val
      · subst k; exact max₂
      exact (good k hk (by scalar_tac)).trans max₁
    · simp at hs
  · refine ⟨by simp, ?_⟩
    intro k hk hlt; scalar_tac

/-- The extracted maximum cannot authorize a degree without a separate
attestation that some coefficient at the reported order is nonzero. -/
theorem degree_spec {orders : Aeneas.Std.Slice U64} {witness : Option U64} {claimed : U64}
    (h : degree_certificate orders witness claimed = ok true)
    (nonzero : ℕ → Prop)
    (coverage : ∀ k, nonzero k → ∃ d ∈ orders.val, d.val = k)
    (attested : ∀ w, witness = some w → nonzero w.val) :
    IsGreatest {k | nonzero k} claimed.val := by
  cases witness with
  | none => simp [degree_certificate] at h
  | some w =>
    simp only [degree_certificate] at h
    split at h
    · rename_i same
      subst w
      obtain ⟨d, hd, h⟩ := splitBind h
      simp at h; subst d
      refine ⟨attested _ rfl, ?_⟩
      intro k hk
      obtain ⟨v, hv, rfl⟩ := coverage k hk
      exact degree_bound hd v hv
    · simp at h

variable {A P : Type} {ops : CertificateAlgebra A P} {a : A} {env : Environment}
  {v : P → ℂ} (s : CertificateSpec ops a env v)

local macro "branch_simp" " at " h:ident : tactic =>
  `(tactic| simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $h:ident)

local macro "polynomial_step" p:ident hp:ident h:ident : tactic =>
  `(tactic| (obtain ⟨res, $hp, $h⟩ := splitBind $h
             rcases res with (_ | $p) | _ <;> branch_simp at $h))

/-- Both multiply-back identities hold, and the claimed linear combination
holds when supplied. Neither conclusion asserts integral normalization. -/
theorem gcd_cofactors_spec {c : Cofactors P} {bezout : Option (P × P)} {run : Exec}
    (va : s.reading.valid c.a) (vb : s.reading.valid c.b) (vg : s.reading.valid c.gcd)
    (vqa : s.reading.valid c.a_cofactor) (vqb : s.reading.valid c.b_cofactor)
    (valid : ∀ x y, bezout = some (x, y) → s.reading.valid x ∧ s.reading.valid y)
    (h : gcd_cofactors ops a c bezout run = ok (.Ok (some true))) :
    v c.a = v c.gcd * v c.a_cofactor ∧ v c.b = v c.gcd * v c.b_cofactor ∧
      ∀ x y, bezout = some (x, y) → v x * v c.a + v y * v c.b = v c.gcd := by
  unfold gcd_cofactors at h
  polynomial_step pa ha h
  polynomial_step pb hb h
  obtain ⟨ta, hta, h⟩ := splitBind h
  cases ta <;> simp at h
  obtain ⟨tb, htb, h⟩ := splitBind h
  cases tb <;> simp at h
  have ⟨vpa, epa⟩ := s.reading.product vg vqa ha
  have ⟨vpb, epb⟩ := s.reading.product vg vqb hb
  refine ⟨(s.equal vpa va hta).symm.trans epa, (s.equal vpb vb htb).symm.trans epb, ?_⟩
  intro x y he
  obtain ⟨vx, vy⟩ := valid x y he
  subst bezout
  polynomial_step sa hsa h
  polynomial_step tb htb h
  obtain ⟨res, hz, h⟩ := splitBind h
  cases res with
  | Err => branch_simp at h
  | Ok z =>
    branch_simp at h
    obtain ⟨b, hb, h⟩ := splitBind h
    simp at h; subst b
    have ⟨vsa, esa⟩ := s.reading.product vx va hsa
    have ⟨vtb, etb⟩ := s.reading.product vy vb htb
    have ⟨vz, ez⟩ := s.reading.sum vsa vtb hz
    rw [← esa, ← etb, ← ez]
    exact s.equal vz vg hb

/-- In a polynomial ring, the same three identities show greatestness
with respect to divisibility. Coefficient normalization is additional. -/
theorem gcd_of_identities {R : Type*} [CommRing R] {a b g u v s t : R}
    (ha : a = g * u) (hb : b = g * v) (h : s * a + t * b = g) :
    g ∣ a ∧ g ∣ b ∧ ∀ d, d ∣ a → d ∣ b → d ∣ g := by
  refine ⟨⟨u, ha⟩, ⟨v, hb⟩, ?_⟩
  intro d da db
  rw [← h]
  exact dvd_add (dvd_mul_of_dvd_right da s) (dvd_mul_of_dvd_right db t)

private theorem plus64 {a b c : U64} (h : (a + b : Result U64) = ok c) :
    c.val = a.val + b.val := by
  have e := UScalar.add_equiv a b; rw [h] at e; exact e.2.1

/-- Lower bounds on actual degrees come from the adapter, just as for
`degree_spec`. The remainder needs only an upper bound: cancellations can
lower it but cannot invalidate the checked strict inequality. -/
theorem pseudo_division_spec {c : Pseudo P} {run : Exec}
    (va : s.reading.valid c.dividend) (vb : s.reading.valid c.divisor)
    (vl : s.reading.valid c.leading) (vr : s.reading.valid c.remainder)
    (vq : s.reading.valid c.quotient)
    (h : pseudo_division ops a c run = ok (.Ok (some true))) :
    c.divisor_degree.val ≤ c.dividend_degree.val ∧
    (∀ d, c.remainder_degree = some d → d.val < c.divisor_degree.val) ∧
    v c.leading ^ (c.dividend_degree.val - c.divisor_degree.val + 1) * v c.dividend =
      v c.quotient * v c.divisor + v c.remainder := by
  simp only [pseudo_division] at h
  split at h
  case' h_2 r hr =>
    split at h
    · simp at h
    rename_i small
    have lower : ∀ d, c.remainder_degree = some d → d.val < c.divisor_degree.val := by
      intro d hd; rw [hr] at hd; simp at hd; subst d; scalar_tac
  case' h_1 hr =>
    have lower : ∀ d, c.remainder_degree = some d → d.val < c.divisor_degree.val := by simp [hr]
  all_goals
    split at h
    · simp at h
    rename_i ordered
    split at h
    · simp at h
    obtain ⟨diff, hd, h⟩ := splitBind h
    obtain ⟨exp, he, h⟩ := splitBind h
    have de := UScalar.sub_equiv c.dividend_degree c.divisor_degree
    rw [hd] at de
    have ee := plus64 he
    polynomial_step scale hs h
    polynomial_step left hl h
    polynomial_step qb hq h
    obtain ⟨res, hz, h⟩ := splitBind h
    cases res with
    | Err => branch_simp at h
    | Ok z =>
      branch_simp at h
      obtain ⟨b, hb, h⟩ := splitBind h
      simp at h; subst b
      have ⟨vs, es⟩ := s.reading.power vl hs
      have ⟨vl', el⟩ := s.reading.product vs va hl
      have ⟨vqb, eqb⟩ := s.reading.product vq vb hq
      have ⟨vz, ez⟩ := s.reading.sum vqb vr hz
      refine ⟨by scalar_tac, lower, ?_⟩
      convert s.equal vl' vz hb using 1
      · have en : exp.val = c.dividend_degree.val - c.divisor_degree.val + 1 := by
          have := de.2.1; scalar_tac
        rw [el, es, en]
      · rw [ez, eqb]

/-- In the short case the quotient is zero and the remainder is exactly the dividend. -/
theorem short_pseudo_spec {p r q : P}
    (vp : s.reading.valid p) (vr : s.reading.valid r) (vq : s.reading.valid q)
    (h : short_pseudo ops a p r q = ok true) : v p = v r ∧ v q = 0 := by
  unfold short_pseudo at h
  obtain ⟨b, hb, h⟩ := splitBind h
  cases b <;> simp at h
  exact ⟨s.equal vp vr hb, s.reading.zero_value _ ((s.reading.zero_test vq h).mp rfl)⟩

end Verin.Verified.Checking.Algebra
