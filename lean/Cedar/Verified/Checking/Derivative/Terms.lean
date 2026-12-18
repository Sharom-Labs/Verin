module
public import Cedar.Verified.Checking.Derivative.Meaning
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.derivative
open cedar_checking.core.euler (Term Linear Side)
open cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Derivative
open Euler Returned
variable {ρ : ℕ → ℂ} {e : Input} {x : Linear} {t : Term}

/-- Both the typing premise for the Euler decision procedure and the
    numeric value, including definedness at this specialization. -/
structure Rep (ρ : ℕ → ℂ) (t : Term) (z : ℂ) : Prop where
  valid : validTerm t
  eq : meaning ρ t = .number z

variable {u : Term} {a b : ℂ}

theorem Rep.add (l : Rep ρ t a) (r : Rep ρ u b) : Rep ρ (.Add t u) (a+b) :=
  ⟨⟨l.valid,r.valid⟩,by rw [meaning,l.eq,r.eq];rfl⟩

theorem Rep.mul (l : Rep ρ t a) (r : Rep ρ u b) : Rep ρ (.Multiply t u) (a*b) :=
  ⟨⟨l.valid,r.valid⟩,by rw [meaning,l.eq,r.eq];rfl⟩

theorem Rep.pow (l : Rep ρ t a) (n : I64) (h : a ≠ 0 ∨ 0 ≤ n.val) :
    Rep ρ (.Power t n) (a ^ n.val) := by
  refine ⟨l.valid,?_⟩
  simp only [meaning,l.eq,combine,interpret,ite_eq_left ((Cedar.Rules.integerDomain _ _).mpr h),
    Complex.cpow_intCast]

theorem Rep.div (l : Rep ρ t a) (r : Rep ρ u b) (nz : b ≠ 0) :
    Rep ρ (.Multiply t (.Power u (-1)#i64)) (a/b) := by
  simpa [div_eq_mul_inv] using l.mul (r.pow (-1)#i64 (.inl nz))

def coeff (n : I64) : Gaussian :=
  ⟨⟨⟨.Small n⟩,⟨.Small 1#i64⟩⟩,⟨⟨.Small 0#i64⟩,⟨.Small 1#i64⟩⟩⟩

open cedar_arithmetic integer rational in
theorem coeff_mk (n : I64) : Gaussian.from_i64 n = ok (coeff n) := by
  simp [Gaussian.from_i64,Integer.from_i64,Integer.small,Rational.from_integer,Integer.ONE,
    real_mk,zeroQ,coeff]

theorem coeff_ok (ρ : ℕ → ℂ) (n : I64) : Rep ρ (.Constant (coeff n)) (n.val : ℂ) := by
  refine ⟨⟨(from_integer_normal ⟨.Small n⟩ trivial).1,zero_normal.1⟩,?_⟩
  rw [meaning]; congr 1
  apply Complex.ext <;> simp [denote,coeff,ratValue,Cedar.Verified.value]

theorem Rep.neg (l : Rep ρ t a) :
    Rep ρ (.Multiply (.Constant (coeff (-1)#i64)) t) (-a) := by
  simpa using (coeff_ok ρ (-1)#i64).mul l

theorem zero_ok (ρ : ℕ → ℂ) : Rep ρ (.Constant (coeff 0#i64)) 0 := by
  simpa using coeff_ok ρ 0#i64

theorem seed_ok {i : Usize} (ρ : ℕ → ℂ) (h : seed i = ok t) :
    Rep ρ t (if i.val = 1 then 1 else 0) := by
  have eq : i = 1#usize ↔ i.val = 1 := by scalar_tac
  simp only [seed,eq,zero_mk,one_mk,bind_ok] at h
  split at h <;> simp at h <;> subst t
  · rename_i hi; rw [ite_eq_left hi]; simpa using! coeff_ok ρ 1#i64
  · rename_i hi; rw [ite_eq_right hi]; exact zero_ok ρ

theorem copy_ok (x : Linear) : cedar_checking.core.derivative.copy x = ok x := by
  induction x <;> rw [cedar_checking.core.derivative.copy] <;>
    simp_all [Gaussian.Insts.CoreCloneClone.clone,ratClone]

theorem rate_ok (ρ : ℕ → ℂ) (hx : legal x) (h : rate x = ok t) : Rep ρ t (velocity x) := by
  induction x generalizing t with
  | Basis i => rw [rate] at h; exact seed_ok ρ h
  | Sum a b ia ib =>
    rw [rate] at h
    obtain ⟨l,hl,h⟩ := splitBind h
    obtain ⟨r,hr,h⟩ := splitBind h
    simp [add] at h; subst t
    exact (ia hx.1 hl).add (ib hx.2 hr)
  | Scale c a ia =>
    rw [rate] at h
    simp only [Gaussian.Insts.CoreCloneClone.clone,ratClone,bind_ok] at h
    obtain ⟨l,hl,h⟩ := splitBind h
    simp [mul] at h; subst t
    exact (show Rep ρ (.Constant c) (denote c) from ⟨hx.1,rfl⟩).mul (ia hx.2 hl)
