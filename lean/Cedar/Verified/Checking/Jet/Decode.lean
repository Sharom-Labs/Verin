module
public import Cedar.Verified.Checking.Jet.Branch
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Filter Topology Asymptotics Aeneas Std Result
open cedar_checking.core.jet cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Jet
open Returned Identity Derivative
variable {α : Type} {s : Scale α} {a b c r : Sparse} {x y : Mono} {run : Poly.Exec} {k l : Usize}

/-! Compositional contract of the handle adapter. `Reads` is equality of
    *values* on the actual punctured path, including the original domain.
    No premise mentions Taylor coefficients, asymptotic errors or limits of
    the answer. The only regularity premise is discharged by `read_ok`. -/

def Reads (s : Scale α) (j : ℤ) (e : Germ) (D : α → Prop) (f : F α) :=
  regular s e → ∀ᶠ x in s.atPoint, D x ∧ f x = shifted s j e x

variable {e d : Germ} {j i : ℤ} {D B : α → Prop} {f g : F α}

abbrev lit (c : Gaussian) : Germ := .Leaf (scalar c)
abbrev scale (c : Gaussian) (e : Germ) := Germ.Mul (lit c) e
abbrev shiftBy (k : Usize) (e : Germ) := Germ.Mul (.Leaf ⟨k,0#usize,0#usize,coeff 1#i64⟩) e

theorem Reads.leaf (s : Scale α) (j : ℤ) (m : Mono) :
    Reads s j (.Leaf m) (fun _ => True) (fun x => s.z x ^ j *
      ((denote m.scalar * s.param ^ m.param.val) * (s.z x ^ m.degree.val * s.L x ^ m.logs.val))) :=
  fun _ => Eventually.of_forall fun _ => ⟨trivial,rfl⟩

theorem Reads.raise (a : Reads s j e D f) (eq : i + k.val = j) : Reads s i (shiftBy k e) D f := by
  intro h
  filter_upwards [a h.2,s.punctured] with x hx nz
  refine ⟨hx.1,?_⟩
  simp [hx.2,shifted,value,term,weight,coeff_val,← eq,zpow_add₀ nz,mul_assoc]

theorem Reads.remove (a : Reads s j e D f) (eq : j + k.val = i) : Reads s i (.Remove k e) D f := by
  intro h
  filter_upwards [a h,s.punctured] with x hx nz
  refine ⟨hx.1,?_⟩
  simp [hx.2,shifted,value,← eq,zpow_add₀ nz,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ nz)]

theorem Reads.add (a : Reads s j e D f) (b : Reads s j d B g) :
    Reads s j (.Add e d) (fun x => D x ∧ B x) (f+g) := by
  intro h
  filter_upwards [a h.1,b h.2] with x hx hy
  exact ⟨⟨hx.1,hy.1⟩,by simp [hx.2,hy.2,shifted,value,mul_add]⟩

theorem Reads.mul (a : Reads s j e D f) (b : Reads s i d B g) :
    Reads s (j+i) (.Mul e d) (fun x => D x ∧ B x) (f*g) := by
  intro h
  filter_upwards [a h.1,b h.2,s.punctured] with x hx hy nz
  exact ⟨⟨hx.1,hy.1⟩,by simp [hx.2,hy.2,shifted,value,zpow_add₀ nz];ring⟩

@[simp] theorem value_lit (s : Scale α) (g : Gaussian) : value s (lit g) = fun _ => denote g :=
  term_scalar ..

@[simp] theorem value_scale (s : Scale α) (g : Gaussian) (e : Germ) :
    value s (scale g e) = (fun _ => denote g) * value s e := by rw [scale,value,value_lit]

theorem Reads.exp (a : Reads s 0 e D f) : Reads s 0 (.Compose false e) D (Complex.exp ∘ f) := by
  intro h
  filter_upwards [a h.1] with x hx
  exact ⟨hx.1,by simp [hx.2,shifted,value,outer]⟩

/-- The two occurrences of the argument in Euler's formulas need not
    be physically shared, but must read the same expression. -/
theorem Reads.circular (a : Reads s 0 e D f) (b : Reads s 0 d D f)
    {u v w half minus : Gaussian} (hu : denote u = Complex.I) (hv : denote v = -Complex.I)
    (hw : denote w = 1/2 * -Complex.I) (hh : denote half = 1/2) (hm : denote minus = -1) :
    let l := Germ.Compose false (scale u e)
    let r := Germ.Compose false (scale v d)
    Reads s 0 (scale w (.Add l (scale minus r))) D (Complex.sin ∘ f) ∧
    Reads s 0 (scale half (.Add l r)) D (Complex.cos ∘ f) := by
  constructor <;> intro h
  · filter_upwards [a h.2.1.1.2,b h.2.2.2.1.2] with x hx hy
    refine ⟨hx.1,?_⟩
    simp [shifted] at hx hy
    simp [shifted,value,term_scalar,outer,hu,hv,hw,hm,← hx.2,← hy.2,Complex.sin,mul_comm Complex.I]; ring
  · filter_upwards [a h.2.1.1.2,b h.2.2.1.2] with x hx hy
    refine ⟨hx.1,?_⟩
    simp [shifted] at hx hy
    simp [shifted,value,term_scalar,outer,hu,hv,hh,← hx.2,← hy.2,Complex.cos,mul_comm Complex.I]; ring
