module
public import Verin.Verified.Checking.Reduction
import all Verin.Verified.Checking.Gaussian

/-! The coefficient rows are the descending-power rows of shifted inputs.
The rightmost column is the polynomial encoded by the remaining columns. -/
@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.gaussian verin_checking.core.matrix
open verin_checking.core.sylvester
namespace Verin.Verified.Checking.Sylvester
open Verin.Verified.Checking.Dense Returned
open Poly (Exec)

/-- In the row beginning at `shift`, the descending coefficient at column
`c` is zero outside its support. `f` is in ascending order. -/
def shifted {k : ℕ} (f : Fin k → ℂ) (shift c : ℕ) : ℂ :=
  if h : shift ≤ c ∧ c - shift < k then f ⟨k - 1 - (c - shift), by omega⟩ else 0

def rawRow {m n : ℕ} (f : Fin m → ℂ) (g : Fin n → ℂ) (j i c : ℕ) : ℂ :=
  if i < n - 1 - j then shifted f i c else shifted g (i - (n - 1 - j)) c

/-- Evaluation of a descending list of coefficients at `x`, starting with
an arbitrary accumulated prefix. -/
def horner (row : ℕ → ℂ) (x : ℂ) (start : ℕ) : ℕ → ℂ → ℂ
  | 0, v => v
  | n + 1, v => horner row x (start + 1) n (v * x + row start)

/-- Sylvester matrix with a chosen interpretation of the polynomial column.
Dimensions `m,n` count coefficients, rather than degrees. -/
def sylvesterMatrix {m n : ℕ} (f : Fin m → ℂ) (g : Fin n → ℂ) (j : ℕ)
    (tail : (ℕ → ℂ) → ℕ → ℕ → ℂ) :
    Mat (m - 1 + (n - 1) - j - j) (m - 1 + (n - 1) - j - j) :=
  fun i c =>
    let width := m - 1 + (n - 1) - j
    let last := width - j - 1
    let row := rawRow f g j i.val
    if c.val = last then tail row width last else row c.val

/-- Evaluation of the tail column, or extraction of its `p`-th coefficient. -/
def tailMeaning : LastColumn → (ℕ → ℂ) → ℕ → ℕ → ℂ
  | .At x, row, width, last => horner row (denote x) last (width - last) 0
  | .Coefficient p, row, width, _ => row (width - 1 - p.val)

def CanonicalColumn : LastColumn → Prop
  | .At x => Canonical x
  | .Coefficient _ => True

private theorem subNat {a b c : Usize} (h : (a - b : Result Usize) = ok c) :
    c.val = a.val - b.val := by
  have e := UScalar.sub_equiv a b
  rw [h] at e
  have := e.2.1
  omega

private theorem entryOk {a : PointMatrix} {m : ℕ} {A : Mat m 1} (ha : Stores a A)
    {shift col : Usize} {z : Gaussian} (h : entry a shift col = ok z) :
    Entry z (shifted (fun i => A i 0) shift.val col.val) := by
  simp only [entry] at h
  split at h
  · rename_i before
    obtain ⟨offset, hoff, h⟩ := splitBind h
    have off := subNat hoff
    split at h
    · rename_i inside
      obtain ⟨l, hl, h⟩ := splitBind h
      obtain ⟨r, hr, h⟩ := splitBind h
      obtain ⟨raw, read, h⟩ := splitBind h
      simp [Gaussian.Insts.CoreCloneClone.clone, ratClone] at h; subst z
      have lt : offset.val < m := by rw [← ha.rows]; scalar_tac
      have one : (1#usize : Usize).val = 1 := rfl
      have bound : r.val < m := by rw [subNat hr, subNat hl, ha.rows, one]; omega
      have e := ha.read bound (j := 0#usize) (by decide) read
      have inside' : shift.val ≤ col.val ∧ col.val - shift.val < m :=
        ⟨by scalar_tac, off ▸ lt⟩
      have rv : r.val = m - 1 - (col.val - shift.val) := by
        rw [subNat hr, subNat hl, ha.rows, one, off]
      simp only [shifted, dite_eq_left inside']
      change Entry raw _
      convert e using 2
      exact Fin.ext rv.symm
    · rename_i outside
      rw [zero_mk] at h; simp at h; subst z
      have outside' : ¬ (shift.val ≤ col.val ∧ col.val - shift.val < m) := by
        rw [← off, ← ha.rows]; scalar_tac
      exact ⟨⟨gZero_b.1.1, gZero_b.2.1⟩, by simp [shifted, outside', gZero_v]⟩
  · rename_i before
    rw [zero_mk] at h; simp at h; subst z
    have outside' : ¬ (shift.val ≤ col.val ∧ col.val - shift.val < m) := by scalar_tac
    exact ⟨⟨gZero_b.1.1, gZero_b.2.1⟩, by simp [shifted, outside', gZero_v]⟩

variable {m n j : ℕ} {a b : PointMatrix} {F : Mat m 1} {G : Mat n 1}
variable {s : Sylvester} {row col : Usize} {x : Gaussian} {run : Exec}

private theorem coefficientOk (ha : Stores a F) (hb : Stores b G)
    (hs : s.first_rows.val = n - 1 - j)
    (h : s.coefficient a b row col = ok x) :
    Entry x (rawRow (fun i => F i 0) (fun i => G i 0) j row.val col.val) := by
  simp only [verin_checking.core.sylvester.Sylvester.coefficient] at h
  split at h
  · rename_i inside
    have e : row.val < n - 1 - j := by rw [← hs]; scalar_tac
    simpa only [rawRow, ite_eq_left e] using entryOk ha h
  · rename_i outside
    have e : ¬ row.val < n - 1 - j := by rw [← hs]; scalar_tac
    obtain ⟨r, hr, h⟩ := splitBind h
    rw [rawRow, ite_eq_right e, ← hs, ← subNat hr]
    exact entryOk hb h

open verin_checking.core.sylvester.Sylvester.Insts.Verin_checkingCoreMatrixGrid

private theorem cellOk (ha : Stores a F) (hb : Stores b G)
    (hs : s.first_rows.val = n - 1 - j)
    (hx : CanonicalColumn s.mode) (hle : s.last.val ≤ s.width.val)
    (h : cell s a b row col run = ok (.Ok x)) :
    Entry x (if col.val = s.last.val then
      tailMeaning s.mode (rawRow (fun i => F i 0) (fun i => G i 0) j row.val)
        s.width.val s.last.val
      else rawRow (fun i => F i 0) (fun i => G i 0) j row.val col.val) := by
  simp only [cell] at h
  split at h
  · rename_i notLast
    have ne : col.val ≠ s.last.val := by scalar_tac
    obtain ⟨g, hg, h⟩ := splitBind h
    simp at h; subst g
    simpa only [ite_eq_right ne] using coefficientOk ha hb hs hg
  · rename_i last
    have e : col.val = s.last.val := by scalar_tac
    rw [ite_eq_left e]
    cases hm : s.mode with
    | Coefficient p =>
      simp only [hm, tailMeaning] at h ⊢
      obtain ⟨v, hv, h⟩ := splitBind h
      obtain ⟨c, hc, h⟩ := splitBind h
      obtain ⟨u, hu, h⟩ := splitBind h
      simp at h; subst u
      have one : (1#usize : Usize).val = 1 := rfl
      have pos : c.val = s.width.val - 1 - p.val := by rw [subNat hc, subNat hv, one]
      exact pos ▸ coefficientOk ha hb hs hu
    | At point =>
      have validPoint : Canonical point := by simpa only [hm, CanonicalColumn] using hx
      simp only [hm, tailMeaning] at h ⊢
      simp only [zero_mk, bind_ok, cell_loop] at h
      let r := rawRow (fun i => F i 0) (fun i => G i 0) j row.val
      let Inv (p : Usize × Gaussian) := Canonical p.2 ∧ p.1.val ≤ s.width.val ∧
        horner r (denote point) p.1.val (s.width.val - p.1.val) (denote p.2) =
          horner r (denote point) s.last.val (s.width.val - s.last.val) 0
      refine loopOk (fun p => cell_loop.body s.first_rows s.width s.last point a b row run p.1 p.2)
        (fun p out => out = .Ok x → Inv p → _) ?_ ?_ _ _ h rfl ?_
      · rintro ⟨k,v⟩ _ hd rfl ⟨cv, le, ev⟩
        simp only [cell_loop.body, core.result.Result.Insts.CoreOpsTry.branch] at hd
        split at hd
        · obtain ⟨_, _, hd⟩ := splitBind hd
          obtain ⟨t, _, hd⟩ := splitBind hd
          cases t <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hd
          obtain ⟨t, _, hd⟩ := splitBind hd
          cases t <;> simp at hd
          obtain ⟨_, _, hd⟩ := splitBind hd
          simp at hd
        · rename_i done
          simp at hd; subst v
          have eq : k.val = s.width.val := by dsimp at le; scalar_tac
          exact ⟨cv, by simpa [eq, horner] using ev⟩
      · rintro ⟨k,v⟩ ⟨k',v'⟩ _ hc ih rfl ⟨cv, le, ev⟩
        simp only [cell_loop.body, core.result.Result.Insts.CoreOpsTry.branch] at hc
        split at hc
        · rename_i more
          obtain ⟨t, ht, hc⟩ := splitBind hc
          obtain ⟨p, hp, hc⟩ := splitBind hc
          cases p with
          | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hc
          | Ok p =>
            simp only [bind_ok] at hc
            obtain ⟨z, hz, hc⟩ := splitBind hc
            cases z with
            | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hc
            | Ok z =>
              simp only [bind_ok] at hc
              obtain ⟨l, he, hc⟩ := splitBind hc
              simp at hc; obtain ⟨rfl, rfl⟩ := hc
              have ⟨ct, et⟩ := coefficientOk ha hb hs ht
              have ⟨cp, ep⟩ := mulOk cv validPoint run hp
              have ⟨cz, ez⟩ := addOk cp ct run hz
              have step := plus he
              have diff : s.width.val - k.val = (s.width.val - l.val) + 1 := by scalar_tac
              apply ih rfl
              refine ⟨cz, by dsimp; scalar_tac, ?_⟩
              change horner r (denote point) l.val (s.width.val - l.val) (denote z) = _
              rw [ez, ep, et, step]
              dsimp at ev
              rw [diff, horner, step] at ev
              exact ev
        · simp at hc
      · exact ⟨⟨gZero_b.1.1, gZero_b.2.1⟩, hle, by simp [gZero_v]⟩

private theorem buildOkSylvester (ha : Stores a F) (hb : Stores b G)
    (first : s.first_rows.val = n - 1 - j) (valid : CanonicalColumn s.mode)
    (width : s.width.val = m - 1 + (n - 1) - j)
    (last : s.last.val = m - 1 + (n - 1) - j - j - 1) (le : s.last.val ≤ s.width.val)
    {size : Usize} (es : size.val = m - 1 + (n - 1) - j - j) {matrix : PointMatrix}
    (h : build Sylvester.Insts.Verin_checkingCoreMatrixGrid s a b size size run = ok (.Ok matrix)) :
    Stores matrix (sylvesterMatrix (fun i => F i 0) (fun i => G i 0) j (tailMeaning s.mode)) := by
  refine buildOk es es (fun i j u _ _ hc => ?_) h
  change cell s a b i j run = _ at hc
  simpa only [sylvesterMatrix, last, width] using cellOk ha hb first valid le hc

/-- Zero-input convention and the determinant of the shifted coefficient
rows otherwise. With `j = 0`, this is the ordinary Sylvester determinant;
with `j > 0`, evaluating its last column evaluates the subresultant. -/
def valueWith {m n : ℕ} (f : Fin m → ℂ) (g : Fin n → ℂ) (j : ℕ)
    (tail : (ℕ → ℂ) → ℕ → ℕ → ℂ) : ℂ :=
  if m = 0 ∨ n = 0 then 0 else (sylvesterMatrix f g j tail).det

def value {m n : ℕ} (f : Fin m → ℂ) (g : Fin n → ℂ) (j : ℕ) (mode : LastColumn) : ℂ :=
  valueWith f g j (tailMeaning mode)

/-- The executable point path constructs the mathematical Sylvester matrix
and applies the proved Stage 2a elimination, with the zero-input convention.
At a sample this is a point equality only, not a symbolic identity. -/
theorem determinant_spec (ha : Stores a F) (hb : Stores b G) {k : Usize}
    {mode : LastColumn} (hx : CanonicalColumn mode) {z : Gaussian}
    (h : determinant a b k mode run = ok (.Ok (some z))) :
    Entry z (value (fun i => F i 0) (fun i => G i 0) k.val mode) := by
  simp only [determinant] at h
  have zeroCase (hz : m = 0 ∨ n = 0) {z : Gaussian}
      (h : (if k = 0#usize then do let u ← Gaussian.ZERO; ok (.Ok (some u))
        else ok (.Ok none) : Result (core.result.Result (Option Gaussian)
          verin_arithmetic.error.ArithmeticError)) = ok (.Ok (some z))) :
      Entry z (value (fun i => F i 0) (fun i => G i 0) k.val mode) := by
    split at h
    · simp [zero_mk] at h; subst z
      exact ⟨⟨gZero_b.1.1, gZero_b.2.1⟩, by simp [value, valueWith, hz, gZero_v]⟩
    · simp at h
  by_cases az : a.rows = 0#usize
  · rw [ite_eq_left az] at h
    exact zeroCase (.inl (by rw [← ha.rows, az]; decide)) h
  rw [ite_eq_right az] at h
  by_cases bz : b.rows = 0#usize
  · rw [ite_eq_left bz] at h
    exact zeroCase (.inr (by rw [← hb.rows, bz]; decide)) h
  rw [ite_eq_right bz] at h
  have nonempty : ¬(m = 0 ∨ n = 0) := by rw [← ha.rows, ← hb.rows]; scalar_tac
  rw [value, valueWith, ite_eq_right nonempty]
  by_cases ac : (a.columns != 1#usize) = true
  · rw [ite_eq_left ac] at h; simp at h
  rw [ite_eq_right ac] at h
  by_cases bc : (b.columns != 1#usize) = true
  · rw [ite_eq_left bc] at h; simp at h
  rw [ite_eq_right bc] at h
  by_cases am : a.rows > 129#usize
  · rw [ite_eq_left am] at h; simp at h
  rw [ite_eq_right am] at h
  by_cases bm : b.rows > 129#usize
  · rw [ite_eq_left bm] at h; simp at h
  rw [ite_eq_right bm] at h
  obtain ⟨p, hp, h⟩ := splitBind h
  obtain ⟨q, hq, h⟩ := splitBind h
  have ep : p.val = m - 1 := by rw [subNat hp, ha.rows]; rfl
  have eq : q.val = n - 1 := by rw [subNat hq, hb.rows]; rfl
  by_cases kp : k > p
  · rw [ite_eq_left kp] at h; simp at h
  rw [ite_eq_right kp] at h
  by_cases kq : k > q
  · rw [ite_eq_left kq] at h; simp at h
  rw [ite_eq_right kq] at h
  by_cases kn : (k != 0#usize) = true
  case' pos =>
    rw [ite_eq_left kn] at h
    by_cases ksame : k = q
    · rw [ite_eq_left ksame] at h; simp at h
    rw [ite_eq_right ksame] at h
  case' neg => rw [ite_eq_right kn] at h
  all_goals
    split at h
    case' h_2 =>
      split at h
      · simp at h
  all_goals
    obtain ⟨sum, hsum, h⟩ := splitBind h
    obtain ⟨width, hw, h⟩ := splitBind h
    obtain ⟨size, hsize, h⟩ := splitBind h
    have ew : width.val = m - 1 + (n - 1) - k.val := by rw [subNat hw, plus hsum, ep, eq]
    have es : size.val = m - 1 + (n - 1) - k.val - k.val := by rw [subNat hsize, ew]
    split at h
    · rename_i empty
      simp [one_mk] at h; subst z
      have zero : m - 1 + (n - 1) - k.val - k.val = 0 := by rw [← es, empty]; decide
      have : IsEmpty (Fin (m - 1 + (n - 1) - k.val - k.val)) := by rw [zero]; infer_instance
      exact ⟨⟨gOne_b.1.1,gOne_b.2.1⟩, by rw [gOne_v, Matrix.det_isEmpty]⟩
    · obtain ⟨r, hr, h⟩ := splitBind h
      obtain ⟨l, hl, h⟩ := splitBind h
      obtain ⟨v, hv, h⟩ := splitBind h
      cases v with
      | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok matrix =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        obtain ⟨reduction, hred, h⟩ := splitBind h
        cases reduction with
        | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        | Ok reduction =>
          simp at h; subst z
          have er : r.val = n - 1 - k.val := by rw [subNat hr, eq]
          have el : l.val = m - 1 + (n - 1) - k.val - k.val - 1 := by rw [subNat hl, es]; rfl
          have le : l.val ≤ width.val := by rw [subNat hl, subNat hsize]; omega
          exact (rowReduce (buildOkSylvester ha hb er hx ew el le es hv) hred).determinant

/-- At index zero the coefficient-mode matrix is precisely the traditional
    Sylvester matrix, without a nonconstant last column. -/
theorem resultant_matrix {m n : ℕ} (f : Fin m → ℂ) (g : Fin n → ℂ) :
    sylvesterMatrix f g 0 (tailMeaning (.Coefficient 0#usize)) =
    fun i c => rawRow f g 0 i.val c.val := by
  ext i c
  simp only [sylvesterMatrix, tailMeaning, Nat.sub_zero]
  split
  · rename_i last
    simpa only [Std.UScalar.ofNatCore_val_eq, Nat.sub_zero] using
      congrArg (rawRow f g 0 i.val) last.symm
  · rfl

/-- The exact discriminant uses the usual `(-1)^(m(m-1)/2)` sign and
    divides by the leading coefficient, which the implementation tests. -/
def discValue (d : ℕ) (r l : ℂ) : ℂ :=
  if (d * (d - 1) / 2) % 2 = 1 then -(r / l) else r / l

theorem discriminant_spec {r l z : Gaussian} {d : Usize} {run : Exec}
    (hr : Canonical r) (hl : Canonical l)
    (h : discriminant_value r l d run = ok (.Ok (some z))) :
    denote l ≠ 0 ∧ Entry z (discValue d.val (denote r) (denote l)) := by
  simp only [discriminant_value, zeroEq l hl, bind_ok] at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i nz
  have notZero : denote l ≠ 0 := by simpa using nz
  obtain ⟨inv, hinv, h⟩ := splitBind h
  cases inv with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok inv =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨v, hv, h⟩ := splitBind h
    cases v with
    | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok v =>
      simp only [bind_ok] at h
      have ⟨ci, ei⟩ := invOk hl notZero run hinv
      have ⟨cv, ev⟩ := mulOk hr ci run hv
      have entry : Entry v (denote r / denote l) := ⟨cv, by rw [ev, ei, div_eq_mul_inv]⟩
      obtain ⟨a, ha, h⟩ := splitBind h
      obtain ⟨b, hb, h⟩ := splitBind h
      obtain ⟨c, hc, h⟩ := splitBind h
      obtain ⟨p, hp, h⟩ := splitBind h
      have two : (2#usize : Usize).val ≠ 0 := by decide
      obtain ⟨q, hq, eq⟩ := UScalar.div_spec b two
      rw [hc] at hq; simp at hq; subst q
      have em := post (UScalar.rem_spec c two) hp
      have parity : p.val = (d.val * (d.val - 1) / 2) % 2 := by
        rw [em, eq, times hb, subNat ha]; rfl
      refine ⟨notZero, ?_⟩
      split at h
      · rename_i odd
        obtain ⟨w, hw, h⟩ := splitBind h
        simp at h; subst w
        have yes : (d.val * (d.val - 1) / 2) % 2 = 1 := by rw [← parity, odd]; decide
        simpa [discValue, yes] using negEntry entry hw
      · rename_i even
        simp at h; subst v
        have no : (d.val * (d.val - 1) / 2) % 2 ≠ 1 := by rw [← parity]; scalar_tac
        simpa [discValue, no] using entry

private def tailPolynomial (r : ℕ → ℂ) (x : ℂ) (start : ℕ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x ^ n * r start + tailPolynomial r x (start + 1) n

private theorem horner_split (r : ℕ → ℂ) (x : ℂ) (k len : ℕ) (init : ℂ) :
    horner r x k len init = init * x ^ len + tailPolynomial r x k len := by
  induction len generalizing k init with
  | zero => simp [horner, tailPolynomial]
  | succ n ih => rw [horner, ih, tailPolynomial, pow_succ]; ring

private theorem det_tail_sum {k : ℕ} (M : Mat k k) (last : Fin k) (row : Fin k → ℕ → ℂ)
    (x : ℂ) (start len : ℕ) :
    (M.updateCol last (fun i => tailPolynomial (row i) x start len)).det =
      ∑ p ∈ Finset.range len, x ^ p *
        (M.updateCol last (fun i => row i (start + len - 1 - p))).det := by
  induction len generalizing start with
  | zero =>
    simp only [tailPolynomial, Finset.range_zero, Finset.sum_empty]
    change (M.updateCol last 0).det = 0
    simpa using Matrix.det_updateCol_smul M last (0 : ℂ) 0
  | succ len ih =>
    have colEq : (fun i => tailPolynomial (row i) x start (len + 1)) =
        (x ^ len • fun i => row i start) + (fun i => tailPolynomial (row i) x (start + 1) len) := by
      funext i; simp [tailPolynomial]
    rw [colEq, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, ih,
      Finset.sum_range_succ, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro p _
      have eq : start + 1 + len - 1 - p = start + (len + 1) - 1 - p := by omega
      simp only [eq]
    · have eq : start + (len + 1) - 1 - len = start := by omega
      simp only [eq]

/-- Reassembling the Gaussian coefficient-mode determinants gives exactly
    the subresultant, not merely agreement at the points tried by sampling. -/
theorem subresultant_coefficients {m n : ℕ} (f : Fin m → ℂ) (g : Fin n → ℂ)
    (j : ℕ) (x : ℂ) (nonzeroSize : 0 < m - 1 + (n - 1) - j - j) :
    valueWith f g j (fun row width last => horner row x last (width - last) 0) =
      ∑ p ∈ Finset.range (j + 1), x ^ p *
        valueWith f g j (fun row width _ => row (width - 1 - p)) := by
  by_cases zeroInput : m = 0 ∨ n = 0
  · simp [valueWith, zeroInput]
  let width := m - 1 + (n - 1) - j
  let size := width - j
  let last : Fin size := ⟨size - 1, by dsimp [size, width]; omega⟩
  let row := rawRow f g j
  let M : Mat size size := fun i c => row i.val c.val
  have shape (tail : (ℕ → ℂ) → ℕ → ℕ → ℂ) :
      sylvesterMatrix f g j tail = M.updateCol last (fun i => tail (row i.val) width last.val) := by
    ext i c
    by_cases e : c = last
    · subst c; simp [sylvesterMatrix, last, width, size, row]
    · have ne : c.val ≠ last.val := fun h => e (Fin.ext h)
      change (if c.val = last.val then tail (row i.val) width last.val else row i.val c.val) = _
      simp [ne, Matrix.updateCol, Function.update_of_ne e, M]
  have len : width - last.val = j + 1 := by dsimp [last, size, width]; omega
  simp only [valueWith, ite_eq_right zeroInput, shape, horner_split, zero_mul, zero_add]
  rw [det_tail_sum, len]
  apply Finset.sum_congr rfl
  intro p _
  have le : last.val ≤ width := by dsimp [last, size]; omega
  have eq : last.val + (j + 1) - 1 - p = width - 1 - p := by omega
  simp only [eq]

end Verin.Verified.Checking.Sylvester
