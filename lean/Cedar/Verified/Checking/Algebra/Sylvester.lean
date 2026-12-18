module
public import Cedar.Verified.Checking.Reduction
import all Cedar.Verified.Checking.Gaussian

/-! The coefficient rows are the descending-power rows of shifted inputs.
The rightmost column is the polynomial encoded by the remaining columns. -/
@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.gaussian cedar_checking.core.matrix
open cedar_checking.core.sylvester
namespace Cedar.Verified.Checking.Sylvester
open Cedar.Verified.Checking.Dense Returned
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

/-- Sylvester determinant, or the determinantal subresultant evaluated at `x`.
Dimensions `m,n` count coefficients, rather than degrees. -/
def sylvesterMatrix {m n : ℕ} (f : Fin m → ℂ) (g : Fin n → ℂ) (j : ℕ) (x : ℂ) :
    Mat (m - 1 + (n - 1) - j - j) (m - 1 + (n - 1) - j - j) :=
  fun i c =>
    let last := m - 1 + (n - 1) - j - j - 1
    let row := rawRow f g j i.val
    if c.val = last then horner row x last (m - 1 + (n - 1) - j - last) 0
    else row c.val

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
  simp only [cedar_checking.core.sylvester.Sylvester.coefficient] at h
  split at h
  · rename_i inside
    have e : row.val < n - 1 - j := by rw [← hs]; scalar_tac
    simpa only [rawRow, ite_eq_left e] using entryOk ha h
  · rename_i outside
    have e : ¬ row.val < n - 1 - j := by rw [← hs]; scalar_tac
    obtain ⟨r, hr, h⟩ := splitBind h
    rw [rawRow, ite_eq_right e, ← hs, ← subNat hr]
    exact entryOk hb h

open cedar_checking.core.sylvester.Sylvester.Insts.Cedar_checkingCoreMatrixGrid

private theorem cellOk (ha : Stores a F) (hb : Stores b G)
    (hs : s.first_rows.val = n - 1 - j)
    (hx : Canonical s.x) (hle : s.last.val ≤ s.width.val)
    (h : cell s a b row col run = ok (.Ok x)) :
    Entry x (if col.val = s.last.val then
      horner (rawRow (fun i => F i 0) (fun i => G i 0) j row.val) (denote s.x)
        s.last.val (s.width.val - s.last.val) 0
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
    simp only [zero_mk, bind_ok, cell_loop] at h
    let r := rawRow (fun i => F i 0) (fun i => G i 0) j row.val
    let Inv (p : Usize × Gaussian) := Canonical p.2 ∧ p.1.val ≤ s.width.val ∧
      horner r (denote s.x) p.1.val (s.width.val - p.1.val) (denote p.2) =
        horner r (denote s.x) s.last.val (s.width.val - s.last.val) 0
    refine loopOk (fun p => cell_loop.body s.first_rows s.width s.last s.x a b row run p.1 p.2)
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
            have ⟨cp, ep⟩ := mulOk cv hx run hp
            have ⟨cz, ez⟩ := addOk cp ct run hz
            have step := plus he
            have diff : s.width.val - k.val = (s.width.val - l.val) + 1 := by scalar_tac
            apply ih rfl
            refine ⟨cz, by dsimp; scalar_tac, ?_⟩
            change horner r (denote s.x) l.val (s.width.val - l.val) (denote z) = _
            rw [ez, ep, et, step]
            dsimp at ev
            rw [diff, horner, step] at ev
            exact ev
      · simp at hc
    · exact ⟨⟨gZero_b.1.1, gZero_b.2.1⟩, hle, by simp [gZero_v]⟩

/-- Zero-input convention and the determinant of the shifted coefficient
rows otherwise. With `j = 0`, this is the ordinary Sylvester determinant;
with `j > 0`, evaluating its last column evaluates the subresultant. -/
def value {m n : ℕ} (f : Fin m → ℂ) (g : Fin n → ℂ) (j : ℕ) (x : ℂ) : ℂ :=
  if m = 0 ∨ n = 0 then 0 else (sylvesterMatrix f g j x).det

/-- The executable point path constructs the mathematical Sylvester matrix
and applies the proved Stage 2a elimination, with the zero-input convention.
At a sample this is a point equality only, not a symbolic identity. -/
theorem determinant_spec (ha : Stores a F) (hb : Stores b G) {k : Usize}
    (hx : Canonical x) {z : Gaussian}
    (h : determinant a b k x run = ok (.Ok (some z))) :
    Entry z (value (fun i => F i 0) (fun i => G i 0) k.val (denote x)) := by
  simp only [determinant] at h
  have zeroCase (hz : m = 0 ∨ n = 0) {z : Gaussian}
      (h : (if k = 0#usize then do let u ← Gaussian.ZERO; ok (.Ok (some u))
        else ok (.Ok none) : Result (core.result.Result (Option Gaussian)
          cedar_arithmetic.error.ArithmeticError)) = ok (.Ok (some z))) :
      Entry z (value (fun i => F i 0) (fun i => G i 0) k.val (denote x)) := by
    split at h
    · simp [zero_mk] at h; subst z
      exact ⟨⟨gZero_b.1.1, gZero_b.2.1⟩, by simp [value, hz, gZero_v]⟩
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
  rw [value, ite_eq_right nonempty]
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
          have store : Stores matrix (sylvesterMatrix (fun i => F i 0)
              (fun i => G i 0) k.val (denote x)) := by
            refine buildOk es es (fun i j u hi hj hc => ?_) hv
            change cell ⟨r, width, l, x⟩ a b i j run = _ at hc
            simpa only [sylvesterMatrix, el, ew] using cellOk ha hb er hx le hc
          exact (rowReduce store hred).determinant

end Cedar.Verified.Checking.Sylvester
