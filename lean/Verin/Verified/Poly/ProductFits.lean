module

public import Verin.Verified.Poly.ProductReady
public import Verin.Verified.MultiplyEdge

/-! A magnitude product that returns `Ok` had room for the result: the input
    lengths sum to at most `Usize.max`. Every branch computes that sum, or
    `len + 1` for a one-limb factor, with checked arithmetic. -/
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

@[expose] public section
open Aeneas Std Result WP verin_arithmetic magnitude.multiplication
namespace Verin.Verified

private theorem bindOk {α β : Type} {x : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind x k = ok y) : ∃ a, x = ok a ∧ k a = ok y := by
  cases x <;> simp_all

private theorem addFits {x y z : Usize} (h : (x + y : Result Usize) = ok z) :
    x.val + y.val ≤ Usize.max := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  have ez : z.val = x.val + y.val := e.2.1
  scalar_tac

theorem karatsubaFits (l s : View) (run : Run) {v : Words}
    (h : karatsuba l s run = ok (.Ok v)) : l.val.length + s.val.length ≤ Usize.max := by
  rw [karatsuba.eq_1] at h
  try dsimp only at h
  try simp only [Std.bind_assoc] at h
  obtain ⟨r, -, h⟩ := bindOk h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      try dsimp only at h
      try simp only [Std.bind_assoc] at h
      obtain ⟨_, -, h⟩ := bindOk h
      try dsimp only at h
      try simp only [Std.bind_assoc] at h
      obtain ⟨_, -, h⟩ := bindOk h
      try dsimp only at h
      try simp only [Std.bind_assoc] at h
      obtain ⟨_, -, h⟩ := bindOk h
      try dsimp only at h
      try simp only [Std.bind_assoc] at h
      obtain ⟨_, -, h⟩ := bindOk h
      try dsimp only at h
      try simp only [Std.bind_assoc] at h
      obtain ⟨_, -, h⟩ := bindOk h
      try dsimp only at h
      try simp only [Std.bind_assoc] at h
      obtain ⟨r, -, h⟩ := bindOk h
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok u =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          try dsimp only at h
          try simp only [Std.bind_assoc] at h
          obtain ⟨r, -, h⟩ := bindOk h
          cases r with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
          | Ok u =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
              try dsimp only at h
              try simp only [Std.bind_assoc] at h
              obtain ⟨_, -, h⟩ := bindOk h
              try dsimp only at h
              try simp only [Std.bind_assoc] at h
              obtain ⟨_, -, h⟩ := bindOk h
              try dsimp only at h
              try simp only [Std.bind_assoc] at h
              obtain ⟨r, -, h⟩ := bindOk h
              cases r with
              | Err e =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
              | Ok u =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
                  try dsimp only at h
                  try simp only [Std.bind_assoc] at h
                  obtain ⟨_, -, h⟩ := bindOk h
                  try dsimp only at h
                  try simp only [Std.bind_assoc] at h
                  obtain ⟨_, -, h⟩ := bindOk h
                  try dsimp only at h
                  try simp only [Std.bind_assoc] at h
                  obtain ⟨z, hz, -⟩ := bindOk h
                  simpa using addFits hz

private theorem limbFits (l s : View) (ns : normalized s.val) (one : s.len = 1#usize)
    {v : core.result.Result Words verin_execution.interrupt.Interrupt}
    (h : (do
        let x ← s.index_usize 0#usize
        let u ← multiply_limb l x
        ok (core.result.Result.Ok u)) = ok v) : l.val.length + s.val.length ≤ Usize.max := by
  have sl : s.val.length = 1 := by scalar_tac
  obtain ⟨x, hx, h⟩ := bindOk h
  have xv : x = s.val[0]'(by omega) := by
    simp [Slice.index_usize, Slice.getElem?_Usize_eq, sl] at hx
    exact hx.symm
  have nz : x ≠ 0#u64 := by
    rw [xv]
    have := ns (by omega)
    simpa [sl] using this
  obtain ⟨u, hu, -⟩ := bindOk h
  unfold multiply_limb at hu
  simp only [nz, ite_false] at hu
  obtain ⟨i, hi, -⟩ := bindOk hu
  have := addFits hi
  simp at this
  omega

private theorem orderedFits (l s : View) (run : Run) (ns : normalized s.val)
    (_pos : 0 < s.val.length) {v : Words}
    (h : (if s.len = 1#usize then do
        let x ← s.index_usize 0#usize
        let u ← multiply_limb l x
        ok (core.result.Result.Ok u)
      else if s.len < KARATSUBA_THRESHOLD then schoolbook l s run
      else do
        let twice ← 2#usize * s.len
        if twice ≤ l.len then unbalanced l s run else karatsuba l s run) = ok (.Ok v)) :
    l.val.length + s.val.length ≤ Usize.max := by
  by_cases one : s.len = 1#usize
  · simp only [one, ite_true] at h
    exact limbFits l s ns one h
  simp only [one, ite_false] at h
  split at h
  · unfold schoolbook at h
    obtain ⟨_, -, h⟩ := bindOk h
    obtain ⟨_, -, h⟩ := bindOk h
    obtain ⟨q, hq, -⟩ := bindOk h
    simpa using addFits hq
  · obtain ⟨d, hd, h⟩ := bindOk h
    split at h
    · rw [unbalanced.eq_1] at h
      obtain ⟨q, hq, -⟩ := bindOk h
      simpa using addFits hq
    · exact karatsubaFits l s run h

/-- A successful magnitude product of normalized inputs had room for them. -/
theorem multiplyFits (a b : View) (run : Run) (na : normalized a.val) (nb : normalized b.val)
    {v : Words} (h : multiply a b run = ok (.Ok v)) : a.val.length + b.val.length ≤ Usize.max := by
  by_cases az : a.val.length = 0
  · have := b.property; simp [az]
  by_cases bz : b.val.length = 0
  · have := a.property; simp [bz]
  rw [multiply.eq_1] at h
  simp [core.slice.Slice.is_empty, az, bz] at h
  split at h
  · exact orderedFits a b run nb (by omega) (by simpa using h)
  · have := orderedFits b a run na (by omega) (by simpa using h)
    omega

end Verin.Verified
