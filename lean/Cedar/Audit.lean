module

import all Cedar.Extracted.Arithmetic.Model
import all Cedar.Extracted.Checking.Gaussian
import all Cedar.Extracted.Checking.Loop
import all Cedar.Extracted.Elementary.Model
import all Cedar.Extracted.Polynomials.Model
import all Cedar.Extracted.Translation.Model
import all Cedar.MustFail
import all Cedar.MustFail.ComplexParts
import all Cedar.MustFail.CutDerivatives
import all Cedar.MustFail.Derivatives
import all Cedar.MustFail.Elementary
import all Cedar.MustFail.Infinities
import all Cedar.MustFail.InverseFunctions
import all Cedar.MustFail.Limits
import all Cedar.MustFail.Piecewise
import all Cedar.MustFail.Radicals
import all Cedar.MustFail.RootIsolation
import all Cedar.MustFail.Rubi
import all Cedar.MustFail.SeriesIntegral
import all Cedar.MustFail.SeriesValuation
import all Cedar.MustFail.Translation
import all Cedar.Replay.Basis
import all Cedar.Replay.Isolation
import all Cedar.Replay.Minimal
import all Cedar.Replay.Order
import all Cedar.Replay.Series
import all Cedar.Rules.AlgebraicNumbers
import all Cedar.Rules.Arithmetic
import all Cedar.Rules.Assumptions
import all Cedar.Rules.ComplexParts
import all Cedar.Rules.ComponentDerivatives
import all Cedar.Rules.CutDerivatives
import all Cedar.Rules.Derivatives
import all Cedar.Rules.Domains
import all Cedar.Rules.Elementary
import all Cedar.Rules.Facts
import all Cedar.Rules.FunctionDerivatives
import all Cedar.Rules.Groebner
import all Cedar.Rules.Hyperbolic
import all Cedar.Rules.InfiniteFunctions
import all Cedar.Rules.Infinities
import all Cedar.Rules.Integration
import all Cedar.Rules.InverseDerivatives
import all Cedar.Rules.InverseTrigonometric
import all Cedar.Rules.LimitLeading
import all Cedar.Rules.LimitOscillation
import all Cedar.Rules.Limits
import all Cedar.Rules.Membership
import all Cedar.Rules.PathDerivatives
import all Cedar.Rules.Piecewise
import all Cedar.Rules.PiecewiseDerivatives
import all Cedar.Rules.Powers
import all Cedar.Rules.Products
import all Cedar.Rules.Radicals
import all Cedar.Rules.RootIsolation
import all Cedar.Rules.Rubi.Binomial
import all Cedar.Rules.Rubi.Powers
import all Cedar.Rules.Rubi.Reductions
import all Cedar.Rules.SeriesBranches
import all Cedar.Rules.SeriesRemainders
import all Cedar.Rules.SeriesValuation
import all Cedar.Rules.Simplification
import all Cedar.Rules.Winding
import all Cedar.Theory.ArgumentPrinciple
import all Cedar.Theory.Buchberger
import all Cedar.Theory.CertificateExamples
import all Cedar.Theory.DerivativeExamples
import all Cedar.Theory.DerivativeGuards
import all Cedar.Theory.Edge
import all Cedar.Theory.Examples
import all Cedar.Theory.Groebner
import all Cedar.Theory.Index
import all Cedar.Theory.Point
import all Cedar.Theory.Recovery
import all Cedar.Theory.Rectangle
import all Cedar.Theory.Reduced
import all Cedar.Theory.Reduction
import all Cedar.Theory.Sturm
import all Cedar.Theory.SturmChain
import all Cedar.Theory.SturmCount
import all Cedar.Theory.SturmJump
import all Cedar.Theory.Turn
import all Cedar.Verified.Accumulate
import all Cedar.Verified.Addition
import all Cedar.Verified.Adjust
import all Cedar.Verified.Atan.Alternating
import all Cedar.Verified.Atan.Cache
import all Cedar.Verified.Atan.Difference
import all Cedar.Verified.Atan.Divide
import all Cedar.Verified.Atan.Eighth
import all Cedar.Verified.Atan.Euler
import all Cedar.Verified.Atan.Evaluate
import all Cedar.Verified.Atan.Inclusion
import all Cedar.Verified.Atan.Point
import all Cedar.Verified.Atan.Reciprocal
import all Cedar.Verified.Atan.Recurrence
import all Cedar.Verified.Atan.Reduction
import all Cedar.Verified.Atan.Series
import all Cedar.Verified.Atan.Small
import all Cedar.Verified.Atan.Sum
import all Cedar.Verified.Ball.Add
import all Cedar.Verified.Ball.Align
import all Cedar.Verified.Ball.Basic
import all Cedar.Verified.Ball.Compare
import all Cedar.Verified.Ball.Convert
import all Cedar.Verified.Ball.Deviation
import all Cedar.Verified.Ball.Direction
import all Cedar.Verified.Ball.Divide
import all Cedar.Verified.Ball.Division
import all Cedar.Verified.Ball.Elementary
import all Cedar.Verified.Ball.Endpoint
import all Cedar.Verified.Ball.ExactRat
import all Cedar.Verified.Ball.Far
import all Cedar.Verified.Ball.FloorRoot
import all Cedar.Verified.Ball.Fraction
import all Cedar.Verified.Ball.FromRat
import all Cedar.Verified.Ball.Grid
import all Cedar.Verified.Ball.Inspect
import all Cedar.Verified.Ball.Integer
import all Cedar.Verified.Ball.Left
import all Cedar.Verified.Ball.Length
import all Cedar.Verified.Ball.Newton
import all Cedar.Verified.Ball.Normalize
import all Cedar.Verified.Ball.Power
import all Cedar.Verified.Ball.Product
import all Cedar.Verified.Ball.Quotient
import all Cedar.Verified.Ball.Radius
import all Cedar.Verified.Ball.Range
import all Cedar.Verified.Ball.Ratio
import all Cedar.Verified.Ball.Rational
import all Cedar.Verified.Ball.Result
import all Cedar.Verified.Ball.Root
import all Cedar.Verified.Ball.RootMath
import all Cedar.Verified.Ball.Round
import all Cedar.Verified.Ball.Scale
import all Cedar.Verified.Ball.Shorter
import all Cedar.Verified.Ball.SquareRoot
import all Cedar.Verified.Ball.Sum
import all Cedar.Verified.Ball.ToRat
import all Cedar.Verified.Ball.Trailing
import all Cedar.Verified.Ball.Value
import all Cedar.Verified.Ball.Verdict
import all Cedar.Verified.Ball.Zero
import all Cedar.Verified.Binary
import all Cedar.Verified.Borrow
import all Cedar.Verified.Box.Angle
import all Cedar.Verified.Box.Argument
import all Cedar.Verified.Box.Basic
import all Cedar.Verified.Box.Entire
import all Cedar.Verified.Box.Examples
import all Cedar.Verified.Box.Log
import all Cedar.Verified.Cancellation
import all Cedar.Verified.Capacity
import all Cedar.Verified.Checking.Algebra.Certificates
import all Cedar.Verified.Checking.Algebra.Gcd
import all Cedar.Verified.Checking.Algebra.Lifted
import all Cedar.Verified.Checking.Algebra.Sylvester
import all Cedar.Verified.Checking.Arithmetic
import all Cedar.Verified.Checking.Bareiss.Determinant
import all Cedar.Verified.Checking.Bareiss.Elimination
import all Cedar.Verified.Checking.Bareiss.Storage
import all Cedar.Verified.Checking.Bareiss.Sylvester
import all Cedar.Verified.Checking.Bases
import all Cedar.Verified.Checking.Binary
import all Cedar.Verified.Checking.Claim.Algebra
import all Cedar.Verified.Checking.Claim.Evaluation
import all Cedar.Verified.Checking.Claim.Guards
import all Cedar.Verified.Checking.Claim.Identity
import all Cedar.Verified.Checking.Claim.Read
import all Cedar.Verified.Checking.Claim.Seeds
import all Cedar.Verified.Checking.Claim.Semantics
import all Cedar.Verified.Checking.Claims
import all Cedar.Verified.Checking.Comparison
import all Cedar.Verified.Checking.ComplexIsolation.Answer
import all Cedar.Verified.Checking.ComplexIsolation.Complete
import all Cedar.Verified.Checking.ComplexIsolation.Contraction
import all Cedar.Verified.Checking.ComplexIsolation.Jet
import all Cedar.Verified.Checking.ComplexIsolation.Layout
import all Cedar.Verified.Checking.ComplexIsolation.Order
import all Cedar.Verified.Checking.ComplexIsolation.Rectangle
import all Cedar.Verified.Checking.ComplexIsolation.Value
import all Cedar.Verified.Checking.Derivative.Calculus
import all Cedar.Verified.Checking.Derivative.Grid
import all Cedar.Verified.Checking.Derivative.Identity
import all Cedar.Verified.Checking.Derivative.Log
import all Cedar.Verified.Checking.Derivative.Meaning
import all Cedar.Verified.Checking.Derivative.Slope
import all Cedar.Verified.Checking.Derivative.Terms
import all Cedar.Verified.Checking.Derivative.Value
import all Cedar.Verified.Checking.Echelon
import all Cedar.Verified.Checking.Elimination
import all Cedar.Verified.Checking.Euler.Coordinates
import all Cedar.Verified.Checking.Euler.Guards
import all Cedar.Verified.Checking.Euler.Identity
import all Cedar.Verified.Checking.Euler.Linear
import all Cedar.Verified.Checking.Euler.Modes
import all Cedar.Verified.Checking.Euler.Ratio
import all Cedar.Verified.Checking.Euler.Read
import all Cedar.Verified.Checking.Euler.WaveRead
import all Cedar.Verified.Checking.Euler.Waves
import all Cedar.Verified.Checking.Evaluation
import all Cedar.Verified.Checking.Gaussian
import all Cedar.Verified.Checking.GaussianField
import all Cedar.Verified.Checking.Identity.Arithmetic
import all Cedar.Verified.Checking.Identity.Coefficients
import all Cedar.Verified.Checking.Identity.Cross
import all Cedar.Verified.Checking.Identity.Division
import all Cedar.Verified.Checking.Identity.Domains
import all Cedar.Verified.Checking.Identity.Powers
import all Cedar.Verified.Checking.Identity.Reader
import all Cedar.Verified.Checking.Identity.Representation
import all Cedar.Verified.Checking.Isolation.Answer
import all Cedar.Verified.Checking.Isolation.Bounds
import all Cedar.Verified.Checking.Isolation.Complete
import all Cedar.Verified.Checking.Isolation.Identification
import all Cedar.Verified.Checking.Isolation.Order
import all Cedar.Verified.Checking.Isolation.Real
import all Cedar.Verified.Checking.Isolation.Sequence
import all Cedar.Verified.Checking.Isolation.Sturm
import all Cedar.Verified.Checking.Isolation.Ties
import all Cedar.Verified.Checking.Isolation.Tower
import all Cedar.Verified.Checking.Isolation.Variations
import all Cedar.Verified.Checking.Jet.Branch
import all Cedar.Verified.Checking.Jet.Claims
import all Cedar.Verified.Checking.Jet.Composition
import all Cedar.Verified.Checking.Jet.Decode
import all Cedar.Verified.Checking.Jet.Leading
import all Cedar.Verified.Checking.Jet.Limit
import all Cedar.Verified.Checking.Jet.Order
import all Cedar.Verified.Checking.Jet.Path
import all Cedar.Verified.Checking.Jet.Product
import all Cedar.Verified.Checking.Jet.Read
import all Cedar.Verified.Checking.Jet.Series
import all Cedar.Verified.Checking.Jet.Sides
import all Cedar.Verified.Checking.Jet.Sparse
import all Cedar.Verified.Checking.Jet.Taylor
import all Cedar.Verified.Checking.Jet.Unit
import all Cedar.Verified.Checking.MatrixClaims
import all Cedar.Verified.Checking.Minors
import all Cedar.Verified.Checking.Pivot
import all Cedar.Verified.Checking.Power
import all Cedar.Verified.Checking.Products
import all Cedar.Verified.Checking.Progress
import all Cedar.Verified.Checking.Reading
import all Cedar.Verified.Checking.Reading.Fractions
import all Cedar.Verified.Checking.Reading.Interface
import all Cedar.Verified.Checking.Reading.Meaning
import all Cedar.Verified.Checking.Reading.Powers
import all Cedar.Verified.Checking.Reading.Radical
import all Cedar.Verified.Checking.Reduction
import all Cedar.Verified.Checking.Semantics
import all Cedar.Verified.Checking.Solutions.Count
import all Cedar.Verified.Checking.Solutions.Horner
import all Cedar.Verified.Checking.Solutions.Ideal
import all Cedar.Verified.Checking.Solutions.Members
import all Cedar.Verified.Checking.Solutions.Roots
import all Cedar.Verified.Checking.Solutions.Solve
import all Cedar.Verified.Checking.Solutions.Substitution
import all Cedar.Verified.Checking.SpaceClaims
import all Cedar.Verified.Checking.Staircase
import all Cedar.Verified.Checking.Storage
import all Cedar.Verified.Checking.Structure.Algebra
import all Cedar.Verified.Checking.Structure.Biquadratic
import all Cedar.Verified.Checking.Structure.CapacityReplay
import all Cedar.Verified.Checking.Structure.Center
import all Cedar.Verified.Checking.Structure.Claims
import all Cedar.Verified.Checking.Structure.Derivative
import all Cedar.Verified.Checking.Structure.FieldCapacity
import all Cedar.Verified.Checking.Structure.FieldReplay
import all Cedar.Verified.Checking.Structure.FiniteField
import all Cedar.Verified.Checking.Structure.FrobeniusReplay
import all Cedar.Verified.Checking.Structure.Hensel
import all Cedar.Verified.Checking.Structure.IntegerImage
import all Cedar.Verified.Checking.Structure.LiftModulus
import all Cedar.Verified.Checking.Structure.LiftedProductReplay
import all Cedar.Verified.Checking.Structure.LiftedReplay
import all Cedar.Verified.Checking.Structure.LiftedTraversal
import all Cedar.Verified.Checking.Structure.Mignotte
import all Cedar.Verified.Checking.Structure.Modular
import all Cedar.Verified.Checking.Structure.PrimeReplay
import all Cedar.Verified.Checking.Structure.PseudoReject
import all Cedar.Verified.Checking.Structure.Quadratic
import all Cedar.Verified.Checking.Structure.Recombination
import all Cedar.Verified.Checking.Structure.Sparse
import all Cedar.Verified.Checking.Structure.Traversal
import all Cedar.Verified.Checking.Structure.Zassenhaus
import all Cedar.Verified.Checking.Structure.ZassenhausReplay
import all Cedar.Verified.Checking.Translation
import all Cedar.Verified.Checking.Truth
import all Cedar.Verified.Checking.Units
import all Cedar.Verified.Checking.Units.Monomial
import all Cedar.Verified.Checking.Units.Read
import all Cedar.Verified.Checking.Units.Semantics
import all Cedar.Verified.Compare
import all Cedar.Verified.CorrectDigit
import all Cedar.Verified.Denormalize
import all Cedar.Verified.Dispatch
import all Cedar.Verified.Divide
import all Cedar.Verified.DivideWord
import all Cedar.Verified.Division
import all Cedar.Verified.Estimate
import all Cedar.Verified.Euclid
import all Cedar.Verified.Exact
import all Cedar.Verified.Examples
import all Cedar.Verified.Exp.Accumulator
import all Cedar.Verified.Exp.Add
import all Cedar.Verified.Exp.Band
import all Cedar.Verified.Exp.Divide
import all Cedar.Verified.Exp.Evaluate
import all Cedar.Verified.Exp.Examples
import all Cedar.Verified.Exp.Fixed
import all Cedar.Verified.Exp.Hull
import all Cedar.Verified.Exp.Inclusion
import all Cedar.Verified.Exp.Length
import all Cedar.Verified.Exp.LogSeries
import all Cedar.Verified.Exp.LogTwo
import all Cedar.Verified.Exp.Narrow
import all Cedar.Verified.Exp.Output
import all Cedar.Verified.Exp.Point
import all Cedar.Verified.Exp.Product
import all Cedar.Verified.Exp.Radius
import all Cedar.Verified.Exp.Reduction
import all Cedar.Verified.Exp.Rows
import all Cedar.Verified.Exp.Series
import all Cedar.Verified.Exp.Shift
import all Cedar.Verified.Exp.Square
import all Cedar.Verified.Exp.Squaring
import all Cedar.Verified.Exp.Taylor
import all Cedar.Verified.Exp.Words
import all Cedar.Verified.Floor
import all Cedar.Verified.Gcd
import all Cedar.Verified.GeneralGcd
import all Cedar.Verified.Integer
import all Cedar.Verified.Interval.Angle
import all Cedar.Verified.Interval.Arcosh
import all Cedar.Verified.Interval.Arcs
import all Cedar.Verified.Interval.Arsinh
import all Cedar.Verified.Interval.Artanh
import all Cedar.Verified.Interval.ArtanhCuts
import all Cedar.Verified.Interval.ArtanhPoint
import all Cedar.Verified.Interval.ArtanhRange
import all Cedar.Verified.Interval.Bounds
import all Cedar.Verified.Interval.Circular
import all Cedar.Verified.Interval.Compare
import all Cedar.Verified.Interval.ComplexAtanh
import all Cedar.Verified.Interval.Cuts
import all Cedar.Verified.Interval.Directed
import all Cedar.Verified.Interval.Examples
import all Cedar.Verified.Interval.FarTanh
import all Cedar.Verified.Interval.Formulas
import all Cedar.Verified.Interval.HyperBox
import all Cedar.Verified.Interval.Hyperbolic
import all Cedar.Verified.Interval.Inverse
import all Cedar.Verified.Interval.Kahan
import all Cedar.Verified.Interval.Near
import all Cedar.Verified.Interval.Origin
import all Cedar.Verified.Interval.Parts
import all Cedar.Verified.Interval.Principal
import all Cedar.Verified.Interval.Radial
import all Cedar.Verified.Interval.RealAtan
import all Cedar.Verified.Interval.RealCuts
import all Cedar.Verified.Interval.Root
import all Cedar.Verified.Interval.Rotation
import all Cedar.Verified.Interval.Saturated
import all Cedar.Verified.Interval.Sech
import all Cedar.Verified.Interval.Tanh
import all Cedar.Verified.Interval.TanhBox
import all Cedar.Verified.Interval.Tiny
import all Cedar.Verified.Interval.Twice
import all Cedar.Verified.Interval.Window
import all Cedar.Verified.Karatsuba
import all Cedar.Verified.Knuth
import all Cedar.Verified.KnuthStep
import all Cedar.Verified.Leading
import all Cedar.Verified.Lehmer
import all Cedar.Verified.LehmerLoop
import all Cedar.Verified.Limbs
import all Cedar.Verified.Log.Atanh
import all Cedar.Verified.Log.Error
import all Cedar.Verified.Log.Evaluate
import all Cedar.Verified.Log.Examples
import all Cedar.Verified.Log.Inclusion
import all Cedar.Verified.Log.Normalize
import all Cedar.Verified.Log.Output
import all Cedar.Verified.Log.Point
import all Cedar.Verified.Log.Radius
import all Cedar.Verified.Log.Series
import all Cedar.Verified.Log.Transform
import all Cedar.Verified.Matrix
import all Cedar.Verified.Multiply
import all Cedar.Verified.MultiplyEdge
import all Cedar.Verified.Normalize
import all Cedar.Verified.Pieces
import all Cedar.Verified.Poly.Accumulation
import all Cedar.Verified.Poly.Bounds
import all Cedar.Verified.Poly.Coefficients
import all Cedar.Verified.Poly.Construct
import all Cedar.Verified.Poly.Degree
import all Cedar.Verified.Poly.Dense
import all Cedar.Verified.Poly.Derivative
import all Cedar.Verified.Poly.Diagonal
import all Cedar.Verified.Poly.Divide
import all Cedar.Verified.Poly.DivisionBuffers
import all Cedar.Verified.Poly.DivisionErrors
import all Cedar.Verified.Poly.DivisionSuffix
import all Cedar.Verified.Poly.DivisionTrace
import all Cedar.Verified.Poly.Eliminate
import all Cedar.Verified.Poly.Embed
import all Cedar.Verified.Poly.ExactRemainder
import all Cedar.Verified.Poly.Examples
import all Cedar.Verified.Poly.FirstDivision
import all Cedar.Verified.Poly.GcdReturn
import all Cedar.Verified.Poly.Horner
import all Cedar.Verified.Poly.IntegerDivision
import all Cedar.Verified.Poly.IntegerSum
import all Cedar.Verified.Poly.Invariant
import all Cedar.Verified.Poly.Leading
import all Cedar.Verified.Poly.LehmerReturn
import all Cedar.Verified.Poly.Loops
import all Cedar.Verified.Poly.Merge
import all Cedar.Verified.Poly.MergeProgress
import all Cedar.Verified.Poly.MergeSuccess
import all Cedar.Verified.Poly.ModDerivative
import all Cedar.Verified.Poly.ModProduct
import all Cedar.Verified.Poly.ModSum
import all Cedar.Verified.Poly.Monomial
import all Cedar.Verified.Poly.MonomialSuccess
import all Cedar.Verified.Poly.Multivariate
import all Cedar.Verified.Poly.PowerIndex
import all Cedar.Verified.Poly.Product
import all Cedar.Verified.Poly.ProductFits
import all Cedar.Verified.Poly.ProductHolds
import all Cedar.Verified.Poly.ProductReady
import all Cedar.Verified.Poly.ProductSuccess
import all Cedar.Verified.Poly.Pseudo
import all Cedar.Verified.Poly.RationalDivision
import all Cedar.Verified.Poly.RationalReturn
import all Cedar.Verified.Poly.RationalSearch
import all Cedar.Verified.Poly.RationalSum
import all Cedar.Verified.Poly.Reject
import all Cedar.Verified.Poly.Residue
import all Cedar.Verified.Poly.Returned
import all Cedar.Verified.Poly.Row
import all Cedar.Verified.Poly.Scale
import all Cedar.Verified.Poly.Schoolbook
import all Cedar.Verified.Poly.SignedDivision
import all Cedar.Verified.Poly.Stage
import all Cedar.Verified.Poly.SubRow
import all Cedar.Verified.Poly.Trim
import all Cedar.Verified.Poly.Unary
import all Cedar.Verified.Poly.Unsigned
import all Cedar.Verified.Predicates
import all Cedar.Verified.Prefix
import all Cedar.Verified.Preview
import all Cedar.Verified.Range
import all Cedar.Verified.RatOrder
import all Cedar.Verified.RatProduct
import all Cedar.Verified.RatSum
import all Cedar.Verified.Rational
import all Cedar.Verified.Reduce
import all Cedar.Verified.Row
import all Cedar.Verified.Schoolbook
import all Cedar.Verified.Shifted
import all Cedar.Verified.Signed
import all Cedar.Verified.Single
import all Cedar.Verified.Submul
import all Cedar.Verified.Top
import all Cedar.Verified.Translation.Algebra
import all Cedar.Verified.Translation.Domains
import all Cedar.Verified.Translation.Guards
import all Cedar.Verified.Translation.Liveness
import all Cedar.Verified.Translation.Preservation
import all Cedar.Verified.Translation.Semantics
import all Cedar.Verified.Translation.Values
import all Cedar.Verified.Trig.Atan
import all Cedar.Verified.Trig.Evaluate
import all Cedar.Verified.Trig.Examples
import all Cedar.Verified.Trig.Inclusion
import all Cedar.Verified.Trig.Machin
import all Cedar.Verified.Trig.Pi
import all Cedar.Verified.Trig.Point
import all Cedar.Verified.Trig.Quadrant
import all Cedar.Verified.Trig.Reduction
import all Cedar.Verified.Trig.Series
import all Cedar.Verified.Trig.Sums
import all Cedar.Verified.Trig.Taylor
import all Cedar.Verified.Truncation
import all Cedar.Verified.Twos
import all Cedar.Verified.Unique
import all Cedar.Verified.Wide
import all Cedar.Verified.Window
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! The same transitive query as `#print axioms`, applied to every exported
    rule and counterexample. The imports are `import all` because the scan
    below reads each module's declarations: under a plain import a module
    lists only its public ones, and a public theorem appears as an axiom
    (its proof is not exported), so private theorems and private axioms
    would go unseen. (`collectAxioms` itself follows dependencies either way.)
    `just lean-theorems` writes the imports above: every module under
    lean/Cedar, sorted. -/
open Lean Elab Command Meta

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  -- The extracted arithmetic definitions transitively mention Run.check
  -- and its interrupt types even when only the Small branch executes.
  let execution := #[`cedar_arithmetic.cedar_execution.run.Run,
    `cedar_arithmetic.cedar_execution.run.Run.check, `cedar_arithmetic.core.time.Duration]
  -- Other externals are confined to generated declarations.
  let externals := #[
    `cedar_arithmetic.Shared0T.Insts.CoreFmtDisplay.fmt,
    `cedar_arithmetic.Str.Insts.CoreFmtDisplay.fmt,
    `cedar_arithmetic.U64.Insts.CoreHashHash.hash,
    `cedar_arithmetic.Isize.Insts.CoreHashHash.hash,
    `cedar_arithmetic.I64.Insts.CoreHashHash.hash,
    `cedar_arithmetic.Bool.Insts.CoreHashHash.hash,
    `cedar_arithmetic.core.mem.maybe_uninit.MaybeUninit,
    `cedar_arithmetic.core.time.Duration,
    `cedar_arithmetic.alloc.vec.Vec.Insts.CoreHashHash.hash,
    `cedar_arithmetic.cedar_execution.run.Run,
    `cedar_arithmetic.cedar_execution.run.Run.check]
  -- The externals that declare types; every other one is a function into
  -- Aeneas's `Result`. Both shapes are inhabited whatever the arguments
  -- (`PUnit`, `Result.div`), so the externals cannot prove `False`.
  let externalTypes := #[`cedar_arithmetic.core.mem.maybe_uninit.MaybeUninit,
    `cedar_arithmetic.core.time.Duration, `cedar_arithmetic.cedar_execution.run.Run]
  let mut arithmetic : NameSet := {}
  let mut generated : NameSet := {}
  let mut seen : Array Name := #[]
  let mut polynomials : Nat := 0
  let mut atanCount : Nat := 0
  let mut intervalCount : Nat := 0
  let mut boxCount : Nat := 0
  let mut logCount : Nat := 0
  let mut trigCount : Nat := 0
  let mut expCount : Nat := 0
  let mut balls : Nat := 0
  let mut theory : Nat := 0
  let mut verified : Nat := 0
  let mut names : Array Name := #[]
  let header := (← getEnv).header
  for mod in header.moduleNames, data in header.moduleData do
    if !(`Cedar).isPrefixOf mod then continue
    for info in data.constants do
      if info.isAxiom then
        unless mod == `Cedar.Extracted.Arithmetic.Model && externals.contains info.name do
          throwError "Cedar declares an unexpected axiom: {info.name}"
        let declaresType := externalTypes.contains info.name
        let shaped ← liftTermElabM <| forallTelescope info.type fun _ body => pure <|
          if declaresType then
            match body with
            | .sort level => level.isNeverZero
            | _ => false
          else body.getAppFn.isConstOf ``Aeneas.Std.Result
        unless shaped do
          throwError "External {info.name} does not have the expected shape \
            ({if declaresType then "a type" else "a function into Result"}): {info.type}"
        seen := seen.push info.name
      if info.isTheorem then
        names := names.push info.name
        -- Gaussian's generated loop equations use the same execution model
        -- as the verified theorems, not the broader arithmetic externals.
        if (`Cedar.Verified).isPrefixOf mod || mod == `Cedar.Extracted.Elementary.Model ||
            mod == `Cedar.Extracted.Checking.Gaussian then
          arithmetic := arithmetic.insert info.name
        if mod == `Cedar.Extracted.Arithmetic.Model || mod == `Cedar.Extracted.Polynomials.Model then
          generated := generated.insert info.name
  unless seen.size == externals.size do throwError "Stale extraction external list"
  let mut rules : Nat := 0
  let mut counterexamples : Nat := 0
  for declName in names.qsort Name.lt do
    let dependencies ← collectAxioms declName
    for dependency in dependencies do
      unless allowed.contains dependency ||
          (arithmetic.contains declName && execution.contains dependency) ||
          (generated.contains declName && externals.contains dependency) do
        throwError "{declName} depends on forbidden axiom {dependency}"
    unless generated.contains declName do logInfo m!"{declName}: {dependencies}"
    if declName.getPrefix == `Cedar.Verified.Atan then atanCount := atanCount + 1
    if declName.getPrefix == `Cedar.Verified.Interval then intervalCount := intervalCount + 1
    if declName.getPrefix == `Cedar.Verified.Box then boxCount := boxCount + 1
    if declName.getPrefix == `Cedar.Verified.Log then logCount := logCount + 1
    if declName.getPrefix == `Cedar.Verified.Trig then trigCount := trigCount + 1
    if declName.getPrefix == `Cedar.Verified.Exp then expCount := expCount + 1
    if declName.getPrefix == `Cedar.Verified.Enclosure then balls := balls + 1
    if (`Cedar.Theory).isPrefixOf declName then theory := theory + 1
    if declName.getPrefix == `Cedar.Verified.Poly then polynomials := polynomials + 1
    if declName.getPrefix == `Cedar.Verified then verified := verified + 1
    if declName.getPrefix == `Cedar.Rules then rules := rules + 1
    if declName.getPrefix == `Cedar.MustFail then counterexamples := counterexamples + 1
  if atanCount == 0 || intervalCount == 0 || boxCount == 0 || logCount == 0 || trigCount == 0 || expCount == 0 || balls == 0 || theory == 0 || polynomials == 0 || verified == 0 || rules == 0 || counterexamples == 0 then throwError "Incomplete Cedar audit imports"
  logInfo m!"Checked {atanCount} atan theorems, {intervalCount} interval theorems, {boxCount} complex box theorems, {logCount} logarithm theorems, {trigCount} trigonometric theorems, {expCount} exponential theorems, {balls} enclosure theorems, {theory} theory theorems, {verified} arithmetic theorems, {polynomials} polynomial theorems, {rules} rules and {counterexamples} counterexamples"
