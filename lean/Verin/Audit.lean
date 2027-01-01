module

import all Verin.Certificates.Antiderivatives
import all Verin.Certificates.Derivatives
import all Verin.Certificates.DifferentialEquations
import all Verin.Certificates.Fractions
import all Verin.Certificates.HypergeometricTerms
import all Verin.Certificates.Ideals
import all Verin.Certificates.Linear
import all Verin.Certificates.Matrices
import all Verin.Certificates.NotPrime
import all Verin.Certificates.Primality
import all Verin.Certificates.PrimalityByCubes
import all Verin.Certificates.PrimalityChains
import all Verin.Certificates.RealRoots
import all Verin.Certificates.Recurrences
import all Verin.Certificates.Satisfiability
import all Verin.Certificates.Saturation
import all Verin.Certificates.Sparse
import all Verin.Certificates.SumsOfSquares
import all Verin.Certificates.Univariate
import all Verin.Extracted.Arithmetic.Model
import all Verin.Extracted.Checking.Gaussian
import all Verin.Extracted.Checking.Leaves.Fn_CoreCloneClone_e87a12523effcc99
import all Verin.Extracted.Checking.Leaves.Fn_clone_96625b5eec7ebb93
import all Verin.Extracted.Checking.Loop
import all Verin.Extracted.Elementary.Model
import all Verin.Extracted.Polynomials.Model
import all Verin.Extracted.Translation.Model
import all Verin.GammaBranch
import all Verin.GammaSegment
import all Verin.HurwitzBranch
import all Verin.MustFail
import all Verin.MustFail.Certificates
import all Verin.MustFail.ComplexParts
import all Verin.MustFail.CutDerivatives
import all Verin.MustFail.Derivatives
import all Verin.MustFail.Elementary
import all Verin.MustFail.Infinities
import all Verin.MustFail.InverseFunctions
import all Verin.MustFail.LeadingTerms
import all Verin.MustFail.Limits
import all Verin.MustFail.Piecewise
import all Verin.MustFail.Radicals
import all Verin.MustFail.RootIsolation
import all Verin.MustFail.Rubi
import all Verin.MustFail.SeriesIntegral
import all Verin.MustFail.SeriesValuation
import all Verin.MustFail.Translation
import all Verin.PolylogBranch
import all Verin.Replay.Basis
import all Verin.Replay.Certificates
import all Verin.Replay.Isolation
import all Verin.Replay.Minimal
import all Verin.Replay.Order
import all Verin.Replay.RealRoots
import all Verin.Replay.RootsAndQuantities
import all Verin.Replay.Series
import all Verin.Replay.TheoremDomains
import all Verin.Rules.Airy
import all Verin.Rules.AirySymmetries
import all Verin.Rules.AlgebraicNumbers
import all Verin.Rules.AppellValues
import all Verin.Rules.Arithmetic
import all Verin.Rules.Assumptions
import all Verin.Rules.BesselComposed
import all Verin.Rules.BesselGrowth
import all Verin.Rules.BesselSeries
import all Verin.Rules.BesselSymmetries
import all Verin.Rules.Beta
import all Verin.Rules.BinomialRoots
import all Verin.Rules.BinomialSeries
import all Verin.Rules.CompleteGamma
import all Verin.Rules.ComplexParts
import all Verin.Rules.ComponentDerivatives
import all Verin.Rules.CutDerivatives
import all Verin.Rules.DerivativeGrowth
import all Verin.Rules.Derivatives
import all Verin.Rules.Domains
import all Verin.Rules.Elementary
import all Verin.Rules.EllipticCentral
import all Verin.Rules.EllipticCompleteContinuation
import all Verin.Rules.EllipticCompleteDisk
import all Verin.Rules.EllipticCompleteIntegral
import all Verin.Rules.EllipticCompleteLimits
import all Verin.Rules.EllipticCompleteSeries
import all Verin.Rules.EllipticThirdValues
import all Verin.Rules.EllipticValues
import all Verin.Rules.EntirePrimitives
import all Verin.Rules.ErrorFunctions
import all Verin.Rules.ExponentialIntegrals
import all Verin.Rules.FactorRoots
import all Verin.Rules.FactorialConstruction
import all Verin.Rules.Facts
import all Verin.Rules.FresnelIntegrals
import all Verin.Rules.FresnelLimits
import all Verin.Rules.FunctionDerivatives
import all Verin.Rules.GammaConnections
import all Verin.Rules.GeneralizedExponentialIntegral
import all Verin.Rules.Groebner
import all Verin.Rules.GruntzComparison
import all Verin.Rules.GruntzTerms
import all Verin.Rules.Hyperbolic
import all Verin.Rules.HypergeometricDomain
import all Verin.Rules.HypergeometricSeries
import all Verin.Rules.IncompleteGamma
import all Verin.Rules.InfiniteFunctions
import all Verin.Rules.Infinities
import all Verin.Rules.IntegralConnections
import all Verin.Rules.IntegralLimits
import all Verin.Rules.Integration
import all Verin.Rules.InverseDerivatives
import all Verin.Rules.InverseTrigonometric
import all Verin.Rules.JacobiAmplitude
import all Verin.Rules.JacobiElliptic
import all Verin.Rules.JacobiUnitParameter
import all Verin.Rules.LambertBranches
import all Verin.Rules.LambertValues
import all Verin.Rules.LambertW
import all Verin.Rules.Lerch
import all Verin.Rules.LimitEquivalents
import all Verin.Rules.LimitLeading
import all Verin.Rules.LimitOscillation
import all Verin.Rules.LimitSides
import all Verin.Rules.Limits
import all Verin.Rules.ListBinderGuards
import all Verin.Rules.ListComponents
import all Verin.Rules.ListEvaluation
import all Verin.Rules.ListFacts
import all Verin.Rules.ListFlatten
import all Verin.Rules.ListGuardCongruence
import all Verin.Rules.ListGuards
import all Verin.Rules.ListIdentities
import all Verin.Rules.ListPermutation
import all Verin.Rules.ListStrictCalls
import all Verin.Rules.Membership
import all Verin.Rules.MixedPartials
import all Verin.Rules.OrthogonalPolynomials
import all Verin.Rules.ParameterIntegrals
import all Verin.Rules.PathDerivatives
import all Verin.Rules.Piecewise
import all Verin.Rules.PiecewiseBoundary
import all Verin.Rules.PiecewiseDerivatives
import all Verin.Rules.Polylog
import all Verin.Rules.PolylogLimits
import all Verin.Rules.PolylogSymmetries
import all Verin.Rules.Powers
import all Verin.Rules.Products
import all Verin.Rules.Quantities
import all Verin.Rules.Radicals
import all Verin.Rules.RootIsolation
import all Verin.Rules.RootListing
import all Verin.Rules.RoundedNumbers
import all Verin.Rules.Rubi.Powers
import all Verin.Rules.SeriesBranches
import all Verin.Rules.SeriesClasses
import all Verin.Rules.SeriesComposition
import all Verin.Rules.SeriesRemainders
import all Verin.Rules.SeriesValuation
import all Verin.Rules.Simplification
import all Verin.Rules.SpecialValueOptions
import all Verin.Rules.TrigonometricIntegrals
import all Verin.Rules.Winding
import all Verin.Rules.Zeta
import all Verin.Theory.ArgumentPrinciple
import all Verin.Theory.Buchberger
import all Verin.Theory.CertificateExamples
import all Verin.Theory.DerivativeExamples
import all Verin.Theory.DerivativeGuards
import all Verin.Theory.Edge
import all Verin.Theory.Examples
import all Verin.Theory.Groebner
import all Verin.Theory.Index
import all Verin.Theory.Point
import all Verin.Theory.Recovery
import all Verin.Theory.Rectangle
import all Verin.Theory.Reduced
import all Verin.Theory.Reduction
import all Verin.Theory.Sturm
import all Verin.Theory.SturmChain
import all Verin.Theory.SturmCount
import all Verin.Theory.SturmJump
import all Verin.Theory.Turn
import all Verin.Verified.Accumulate
import all Verin.Verified.Addition
import all Verin.Verified.Adjust
import all Verin.Verified.Atan.Alternating
import all Verin.Verified.Atan.Cache
import all Verin.Verified.Atan.Difference
import all Verin.Verified.Atan.Divide
import all Verin.Verified.Atan.Eighth
import all Verin.Verified.Atan.Euler
import all Verin.Verified.Atan.Evaluate
import all Verin.Verified.Atan.Inclusion
import all Verin.Verified.Atan.Point
import all Verin.Verified.Atan.Reciprocal
import all Verin.Verified.Atan.Recurrence
import all Verin.Verified.Atan.Reduction
import all Verin.Verified.Atan.Series
import all Verin.Verified.Atan.Small
import all Verin.Verified.Atan.Sum
import all Verin.Verified.Ball.Add
import all Verin.Verified.Ball.Align
import all Verin.Verified.Ball.Basic
import all Verin.Verified.Ball.Compare
import all Verin.Verified.Ball.Convert
import all Verin.Verified.Ball.Deviation
import all Verin.Verified.Ball.Direction
import all Verin.Verified.Ball.Divide
import all Verin.Verified.Ball.Division
import all Verin.Verified.Ball.Elementary
import all Verin.Verified.Ball.Endpoint
import all Verin.Verified.Ball.ExactRat
import all Verin.Verified.Ball.Far
import all Verin.Verified.Ball.FloorRoot
import all Verin.Verified.Ball.Fraction
import all Verin.Verified.Ball.FromRat
import all Verin.Verified.Ball.Grid
import all Verin.Verified.Ball.Inspect
import all Verin.Verified.Ball.Integer
import all Verin.Verified.Ball.Left
import all Verin.Verified.Ball.Length
import all Verin.Verified.Ball.Newton
import all Verin.Verified.Ball.Normalize
import all Verin.Verified.Ball.Power
import all Verin.Verified.Ball.Product
import all Verin.Verified.Ball.Quotient
import all Verin.Verified.Ball.Radius
import all Verin.Verified.Ball.Range
import all Verin.Verified.Ball.Ratio
import all Verin.Verified.Ball.Rational
import all Verin.Verified.Ball.Result
import all Verin.Verified.Ball.Root
import all Verin.Verified.Ball.RootMath
import all Verin.Verified.Ball.Round
import all Verin.Verified.Ball.Scale
import all Verin.Verified.Ball.Shorter
import all Verin.Verified.Ball.SquareRoot
import all Verin.Verified.Ball.Sum
import all Verin.Verified.Ball.ToRat
import all Verin.Verified.Ball.Trailing
import all Verin.Verified.Ball.Value
import all Verin.Verified.Ball.Verdict
import all Verin.Verified.Ball.Zero
import all Verin.Verified.Binary
import all Verin.Verified.Borrow
import all Verin.Verified.Box.Angle
import all Verin.Verified.Box.Argument
import all Verin.Verified.Box.Basic
import all Verin.Verified.Box.Entire
import all Verin.Verified.Box.Examples
import all Verin.Verified.Box.Log
import all Verin.Verified.Cancellation
import all Verin.Verified.Capacity
import all Verin.Verified.Checking.Algebra.Certificates
import all Verin.Verified.Checking.Algebra.Gcd
import all Verin.Verified.Checking.Algebra.Lifted
import all Verin.Verified.Checking.Algebra.Sylvester
import all Verin.Verified.Checking.Arithmetic
import all Verin.Verified.Checking.Bareiss.Determinant
import all Verin.Verified.Checking.Bareiss.Elimination
import all Verin.Verified.Checking.Bareiss.Storage
import all Verin.Verified.Checking.Bareiss.Sylvester
import all Verin.Verified.Checking.Bases
import all Verin.Verified.Checking.Binary
import all Verin.Verified.Checking.Claim.Algebra
import all Verin.Verified.Checking.Claim.Evaluation
import all Verin.Verified.Checking.Claim.Guards
import all Verin.Verified.Checking.Claim.Identity
import all Verin.Verified.Checking.Claim.Read
import all Verin.Verified.Checking.Claim.Seeds
import all Verin.Verified.Checking.Claim.Semantics
import all Verin.Verified.Checking.Claims
import all Verin.Verified.Checking.Comparison
import all Verin.Verified.Checking.ComplexIsolation.Answer
import all Verin.Verified.Checking.ComplexIsolation.Complete
import all Verin.Verified.Checking.ComplexIsolation.Contraction
import all Verin.Verified.Checking.ComplexIsolation.Jet
import all Verin.Verified.Checking.ComplexIsolation.Layout
import all Verin.Verified.Checking.ComplexIsolation.Order
import all Verin.Verified.Checking.ComplexIsolation.Rectangle
import all Verin.Verified.Checking.ComplexIsolation.Value
import all Verin.Verified.Checking.Derivative.Calculus
import all Verin.Verified.Checking.Derivative.Grid
import all Verin.Verified.Checking.Derivative.Identity
import all Verin.Verified.Checking.Derivative.Log
import all Verin.Verified.Checking.Derivative.Meaning
import all Verin.Verified.Checking.Derivative.Slope
import all Verin.Verified.Checking.Derivative.Terms
import all Verin.Verified.Checking.Derivative.Value
import all Verin.Verified.Checking.Echelon
import all Verin.Verified.Checking.Elimination
import all Verin.Verified.Checking.Euler.Coordinates
import all Verin.Verified.Checking.Euler.Guards
import all Verin.Verified.Checking.Euler.Identity
import all Verin.Verified.Checking.Euler.Linear
import all Verin.Verified.Checking.Euler.Modes
import all Verin.Verified.Checking.Euler.Ratio
import all Verin.Verified.Checking.Euler.Read
import all Verin.Verified.Checking.Euler.WaveRead
import all Verin.Verified.Checking.Euler.Waves
import all Verin.Verified.Checking.Evaluation
import all Verin.Verified.Checking.Gaussian
import all Verin.Verified.Checking.GaussianField
import all Verin.Verified.Checking.Identity.Arithmetic
import all Verin.Verified.Checking.Identity.Coefficients
import all Verin.Verified.Checking.Identity.Cross
import all Verin.Verified.Checking.Identity.Division
import all Verin.Verified.Checking.Identity.Domains
import all Verin.Verified.Checking.Identity.Powers
import all Verin.Verified.Checking.Identity.Reader
import all Verin.Verified.Checking.Identity.Representation
import all Verin.Verified.Checking.Isolation.Answer
import all Verin.Verified.Checking.Isolation.Bounds
import all Verin.Verified.Checking.Isolation.Complete
import all Verin.Verified.Checking.Isolation.Identification
import all Verin.Verified.Checking.Isolation.Order
import all Verin.Verified.Checking.Isolation.Real
import all Verin.Verified.Checking.Isolation.Sequence
import all Verin.Verified.Checking.Isolation.Sturm
import all Verin.Verified.Checking.Isolation.Ties
import all Verin.Verified.Checking.Isolation.Tower
import all Verin.Verified.Checking.Isolation.Variations
import all Verin.Verified.Checking.Jet.Branch
import all Verin.Verified.Checking.Jet.Claims
import all Verin.Verified.Checking.Jet.Composition
import all Verin.Verified.Checking.Jet.Decode
import all Verin.Verified.Checking.Jet.Leading
import all Verin.Verified.Checking.Jet.Limit
import all Verin.Verified.Checking.Jet.Order
import all Verin.Verified.Checking.Jet.Path
import all Verin.Verified.Checking.Jet.Product
import all Verin.Verified.Checking.Jet.Read
import all Verin.Verified.Checking.Jet.Series
import all Verin.Verified.Checking.Jet.Sides
import all Verin.Verified.Checking.Jet.Sparse
import all Verin.Verified.Checking.Jet.Taylor
import all Verin.Verified.Checking.Jet.Unit
import all Verin.Verified.Checking.MatrixClaims
import all Verin.Verified.Checking.Minors
import all Verin.Verified.Checking.Pivot
import all Verin.Verified.Checking.Power
import all Verin.Verified.Checking.Products
import all Verin.Verified.Checking.Progress
import all Verin.Verified.Checking.Reading
import all Verin.Verified.Checking.Reading.Fractions
import all Verin.Verified.Checking.Reading.Interface
import all Verin.Verified.Checking.Reading.Meaning
import all Verin.Verified.Checking.Reading.Powers
import all Verin.Verified.Checking.Reading.Radical
import all Verin.Verified.Checking.Reduction
import all Verin.Verified.Checking.Semantics
import all Verin.Verified.Checking.Solutions.Count
import all Verin.Verified.Checking.Solutions.Horner
import all Verin.Verified.Checking.Solutions.Ideal
import all Verin.Verified.Checking.Solutions.Members
import all Verin.Verified.Checking.Solutions.Roots
import all Verin.Verified.Checking.Solutions.Solve
import all Verin.Verified.Checking.Solutions.Substitution
import all Verin.Verified.Checking.SpaceClaims
import all Verin.Verified.Checking.Staircase
import all Verin.Verified.Checking.Storage
import all Verin.Verified.Checking.Structure.Algebra
import all Verin.Verified.Checking.Structure.Biquadratic
import all Verin.Verified.Checking.Structure.CapacityReplay
import all Verin.Verified.Checking.Structure.Center
import all Verin.Verified.Checking.Structure.Claims
import all Verin.Verified.Checking.Structure.Derivative
import all Verin.Verified.Checking.Structure.FieldCapacity
import all Verin.Verified.Checking.Structure.FieldReplay
import all Verin.Verified.Checking.Structure.FiniteField
import all Verin.Verified.Checking.Structure.FrobeniusReplay
import all Verin.Verified.Checking.Structure.Hensel
import all Verin.Verified.Checking.Structure.IntegerImage
import all Verin.Verified.Checking.Structure.LiftModulus
import all Verin.Verified.Checking.Structure.LiftedProductReplay
import all Verin.Verified.Checking.Structure.LiftedReplay
import all Verin.Verified.Checking.Structure.LiftedTraversal
import all Verin.Verified.Checking.Structure.Mignotte
import all Verin.Verified.Checking.Structure.Modular
import all Verin.Verified.Checking.Structure.PrimeReplay
import all Verin.Verified.Checking.Structure.PseudoReject
import all Verin.Verified.Checking.Structure.Quadratic
import all Verin.Verified.Checking.Structure.Recombination
import all Verin.Verified.Checking.Structure.Sparse
import all Verin.Verified.Checking.Structure.Traversal
import all Verin.Verified.Checking.Structure.Zassenhaus
import all Verin.Verified.Checking.Structure.ZassenhausReplay
import all Verin.Verified.Checking.Translation
import all Verin.Verified.Checking.Truth
import all Verin.Verified.Checking.Units
import all Verin.Verified.Checking.Units.Monomial
import all Verin.Verified.Checking.Units.Read
import all Verin.Verified.Checking.Units.Semantics
import all Verin.Verified.Compare
import all Verin.Verified.CorrectDigit
import all Verin.Verified.Denormalize
import all Verin.Verified.Dispatch
import all Verin.Verified.Divide
import all Verin.Verified.DivideWord
import all Verin.Verified.Division
import all Verin.Verified.Estimate
import all Verin.Verified.Euclid
import all Verin.Verified.Exact
import all Verin.Verified.Examples
import all Verin.Verified.Exp.Accumulator
import all Verin.Verified.Exp.Add
import all Verin.Verified.Exp.Band
import all Verin.Verified.Exp.Divide
import all Verin.Verified.Exp.Evaluate
import all Verin.Verified.Exp.Examples
import all Verin.Verified.Exp.Fixed
import all Verin.Verified.Exp.Hull
import all Verin.Verified.Exp.Inclusion
import all Verin.Verified.Exp.Length
import all Verin.Verified.Exp.LogSeries
import all Verin.Verified.Exp.LogTwo
import all Verin.Verified.Exp.Narrow
import all Verin.Verified.Exp.Output
import all Verin.Verified.Exp.Point
import all Verin.Verified.Exp.Product
import all Verin.Verified.Exp.Radius
import all Verin.Verified.Exp.Reduction
import all Verin.Verified.Exp.Rows
import all Verin.Verified.Exp.Series
import all Verin.Verified.Exp.Shift
import all Verin.Verified.Exp.Square
import all Verin.Verified.Exp.Squaring
import all Verin.Verified.Exp.Taylor
import all Verin.Verified.Exp.Words
import all Verin.Verified.Floor
import all Verin.Verified.Gcd
import all Verin.Verified.GeneralGcd
import all Verin.Verified.Integer
import all Verin.Verified.Interval.Angle
import all Verin.Verified.Interval.Arcosh
import all Verin.Verified.Interval.Arcs
import all Verin.Verified.Interval.Arsinh
import all Verin.Verified.Interval.Artanh
import all Verin.Verified.Interval.ArtanhCuts
import all Verin.Verified.Interval.ArtanhPoint
import all Verin.Verified.Interval.ArtanhRange
import all Verin.Verified.Interval.Bounds
import all Verin.Verified.Interval.Circular
import all Verin.Verified.Interval.Compare
import all Verin.Verified.Interval.ComplexAtanh
import all Verin.Verified.Interval.Cuts
import all Verin.Verified.Interval.Directed
import all Verin.Verified.Interval.Examples
import all Verin.Verified.Interval.FarTanh
import all Verin.Verified.Interval.Formulas
import all Verin.Verified.Interval.HyperBox
import all Verin.Verified.Interval.Hyperbolic
import all Verin.Verified.Interval.Inverse
import all Verin.Verified.Interval.Kahan
import all Verin.Verified.Interval.Near
import all Verin.Verified.Interval.Origin
import all Verin.Verified.Interval.Parts
import all Verin.Verified.Interval.Principal
import all Verin.Verified.Interval.Radial
import all Verin.Verified.Interval.RealAtan
import all Verin.Verified.Interval.RealCuts
import all Verin.Verified.Interval.Root
import all Verin.Verified.Interval.Rotation
import all Verin.Verified.Interval.Saturated
import all Verin.Verified.Interval.Sech
import all Verin.Verified.Interval.Tanh
import all Verin.Verified.Interval.TanhBox
import all Verin.Verified.Interval.Tiny
import all Verin.Verified.Interval.Twice
import all Verin.Verified.Interval.Window
import all Verin.Verified.Karatsuba
import all Verin.Verified.Knuth
import all Verin.Verified.KnuthStep
import all Verin.Verified.Leading
import all Verin.Verified.Lehmer
import all Verin.Verified.LehmerLoop
import all Verin.Verified.Limbs
import all Verin.Verified.Log.Atanh
import all Verin.Verified.Log.Error
import all Verin.Verified.Log.Evaluate
import all Verin.Verified.Log.Examples
import all Verin.Verified.Log.Inclusion
import all Verin.Verified.Log.Normalize
import all Verin.Verified.Log.Output
import all Verin.Verified.Log.Point
import all Verin.Verified.Log.Radius
import all Verin.Verified.Log.Series
import all Verin.Verified.Log.Transform
import all Verin.Verified.Matrix
import all Verin.Verified.Multiply
import all Verin.Verified.MultiplyEdge
import all Verin.Verified.Normalize
import all Verin.Verified.Pieces
import all Verin.Verified.Poly.Accumulation
import all Verin.Verified.Poly.Bounds
import all Verin.Verified.Poly.Coefficients
import all Verin.Verified.Poly.Construct
import all Verin.Verified.Poly.Degree
import all Verin.Verified.Poly.Dense
import all Verin.Verified.Poly.Derivative
import all Verin.Verified.Poly.Diagonal
import all Verin.Verified.Poly.Divide
import all Verin.Verified.Poly.DivisionBuffers
import all Verin.Verified.Poly.DivisionErrors
import all Verin.Verified.Poly.DivisionSuffix
import all Verin.Verified.Poly.DivisionTrace
import all Verin.Verified.Poly.Eliminate
import all Verin.Verified.Poly.Embed
import all Verin.Verified.Poly.ExactRemainder
import all Verin.Verified.Poly.Examples
import all Verin.Verified.Poly.FirstDivision
import all Verin.Verified.Poly.GcdReturn
import all Verin.Verified.Poly.Horner
import all Verin.Verified.Poly.IntegerDivision
import all Verin.Verified.Poly.IntegerSum
import all Verin.Verified.Poly.Invariant
import all Verin.Verified.Poly.Leading
import all Verin.Verified.Poly.LehmerReturn
import all Verin.Verified.Poly.Loops
import all Verin.Verified.Poly.Merge
import all Verin.Verified.Poly.MergeProgress
import all Verin.Verified.Poly.MergeSuccess
import all Verin.Verified.Poly.ModDerivative
import all Verin.Verified.Poly.ModProduct
import all Verin.Verified.Poly.ModSum
import all Verin.Verified.Poly.Monomial
import all Verin.Verified.Poly.MonomialSuccess
import all Verin.Verified.Poly.Multivariate
import all Verin.Verified.Poly.PowerIndex
import all Verin.Verified.Poly.Product
import all Verin.Verified.Poly.ProductFits
import all Verin.Verified.Poly.ProductHolds
import all Verin.Verified.Poly.ProductReady
import all Verin.Verified.Poly.ProductSuccess
import all Verin.Verified.Poly.Pseudo
import all Verin.Verified.Poly.RationalDivision
import all Verin.Verified.Poly.RationalReturn
import all Verin.Verified.Poly.RationalSearch
import all Verin.Verified.Poly.RationalSum
import all Verin.Verified.Poly.Reject
import all Verin.Verified.Poly.Residue
import all Verin.Verified.Poly.Returned
import all Verin.Verified.Poly.Row
import all Verin.Verified.Poly.Scale
import all Verin.Verified.Poly.Schoolbook
import all Verin.Verified.Poly.SignedDivision
import all Verin.Verified.Poly.Stage
import all Verin.Verified.Poly.SubRow
import all Verin.Verified.Poly.Trim
import all Verin.Verified.Poly.Unary
import all Verin.Verified.Poly.Unsigned
import all Verin.Verified.Predicates
import all Verin.Verified.Prefix
import all Verin.Verified.Preview
import all Verin.Verified.Range
import all Verin.Verified.RatOrder
import all Verin.Verified.RatProduct
import all Verin.Verified.RatSum
import all Verin.Verified.Rational
import all Verin.Verified.Reduce
import all Verin.Verified.Row
import all Verin.Verified.Schoolbook
import all Verin.Verified.Shifted
import all Verin.Verified.Signed
import all Verin.Verified.Single
import all Verin.Verified.Submul
import all Verin.Verified.Top
import all Verin.Verified.Translation.Algebra
import all Verin.Verified.Translation.Domains
import all Verin.Verified.Translation.Guards
import all Verin.Verified.Translation.Liveness
import all Verin.Verified.Translation.Preservation
import all Verin.Verified.Translation.Semantics
import all Verin.Verified.Translation.Values
import all Verin.Verified.Trig.Atan
import all Verin.Verified.Trig.Evaluate
import all Verin.Verified.Trig.Examples
import all Verin.Verified.Trig.Inclusion
import all Verin.Verified.Trig.Machin
import all Verin.Verified.Trig.Pi
import all Verin.Verified.Trig.Point
import all Verin.Verified.Trig.Quadrant
import all Verin.Verified.Trig.Reduction
import all Verin.Verified.Trig.Series
import all Verin.Verified.Trig.Sums
import all Verin.Verified.Trig.Taylor
import all Verin.Verified.Truncation
import all Verin.Verified.Twos
import all Verin.Verified.Unique
import all Verin.Verified.Wide
import all Verin.Verified.Window
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! The same transitive query as `#print axioms`, applied to every exported
    rule and counterexample. The imports are `import all` because the scan
    below reads each module's declarations: under a plain import a module
    lists only its public ones, and a public theorem appears as an axiom
    (its proof is not exported), so private theorems and private axioms
    would go unseen. (`collectAxioms` itself follows dependencies either way.)
    `just lean-theorems` writes the imports above: every module under
    lean/Verin, sorted. -/
open Lean Elab Command Meta

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  -- The extracted arithmetic definitions transitively mention Run.check
  -- and its interrupt types even when only the Small branch executes.
  let execution := #[`verin_arithmetic.verin_execution.run.Run,
    `verin_arithmetic.verin_execution.run.Run.check, `verin_arithmetic.core.time.Duration]
  -- Other externals are confined to generated declarations.
  let externals := #[
    `verin_arithmetic.Shared0T.Insts.CoreFmtDisplay.fmt,
    `verin_arithmetic.Str.Insts.CoreFmtDisplay.fmt,
    `verin_arithmetic.U64.Insts.CoreHashHash.hash,
    `verin_arithmetic.Isize.Insts.CoreHashHash.hash,
    `verin_arithmetic.I64.Insts.CoreHashHash.hash,
    `verin_arithmetic.Bool.Insts.CoreHashHash.hash,
    -- Machine-ratio conversion is not used by the verified theorems.
    `verin_arithmetic.I128.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
    `verin_arithmetic.core.num.I128.unsigned_abs,
    `verin_arithmetic.core.mem.maybe_uninit.MaybeUninit,
    `verin_arithmetic.core.time.Duration,
    `verin_arithmetic.alloc.vec.Vec.Insts.CoreHashHash.hash,
    `verin_arithmetic.verin_execution.run.Run,
    `verin_arithmetic.verin_execution.run.Run.check]
  -- The externals that declare types; every other one is a function into
  -- Aeneas's `Result`. Both shapes are inhabited whatever the arguments
  -- (`PUnit`, `Result.div`), so the externals cannot prove `False`.
  let externalTypes := #[`verin_arithmetic.core.mem.maybe_uninit.MaybeUninit,
    `verin_arithmetic.core.time.Duration, `verin_arithmetic.verin_execution.run.Run]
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
    if !(`Verin).isPrefixOf mod then continue
    for info in data.constants do
      if info.isAxiom then
        unless mod == `Verin.Extracted.Arithmetic.Model && externals.contains info.name do
          throwError "Verin declares an unexpected axiom: {info.name}"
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
        if (`Verin.Verified).isPrefixOf mod || mod == `Verin.Extracted.Elementary.Model ||
            mod == `Verin.Extracted.Checking.Gaussian then
          arithmetic := arithmetic.insert info.name
        if mod == `Verin.Extracted.Arithmetic.Model || mod == `Verin.Extracted.Polynomials.Model then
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
    if declName.getPrefix == `Verin.Verified.Atan then atanCount := atanCount + 1
    if declName.getPrefix == `Verin.Verified.Interval then intervalCount := intervalCount + 1
    if declName.getPrefix == `Verin.Verified.Box then boxCount := boxCount + 1
    if declName.getPrefix == `Verin.Verified.Log then logCount := logCount + 1
    if declName.getPrefix == `Verin.Verified.Trig then trigCount := trigCount + 1
    if declName.getPrefix == `Verin.Verified.Exp then expCount := expCount + 1
    if declName.getPrefix == `Verin.Verified.Enclosure then balls := balls + 1
    if (`Verin.Theory).isPrefixOf declName then theory := theory + 1
    if declName.getPrefix == `Verin.Verified.Poly then polynomials := polynomials + 1
    if declName.getPrefix == `Verin.Verified then verified := verified + 1
    if declName.getPrefix == `Verin.Rules then rules := rules + 1
    if declName.getPrefix == `Verin.MustFail then counterexamples := counterexamples + 1
  if atanCount == 0 || intervalCount == 0 || boxCount == 0 || logCount == 0 || trigCount == 0 || expCount == 0 || balls == 0 || theory == 0 || polynomials == 0 || verified == 0 || rules == 0 || counterexamples == 0 then throwError "Incomplete Verin audit imports"
  logInfo m!"Checked {atanCount} atan theorems, {intervalCount} interval theorems, {boxCount} complex box theorems, {logCount} logarithm theorems, {trigCount} trigonometric theorems, {expCount} exponential theorems, {balls} enclosure theorems, {theory} theory theorems, {verified} arithmetic theorems, {polynomials} polynomial theorems, {rules} rules and {counterexamples} counterexamples"
