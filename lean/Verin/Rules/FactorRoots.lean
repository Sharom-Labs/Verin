module
public import Verin.Rules.RootListing

/-! A root of a product is a root of one factor. Its index there follows from
    merging the roots of all factors, each as often as its factor occurs. -/
@[expose] public section
namespace Verin.Rules
open Polynomial

/-- A factor with its multiplicity and its roots in order. -/
structure ListedFactor where
  polynomial : ℚ[X]
  multiplicity : ℕ
  roots : List ℂ
  nonzero : polynomial ≠ 0
  listing : RootListing polynomial roots

/-- The product of the factors, each to its multiplicity. -/
noncomputable def factorProduct (factors : List ListedFactor) : ℚ[X] :=
  (factors.map fun f => f.polynomial ^ f.multiplicity).prod

/-- The roots of each factor, as often as its multiplicity says. -/
def factorRoots (factors : List ListedFactor) : Multiset ℂ :=
  (factors.map fun f => f.multiplicity • (f.roots : Multiset ℂ)).sum

private theorem rootsOfProduct (factors : List ListedFactor) :
    factorProduct factors ≠ 0 ∧ (factorProduct factors).aroots ℂ = factorRoots factors := by
  induction factors with
  | nil =>
    rw [factorProduct, factorRoots, List.map_nil, List.map_nil, List.prod_nil, List.sum_nil]
    exact ⟨one_ne_zero, aroots_one⟩
  | cons f factors ih =>
    have hf : f.polynomial ^ f.multiplicity ≠ 0 := pow_ne_zero _ f.nonzero
    have hp : factorProduct (f :: factors) =
        f.polynomial ^ f.multiplicity * factorProduct factors := by
      rw [factorProduct, List.map_cons, List.prod_cons, factorProduct]
    have hr : factorRoots (f :: factors) =
        f.multiplicity • (f.roots : Multiset ℂ) + factorRoots factors := by
      rw [factorRoots, List.map_cons, List.sum_cons, factorRoots]
    have hn := mul_ne_zero hf ih.1
    rw [hp, hr]
    exact ⟨hn, by rw [aroots_mul hn, ih.2, aroots_pow, f.listing.roots]⟩

/-- Merging the roots of the factors in order gives the roots of the product. -/
theorem rootListingOfFactors {p : ℚ[X]} {u : ℚ} (hu : u ≠ 0) {factors : List ListedFactor}
    (h : p = C u * factorProduct factors) {merged : List ℂ}
    (copies : (merged : Multiset ℂ) = factorRoots factors)
    (sorted : merged.Pairwise RootBefore) : RootListing p merged :=
  ⟨by rw [copies, h, aroots_C_mul _ hu, (rootsOfProduct factors).2], sorted⟩

/-- Root `i` of `p` is root `k` of the factor `f`, if entry `i` of the merged
    list was taken from place `k` of the roots of `f`. Nothing here needs the
    factor to be irreducible; that only makes the new call the normal form. -/
theorem rootOfIrreducibleFactor {p : ℚ[X]} {u : ℚ} (hu : u ≠ 0) {factors : List ListedFactor}
    (h : p = C u * factorProduct factors) {merged : List ℂ}
    (copies : (merged : Multiset ℂ) = factorRoots factors)
    (sorted : merged.Pairwise RootBefore) (f : ListedFactor) {i k : ℕ}
    (chosen : merged[i]? = f.roots[k]?) {zs ws : List ℂ} (hz : RootListing p zs)
    (hw : RootListing f.polynomial ws) : zs[i]? = ws[k]? := by
  rw [rootListingUnique hz (rootListingOfFactors hu h copies sorted),
    rootListingUnique hw f.listing]
  exact chosen

end Verin.Rules
