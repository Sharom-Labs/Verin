module
public import Cedar.Rules.Groebner
@[expose] public section
namespace Cedar.Replay
variable {n : ℕ}

/-- Compare prefix totals, longest first. At equal total degree, the first
unequal total omits the last differing coordinate, reversing its order. -/
def prefixSum (x : Fin n →₀ ℕ) (k : ℕ) :=
  ∑ i ∈ Finset.range k, if h : i < n then x ⟨i,h⟩ else 0
noncomputable def totals (x : Fin n →₀ ℕ) : Lex (Fin (n+1) →₀ ℕ) :=
  toLex (Finsupp.equivFunOnFinite.symm fun i => prefixSum x (n-i.val))

theorem totals_inj : Function.Injective (totals (n:=n)) := by
  intro x y h
  have he (k : ℕ) (hk : k ≤ n) : prefixSum x k = prefixSum y k := by
    have a := congrArg (fun t : Lex (Fin (n+1) →₀ ℕ) => ofLex t (⟨n-k,by omega⟩ : Fin (n+1))) h
    simpa [totals,Nat.sub_sub_self hk] using a
  ext i
  have a := he (i.val+1) i.isLt
  have b := he i.val i.isLt.le
  rw [prefixSum,Finset.sum_range_succ,dite_eq_left i.isLt,prefixSum,Finset.sum_range_succ,dite_eq_left i.isLt] at a
  change prefixSum x i.val + x i = prefixSum y i.val + y i at a
  rw [b] at a
  exact add_left_cancel a

theorem totals_add (x y : Fin n →₀ ℕ) : totals (x+y) = totals x + totals y := by
  apply ofLex.injective
  ext i
  simp [totals,prefixSum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

theorem totals_mono : Monotone (totals (n:=n)) := by
  intro x y h
  apply Finsupp.toLex_monotone
  intro i
  simp [prefixSum]
  apply Finset.sum_le_sum
  intro j _
  split
  · exact h _
  · exact le_rfl

def Rev (n : ℕ) := Fin n →₀ ℕ
noncomputable instance : AddCommMonoid (Rev n) := inferInstanceAs (AddCommMonoid (Fin n →₀ ℕ))
noncomputable instance : LinearOrder (Rev n) := LinearOrder.lift' totals totals_inj
instance : IsOrderedAddMonoid (Rev n) :=
  Function.Injective.isOrderedAddMonoid (fun x : Rev n => totals x) totals_add (by intros; rfl)
instance : WellFoundedLT (Rev n) := WellFounded.onFun (f:=totals (n:=n)) wellFounded_lt
noncomputable def grevlex : MonomialOrder (Fin n) where
  syn := Rev n
  toSyn := AddEquiv.refl _
  toSyn_monotone := by intro x y h; exact totals_mono h

theorem grevLt {x y : Fin n →₀ ℕ} (i : Fin (n+1))
    (eq : ∀ j : Fin (n+1), j < i → prefixSum x (n-j.val) = prefixSum y (n-j.val))
    (lt : prefixSum x (n-i.val) < prefixSum y (n-i.val)) :
    grevlex.toSyn x < grevlex.toSyn y := by
  change totals x < totals y
  exact ⟨i,by simpa [totals] using eq,by simpa [totals] using lt⟩
end Cedar.Replay
