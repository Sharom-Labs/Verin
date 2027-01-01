module
public import Verin.Certificates.PrimalityByCubes
public import Mathlib.Data.Nat.Factors

/-! Proofs of primality that use each other.

A certificate is a list of steps. Each step proves one number prime from the
primes proved before it, so a tree of certificates becomes a list, and a prime used
twice is proved once. A step is Lucas' test with all of `p - 1` factored
(the certificate of Pratt), or one of the two tests after Pocklington. -/
@[expose] public section
namespace Verin.Certificates.Primality
open Mathlib.Tactic.Primality

inductive Step
  | lucas (p root : ℕ) (factorization : List (ℕ × ℕ))
  | pocklington (p : ℕ) (factors : List Factor)
  | cubeRoot (p : ℕ) (factors : List Factor) (s : ℕ)

def Step.number : Step → ℕ
  | .lucas p _ _ => p
  | .pocklington p _ => p
  | .cubeRoot p _ _ => p

def isKnown (q : ℕ) : List ℕ → Bool
  | [] => false
  | p :: known => Nat.beq q p || isKnown q known

def allKnown (known : List ℕ) : List ℕ → Bool
  | [] => true
  | q :: others => isKnown q known && allKnown known others

def checkStep (known : List ℕ) : Step → Bool
  | .lucas p root factorization =>
    allKnown known (factorization.map (·.1)) && lucasCheck p root factorization
  | .pocklington p factors => allKnown known (factors.map (·.prime)) && checkPocklington p factors
  | .cubeRoot p factors s =>
    allKnown known (factors.map (·.prime)) && checkCubeRoot p factors s

/-- Each step may use the primes before it, and 2. -/
def checkSteps : List ℕ → List Step → Bool
  | _, [] => true
  | known, step :: steps => checkStep known step && checkSteps (step.number :: known) steps

theorem isKnown_prime {q : ℕ} : ∀ {known : List ℕ}, (∀ p ∈ known, p.Prime) →
    isKnown q known = true → q.Prime
  | [], _, h => absurd h Bool.false_ne_true
  | p :: known, primes, h => by
    simp only [isKnown, Bool.or_eq_true] at h
    rcases h with here | later
    · rw [Nat.eq_of_beq_eq_true here]
      exact primes p List.mem_cons_self
    · exact isKnown_prime (fun r mem => primes r (List.mem_cons_of_mem _ mem)) later

theorem allKnown_prime {known : List ℕ} (primes : ∀ p ∈ known, p.Prime) : ∀ {others : List ℕ},
    allKnown known others = true → ∀ q ∈ others, q.Prime
  | [], _, _, mem => absurd mem List.not_mem_nil
  | q :: others, h, r, mem => by
    simp only [allKnown, Bool.and_eq_true] at h
    rcases List.mem_cons.mp mem with rfl | mem
    · exact isKnown_prime primes h.1
    · exact allKnown_prime primes h.2 r mem

theorem checkStep_prime {known : List ℕ} (primes : ∀ p ∈ known, p.Prime) :
    ∀ {step : Step}, checkStep known step = true → step.number.Prime
  | .lucas p root factorization, h => by
    simp only [checkStep, Bool.and_eq_true] at h
    have all := allKnown_prime primes h.1
    exact prime_of_lucasCheck (fun f mem => all f.1 (List.mem_map.mpr ⟨f, mem, rfl⟩)) h.2
  | .pocklington p factors, h => by
    simp only [checkStep, Bool.and_eq_true] at h
    have all := allKnown_prime primes h.1
    exact prime_of_checkPocklington (fun f mem => all f.prime (List.mem_map.mpr ⟨f, mem, rfl⟩)) h.2
  | .cubeRoot p factors s, h => by
    simp only [checkStep, Bool.and_eq_true] at h
    have all := allKnown_prime primes h.1
    exact prime_of_checkCubeRoot (fun f mem => all f.prime (List.mem_map.mpr ⟨f, mem, rfl⟩)) h.2

theorem checkSteps_prime : ∀ {known : List ℕ} {steps : List Step}, (∀ p ∈ known, p.Prime) →
    checkSteps known steps = true → ∀ step ∈ steps, step.number.Prime
  | _, [], _, _, _, mem => absurd mem List.not_mem_nil
  | known, step :: steps, primes, h, other, mem => by
    simp only [checkSteps, Bool.and_eq_true] at h
    have first := checkStep_prime primes h.1
    rcases List.mem_cons.mp mem with rfl | mem
    · exact first
    · refine checkSteps_prime (known := step.number :: known) ?_ h.2 other mem
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact first
      · exact primes p hp

/-- **Every number that the list of steps reaches is prime.** -/
theorem prime_of_steps {steps : List Step} (h : checkSteps [2] steps = true) :
    ∀ step ∈ steps, step.number.Prime :=
  checkSteps_prime (fun p mem => by
    rw [List.mem_singleton.mp mem]
    exact Nat.prime_two) h

/-- **The factorization of a number** is the list of its prime factors, each
as often as its multiplicity, and no other list of primes has this product. -/
theorem factorization_complete {n : ℕ} {factors : List ℕ} (product : factors.prod = n)
    (primes : ∀ p ∈ factors, p.Prime) : factors.Perm n.primeFactorsList :=
  Nat.primeFactorsList_unique product primes
end Verin.Certificates.Primality
