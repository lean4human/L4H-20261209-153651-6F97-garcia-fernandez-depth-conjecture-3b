import Mathlib

/-- The three distinct site inhomogeneities in §3.3.1. -/
inductive GFRInhomogeneity
  | plusKappa
  | minusKappa
  | rho
  deriving DecidableEq

/-- The nominal support of a bulk gate on bond `i` in zero-based indexing. -/
def gfrBondSupport (i : ℕ) : Finset ℕ := {i, i + 1}

/-- Gate occurrences in product order for Eqs. (35) and (47), with scalar
identity factors removed. Admissible layouts have a terminal sign ±κ. -/
def gfrCircuitSupports (theta : List GFRInhomogeneity) : List (Finset ℕ) :=
  let bonds := List.range (theta.length - 1)
  let descending :=
    (bonds.reverse.filter fun i => decide (theta[i]? ≠ some .plusKappa)).map
      gfrBondSupport
  let ascending :=
    (bonds.filter fun i => decide (theta[i]? ≠ some .minusKappa)).map
      gfrBondSupport
  let rightBoundary : Finset ℕ := {0}
  let withRightBoundary := descending ++ [rightBoundary] ++ ascending
  let leftBoundary : Finset ℕ := {theta.length - 1}
  if theta.getLast? = some .minusKappa then
    leftBoundary :: withRightBoundary
  else
    withRightBoundary ++ [leftBoundary]

/-- A layer schedule preserves the order of all gate occurrences sharing a site.
Reversing all layer numbers turns product order into chronological order. -/
def gfrRunsIn (gates : List (Finset ℕ)) (d : ℕ) : Prop :=
  ∃ layer : Fin gates.length → Fin d,
    ∀ i j : Fin gates.length, i < j →
      (∃ site : ℕ, site ∈ gates.get i ∧ site ∈ gates.get j) →
      layer i < layer j

/-- The admissible placements for fixed counts in Conjecture 3b. -/
def gfrConjecture3bAdmissible (m r : ℕ) (theta : List GFRInhomogeneity) : Prop :=
  theta.length = 3 * m - 1 ∧
    (theta.filter fun t => decide (t = .minusKappa)).length = m ∧
    (theta.filter fun t => decide (t = .rho)).length = r ∧
    theta.getLast? ≠ some .rho

/-- Eq. (76) puts −κ at one-based sites 1, 4, … and ρ at 3, 6, …, 3r. -/
def gfrConjecture3bLayout (m r : ℕ) : List GFRInhomogeneity :=
  (List.range (3 * m - 1)).map fun i =>
    if i % 3 = 0 then .minusKappa
    else if i % 3 = 2 ∧ i / 3 < r then .rho
    else .plusKappa

/-- Conjecture 3b with the value, attaining configuration and lower bound. -/
def wishpool_target_prop : Prop :=
  ∀ m r : ℕ, 2 ≤ m → 1 ≤ r → r ≤ m - 1 →
    gfrConjecture3bAdmissible m r (gfrConjecture3bLayout m r) ∧
    gfrRunsIn (gfrCircuitSupports (gfrConjecture3bLayout m r)) 4 ∧
    ∀ (theta : List GFRInhomogeneity) (d : ℕ),
      gfrConjecture3bAdmissible m r theta →
      gfrRunsIn (gfrCircuitSupports theta) d → 4 ≤ d
