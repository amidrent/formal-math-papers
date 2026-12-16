import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat

/-!
# Written on the Wall II — Conjecture 402 Disproof & Unbounded-Gap Family
(Immutable Challenge Specification)

Source: `google-deepmind/formal-conjectures`
  (`FormalConjectures/WrittenOnTheWallII/GraphConjecture402.lean`, `@[category research open, AMS 5]`).

Definitions `IsTotalDominating`, `IsTotalNDominatingSet`, `totalDominationNumber`,
`IsKDominating`, and `kDominationNumber` are ported (monomorphized from universe-polymorphic
`Type*` to `Type`) from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`;
the target states the universal negation on `Fin n` paired with a parametric `gap : ℕ`.

Target:
1. Exact formal disproof of WOWII Conjecture 402 (fails already at `n = 13`).
2. Infinite parametric refutation: for every additive margin `gap : ℕ`, there exists a
   finite simple connected graph `G` on `n > 2` vertices whose 2-domination number exceeds
   the conjectured upper bound by strictly more than `gap`.
-/

namespace Challenge

open SimpleGraph

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex in `D`. -/
def IsTotalDominating {α : Type} (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
structure IsTotalNDominatingSet {α : Type} (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : IsTotalDominating G (D : Set α)
  card_eq : D.card = n

/-- The total domination number `γ_t(G)`. -/
noncomputable def totalDominationNumber {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsTotalNDominatingSet G n D}

/-- A set `D` is `k`-dominating if every vertex outside `D` has at least `k` neighbors in `D`. -/
def IsKDominating {α : Type} (G : SimpleGraph α) [DecidableRel G.Adj]
    (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

/-- The `k`-domination number `γ_k(G)`. -/
noncomputable def kDominationNumber {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, IsKDominating G k D ∧ D.card = n}

/-- The WOWII Conjecture 402 inequality for a finite simple graph `G`. -/
def WOWII402Holds {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] : Prop :=
  let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
  let AD := Finset.univ.filter fun v => G.degree v = G.maxDegree
  kDominationNumber G 2 ≤ 2 * ((Ad.filter fun v => ∀ u ∈ Ad, ¬ G.Adj v u).card +
    (Finset.univ.filter fun v => (AD.filter (G.Adj v)).card = 1).card +
    totalDominationNumber G)

/-- Immutable target: formal disproof of WOWII Conjecture 402 with unbounded violation gap. -/
def wowii_conj402_disproof : Prop :=
  (¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → 2 < n → WOWII402Holds G) ∧
  (∀ (gap : ℕ), ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ 2 < n ∧
      let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
      let AD := Finset.univ.filter fun v => G.degree v = G.maxDegree
      2 * ((Ad.filter fun v => ∀ u ∈ Ad, ¬ G.Adj v u).card +
        (Finset.univ.filter fun v => (AD.filter (G.Adj v)).card = 1).card +
        totalDominationNumber G) + gap < kDominationNumber G 2)

end Challenge
