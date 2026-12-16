import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Real.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Written on the Wall II — Conjecture 137 (Immutable Challenge Specification)

Source: `google-deepmind/formal-conjectures`
  (`FormalConjectures/WrittenOnTheWallII/GraphConjecture137.lean`, `@[category research open, AMS 5]`).

Definitions `IsPathCover`, `pathCoverNumber`, `isInducedPath`, and `path` are ported
(monomorphized from universe-polymorphic `Type*` to `Type`) from
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.PathCover` and
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance`.

Statement:
For every finite nontrivial simple connected graph `G`,
  `(4 : ℝ) / pathCoverNumber Gᶜ ≤ path G`.
-/

namespace Challenge

open SimpleGraph

/-- A family of vertex-disjoint paths covering all vertices of `G`. -/
def IsPathCover {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Minimum cardinality of a path cover of `G`. -/
noncomputable def pathCoverNumber {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

/-- Predicate characterizing a list of vertices forming an induced path in `G`. -/
def isInducedPath {α : Type} (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧
    ∀ i j : Fin l.length,
      G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The path number of `G`: maximum number of vertices in an induced path of `G`. -/
noncomputable def path {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

/-- Immutable WOWII Conjecture 137 target statement. -/
def wowii_conj137 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α), G.Connected →
    (4 : ℝ) / (pathCoverNumber Gᶜ : ℝ) ≤ (path G : ℝ)

end Challenge
