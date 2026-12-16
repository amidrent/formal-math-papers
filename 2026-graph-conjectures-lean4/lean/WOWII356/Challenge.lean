import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Real.Basic

/-!
# Written on the Wall II — Conjecture 356 (Immutable Challenge Specification)

Source: `google-deepmind/formal-conjectures`
  (`FormalConjectures/WrittenOnTheWallII/GraphConjecture356.lean`, `@[category research open, AMS 5]`).

Definitions `IsTotalDominating`, `IsTotalNDominatingSet`, `totalDominationNumber`,
and `distToSet` are ported (monomorphized from universe-polymorphic `Type*` to `Type`) from:
  - `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`
  - `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance`

Statement:
For every finite tree `T` on `n > 2` vertices,
  `(|C| : ℝ) * (∑ v ∈ P, dist(v, L)) / |P| ≤ γ_t(T)`,
where `C = T.center`, `L = {v | T.degree v = 1}`, `P = {v | 0 < dist(v, L)}`,
and `γ_t(T) = totalDominationNumber T`.
-/

namespace Challenge

open SimpleGraph

/-- A set `D` is total dominating in `G` if every vertex has a neighbour in `D`.
    Ported (`Type*` → `Type`) from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
def IsTotalDominating {α : Type} (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices.
    Ported (`Type*` → `Type`) from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
structure IsTotalNDominatingSet {α : Type} (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : IsTotalDominating G (D : Set α)
  card_eq : D.card = n

/-- The total domination number of `G`.
    Ported (`Type*` → `Type`) from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
noncomputable def totalDominationNumber {α : Type} (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsTotalNDominatingSet G n D}

/-- Distance from a vertex `v` to a set `S` of vertices in `G`.
    Ported (`Type*` → `Type`) from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance`. -/
noncomputable def distToSet {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) (S : Set α) : ℕ :=
  open scoped Classical in
  if h : S.toFinset.Nonempty then
    (S.toFinset.image (fun s => G.dist v s)).min' (Finset.Nonempty.image h _)
  else 0

/-- Immutable WOWII Conjecture 356 target statement (ported `Type*` → `Type` from `GraphConjecture356.lean`). -/
def wowii_conj356 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α]
    (T : SimpleGraph α) [DecidableRel T.Adj] (_hT : T.IsTree)
    (_hn : 2 < Fintype.card α),
    let L : Set α := {v | T.degree v = 1}
    let P := Finset.univ.filter fun v => 0 < distToSet T v L
    (T.center.ncard : ℝ) * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) / P.card ≤
      totalDominationNumber T

end Challenge
