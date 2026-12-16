import OPR14.EncodingModel
import OPR14.RelaxationModel

/-!
Public targets. H is the arithmetic reduction, not the complexity classification.
P uses the global grid. The distinct-width extension P′ is paper-only.
A specifies bounds, not execution time. R compares decision thresholds, including zero.
-/
set_option autoImplicit false
namespace OPR14.Challenge
open Encoding Encoding.Code Buckets Scan Relax

/-- The output is fixed by the input, code and budget, before testing the cover. -/
def H : Prop :=
  ∀ {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (X : X3C ι κ),
  Nonempty (Code X) ∧ ∀ (w : Code X) {a b : ℕ}, 0 < a → 0 < b →
    let z := w.encode a b
    1 ≤ z.quota ∧ z.quota ≤ z.items.card ∧ z.items.card ≤ itemBound X.u + a ∧
    0 < z.first ∧ z.first ≤ maxLevel X.u b ∧ z.bound ≤ maxThreshold X.u a b ∧
    (∀ i ∈ z.items, z.nominal i ≤ maxLevel X.u b ∧ 0 < z.width i ∧
      z.width i ≤ maxScale X.u b * denBound X.u) ∧
    ((∃ Y ⊆ X.E, ∀ j ∈ X.V, (Y.filter fun e => j ∈ X.triple e).card = 1) ↔
      ∃ S ⊆ z.items, S.card ≤ z.quota ∧
        ∀ δ : (Tag ι κ ⊕ ℕ) → ℝ, (∀ i ∈ z.items, 0 ≤ δ i ∧ δ i ≤ 1) →
          ∑ i ∈ z.items, δ i ≤ (a:ℝ)/b →
          ∃ T ⊆ z.items \ S, S.card + T.card = z.quota ∧
            (S.card:ℝ)*z.first + ∑ i ∈ T, ((z.nominal i:ℝ) + z.width i * δ i) ≤ z.bound)

/-- The minimum on the finite scan is attained by a price-only binary policy. -/
def P : Prop :=
  ∀ (us : List Group) (g : ℝ), WellFormed us → 0 ≤ g →
    ∃ p ∈ cells us, ∃ V, Winner us g p V ∧ (∀ B, Game us g B ↔ V ≤ B) ∧
      ∃ S : Sets us, allowed us S ∧ ∃ rule : Buckets.Vector us → Sets us,
        ∀ δ ∈ Dual.Attack (Loc us) g, let f := prices us δ
        validReply us S (rule f) ∧ fee us S + replyCost us (rule f) f ≤ V

/-- Both grids give feasible multiplicative guarantees without dividing by the optimum. -/
def A : Prop :=
  ∀ (us : List Group) (g ε : ℝ), WellFormed us → 1 ≤ count us → 0 ≤ g → 0 < ε →
    (∃ U, Static g us U ∧ ∃ a ∈ candidates us g ε U,
      (∀ b ∈ candidates us g ε U, a ≤ b) ∧ Game us g a ∧
      ∀ B, Game us g B → a ≤ (1+ε)*B) ∧
    ∃ L U, Estimate us g L ∧ Static g us U ∧ ∀ I, Game us g I → I ≤ U →
      ∃ a ∈ Fast.outcomes us g ε L I,
        (∀ b ∈ Fast.outcomes us g ε L I, a ≤ b) ∧ Game us g a ∧
        ∀ B, Game us g B → a ≤ (1+ε)*B

/-- Both optima, both inequalities and integer equality examples for every size. -/
def R : Prop :=
  (∀ (us : List Group) (g : ℝ), WellFormed us → 1 ≤ count us → 0 ≤ g →
    ∃ V L, (∀ B, Game us g B ↔ V ≤ B) ∧ Estimate us g L ∧ keep (count us)*V ≤ L ∧ L ≤ V) ∧
  ∀ n : ℕ, 1 ≤ n →
    let M := n^(n-1)
    0 < M ∧ ∃ u : Group, u.items.length = n ∧ u.quota = n ∧
      (∀ j : Index u, 0 < integerWidth n j.val ∧
        (u.items.get j).nominal = 0 ∧ (u.items.get j).width = (integerWidth n j.val : ℝ) ∧
        (u.items.get j).early = ((integerWidth n j.val - integerWidth n (j.val+1) : ℕ) : ℝ)) ∧
      (∀ B, Game [u] 1 B ↔ (M:ℝ) ≤ B) ∧
      (∀ B, LP [u] 1 B ↔ keep n * M ≤ B)

end OPR14.Challenge
