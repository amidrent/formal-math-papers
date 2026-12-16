import OPR14.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! Frozen definitions. Only existence witnesses used to construct data belong here. -/
set_option autoImplicit false

/- Capacity -/
namespace OPR14.Buckets
noncomputable section

variable {θ t b q z : ℝ} {i : Item} {x : Choice}

def limit (b c : ℝ) := if c = 0 then 1 else b/c

def amount (i : Item) (θ b : ℝ) :=
  min 1 (min (limit b i.nominal) (limit (b+θ) (i.nominal+i.width)))

def offer (i : Item) (θ b : ℝ) : Choice :=
  if i.early ≤ b then .buy else .late (amount i θ b)

/-- One legal choice for each item, exact total mass and charge. -/
inductive Packed (θ : ℝ) : List Item → ℝ → ℝ → Prop
  | nil : Packed θ [] 0 0
  | cons {i : Item} {xs : List Item} {x : Choice} {q z : ℝ} (hx : x.Valid)
    (tail : Packed θ xs q z) : Packed θ (i::xs) (x.mass+q) (x.cost i θ+z)

variable {xs : List Item}

end
end OPR14.Buckets

/- DP -/
namespace OPR14.Buckets
noncomputable section
open Finset

def charge (τ : ℝ) (b : ℕ) : ℝ := b * τ

variable {θ t τ q z : ℝ} {xs : List Item} {b k : ℕ}

/-- The ceiling of the charge in bucket units. -/
def up (τ z : ℝ) : ℕ := ⌈z/τ⌉₊

theorem budgets_nonempty (b : ℕ) : (range (b+1)).Nonempty :=
  ⟨0,mem_range.mpr (Nat.zero_lt_succ b)⟩

def dp (θ τ : ℝ) : List Item → ℕ → ℝ
  | [], _ => 0
  | i::rest,b => (range (b+1)).sup' (budgets_nonempty b)
      (fun a => (offer i θ (charge τ a)).mass + dp θ τ rest (b-a))

structure Group where
  items : List Item
  quota : ℕ

def reaches (θ τ : ℝ) (u : Group) (b : ℕ) : Prop := (u.quota : ℝ) ≤ dp θ τ u.items b

/-- Least budget reaching the quota, with K+1 denoting failure. -/
def need (θ τ : ℝ) (K : ℕ) (u : Group) : ℕ := by
  classical
  exact if h : ∃ b ≤ K, reaches θ τ u b then Nat.find h else K+1

inductive Certificate (θ : ℝ) : List Group → ℝ → Prop
  | nil : Certificate θ [] 0
  | cons {u : Group} {us : List Group} {c z : ℝ}
      (h : Packed θ u.items u.quota c) (tail : Certificate θ us z) :
      Certificate θ (u::us) (c+z)

def count : List Group → ℕ
  | [] => 0
  | u::us => u.items.length + count us

def spend (θ τ : ℝ) (K : ℕ) : List Group → ℕ
  | [] => 0
  | u::us => need θ τ K u + spend θ τ K us

variable {us : List Group} {K : ℕ}

end
end OPR14.Buckets

/- Scheme -/
namespace OPR14.Buckets
noncomputable section
open Finset

def step (n : ℕ) (ε G : ℝ) : ℝ := ε*G/(n+1)
def cap (n : ℕ) (ε : ℝ) : ℕ := ⌈2*((n : ℝ)+1)/ε⌉₊ + n + 1
def price (g τ : ℝ) (k : ℕ) := charge τ k / g
def score (us : List Group) (g τ : ℝ) (K k : ℕ) :=
  k + spend (price g τ k) τ K us

variable {θ τ z g V U ε G : ℝ} {us : List Group} {K k d : ℕ}

def unitAt (us : List Group) (ε U : ℝ) (j : ℕ) := step (count us) ε (U/2^j)

def trials (us : List Group) (g ε U : ℝ) (d : ℕ) : Finset (ℕ × ℕ) :=
  let K := cap (count us) ε
  ((range (d+1)) ×ˢ (range (K+1))).filter
    (fun x => score us g (unitAt us ε U x.1) K x.2 ≤ K)

def bound (us : List Group) (g ε U : ℝ) (x : ℕ × ℕ) : ℝ :=
  let τ := unitAt us ε U x.1
  charge τ (score us g τ (cap (count us) ε) x.2)

end
end OPR14.Buckets

/- Vectors -/
namespace OPR14.Buckets
noncomputable section
open Finset

variable {θ q z : ℝ} {xs : List Item} {us : List Group}

def WellFormed (us : List Group) : Prop := ∀ u ∈ us, u.quota ≤ u.items.length

end
end OPR14.Buckets

/- Static -/
namespace OPR14.Buckets
noncomputable section
open Finset

def weight (g : ℝ) (i : Item) := min i.early (i.nominal + min 1 g * i.width)

def Cheaper (g : ℝ) (u : Group) (U : ℝ) : Prop :=
  ∃ S : Finset (Fin u.items.length), S.card = u.quota ∧
    U = ∑ i ∈ S, weight g (u.items.get i) ∧
    ∀ T : Finset (Fin u.items.length), T.card = u.quota →
      U ≤ ∑ i ∈ T, weight g (u.items.get i)

inductive Static (g : ℝ) : List Group → ℝ → Prop
  | nil : Static g [] 0
  | cons {u : Group} {us : List Group} {U Z : ℝ} (localMin : Cheaper g u U)
    (tail : Static g us Z) : Static g (u::us) (U+Z)

variable {g θ t U z q N : ℝ} {u : Group} {us : List Group} {xs : List Item}

end
end OPR14.Buckets

/- Approximation -/
namespace OPR14.Buckets
noncomputable section
open Finset

def depth (n : ℕ) := if n ≤ 1 then 0 else (n-1).log2 + 1

/-- Returned bounds are either the initial cap or a successful trial.
The implementation only computes candidates that can strictly improve it. -/
def candidates (us : List Group) (g ε U : ℝ) : Finset ℝ :=
  if g = 0 ∨ U = 0 then {U}
  else insert U ((trials us g ε U (depth (count us))).image (bound us g ε U))

def Achieves (us : List Group) (g B : ℝ) : Prop :=
  ∃ θ ≥ (0 : ℝ), ∃ z, Certificate θ us z ∧ g*θ+z ≤ B

variable {us : List Group} {g U ε B : ℝ}

end
end OPR14.Buckets

/- Decisions -/
namespace OPR14.Buckets
noncomputable section
open Finset

abbrev Index (u : Group) := Fin u.items.length
def earlyCost (u : Group) (S : Finset (Index u)) := ∑ i ∈ S, (u.items.get i).early
def paid (u : Group) (θ : ℝ) (y : Index u → ℝ) :=
  ∑ i, lateCost (u.items.get i).nominal (u.items.get i).width θ (y i)

def earlyFlag : Choice → Bool
  | .buy => true
  | .late _ => false

def latePart : Choice → ℝ
  | .buy => 0
  | .late y => y

variable {u : Group} {S : Finset (Index u)} {θ z : ℝ}

def ch (S : Finset (Index u)) (y : Index u → ℝ) (i : Index u) : Choice :=
  if i ∈ S then .buy else .late (y i)

end
end OPR14.Buckets

/- Saddle -/
namespace OPR14.Dual
noncomputable section
open Finset
variable {κ : Type} [Fintype κ] {α : κ → Type} [∀ j, Fintype (α j)]

abbrev Field (α : κ → Type) := ∀ j, α j → ℝ

def Fill (S : ∀ j, Finset (α j)) (q : κ → ℕ) : Set (Field α) :=
  {y | (∀ j, Box univ (y j)) ∧ (∀ j, ∀ i ∈ S j, y j i = 0) ∧
       ∀ j, ∑ i, y j i = (q j : ℝ)}

def Attack (α : κ → Type) [∀ j, Fintype (α j)] (g : ℝ) : Set (Field α) :=
  {δ | (∀ j, Box univ (δ j)) ∧ ∑ j, ∑ i, δ j i ≤ g}

def payoff (c D y δ : Field α) : ℝ :=
  ∑ j, ∑ i, (c j i + D j i * δ j i) * y j i

def penalty (c D y : Field α) (θ : ℝ) : ℝ :=
  ∑ j, ∑ i, lateCost (c j i) (D j i) θ (y j i)

variable {S : ∀ j, Finset (α j)} {q : κ → ℕ} {g : ℝ}

end
end OPR14.Dual

/- Game -/
namespace OPR14.Buckets
noncomputable section
open Finset OPR14.Dual

abbrev Loc (us : List Group) (j : Fin us.length) := Index (us.get j)
abbrev Sets (us : List Group) := ∀ j, Finset (Loc us j)
abbrev Vector (us : List Group) := Field (Loc us)

def c (us : List Group) : Vector us := fun j i => ((us.get j).items.get i).nominal
def D (us : List Group) : Vector us := fun j i => ((us.get j).items.get i).width
def prices (us : List Group) (δ : Vector us) : Vector us :=
  fun j i => c us j i + D us j i * δ j i

def allowed (us : List Group) (S : Sets us) : Prop := ∀ j, (S j).card ≤ (us.get j).quota
def residual (us : List Group) (S : Sets us) (j : Fin us.length) :=
  (us.get j).quota - (S j).card
def fee (us : List Group) (S : Sets us) := ∑ j, earlyCost (us.get j) (S j)

def validReply (us : List Group) (S T : Sets us) : Prop :=
  ∀ j, T j ⊆ univ \ S j ∧ (T j).card = residual us S j

def replyCost (us : List Group) (T : Sets us) (f : Vector us) := ∑ j, ∑ i ∈ T j, f j i

def Game (us : List Group) (g B : ℝ) : Prop :=
  ∃ S : Sets us, allowed us S ∧ ∀ δ ∈ Attack (Loc us) g,
    ∃ T : Sets us, validReply us S T ∧ fee us S + replyCost us T (prices us δ) ≤ B

variable {us : List Group} {g B θ z : ℝ} {S T : Sets us}

end
end OPR14.Buckets
