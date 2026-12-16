import OPR14.Model
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset

/-! Frozen definitions. Only existence witnesses used to construct data belong here. -/
set_option autoImplicit false

/- Primes -/
namespace OPR14.Encoding
noncomputable section
open Finset

def primesTo (n : ℕ) := (range (n+1)).filter Nat.Prime

variable {ν : Type} [DecidableEq ν] {V : Finset ν} {p : ν → ℕ} {u : ℕ}

structure Primes (V : Finset ν) (u : ℕ) (p : ν → ℕ) : Prop where
  size : V.card ≤ u
  large : 3 ≤ u
  prime : ∀ j ∈ V, (p j).Prime
  distinct : Set.InjOn p V
  lower : ∀ j ∈ V, u < p j
  upper : ∀ j ∈ V, p j ≤ 32*u^2

end
end OPR14.Encoding

/- Triples -/
namespace OPR14.Encoding
noncomputable section
open Finset

variable {ν : Type} [DecidableEq ν] {V R : Finset ν} {p : ν → ℕ} {u : ℕ}

def product (p : ν → ℕ) (R : Finset ν) := ∏ i ∈ R, p i
def other (p : ν → ℕ) (R : Finset ν) (j : ν) := ∏ i ∈ R.erase j, p i
def total (p : ν → ℕ) (R : Finset ν) := ∑ i ∈ R, other p R i
def primeBound (u : ℕ) := 32*u^2
def tripleBound (u : ℕ) := (primeBound u)^3
def multiplierBound (u : ℕ) := (u+1)*tripleBound u

structure Inverse (V R : Finset ν) (p : ν → ℕ) (k a : ℕ) : Prop where
  positive : 0 < k
  bound : k ≤ (V.card+1) * product p R
  avoid : ∀ j ∈ V, (p j).Coprime k
  identity : k * total p R = a * product p R + 1
  copies : a < k

end
end OPR14.Encoding

/- Labels -/
namespace OPR14.Encoding
noncomputable section
open Finset

structure X3C (ν ε : Type) where
  V : Finset ν
  E : Finset ε
  triple : ε → Finset ν
  sub : ∀ e ∈ E, triple e ⊆ V
  three : ∀ e ∈ E, (triple e).card = 3
  size : 3 ≤ V.card

inductive Tag (ν ε : Type)
  | forced (j : ν) (n : ℕ)
  | edge (e : ε) (n : ℕ)
  | filler (n : ℕ)
  deriving DecidableEq

variable {ν ε : Type}
def X3C.u (X : X3C ν ε) := max X.V.card X.E.card
def marker (e : ε) : Tag ν ε := .edge e 0
def flag : Tag ν ε → ℝ
  | .forced _ _ => 2
  | _ => 1

variable [DecidableEq ν] [DecidableEq ε]

def X3C.inc (X : X3C ν ε) (j : ν) := X.E.filter fun e => j ∈ X.triple e

structure Code (X : X3C ν ε) where
  p : ν → ℕ
  k : ε → ℕ
  a : ε → ℕ
  ps : Primes X.V X.u p
  inv : ∀ e ∈ X.E, Inverse X.V (X.triple e) p (k e) (a e)

namespace Code
variable {X : X3C ν ε} (w : Code X)

def force (j : ν) : Finset (Tag ν ε) :=
  (range (w.p j-1)).image (Tag.forced j)

def block : Tag ν ε → Finset (Tag ν ε)
  | .edge e _ => (range (w.a e+1)).image (Tag.edge e)
  | _ => ∅

def X3CMarkers (X : X3C ν ε) : Finset (Tag ν ε) := X.E.image marker

def markedAt (X : X3C ν ε) (j : ν) : Finset (Tag ν ε) := (X.inc j).image marker

def base : Finset (Tag ν ε) := X.V.biUnion w.force ∪ (X3CMarkers X).biUnion w.block
def fill : Finset (Tag ν ε) := (range (2*w.base.card)).image Tag.filler
def items := w.base ∪ w.fill

def den : Tag ν ε → ℕ
  | .forced j _ => w.p j
  | .edge e 0 => w.k e * product w.p (X.triple e)
  | .edge e (_+1) => w.k e
  | .filler _ => 2

def d (t : Tag ν ε) : ℝ := w.den t
def r (t : Tag ν ε) : ℝ := 1 / w.d t

end Code
end
end OPR14.Encoding

/- Gadget -/
namespace OPR14.Encoding.Code
noncomputable section
open Finset

variable {ν ε : Type} [DecidableEq ν] [DecidableEq ε] {X : X3C ν ε} (w : Code X)

def denBound (u : ℕ) := 2 + primeBound u + multiplierBound u * (tripleBound u + 1)
def itemBound (u : ℕ) := 3*(u*primeBound u + u*multiplierBound u)

end
end OPR14.Encoding.Code

/- Hardness -/
namespace OPR14.Encoding
noncomputable section
open Finset

def anchors (a b : ℕ) := range (a ⌈/⌉ b)

def flagNat : {ν ε : Type} → Tag ν ε → ℕ
  | _,_,.forced _ _ => 2
  | _,_,_ => 1

variable {ν ε : Type}

namespace Code
variable [DecidableEq ν] [DecidableEq ε] {X : X3C ν ε} (w : Code X)

def scale (b : ℕ) := 4*w.items.card*b
def level (b : ℕ) := w.scale b + 2*w.items.sup w.den + 2
def demand := w.items.card - w.base.card
def threshold (a b : ℕ) := 4*w.items.card*a + w.level b*w.demand - ∑ i ∈ w.items, flagNat i

def decision (a b : ℕ) : Prop :=
  Reduction w.items (anchors a b) flag w.d ((a:ℝ)/b) (w.scale b) (w.level b) w.demand

def maxScale (u b : ℕ) := 4*itemBound u*b
def maxLevel (u b : ℕ) := maxScale u b + 2*denBound u + 2
def maxThreshold (u a b : ℕ) := 4*itemBound u*a + maxLevel u b*itemBound u

end Code

end
end OPR14.Encoding

/- Flat -/
namespace OPR14
noncomputable section
open Finset

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {O S : Finset ι} {A Q : Finset κ}

def Single (I : Finset ι) (g C B : ℝ) (p : ℕ) (c D : ι → ℝ) : Prop :=
  ∃ S ⊆ I, S.card ≤ p ∧
    ∀ δ : ι → ℝ, (∀ i ∈ I, 0 ≤ δ i ∧ δ i ≤ 1) → ∑ i ∈ I, δ i ≤ g →
      ∃ T ⊆ I \ S, S.card + T.card = p ∧
        (S.card:ℝ)*C + ∑ i ∈ T, (c i + D i * δ i) ≤ B

namespace Encoding
open Code

structure IntegerGame (α : Type) where
  items : Finset α
  quota : ℕ
  first : ℕ
  bound : ℕ
  nominal : α → ℕ
  width : α → ℕ

/-- Equation (7) on the tagged disjoint union. Only the code and the
budget determine the output, including the costs of every copy. -/
def Code.encode {X : X3C ι κ} (w : Code X) (a b : ℕ) : IntegerGame (Tag ι κ ⊕ ℕ) where
  items := w.items.disjSum (anchors a b)
  quota := w.demand + (anchors a b).card
  first := w.level b - 1
  bound := w.threshold a b
  nominal := Sum.elim (fun i => w.level b - flagNat i * w.den i) (fun _ => 0)
  width := Sum.elim (fun i => w.scale b * w.den i) (fun _ => w.scale b)

end Encoding
end
end OPR14
