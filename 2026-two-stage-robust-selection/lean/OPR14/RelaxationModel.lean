import OPR14.ScanModel

/-! Frozen definitions. Only existence witnesses used to construct data belong here. -/
set_option autoImplicit false

/- Threshold -/
namespace OPR14.Relax
noncomputable section
open Finset

def keep (n : ℕ) : ℝ := 1 - (((n : ℝ)-1)/n)^n

variable {ι : Type*} {s : Finset ι} {x C : ι → ℝ} {V T : ℝ}

/-- Left endpoints of the intervals on which the strict early set is fixed. -/
def cuts (s : Finset ι) (x : ι → ℝ) : Finset ℝ :=
  insert 0 ((s.image x).filter (· < 1))

end
end OPR14.Relax

/- Refill -/
namespace OPR14.Relax
noncomputable section
open Finset

variable {ι : Type*} [Fintype ι] {x y : ι → ℝ} {p : ℕ} {r : ℝ}

def Row (x y : ι → ℝ) (p : ℕ) : Prop :=
  (∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ x i+y i ≤ 1) ∧ (∑ i, (x i+y i)) = p

end
end OPR14.Relax

/- Relaxed -/
namespace OPR14.Relax
noncomputable section
open Finset OPR14.Buckets

def first (u : Group) (i : Index u) : ℝ := (u.items.get i).early
def earlySum (u : Group) (x : Index u → ℝ) := ∑ i, first u i * x i
def threshold (u : Group) (x : Index u → ℝ) (r : ℝ) :=
  ∑ i, if r < x i then first u i else 0

def Early (us : List Group) (x : Buckets.Vector us) := ∑ j, earlySum (us.get j) (x j)
def Late (us : List Group) (g θ : ℝ) (y : Buckets.Vector us) :=
  g*θ + ∑ j, paid (us.get j) θ (y j)
def LP (us : List Group) (g B : ℝ) : Prop :=
  ∃ θ ≥ (0:ℝ), ∃ x y : Buckets.Vector us, (∀ j, Row (x j) (y j) (us.get j).quota) ∧
    Early us x + Late us g θ y ≤ B

variable {us : List Group} {u : Group} {θ B V g r : ℝ}

variable {x y : Buckets.Vector us} {W T : ℝ}

def thresholds (us : List Group) (x : Buckets.Vector us) :=
  cuts univ (fun a : Sigma (Loc us) => x a.1 a.2)

def thresholdCost (us : List Group) (x : Buckets.Vector us) (T r : ℝ) :=
  (∑ j, threshold (us.get j) (x j) r) + T/(1-r)

/-- A sweep may charge less than (16) after trimming. If every early
coordinate is positive, the certificate at zero uses price zero. -/
def Sweep (us : List Group) (g : ℝ) (x : Buckets.Vector us) (T : ℝ) (cost : ℝ → ℝ) : Prop :=
  (∀ r ∈ thresholds us x, Game us g (cost r) ∧ cost r ≤ thresholdCost us x T r) ∧
  ((∀ j i, 0 < x j i) → cost 0 ≤ ∑ j, ∑ i, first (us.get j) i)

end
end OPR14.Relax

/- Geometric -/
namespace OPR14.Relax
noncomputable section
open Finset OPR14.Buckets

variable {r D θ z q : ℝ} {hr : 0 ≤ r ∧ r < 1} {hd : 0 ≤ D} {xs : List Item}

/-- D_(n-j) in (17), including the terminal D_0 = 0. -/
def integerWidth (n j : ℕ) : ℕ := if j < n then n^(n-1-j)*(n-1)^j else 0

end
end OPR14.Relax

/- Clipped -/
namespace OPR14.Relax
noncomputable section
open Finset OPR14.Buckets OPR14.Scan

variable {C c D a b θ x y l v u : ℝ}

def left (g : Group) (a : ℝ) (i : Index g) : Segment :=
  ⟨min (first g i) (nom g i),cheap (width g i) a⟩
def right (g : Group) (a : ℝ) (i : Index g) : Segment :=
  ⟨min (first g i) (nom g i+width g i),(Line.constant 1).minus (cheap (width g i) a)⟩

inductive Clipped (g : Group) (a : ℝ) : Finset (Index g) → List Segment → Prop
  | nil : Clipped g a ∅ []
  | cons {i : Index g} {R : Finset (Index g)} {ss : List Segment} (fresh : i ∉ R)
      (tail : Clipped g a R ss) : Clipped g a (insert i R) (left g a i :: right g a i :: ss)

variable {g : Group} {ss : List Segment} {R : Finset (Index g)} {q z : ℝ}

theorem clipped_exists (g : Group) (a : ℝ) (R : Finset (Index g)) :
    ∃ ss, Clipped g a R ss := by
  induction R using Finset.induction_on with
  | empty => exact ⟨_,.nil⟩
  | insert i R hi ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.cons hi h⟩

def bill (g : Group) (i : Index g) (θ x y : ℝ) : ℝ :=
  first g i*x + lateCost (nom g i) (width g i) θ y

end
end OPR14.Relax

/- Estimate -/
namespace OPR14.Relax
noncomputable section
open Finset OPR14.Buckets OPR14.Scan

theorem sorted_pair (u : Group) (a : ℝ) :
    ∃ ts, Sorted ts ∧ ∃ ss, Clipped u a univ ss ∧ ss.Perm ts := by
  obtain ⟨ss,pack⟩ := clipped_exists u a univ
  obtain ⟨ts,hp,sort⟩ := sorted_exists ss
  exact ⟨ts,sort,ss,pack,hp⟩

def clipped (u : Group) (a : ℝ) : OptionData :=
  ⟨0,u.quota,Classical.choose (sorted_pair u a)⟩

variable {u : Group} {a b θ g B : ℝ} {p : ℝ × ℝ} {us : List Group}

def schedule (us : List Group) (a : ℝ) (j : Fin us.length) := clipped (us.get j) a
def events (us : List Group) (p : ℝ × ℝ) :=
  grid univ (fun j => {schedule us p.1 j}) p.1 p.2

def score (us : List Group) (g : ℝ) (p : ℝ × ℝ) (θ : ℝ) :=
  value univ g θ (schedule us p.1)

def Estimate (us : List Group) (g L : ℝ) : Prop :=
  (∃ p ∈ cells us, ∃ t ∈ events us p, score us g p t = L) ∧
  LP us g L ∧ ∀ b, LP us g b → L ≤ b

end
end OPR14.Relax

/- Stride -/
namespace OPR14.Fast
noncomputable section
open Finset OPR14.Buckets OPR14.Relax

def unit (n : ℕ) (ε L : ℝ) := ε*L/(2*n)
def limit (n : ℕ) (ε : ℝ) : ℕ := ⌈4*(n:ℝ)/ε⌉₊ + 2*n

def menu (us : List Group) (g ε L : ℝ) : Finset ℝ :=
  let n := count us
  let τ := unit n ε L
  let K := limit n ε
  let f := fun j => score us g τ K (j*n)
  ((range (K/n+1)).filter (fun j => f j ≤ K)).image (fun j => charge τ (f j))

variable {n : ℕ} {us : List Group} {g ε L τ θ V z A : ℝ}

end
end OPR14.Fast

/- Accelerated -/
namespace OPR14.Fast
noncomputable section
open Finset OPR14.Buckets OPR14.Relax

def outcomes (us : List Group) (g ε L I : ℝ) : Finset ℝ :=
  if g = 0 ∨ I ≤ (1+ε)*L then {I} else insert I (menu us g ε L)

variable {us : List Group} {g ε : ℝ}

end
end OPR14.Fast
