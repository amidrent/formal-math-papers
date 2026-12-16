import OPR14.GameModel
import Mathlib.Data.Finset.Prod

/-! Frozen definitions. Only existence witnesses used to construct data belong here. -/
set_option autoImplicit false

/- Segments -/
namespace OPR14.Scan
noncomputable section

structure Line where
  m : ℝ
  b : ℝ

def Line.atPrice (f : Line) (θ : ℝ) := f.m * θ + f.b
def Line.minus (f h : Line) : Line := ⟨f.m-h.m, f.b-h.b⟩
def Line.constant (b : ℝ) : Line := ⟨0,b⟩
def Line.root (f : Line) := -f.b / f.m

def cheap (D l : ℝ) : Line :=
  if D ≤ l then Line.constant 1 else ⟨1 / D, 0⟩

structure Segment where
  price : ℝ
  length : Line

def Sorted : List Segment → Prop
  | [] => True
  | s :: ss => (∀ r ∈ ss, s.price ≤ r.price) ∧ Sorted ss

def Capacity (θ : ℝ) : List Segment → ℝ
  | [] => 0
  | s :: ss => s.length.atPrice θ + Capacity θ ss

def Filled (θ : ℝ) : List Segment → ℝ → ℝ → Prop
  | [], q, z => q = 0 ∧ z = 0
  | s :: ss, q, z => ∃ x, 0 ≤ x ∧ x ≤ s.length.atPrice θ ∧
      Filled θ ss (q-x) (z-s.price*x)

def greedy (θ : ℝ) : List Segment → ℝ → ℝ
  | [], _ => 0
  | s :: ss, q =>
      let x := min q (s.length.atPrice θ)
      s.price*x + greedy θ ss (q-x)

variable {θ q z : ℝ} {ss : List Segment}

end
end OPR14.Scan

/- Cells -/
namespace OPR14.Scan
noncomputable section
open Finset

def mix (t x y : ℝ) := (1-t)*x + t*y

def cuts : List Segment → Line → Finset ℝ
  | [], _ => ∅
  | s :: ss, q =>
    let d := q.minus s.length
    let tail := cuts ss d
    if d.m = 0 then tail else insert d.root tail

def ValidLengths (ss : List Segment) (l u : ℝ) : Prop :=
  ∀ s ∈ ss, ∀ x : ℝ, l ≤ x → x ≤ u → 0 ≤ s.length.atPrice x

end
end OPR14.Scan

/- Scan -/
namespace OPR14.Scan
noncomputable section
open Finset

structure OptionData where
  fee : ℝ
  quota : ℝ
  parts : List Segment

def OptionData.cost (o : OptionData) (θ : ℝ) := o.fee + greedy θ o.parts o.quota

def OptionData.events (o : OptionData) := cuts o.parts (Line.constant o.quota)

def OptionData.Valid (o : OptionData) (a b : ℝ) : Prop :=
  Sorted o.parts ∧ ValidLengths o.parts a b ∧ 0 ≤ o.quota ∧
    ∀ θ : ℝ, a ≤ θ → θ ≤ b → o.quota ≤ Capacity θ o.parts

variable {ι : Type} (G : Finset ι) (opts : ι → Finset OptionData)

/-- Only one group and one option at a time enter the union. -/
def grid (a b : ℝ) : Finset ℝ :=
  insert a (insert b ((G.biUnion fun j => (opts j).biUnion OptionData.events).filter
    fun θ => a ≤ θ ∧ θ ≤ b))

def value (g θ : ℝ) (σ : ι → OptionData) :=
  g*θ + ∑ i ∈ G, (σ i).cost θ

variable {G opts} {a b g θ : ℝ}

end
end OPR14.Scan

/- Pairs -/
namespace OPR14.Scan
noncomputable section
open Finset

variable {ι : Type} [DecidableEq ι] {R : Finset ι} {c D : ι → ℝ}
  {a b θ q z : ℝ} {ss ts : List Segment}

def low (c D a : ℝ) : Segment := ⟨c,cheap D a⟩
def high (c D a : ℝ) : Segment := ⟨c+D,(Line.constant 1).minus (cheap D a)⟩

inductive Paired (c D : ι → ℝ) (a : ℝ) : Finset ι → List Segment → Prop
  | nil : Paired c D a ∅ []
  | cons {i : ι} {R : Finset ι} {ss : List Segment} (fresh : i ∉ R)
      (tail : Paired c D a R ss) : Paired c D a (insert i R)
        (low (c i) (D i) a :: high (c i) (D i) a :: ss)

theorem paired_exists (c D : ι → ℝ) (a : ℝ) (R : Finset ι) :
    ∃ ss, Paired c D a R ss := by
  induction R using Finset.induction_on with
  | empty => exact ⟨_,.nil⟩
  | insert i R hi ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.cons hi h⟩

theorem sorted_exists (ss : List Segment) :
    ∃ ts, ss.Perm ts ∧ Sorted ts := by
  let rel := fun x y : Segment => decide (x.price ≤ y.price)
  have trans : ∀ x y z, rel x y = true → rel y z = true → rel x z = true := by
    simp only [rel,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have total : ∀ x y, (rel x y || rel y x) = true := by
    simp only [rel,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  have sorted (ls : List Segment) (h : ls.Pairwise fun x y => rel x y = true) : Sorted ls := by
    induction ls with
    | nil => trivial
    | cons s ss ih =>
      rw [List.pairwise_cons] at h
      exact ⟨fun t ht => of_decide_eq_true (h.1 t ht),ih h.2⟩
  exact ⟨_,(List.mergeSort_perm ss rel).symm,sorted _ (List.pairwise_mergeSort trans total ss)⟩

def Stratum (D : ι → ℝ) (a b : ℝ) : Prop :=
  0 ≤ a ∧ ∀ i, 0 ≤ D i ∧ (D i ≤ a ∨ b ≤ D i)

end
end OPR14.Scan

/- Options -/
namespace OPR14.Scan
noncomputable section
open Finset OPR14.Buckets

def nom (u : Group) := fun i : Index u => (u.items.get i).nominal
def width (u : Group) := fun i : Index u => (u.items.get i).width

def earlySets (u : Group) : Finset (Finset (Index u)) :=
  (range (u.quota+1)).biUnion fun s => powersetCard s univ

theorem raw_sorted (u : Group) (a : ℝ) (S : Finset (Index u)) :
    ∃ ts, Sorted ts ∧ ∃ ss, Paired (nom u) (width u) a (univ \ S) ss ∧ ss.Perm ts := by
  obtain ⟨ss,h⟩ := paired_exists (nom u) (width u) a (univ \ S)
  obtain ⟨ts,p,q⟩ := sorted_exists ss
  exact ⟨ts,q,ss,h,p⟩

def localOption (u : Group) (a : ℝ) (S : Finset (Index u)) : OptionData :=
  ⟨earlyCost u S,(u.quota-S.card : ℕ),Classical.choose (raw_sorted u a S)⟩

def options (u : Group) (a : ℝ) : Finset OptionData := by
  classical
  exact (earlySets u).image (localOption u a)

variable {u : Group} {a b θ z : ℝ} {o : OptionData}

end
end OPR14.Scan

/- Intervals -/
namespace OPR14.Scan
noncomputable section
open Finset OPR14.Buckets

def menu (us : List Group) (a : ℝ) := fun j : Fin us.length => options (us.get j) a
def knots (us : List Group) (a b : ℝ) := grid univ (menu us a) a b

def widths (us : List Group) : Finset ℝ :=
  insert 0 (univ.biUnion fun j : Fin us.length => univ.image (width (us.get j)))

def cells (us : List Group) : Finset (ℝ × ℝ) := by
  classical
  let W := widths us
  exact (W ×ˢ W).filter fun p => p.1 ≤ p.2 ∧ ∀ x ∈ W, ¬(p.1 < x ∧ x < p.2)

variable {us : List Group} {a b θ z : ℝ} {p : ℝ × ℝ}

end
end OPR14.Scan

/- Exact -/
namespace OPR14.Scan
noncomputable section
open Finset OPR14.Buckets

def Winner (us : List Group) (g : ℝ) (p : ℝ × ℝ) (A : ℝ) : Prop :=
  ∃ x ∈ knots us p.1 p.2, ∃ σ : Fin us.length → OptionData,
    (∀ j, σ j ∈ menu us p.1 j ∧ ∀ o ∈ menu us p.1 j, (σ j).cost x ≤ o.cost x) ∧
    A = value univ g x σ ∧ Achieves us g A ∧
    ∀ θ z : ℝ, p.1 ≤ θ → θ ≤ p.2 → Certificate θ us z → A ≤ g*θ+z

variable {us : List Group} {p : ℝ × ℝ} {g : ℝ}

end
end OPR14.Scan
