import Robust.P6.Challenge
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-!
# Primal Optimal LDR Policies & Exact Support Attainment for `P6` (`G = 2`)

Constructs two closed-form optimal linear decision rules for every horizon `T ≥ 3`
and unit costs `0 < h < c`:
  - The **telescoping policy** (`teleA`, `teleSlope`, used for `T = 3, 4`), with exact
    support cardinality `T * (T - 1) / 2`;
  - The **minimal-support optimal policy** (`minSuppA`, `minSuppSlope`, for `T ≥ 5`),
    which zeroes out `a 3 = A 3 0 = A 3 1 = 0` and attains exact support cardinality
    `T * (T - 1) / 2 - 2`.

Both satisfy the exact pathwise cost identity `J T c h (affine a A) z = denseLdrValue T c h - h * z (T - 1)`
for EVERY `z : Path`, giving an exact upper bound and attainment at `z = 0`.
-/

noncomputable section

open scoped BigOperators
open Finset AroProofs.P6 Challenge

namespace Solution.PrimalPolicy

/-- Splitting off the top element of a `Finset.Ico` sum. -/
lemma sum_Ico_succ_top' {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ i ∈ Ico a (b + 1), f i = (∑ i ∈ Ico a b, f i) + f b := by
  have h : Ico a (b + 1) = insert b (Ico a b) := by
    ext x; simp only [mem_Ico, mem_insert]; omega
  rw [h, sum_insert (by simp), add_comm]

/-- Double-sum swap for triangular prefix sums `∑_{i < n} ∑_{r ≤ i} f r = ∑_{r < n} (n - r) f r`. -/
lemma sum_range_sum_range_succ (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range n, ∑ r ∈ range (i + 1), f r = ∑ r ∈ range n, ((n - r : ℕ) : ℝ) * f r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    rw [sum_range_succ, ← add_assoc, ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro r hr
      have hrn : r < n := mem_range.mp hr
      have hsub : ((n + 1 - r : ℕ) : ℝ) = ((n - r : ℕ) : ℝ) + 1 := by
        have : n + 1 - r = (n - r) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hsub]; ring
    · rw [show n + 1 - n = 1 by omega]; simp

/-- Exact telescoping parameter `r(d) = (c - h)(c + 2h) / ((c + d*h)(c + (d+1)*h))`. -/
def rParam (c h : ℝ) (d : ℕ) : ℝ :=
  (c - h) * (c + 2 * h) / ((c + (d : ℝ) * h) * (c + ((d : ℝ) + 1) * h))

/-- Cost weight of order `u_i` in the objective `J_T(c, h)`: `W_i = c + (T - i)*h`. -/
def orderWeight (T : ℕ) (c h : ℝ) (i : ℕ) : ℝ :=
  c + ((T - i : ℕ) : ℝ) * h

lemma denom_pos {c h : ℝ} (hh : 0 < h) (hc : h < c) (d : ℕ) :
    0 < c + (d : ℝ) * h := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

lemma rParam_pos {c h : ℝ} (hh : 0 < h) (hc : h < c) (d : ℕ) :
    0 < rParam c h d := by
  unfold rParam
  have h1 : 0 < c + (d : ℝ) * h := denom_pos hh hc d
  have h2 : 0 < c + ((d : ℝ) + 1) * h := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hnum : 0 < (c - h) * (c + 2 * h) := by nlinarith
  positivity

lemma rParam_one {c h : ℝ} (hh : 0 < h) (hc : h < c) :
    rParam c h 1 = (c - h) / (c + h) := by
  unfold rParam
  have h1 : (c + (1 : ℝ) * h) * (c + ((1 : ℝ) + 1) * h) ≠ 0 := by
    have : 0 < c + (1 : ℝ) * h := by linarith
    have : 0 < c + ((1 : ℝ) + 1) * h := by linarith
    positivity
  have h2 : c + h ≠ 0 := by linarith
  rw [Nat.cast_one, div_eq_div_iff h1 h2]
  ring

lemma rParam_lt_one {c h : ℝ} (hh : 0 < h) (hc : h < c) {d : ℕ} (hd : 1 ≤ d) :
    rParam c h d < 1 := by
  unfold rParam
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 < c + (d : ℝ) * h := by nlinarith
  have h2 : 0 < c + ((d : ℝ) + 1) * h := by nlinarith
  rw [div_lt_one (mul_pos h1 h2)]
  have hdh : h ≤ (d : ℝ) * h := by nlinarith
  have hdh2 : (0 : ℝ) ≤ (d : ℝ) * h * ((d : ℝ) * h) := mul_self_nonneg _
  nlinarith

lemma rParam_diff {c h : ℝ} (hh : 0 < h) (hc : h < c) (d : ℕ) :
    rParam c h d - rParam c h (d + 1) =
      2 * h * (c - h) * (c + 2 * h) /
        ((c + (d : ℝ) * h) * (c + ((d : ℝ) + 1) * h) * (c + ((d : ℝ) + 2) * h)) := by
  unfold rParam
  push_cast
  have h0 : 0 < c + (d : ℝ) * h := denom_pos hh hc d
  have h1 : 0 < c + ((d : ℝ) + 1) * h := by linarith
  have h2 : 0 < c + ((d : ℝ) + 2) * h := by linarith
  have h1' : (c + ((d : ℝ) + 1 + 1) * h) = c + ((d : ℝ) + 2) * h := by ring
  rw [h1']
  have hd1 : (c + (d : ℝ) * h) * (c + ((d : ℝ) + 1) * h) ≠ 0 := ne_of_gt (mul_pos h0 h1)
  have hd2 : (c + ((d : ℝ) + 1) * h) * (c + ((d : ℝ) + 2) * h) ≠ 0 := ne_of_gt (mul_pos h1 h2)
  have hd3 : (c + (d : ℝ) * h) * (c + ((d : ℝ) + 1) * h) * (c + ((d : ℝ) + 2) * h) ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos h0 h1) h2)
  rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
  ring

lemma rParam_strictAnti {c h : ℝ} (hh : 0 < h) (hc : h < c) {d₁ d₂ : ℕ} (h12 : d₁ < d₂) :
    rParam c h d₂ < rParam c h d₁ := by
  induction d₂ with
  | zero => omega
  | succ k ih =>
    have hstep : rParam c h (k + 1) < rParam c h k := by
      have hdiff := rParam_diff hh hc k
      have hpos : 0 < 2 * h * (c - h) * (c + 2 * h) /
          ((c + (k : ℝ) * h) * (c + ((k : ℝ) + 1) * h) * (c + ((k : ℝ) + 2) * h)) := by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have d1 : 0 < c + (k : ℝ) * h := by nlinarith
        have d2 : 0 < c + ((k : ℝ) + 1) * h := by nlinarith
        have d3 : 0 < c + ((k : ℝ) + 2) * h := by nlinarith
        have hch : 0 < c - h := sub_pos.mpr hc
        have hc2 : 0 < c + 2 * h := by linarith
        positivity
      linarith
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h12) with hlt | rfl
    · exact hstep.trans (ih hlt)
    · exact hstep

lemma rParam_antitone {c h : ℝ} (hh : 0 < h) (hc : h < c) {d₁ d₂ : ℕ} (h12 : d₁ ≤ d₂) :
    rParam c h d₂ ≤ rParam c h d₁ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · exact (rParam_strictAnti hh hc hlt).le

/-- Exact telescoping sum identity:
`∑_{j=0}^{m-1} (c + (j+1)*h) * (r(j+1) - r(j+2)) = 2*h*(c - h)*m / (c + (m+2)*h)`. -/
lemma sum_weighted_rDiff {c h : ℝ} (hh : 0 < h) (hc : h < c) (m : ℕ) :
    ∑ j ∈ range m, (c + ((j + 1 : ℕ) : ℝ) * h) * (rParam c h (j + 1) - rParam c h (j + 2)) =
      2 * h * (c - h) * (m : ℝ) / (c + ((m : ℝ) + 2) * h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, rParam_diff hh hc (m + 1)]
    push_cast
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : 0 < c + ((m : ℝ) + 1) * h := by nlinarith
    have h2 : 0 < c + ((m : ℝ) + 2) * h := by nlinarith
    have h3 : 0 < c + ((m : ℝ) + 3) * h := by nlinarith
    have he1 : c + ((m : ℝ) + 1 + 1) * h = c + ((m : ℝ) + 2) * h := by ring
    have he2 : c + ((m : ℝ) + 1 + 2) * h = c + ((m : ℝ) + 3) * h := by ring
    rw [he1, he2]
    have d1 : c + ((m : ℝ) + 1) * h ≠ 0 := ne_of_gt h1
    have d2 : c + ((m : ℝ) + 2) * h ≠ 0 := ne_of_gt h2
    have d3 : c + ((m : ℝ) + 3) * h ≠ 0 := ne_of_gt h3
    rw [mul_div_assoc', div_add_div _ _ d2 (mul_ne_zero (mul_ne_zero d1 d2) d3),
      div_eq_div_iff (mul_ne_zero d2 (mul_ne_zero (mul_ne_zero d1 d2) d3)) d3]
    ring

/-- Reindexed tail sum over `i ∈ Ico (T - m) T`:
`∑_{i = T - m}^{T - 1} W_i * (r(T - i) - r(T - i + 1)) = 2*h*(c - h)*m / (c + (m + 2)*h)`
when `m ≤ T - 1` (so `T - i ≥ 1` on the sum). -/
lemma sum_Ico_weighted_rDiff {T m : ℕ} {c h : ℝ} (hh : 0 < h) (hc : h < c) (hm : m < T) :
    ∑ i ∈ Ico (T - m) T, orderWeight T c h i * (rParam c h (T - i) - rParam c h (T - i + 1)) =
      2 * h * (c - h) * (m : ℝ) / (c + ((m : ℝ) + 2) * h) := by
  -- Bijection j ↦ T - 1 - j from range m to Ico (T - m) T.
  rw [← sum_weighted_rDiff hh hc m]
  symm
  refine Finset.sum_bij (fun j _ => T - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_range] at hj
    simp only [mem_Ico]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [mem_range] at hj₁ hj₂
    omega
  · intro i hi
    simp only [mem_Ico] at hi
    refine ⟨T - 1 - i, mem_range.mpr (by omega), by omega⟩
  · intro j hj
    simp only [mem_range] at hj
    have h1 : T - (T - 1 - j) = j + 1 := by omega
    unfold orderWeight
    rw [h1]

/-- General exact affine-policy cost expansion in terms of order intercepts `a_i` and slopes `A_{i,k}`:
`J T c h (affine a A) z = ∑_{i<T} W_i a_i + ∑_{k<T} (∑_{i=k+1}^{T-1} W_i A_{i,k} - (T-k)h) z_k`. -/
theorem affine_J_expand (T : ℕ) (c h : ℝ) (a : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (z : Path) :
    J T c h (affine a A) z =
      (∑ i ∈ range T, orderWeight T c h i * a i) +
      ∑ k ∈ range T, ((∑ i ∈ Ico (k + 1) T, orderWeight T c h i * A i k) - ((T - k : ℕ) : ℝ) * h) * z k := by
  -- First compute ∑_{i < T} X_{i+1}(z) = ∑_{r < T} (T - r) * u_r(z).
  let u : ℕ → ℝ := fun r => a r + ∑ k ∈ range r, A r k * z k
  have hX : ∀ n, affine a A n z = ∑ r ∈ range n, u r := fun _ => rfl
  have hsumX : ∑ i ∈ range T, affine a A (i + 1) z = ∑ r ∈ range T, ((T - r : ℕ) : ℝ) * u r := by
    simp_rw [hX]
    exact sum_range_sum_range_succ T u
  have hsumD : ∑ i ∈ range T, D (i + 1) z = ∑ k ∈ range T, ((T - k : ℕ) : ℝ) * z k :=
    sum_range_sum_range_succ T z
  have hJ1 : J T c h (affine a A) z =
      (∑ i ∈ range T, orderWeight T c h i * u i) - h * ∑ k ∈ range T, ((T - k : ℕ) : ℝ) * z k := by
    unfold J orderWeight
    rw [sum_sub_distrib, hsumX, hsumD, hX, mul_sub, ← add_sub_assoc, mul_sum, mul_sum, ← sum_add_distrib]
    have hcomb : ∑ i ∈ range T, (c * u i + h * (((T - i : ℕ) : ℝ) * u i)) =
        ∑ i ∈ range T, (c + ((T - i : ℕ) : ℝ) * h) * u i := by
      apply sum_congr rfl; intro i _; ring
    linarith [hcomb]
  -- Swap the inner double sum ∑_{i<T} W_i ∑_{k<i} A i k z k = ∑_{k<T} (∑_{i=k+1}^{T-1} W_i A i k) z k.
  have hdouble : ∑ i ∈ range T, orderWeight T c h i * (∑ k ∈ range i, A i k * z k) =
      ∑ k ∈ range T, (∑ i ∈ Ico (k + 1) T, orderWeight T c h i * A i k) * z k := by
    simp_rw [mul_sum]
    have hstep : ∀ n : ℕ, ∑ i ∈ range n, ∑ k ∈ range i, orderWeight T c h i * (A i k * z k) =
        ∑ k ∈ range n, (∑ i ∈ Ico (k + 1) n, orderWeight T c h i * A i k) * z k := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih, sum_range_succ]
        simp only [Ico_eq_empty_of_le (Nat.le_refl (n + 1)), sum_empty, zero_mul, add_zero]
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro k hk
        have hkn : k < n := mem_range.mp hk
        rw [sum_Ico_succ_top' (by omega : k + 1 ≤ n)]
        ring
    exact hstep T
  rw [hJ1]
  have hsplit : ∑ i ∈ range T, orderWeight T c h i * u i =
      (∑ i ∈ range T, orderWeight T c h i * a i) +
      ∑ i ∈ range T, orderWeight T c h i * (∑ k ∈ range i, A i k * z k) := by
    simp only [u, mul_add, sum_add_distrib]
  rw [hsplit, hdouble, mul_sum]
  have hsub : (∑ k ∈ range T, (∑ i ∈ Ico (k + 1) T, orderWeight T c h i * A i k) * z k) -
      ∑ k ∈ range T, h * (((T - k : ℕ) : ℝ) * z k) =
      ∑ k ∈ range T, ((∑ i ∈ Ico (k + 1) T, orderWeight T c h i * A i k) - ((T - k : ℕ) : ℝ) * h) * z k := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro k _; ring
  linarith

/-- Universal coverage lemma for `G = 2`: if `0 ≤ r ≤ 1` and `1 + r + (1 - r) * D i z ≤ X`,
then `D (i + 1) z ≤ X` on every `z ∈ Adm T 2`. -/
lemma cover_of_linear_envelope {T i : ℕ} {r : ℝ} {z : Path} (hz : Adm T 2 z) (hi : i < T)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    D (i + 1) z ≤ (1 + r) + (1 - r) * D i z := by
  have hDi1 : D (i + 1) z = D i z + z i := sum_range_succ z i
  have hzi : 0 ≤ z i ∧ z i ≤ 1 := hz.1 i hi
  have hsum_le : D (i + 1) z ≤ 2 := by
    calc D (i + 1) z ≤ D T z := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
            (fun k hk _ => (hz.1 k (mem_range.mp hk)).1)
      _ ≤ 2 := by exact_mod_cast hz.2
  rw [hDi1] at hsum_le ⊢
  rcases le_or_gt (D i z) 1 with hle | hgt
  · nlinarith
  · nlinarith

/-- Helper: partial sum of nonnegative `z_k` over `range n` is at most `2` on `Adm T 2`. -/
lemma prefix_le_two {T n : ℕ} {z : Path} (hz : Adm T 2 z) (hn : n ≤ T) :
    D n z ≤ 2 := by
  calc D n z ≤ D T z := sum_le_sum_of_subset_of_nonneg (range_mono hn)
          (fun k hk _ => (hz.1 k (mem_range.mp hk)).1)
    _ ≤ 2 := by exact_mod_cast hz.2

/-! ### Policy 1: Full Telescoping Optimal LDR (exact support `T*(T-1)/2`, used for `T = 3, 4`) -/

def teleA (T : ℕ) (c h : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1
  else if i = 1 then 0
  else if i = 2 then rParam c h (T - 2)
  else if i < T then rParam c h (T - i) - rParam c h (T - i + 1)
  else 0

def teleSlope (T : ℕ) (c h : ℝ) (i k : ℕ) : ℝ :=
  if i = 1 ∧ k = 0 then 1
  else if i = 2 ∧ k = 0 then -rParam c h (T - 2)
  else if i = 2 ∧ k = 1 then 1 - rParam c h (T - 2)
  else if 3 ≤ i ∧ i < T ∧ k < i - 1 then -(rParam c h (T - i) - rParam c h (T - i + 1)) / 2
  else if 3 ≤ i ∧ i < T ∧ k = i - 1 then 1 - rParam c h (T - i)
  else 0

lemma tele_cumulative_intercept {T : ℕ} {c h : ℝ} (hT : 3 ≤ T) {n : ℕ} (hn2 : 2 ≤ n) (hn : n < T) :
    ∑ i ∈ range (n + 1), teleA T c h i = 1 + rParam c h (T - n) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (show 2 ≤ m + 1 by omega)) with hm | hm
    · rw [sum_range_succ, ih (by omega) (by omega)]
      have h1 : m + 1 ≠ 0 := by omega
      have h2 : m + 1 ≠ 1 := by omega
      have h3 : m + 1 ≠ 2 := by omega
      have h4 : T - (m + 1) + 1 = T - m := by omega
      simp only [teleA, h1, h2, h3, hn, ↓reduceIte, h4]
      ring
    · have hm1 : m = 1 := by omega
      subst hm1
      simp [sum_range_succ, teleA]

lemma tele_cumulative_slope_ge {T : ℕ} {c h : ℝ} (hh : 0 < h) (hc : h < c) (hT : 3 ≤ T)
    {n k : ℕ} (hn2 : 2 ≤ n) (hn : n < T) (hk : k < n) :
    1 - rParam c h (T - n) ≤ ∑ i ∈ Ico (k + 1) (n + 1), teleSlope T c h i k := by
  -- Compute exact sum of teleSlope i k for i = k+1 .. n!
  have hsum_exact : ∑ i ∈ Ico (k + 1) (n + 1), teleSlope T c h i k =
      if k = n - 1 then 1 - rParam c h (T - n)
      else if k = 0 then 1 - (rParam c h (T - 2) + rParam c h (T - n)) / 2
      else 1 - (rParam c h (T - (k + 1)) + rParam c h (T - n)) / 2 := by
    induction n with
    | zero => omega
    | succ m ih =>
      rw [sum_Ico_succ_top' (by omega : k + 1 ≤ m + 1)]
      by_cases hkm : k = m
      · subst hkm
        simp only [Ico_self, sum_empty, zero_add, Nat.add_sub_cancel, ↓reduceIte]
        by_cases hk1 : k = 1
        · subst hk1; simp [teleSlope]
        · have hk2 : 3 ≤ k + 1 := by omega
          have hne1 : k + 1 ≠ 1 := by omega
          have hne2 : k + 1 ≠ 2 := by omega
          simp only [teleSlope, hne1, hne2, false_and, ↓reduceIte, hk2, hn,
            Nat.add_sub_cancel, lt_self_iff_false, and_false, and_self]
      · have hkm_lt : k < m := by omega
        by_cases hm1 : m = 1
        · subst hm1
          have hk0 : k = 0 := by omega
          subst hk0
          simp only [show Ico 1 2 = {1} from rfl, sum_singleton, teleSlope]
          norm_num
          ring
        · have hm2 : 2 ≤ m := by omega
          rw [ih hm2 (by omega) hkm_lt]
          have hstep : teleSlope T c h (m + 1) k =
              -(rParam c h (T - (m + 1)) - rParam c h (T - m)) / 2 := by
            have h3 : 3 ≤ m + 1 := by omega
            have hlt : k < (m + 1) - 1 := by omega
            have hne1 : m + 1 ≠ 1 := by omega
            have hne2 : m + 1 ≠ 2 := by omega
            have hsub : T - (m + 1) + 1 = T - m := by omega
            simp only [teleSlope, hne1, hne2, false_and, ↓reduceIte, h3, hn, hlt, and_self, hsub]
          rw [hstep]
          have hne_top : k ≠ (m + 1) - 1 := by omega
          simp only [hne_top, ↓reduceIte]
          by_cases hkm1 : k = m - 1
          · simp only [hkm1, ↓reduceIte]
            split_ifs <;> try omega
            rw [show m - 1 + 1 = m by omega]; ring
          · simp only [hkm1, ↓reduceIte]
            split_ifs <;> ring
  rw [hsum_exact]
  split_ifs with h1 h2
  · exact le_rfl
  · have hle := rParam_antitone hh hc (show T - n ≤ T - 2 by omega)
    linarith
  · have hle := rParam_antitone hh hc (show T - n ≤ T - (k + 1) by omega)
    linarith

lemma tele_feasible {T : ℕ} {c h : ℝ} (hT : 3 ≤ T) (hh : 0 < h) (hc : h < c) :
    Feasible T 2 (affine (teleA T c h) (teleSlope T c h)) := by
  refine ⟨affine_causal T _ _, ?_, fun _ => by simp [affine], ?_⟩
  · -- Covers
    intro z hz i hi
    rcases lt_or_ge i 2 with hi2 | hi2
    · interval_cases i
      · simp only [affine, D, sum_range_succ, sum_range_zero, zero_add, add_zero, teleA, ↓reduceIte]
        exact (hz.1 0 (by omega)).2
      · simp only [affine, D, sum_range_succ, sum_range_zero, zero_add, add_zero,
          teleA, teleSlope, ↓reduceIte, one_ne_zero, one_mul, and_self]
        linarith [(hz.1 1 (by omega)).2]
    · -- i ≥ 2: use linear envelope 1 + r(T-i) + (1 - r(T-i)) * D i z
      have hr0 : 0 ≤ rParam c h (T - i) := (rParam_pos hh hc (T - i)).le
      have hr1 : rParam c h (T - i) ≤ 1 := (rParam_lt_one hh hc (by omega)).le
      have henv := cover_of_linear_envelope hz hi hr0 hr1
      -- Expand affine (i + 1) z = ∑_{r ≤ i} a_r + ∑_{k < i} (∑_{r = k+1}^{i} A r k) z k
      have hexp : affine (teleA T c h) (teleSlope T c h) (i + 1) z =
          (∑ r ∈ range (i + 1), teleA T c h r) +
          ∑ k ∈ range i, (∑ r ∈ Ico (k + 1) (i + 1), teleSlope T c h r k) * z k := by
        unfold affine
        rw [sum_add_distrib]
        congr 1
        have hsw : ∀ n : ℕ, ∑ r ∈ range n, ∑ k ∈ range r, teleSlope T c h r k * z k =
            ∑ k ∈ range (n - 1), (∑ r ∈ Ico (k + 1) n, teleSlope T c h r k) * z k := by
          intro n
          induction n with
          | zero => simp
          | succ m ih =>
            cases m with
            | zero => simp
            | succ p =>
              rw [sum_range_succ, ih]
              simp only [Nat.add_sub_cancel]
              rw [sum_range_succ, sum_range_succ, sum_Ico_succ_top' (by omega : p + 1 ≤ p + 1)]
              simp only [Ico_self, sum_empty, zero_add]
              have hleft : (∑ k ∈ range p, (∑ r ∈ Ico (k + 1) (p + 1), teleSlope T c h r k) * z k) +
                  (∑ k ∈ range p, teleSlope T c h (p + 1) k * z k) =
                  ∑ k ∈ range p, (∑ r ∈ Ico (k + 1) (p + 2), teleSlope T c h r k) * z k := by
                rw [← sum_add_distrib]
                apply sum_congr rfl
                intro k hk
                have hkp : k < p := mem_range.mp hk
                rw [sum_Ico_succ_top' (by omega : k + 1 ≤ p + 1)]
                ring
              linarith
        simpa only [Nat.add_sub_cancel] using hsw (i + 1)
      rw [hexp, tele_cumulative_intercept hT hi2 hi]
      have hge : (1 - rParam c h (T - i)) * D i z ≤
          ∑ k ∈ range i, (∑ r ∈ Ico (k + 1) (i + 1), teleSlope T c h r k) * z k := by
        unfold D; rw [mul_sum]
        apply sum_le_sum
        intro k hk
        have hki : k < i := mem_range.mp hk
        exact mul_le_mul_of_nonneg_right (tele_cumulative_slope_ge hh hc hT hi2 hi hki)
          (hz.1 k (by omega)).1
      linarith
  · -- Order nonnegativity: X i z ≤ X (i + 1) z
    intro z hz i hi
    unfold affine
    rw [sum_range_succ]
    suffices hnn : 0 ≤ teleA T c h i + ∑ k ∈ range i, teleSlope T c h i k * z k by linarith
    rcases lt_or_ge i 3 with hi3 | hi3
    · interval_cases i
      · simp [teleA]
      · simp [teleA, teleSlope, (hz.1 0 (by omega)).1]
      · simp only [sum_range_succ, sum_range_zero, zero_add, teleA, teleSlope]
        norm_num
        have hr0 : 0 ≤ rParam c h (T - 2) := (rParam_pos hh hc (T - 2)).le
        have hr1 : rParam c h (T - 2) ≤ 1 := (rParam_lt_one hh hc (by omega)).le
        have hz0 := hz.1 0 (by omega)
        have hz1 := (hz.1 1 (by omega)).1
        nlinarith
    · -- i ≥ 3: u_i(z) = (r(T-i) - r(T-i+1))*(1 - D (i-1) z / 2) + (1 - r(T-i))*z_{i-1} ≥ 0
      have hi_pos : 0 < i := by omega
      have hsplit : ∑ k ∈ range i, teleSlope T c h i k * z k =
          (∑ k ∈ range (i - 1), teleSlope T c h i k * z k) + teleSlope T c h i (i - 1) * z (i - 1) := by
        have hri : range i = insert (i - 1) (range (i - 1)) := by
          ext x; simp only [mem_range, mem_insert]; omega
        rw [hri, sum_insert (by simp), add_comm]
      rw [hsplit]
      have hhead : ∑ k ∈ range (i - 1), teleSlope T c h i k * z k =
          (-(rParam c h (T - i) - rParam c h (T - i + 1)) / 2) * D (i - 1) z := by
        unfold D; rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        have hki : k < i - 1 := mem_range.mp hk
        have hne1 : i ≠ 1 := by omega
        have hne2 : i ≠ 2 := by omega
        simp [teleSlope, hne1, hne2, hi3, hi, hki]
      have hlast : teleSlope T c h i (i - 1) = 1 - rParam c h (T - i) := by
        have hne1 : i ≠ 1 := by omega
        have hne2 : i ≠ 2 := by omega
        simp [teleSlope, hne1, hne2, hi3, hi]
      have hAi : teleA T c h i = rParam c h (T - i) - rParam c h (T - i + 1) := by
        have hne0 : i ≠ 0 := by omega
        have hne1 : i ≠ 1 := by omega
        have hne2 : i ≠ 2 := by omega
        simp [teleA, hne0, hne1, hne2, hi]
      rw [hhead, hlast, hAi]
      have hdiff : 0 ≤ rParam c h (T - i) - rParam c h (T - i + 1) :=
        sub_nonneg.mpr (rParam_antitone hh hc (by omega))
      have hD2 : D (i - 1) z ≤ 2 := prefix_le_two hz (by omega)
      have hr1 : rParam c h (T - i) ≤ 1 := (rParam_lt_one hh hc (by omega)).le
      have hz_last : 0 ≤ z (i - 1) := (hz.1 (i - 1) (by omega)).1
      nlinarith

lemma tele_cost_exact {T : ℕ} {c h : ℝ} (hT : 3 ≤ T) (hh : 0 < h) (hc : h < c) (z : Path) :
    J T c h (affine (teleA T c h) (teleSlope T c h)) z = denseLdrValue T c h - h * z (T - 1) := by
  rw [affine_J_expand]
  -- 1. Intercept sum = denseLdrValue T c h.
  have hJ0 : ∑ i ∈ range T, orderWeight T c h i * teleA T c h i = denseLdrValue T c h := by
    have hsplit : range T = {0, 1, 2} ∪ Ico 3 T := by
      ext i; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ico]; omega
    have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Ico 3 T) := by
      rw [disjoint_left]; intro i hi1 hi2
      simp only [mem_insert, mem_singleton] at hi1; simp only [mem_Ico] at hi2; omega
    rw [hsplit, sum_union hdisj]
    have htail : ∑ i ∈ Ico 3 T, orderWeight T c h i * teleA T c h i =
        2 * h * (c - h) * ((T - 3 : ℕ) : ℝ) / (c + (((T - 3 : ℕ) : ℝ) + 2) * h) := by
      have heq : ∑ i ∈ Ico 3 T, orderWeight T c h i * teleA T c h i =
          ∑ i ∈ Ico (T - (T - 3)) T,
            orderWeight T c h i * (rParam c h (T - i) - rParam c h (T - i + 1)) := by
        rw [show T - (T - 3) = 3 by omega]
        apply sum_congr rfl
        intro i hi
        simp only [mem_Ico] at hi
        have h0 : i ≠ 0 := by omega
        have h1 : i ≠ 1 := by omega
        have h2 : i ≠ 2 := by omega
        simp [teleA, h0, h1, h2, hi.2]
      rw [heq]
      exact sum_Ico_weighted_rDiff hh hc (by omega)
    rw [htail]
    simp only [sum_insert (show (0 : ℕ) ∉ ({1, 2} : Finset ℕ) by decide),
      sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide), sum_singleton, teleA, ↓reduceIte,
      one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, mul_one, mul_zero, add_zero]
    unfold orderWeight rParam denseLdrValue
    have hc0 : 0 < c := hh.trans hc
    set q : ℕ := T - 3
    have hT0 : T - 0 = T := by omega
    have hTq : (T : ℝ) = (q : ℝ) + 3 := by
      have : T = q + 3 := by omega
      rw [this]; push_cast; ring
    have hT2 : ((T - 2 : ℕ) : ℝ) = (q : ℝ) + 1 := by
      have : T - 2 = q + 1 := by omega
      rw [this]; push_cast; ring
    rw [hT0, hT2, hTq]
    rw [show (q : ℝ) + 3 - 1 = (q : ℝ) + 2 by ring,
        show (q : ℝ) + 3 - 3 = (q : ℝ) by ring,
        show (q : ℝ) + 1 + 1 = (q : ℝ) + 2 by ring]
    field_simp
    ring
  -- 2. Slope weights: 0 for k < T - 1, and -h for k = T - 1.
  have hwk : ∀ k ∈ range T,
      ((∑ i ∈ Ico (k + 1) T, orderWeight T c h i * teleSlope T c h i k) - ((T - k : ℕ) : ℝ) * h) =
        if k = T - 1 then -h else 0 := by
    intro k hk
    have hkT : k < T := mem_range.mp hk
    by_cases hlast : k = T - 1
    · subst hlast
      simp only [↓reduceIte, show T - 1 + 1 = T by omega, Ico_self, sum_empty, zero_sub,
        show T - (T - 1) = 1 by omega, Nat.cast_one, one_mul]
    · simp only [hlast, ↓reduceIte]
      have hk_lt : k < T - 1 := by omega
      by_cases hk0 : k = 0
      · subst hk0
        have hsp : Ico 1 T = {1, 2} ∪ Ico 3 T := by
          ext i; simp only [mem_Ico, mem_union, mem_insert, mem_singleton]; omega
        have hdj : Disjoint ({1, 2} : Finset ℕ) (Ico 3 T) := by
          rw [disjoint_left]; intro i h1 h2
          simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
        rw [hsp, sum_union hdj]
        have ht : ∑ i ∈ Ico 3 T, orderWeight T c h i * teleSlope T c h i 0 =
            -(2 * h * (c - h) * ((T - 3 : ℕ) : ℝ) / (c + (((T - 3 : ℕ) : ℝ) + 2) * h)) / 2 := by
          have heq : ∑ i ∈ Ico 3 T, orderWeight T c h i * teleSlope T c h i 0 =
              (-1 / 2 : ℝ) * ∑ i ∈ Ico (T - (T - 3)) T,
                orderWeight T c h i * (rParam c h (T - i) - rParam c h (T - i + 1)) := by
            rw [show T - (T - 3) = 3 by omega, mul_sum]
            apply sum_congr rfl
            intro i hi; simp only [mem_Ico] at hi
            have h1 : i ≠ 1 := by omega
            have h2 : i ≠ 2 := by omega
            have h3 : 3 ≤ i := hi.1
            have h4 : 0 < i - 1 := by omega
            simp only [teleSlope, h1, h2, false_and, ↓reduceIte, h3, hi.2, h4, and_self]
            ring
          rw [heq, sum_Ico_weighted_rDiff hh hc (by omega)]; ring
        rw [ht]
        simp only [sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide), sum_singleton,
          teleSlope, ↓reduceIte, and_self, OfNat.ofNat_ne_one, false_and, mul_one]
        unfold orderWeight rParam
        have hc0 : 0 < c := hh.trans hc
        set q : ℕ := T - 3
        have hTq : (T : ℝ) = (q : ℝ) + 3 := by
          have : T = q + 3 := by omega
          rw [this]; push_cast; ring
        have hT1 : ((T - 1 : ℕ) : ℝ) = (q : ℝ) + 2 := by
          have : T - 1 = q + 2 := by omega
          rw [this]; push_cast; ring
        have hT2 : ((T - 2 : ℕ) : ℝ) = (q : ℝ) + 1 := by
          have : T - 2 = q + 1 := by omega
          rw [this]; push_cast; ring
        rw [Nat.sub_zero, hT1, hT2, hTq]
        rw [show (q : ℝ) + 1 + 1 = (q : ℝ) + 2 by ring]
        field_simp
        ring
      · -- 1 ≤ k ≤ T - 2: first term i = k + 1 has slope 1 - r(T - (k + 1)), tail i ∈ Ico (k + 2) T has -(r(T-i)-r(T-i+1))/2!
        have hsp : Ico (k + 1) T = insert (k + 1) (Ico (k + 2) T) := by
          ext i; simp only [mem_Ico, mem_insert]; omega
        have hnotmem : k + 1 ∉ Ico (k + 2) T := by simp
        rw [hsp, sum_insert hnotmem]
        have hfirst : teleSlope T c h (k + 1) k = 1 - rParam c h (T - (k + 1)) := by
          by_cases hk1 : k = 1
          · subst hk1; simp [teleSlope]
          · have h3 : 3 ≤ k + 1 := by omega
            have hne1 : k + 1 ≠ 1 := by omega
            have hne2 : k + 1 ≠ 2 := by omega
            simp only [teleSlope, hne1, hne2, false_and, ↓reduceIte, h3, show k + 1 < T by omega,
              Nat.add_sub_cancel, lt_self_iff_false, and_false, and_self]
        have htail : ∑ i ∈ Ico (k + 2) T, orderWeight T c h i * teleSlope T c h i k =
            -(2 * h * (c - h) * ((T - (k + 2) : ℕ) : ℝ) /
              (c + (((T - (k + 2) : ℕ) : ℝ) + 2) * h)) / 2 := by
          have heq : ∑ i ∈ Ico (k + 2) T, orderWeight T c h i * teleSlope T c h i k =
              (-1 / 2 : ℝ) * ∑ i ∈ Ico (T - (T - (k + 2))) T,
                orderWeight T c h i * (rParam c h (T - i) - rParam c h (T - i + 1)) := by
            rw [show T - (T - (k + 2)) = k + 2 by omega, mul_sum]
            apply sum_congr rfl
            intro i hi; simp only [mem_Ico] at hi
            have h1 : i ≠ 1 := by omega
            have h2 : i ≠ 2 := by omega
            have h3 : 3 ≤ i := by omega
            have h4 : k < i - 1 := by omega
            simp only [teleSlope, h1, h2, false_and, ↓reduceIte, h3, hi.2, h4, and_self]
            ring
          rw [heq, sum_Ico_weighted_rDiff hh hc (by omega)]; ring
        rw [hfirst, htail]
        unfold orderWeight rParam
        have hc0 : 0 < c := hh.trans hc
        set m : ℕ := T - (k + 1)
        have hm1 : 1 ≤ m := by omega
        have hsub0 : T - k = m + 1 := by omega
        have hsub2 : T - (k + 2) = m - 1 := by omega
        rw [hsub0, hsub2]
        have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1]; norm_num
        rw [hm_sub]
        push_cast
        rw [show (m : ℝ) - 1 + 2 = (m : ℝ) + 1 by ring]
        field_simp
        ring
  rw [hJ0]
  have hsum_z : ∑ k ∈ range T,
      ((∑ i ∈ Ico (k + 1) T, orderWeight T c h i * teleSlope T c h i k) - ((T - k : ℕ) : ℝ) * h) * z k =
      -h * z (T - 1) := by
    calc ∑ k ∈ range T,
            ((∑ i ∈ Ico (k + 1) T, orderWeight T c h i * teleSlope T c h i k) - ((T - k : ℕ) : ℝ) * h) * z k
        = ∑ k ∈ range T, (if k = T - 1 then -h else 0) * z k :=
          sum_congr rfl (fun k hk => by rw [hwk k hk])
      _ = ∑ k ∈ range T, if k = T - 1 then -h * z k else 0 :=
          sum_congr rfl (fun k _ => by split_ifs <;> ring)
      _ = -h * z (T - 1) := by simp [show T - 1 < T by omega]
  rw [hsum_z]
  ring

/-- Exact number of strictly lower-triangular pairs `(i, k)` with `k < i < T`. -/
lemma card_strict_lower_tri (T : ℕ) :
    ((range T ×ˢ range T).filter fun p => p.2 < p.1).card = T * (T - 1) / 2 := by
  induction T with
  | zero => simp
  | succ n ih =>
    have hsplit : ((range (n + 1) ×ˢ range (n + 1)).filter fun p => p.2 < p.1) =
        ((range n ×ˢ range n).filter fun p => p.2 < p.1) ∪
        ((range n).image fun k => (n, k)) := by
      ext ⟨i, k⟩
      simp only [mem_filter, mem_product, mem_range, mem_union, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hk⟩, hki⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · exact Or.inl ⟨⟨hlt, by omega⟩, hki⟩
        · exact Or.inr ⟨k, hki, rfl, rfl⟩
      · rintro (⟨⟨hi, hk⟩, hki⟩ | ⟨k', hk', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hki⟩
        · exact ⟨⟨by omega, by omega⟩, hk'⟩
    have hdisj : Disjoint ((range n ×ˢ range n).filter fun p => p.2 < p.1)
        ((range n).image fun k => (n, k)) := by
      rw [disjoint_left]; intro p h1 h2
      simp only [mem_filter, mem_product, mem_range] at h1
      simp only [mem_image, mem_range] at h2
      rcases h2 with ⟨k, _, rfl⟩
      omega
    rw [hsplit, card_union_of_disjoint hdisj, ih,
      card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), card_range]
    have hdiv : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
      cases n with
      | zero => simp
      | succ m =>
        have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [show m + 1 - 1 = m by omega, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    simpa only [Nat.add_sub_cancel] using hdiv.symm

lemma tele_support_card {T : ℕ} {c h : ℝ} (hT : 3 ≤ T) (hh : 0 < h) (hc : h < c) :
    (support T (teleSlope T c h)).card = T * (T - 1) / 2 := by
  have heq : support T (teleSlope T c h) = (range T ×ˢ range T).filter fun p => p.2 < p.1 := by
    ext ⟨i, k⟩
    simp only [support, mem_filter, mem_product, mem_range]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
    rcases h with ⟨⟨hi, _⟩, hki⟩
    rcases lt_or_ge i 3 with hi3 | hi3
    · interval_cases i
      · omega
      · have hk0 : k = 0 := by omega
        subst hk0; simp [teleSlope]
      · interval_cases k
        · simp only [teleSlope, OfNat.ofNat_ne_one, false_and, ↓reduceIte, and_self]
          exact neg_ne_zero.mpr (ne_of_gt (rParam_pos hh hc (T - 2)))
        · simp only [teleSlope, OfNat.ofNat_ne_one, false_and, ↓reduceIte, one_ne_zero, and_false, and_self]
          exact ne_of_gt (sub_pos.mpr (rParam_lt_one hh hc (by omega)))
    · by_cases htop : k = i - 1
      · subst htop
        have hne1 : i ≠ 1 := by omega
        have hne2 : i ≠ 2 := by omega
        simp only [teleSlope, hne1, hne2, false_and, ↓reduceIte, hi3, hi, lt_self_iff_false,
          and_false, and_self]
        exact ne_of_gt (sub_pos.mpr (rParam_lt_one hh hc (by omega)))
      · have hne1 : i ≠ 1 := by omega
        have hne2 : i ≠ 2 := by omega
        have hlt : k < i - 1 := by omega
        simp only [teleSlope, hne1, hne2, false_and, ↓reduceIte, hi3, hi, hlt, and_self]
        have hdiff : 0 < rParam c h (T - i) - rParam c h (T - i + 1) :=
          sub_pos.mpr (rParam_strictAnti hh hc (by omega))
        linarith
  rw [heq, card_strict_lower_tri]

/-! ### Policy 2: Minimal-Support Optimal LDR for `T ≥ 5` (exact support `T*(T-1)/2 - 2`) -/

def minA2 (T : ℕ) (c h : ℝ) : ℝ :=
  (c - h) * (c + 2 * h) / ((c + ((T - 3 : ℕ) : ℝ) * h) * (c + ((T - 1 : ℕ) : ℝ) * h))

def minA4 (T : ℕ) (c h : ℝ) : ℝ :=
  rParam c h (T - 4) - minA2 T c h

def minSuppA (T : ℕ) (c h : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1
  else if i = 1 then 0
  else if i = 2 then minA2 T c h
  else if i = 3 then 0
  else if i = 4 then minA4 T c h
  else if i < T then rParam c h (T - i) - rParam c h (T - i + 1)
  else 0

def minSuppSlope (T : ℕ) (c h : ℝ) (i k : ℕ) : ℝ :=
  if i = 1 ∧ k = 0 then 1
  else if i = 2 ∧ k = 0 then -minA2 T c h
  else if i = 2 ∧ k = 1 then 1 - minA2 T c h
  else if i = 3 ∧ k = 2 then 1 - minA2 T c h
  else if i = 4 ∧ (k = 0 ∨ k = 1) then -minA4 T c h / 3
  else if i = 4 ∧ k = 2 then -2 * minA4 T c h / 3
  else if i = 4 ∧ k = 3 then 1 - rParam c h (T - 4)
  else if 5 ≤ i ∧ i < T ∧ k < i - 1 then -(rParam c h (T - i) - rParam c h (T - i + 1)) / 2
  else if 5 ≤ i ∧ i < T ∧ k = i - 1 then 1 - rParam c h (T - i)
  else 0

lemma minA2_pos {T : ℕ} {c h : ℝ} (hT : 5 ≤ T) (hh : 0 < h) (hc : h < c) :
    0 < minA2 T c h := by
  unfold minA2
  have h1 : 0 < c + ((T - 3 : ℕ) : ℝ) * h := denom_pos hh hc (T - 3)
  have h2 : 0 < c + ((T - 1 : ℕ) : ℝ) * h := denom_pos hh hc (T - 1)
  have hnum : 0 < (c - h) * (c + 2 * h) := by nlinarith
  positivity

lemma minA2_lt_rParam {T : ℕ} {c h : ℝ} (hT : 5 ≤ T) (hh : 0 < h) (hc : h < c) :
    minA2 T c h < rParam c h (T - 4) := by
  unfold minA2 rParam
  have hnum : 0 < (c - h) * (c + 2 * h) := by nlinarith
  have hT3 : ((T - 3 : ℕ) : ℝ) = ((T - 4 : ℕ) : ℝ) + 1 := by
    have : T - 3 = (T - 4) + 1 := by omega
    rw [this]; push_cast; ring
  have hT1 : ((T - 1 : ℕ) : ℝ) = ((T - 4 : ℕ) : ℝ) + 3 := by
    have : T - 1 = (T - 4) + 3 := by omega
    rw [this]; push_cast; ring
  rw [hT3, hT1]
  have hd0 : 0 < c + ((T - 4 : ℕ) : ℝ) * h := denom_pos hh hc (T - 4)
  have hd1 : 0 < c + (((T - 4 : ℕ) : ℝ) + 1) * h := by nlinarith [Nat.cast_nonneg (α := ℝ) (T - 4)]
  have hd3 : 0 < c + (((T - 4 : ℕ) : ℝ) + 3) * h := by nlinarith [Nat.cast_nonneg (α := ℝ) (T - 4)]
  rw [div_lt_div_iff₀ (mul_pos hd1 hd3) (mul_pos hd0 hd1)]
  have hden : (c + ((T - 4 : ℕ) : ℝ) * h) * (c + (((T - 4 : ℕ) : ℝ) + 1) * h) <
      (c + (((T - 4 : ℕ) : ℝ) + 1) * h) * (c + (((T - 4 : ℕ) : ℝ) + 3) * h) := by nlinarith
  exact mul_lt_mul_of_pos_left hden hnum

lemma minA4_pos {T : ℕ} {c h : ℝ} (hT : 5 ≤ T) (hh : 0 < h) (hc : h < c) :
    0 < minA4 T c h :=
  sub_pos.mpr (minA2_lt_rParam hT hh hc)

lemma minA2_lt_one {T : ℕ} {c h : ℝ} (hT : 5 ≤ T) (hh : 0 < h) (hc : h < c) :
    minA2 T c h < 1 :=
  (minA2_lt_rParam hT hh hc).trans (rParam_lt_one hh hc (by omega))

lemma minSupp_cumulative_intercept {T : ℕ} {c h : ℝ} (hT : 5 ≤ T) {n : ℕ} (hn4 : 4 ≤ n) (hn : n < T) :
    ∑ i ∈ range (n + 1), minSuppA T c h i = 1 + rParam c h (T - n) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (show 4 ≤ m + 1 by omega)) with hm | hm
    · rw [sum_range_succ, ih (by omega) (by omega)]
      have h0 : m + 1 ≠ 0 := by omega
      have h1 : m + 1 ≠ 1 := by omega
      have h2 : m + 1 ≠ 2 := by omega
      have h3 : m + 1 ≠ 3 := by omega
      have h4 : m + 1 ≠ 4 := by omega
      have hsub : T - (m + 1) + 1 = T - m := by omega
      simp only [minSuppA, h0, h1, h2, h3, h4, hn, ↓reduceIte, hsub]
      ring
    · have hm3 : m = 3 := by omega
      subst hm3
      simp [sum_range_succ, minSuppA, minA4]

lemma minSupp_cumulative_slope_ge {T : ℕ} {c h : ℝ} (hh : 0 < h) (hc : h < c) (hT : 5 ≤ T)
    {n k : ℕ} (hn4 : 4 ≤ n) (hn : n < T) (hk : k < n) :
    1 - rParam c h (T - n) ≤ ∑ i ∈ Ico (k + 1) (n + 1), minSuppSlope T c h i k := by
  have hsum_exact : ∑ i ∈ Ico (k + 1) (n + 1), minSuppSlope T c h i k =
      if k = n - 1 then 1 - rParam c h (T - n)
      else if k = 0 ∨ k = 1 then
        (1 - minA2 T c h - minA4 T c h / 3) - (rParam c h (T - n) - rParam c h (T - 4)) / 2
      else if k = 2 then
        (1 - minA2 T c h - 2 * minA4 T c h / 3) - (rParam c h (T - n) - rParam c h (T - 4)) / 2
      else 1 - (rParam c h (T - (k + 1)) + rParam c h (T - n)) / 2 := by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm3 : m = 3
      · subst hm3
        interval_cases k
        · rw [show Ico 1 5 = {1, 2, 3, 4} from rfl]
          simp [minSuppSlope]; ring
        · rw [show Ico 2 5 = {2, 3, 4} from rfl]
          simp [minSuppSlope]; ring
        · rw [show Ico 3 5 = {3, 4} from rfl]
          simp [minSuppSlope]; ring
        · rw [show Ico 4 5 = {4} from rfl]
          simp [minSuppSlope]
      · have hm4 : 4 ≤ m := by omega
        rw [sum_Ico_succ_top' (by omega : k + 1 ≤ m + 1)]
        by_cases hkm : k = m
        · subst hkm
          simp only [Ico_self, sum_empty, zero_add, Nat.add_sub_cancel, ↓reduceIte]
          have h5 : 5 ≤ k + 1 := by omega
          have hne1 : k + 1 ≠ 1 := by omega
          have hne2 : k + 1 ≠ 2 := by omega
          have hne3 : k + 1 ≠ 3 := by omega
          have hne4 : k + 1 ≠ 4 := by omega
          simp only [minSuppSlope, hne1, hne2, hne3, hne4, false_and, ↓reduceIte, h5, hn,
            Nat.add_sub_cancel, lt_self_iff_false, and_false, and_self]
        · have hkm_lt : k < m := by omega
          rw [ih hm4 (by omega) hkm_lt]
          have hstep : minSuppSlope T c h (m + 1) k =
              -(rParam c h (T - (m + 1)) - rParam c h (T - m)) / 2 := by
            have h5 : 5 ≤ m + 1 := by omega
            have hne1 : m + 1 ≠ 1 := by omega
            have hne2 : m + 1 ≠ 2 := by omega
            have hne3 : m + 1 ≠ 3 := by omega
            have hne4 : m + 1 ≠ 4 := by omega
            have hlt : k < (m + 1) - 1 := by omega
            have hsub : T - (m + 1) + 1 = T - m := by omega
            simp only [minSuppSlope, hne1, hne2, hne3, hne4, false_and, ↓reduceIte, h5, hn, hlt,
              and_self, hsub]
          rw [hstep]
          have hne_top : k ≠ (m + 1) - 1 := by omega
          simp only [hne_top, ↓reduceIte]
          by_cases hkm1 : k = m - 1
          · simp only [hkm1, ↓reduceIte]
            split_ifs <;> try omega
            rw [show m - 1 + 1 = m by omega]; ring
          · simp only [hkm1, ↓reduceIte]
            split_ifs <;> ring
  rw [hsum_exact]
  have ha4 : 0 < minA4 T c h := minA4_pos hT hh hc
  have hsum4 : minA2 T c h + minA4 T c h = rParam c h (T - 4) := by unfold minA4; ring
  split_ifs with h1 h2 h3
  · exact le_rfl
  · have hle := rParam_antitone hh hc (show T - n ≤ T - 4 by omega)
    linarith
  · have hle := rParam_antitone hh hc (show T - n ≤ T - 4 by omega)
    linarith
  · have hle := rParam_antitone hh hc (show T - n ≤ T - (k + 1) by omega)
    linarith

lemma minSupp_feasible {T : ℕ} {c h : ℝ} (hT : 5 ≤ T) (hh : 0 < h) (hc : h < c) :
    Feasible T 2 (affine (minSuppA T c h) (minSuppSlope T c h)) := by
  refine ⟨affine_causal T _ _, ?_, fun _ => by simp [affine], ?_⟩
  · -- Covers
    intro z hz i hi
    rcases lt_or_ge i 4 with hi4 | hi4
    · interval_cases i
      · simp only [affine, D, sum_range_succ, sum_range_zero, zero_add, add_zero, minSuppA, ↓reduceIte]
        exact (hz.1 0 (by omega)).2
      · simp only [affine, D, sum_range_succ, sum_range_zero, zero_add, add_zero,
          minSuppA, minSuppSlope, ↓reduceIte, one_ne_zero, one_mul, and_self]
        linarith [(hz.1 1 (by omega)).2]
      · -- i = 2: X_3(z) = 1 + a2 + (1 - a2)*(z_0 + z_1)
        have hval : affine (minSuppA T c h) (minSuppSlope T c h) 3 z =
            (1 + minA2 T c h) + (1 - minA2 T c h) * D 2 z := by
          simp only [affine, D, sum_range_succ, sum_range_zero, zero_add, minSuppA, minSuppSlope]
          norm_num; ring
        rw [hval]
        exact cover_of_linear_envelope hz (by omega) (minA2_pos hT hh hc).le (minA2_lt_one hT hh hc).le
      · -- i = 3: X_4(z) = 1 + a2 + (1 - a2)*(z_0 + z_1 + z_2)
        have hval : affine (minSuppA T c h) (minSuppSlope T c h) 4 z =
            (1 + minA2 T c h) + (1 - minA2 T c h) * D 3 z := by
          simp only [affine, D, sum_range_succ, sum_range_zero, zero_add, minSuppA, minSuppSlope]
          norm_num; ring
        rw [hval]
        exact cover_of_linear_envelope hz (by omega) (minA2_pos hT hh hc).le (minA2_lt_one hT hh hc).le
    · -- i ≥ 4: linear envelope with r(T - i)
      have hr0 : 0 ≤ rParam c h (T - i) := (rParam_pos hh hc (T - i)).le
      have hr1 : rParam c h (T - i) ≤ 1 := (rParam_lt_one hh hc (by omega)).le
      have henv := cover_of_linear_envelope hz hi hr0 hr1
      have hexp : affine (minSuppA T c h) (minSuppSlope T c h) (i + 1) z =
          (∑ r ∈ range (i + 1), minSuppA T c h r) +
          ∑ k ∈ range i, (∑ r ∈ Ico (k + 1) (i + 1), minSuppSlope T c h r k) * z k := by
        unfold affine
        rw [sum_add_distrib]
        congr 1
        have hsw : ∀ n : ℕ, ∑ r ∈ range n, ∑ k ∈ range r, minSuppSlope T c h r k * z k =
            ∑ k ∈ range (n - 1), (∑ r ∈ Ico (k + 1) n, minSuppSlope T c h r k) * z k := by
          intro n
          induction n with
          | zero => simp
          | succ m ih =>
            cases m with
            | zero => simp
            | succ p =>
              rw [sum_range_succ, ih]
              simp only [Nat.add_sub_cancel]
              rw [sum_range_succ, sum_range_succ, sum_Ico_succ_top' (by omega : p + 1 ≤ p + 1)]
              simp only [Ico_self, sum_empty, zero_add]
              have hleft : (∑ k ∈ range p, (∑ r ∈ Ico (k + 1) (p + 1), minSuppSlope T c h r k) * z k) +
                  (∑ k ∈ range p, minSuppSlope T c h (p + 1) k * z k) =
                  ∑ k ∈ range p, (∑ r ∈ Ico (k + 1) (p + 2), minSuppSlope T c h r k) * z k := by
                rw [← sum_add_distrib]
                apply sum_congr rfl
                intro k hk
                have hkp : k < p := mem_range.mp hk
                rw [sum_Ico_succ_top' (by omega : k + 1 ≤ p + 1)]
                ring
              linarith
        simpa only [Nat.add_sub_cancel] using hsw (i + 1)
      rw [hexp, minSupp_cumulative_intercept hT hi4 hi]
      have hge : (1 - rParam c h (T - i)) * D i z ≤
          ∑ k ∈ range i, (∑ r ∈ Ico (k + 1) (i + 1), minSuppSlope T c h r k) * z k := by
        unfold D; rw [mul_sum]
        apply sum_le_sum
        intro k hk
        have hki : k < i := mem_range.mp hk
        exact mul_le_mul_of_nonneg_right (minSupp_cumulative_slope_ge hh hc hT hi4 hi hki)
          (hz.1 k (by omega)).1
      linarith
  · -- Nonnegative orders
    intro z hz i hi
    unfold affine
    rw [sum_range_succ]
    suffices hnn : 0 ≤ minSuppA T c h i + ∑ k ∈ range i, minSuppSlope T c h i k * z k by linarith
    rcases lt_or_ge i 5 with hi5 | hi5
    · interval_cases i
      · simp [minSuppA]
      · simp [minSuppA, minSuppSlope, (hz.1 0 (by omega)).1]
      · simp only [sum_range_succ, sum_range_zero, zero_add, minSuppA, minSuppSlope]
        norm_num
        have ha2_0 := (minA2_pos hT hh hc).le
        have ha2_1 := (minA2_lt_one hT hh hc).le
        have hz0 := hz.1 0 (by omega)
        have hz1 := (hz.1 1 (by omega)).1
        nlinarith
      · simp only [sum_range_succ, sum_range_zero, zero_add, minSuppA, minSuppSlope]
        norm_num
        have ha2_1 := (minA2_lt_one hT hh hc).le
        have hz2 := (hz.1 2 (by omega)).1
        nlinarith
      · simp only [sum_range_succ, sum_range_zero, zero_add, minSuppA, minSuppSlope]
        norm_num
        -- u_4(z) = a4 * (1 - z0/3 - z1/3 - 2*z2/3) + (1 - r(T-4)) * z3 ≥ 0!
        -- Notice z0 + z1 + 2*z2 = (z0 + z1 + z2) + z2 ≤ 2 + 1 = 3!!
        have ha4 := (minA4_pos hT hh hc).le
        have hr1 := (rParam_lt_one hh hc (show 1 ≤ T - 4 by omega)).le
        have hD3 : D 3 z ≤ 2 := prefix_le_two hz (by omega)
        simp only [D, sum_range_succ, sum_range_zero, zero_add] at hD3
        have hz2 := hz.1 2 (by omega)
        have hz3 := (hz.1 3 (by omega)).1
        nlinarith
    · -- i ≥ 5: identical to telescoping policy
      have hsplit : ∑ k ∈ range i, minSuppSlope T c h i k * z k =
          (∑ k ∈ range (i - 1), minSuppSlope T c h i k * z k) +
            minSuppSlope T c h i (i - 1) * z (i - 1) := by
        have hri : range i = insert (i - 1) (range (i - 1)) := by
          ext x; simp only [mem_range, mem_insert]; omega
        rw [hri, sum_insert (by simp), add_comm]
      rw [hsplit]
      have hhead : ∑ k ∈ range (i - 1), minSuppSlope T c h i k * z k =
          (-(rParam c h (T - i) - rParam c h (T - i + 1)) / 2) * D (i - 1) z := by
        unfold D; rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        have hki : k < i - 1 := mem_range.mp hk
        have h1 : i ≠ 1 := by omega
        have h2 : i ≠ 2 := by omega
        have h3 : i ≠ 3 := by omega
        have h4 : i ≠ 4 := by omega
        simp [minSuppSlope, h1, h2, h3, h4, hi5, hi, hki]
      have hlast : minSuppSlope T c h i (i - 1) = 1 - rParam c h (T - i) := by
        have h1 : i ≠ 1 := by omega
        have h2 : i ≠ 2 := by omega
        have h3 : i ≠ 3 := by omega
        have h4 : i ≠ 4 := by omega
        simp [minSuppSlope, h1, h2, h3, h4, hi5, hi]
      have hAi : minSuppA T c h i = rParam c h (T - i) - rParam c h (T - i + 1) := by
        have h0 : i ≠ 0 := by omega
        have h1 : i ≠ 1 := by omega
        have h2 : i ≠ 2 := by omega
        have h3 : i ≠ 3 := by omega
        have h4 : i ≠ 4 := by omega
        simp [minSuppA, h0, h1, h2, h3, h4, hi]
      rw [hhead, hlast, hAi]
      have hdiff : 0 ≤ rParam c h (T - i) - rParam c h (T - i + 1) :=
        sub_nonneg.mpr (rParam_antitone hh hc (by omega))
      have hD2 : D (i - 1) z ≤ 2 := prefix_le_two hz (by omega)
      have hr1 : rParam c h (T - i) ≤ 1 := (rParam_lt_one hh hc (by omega)).le
      have hz_last : 0 ≤ z (i - 1) := (hz.1 (i - 1) (by omega)).1
      nlinarith

lemma minSupp_cost_exact {T : ℕ} {c h : ℝ} (hT : 5 ≤ T) (hh : 0 < h) (hc : h < c) (z : Path) :
    J T c h (affine (minSuppA T c h) (minSuppSlope T c h)) z = denseLdrValue T c h - h * z (T - 1) := by
  rw [affine_J_expand]
  set m : ℕ := T - 4
  have hm1 : 1 ≤ m := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hT_eq : (T : ℝ) = (m : ℝ) + 4 := by
    have : T = m + 4 := by omega
    rw [this]; push_cast; ring
  have hT5_eq : ((T - 5 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    have : T - 5 = m - 1 := by omega
    rw [this, Nat.cast_sub hm1]; norm_num
  have hT3_eq : ((T - 3 : ℕ) : ℝ) = (m : ℝ) + 1 := by
    have : T - 3 = m + 1 := by omega
    rw [this]; push_cast; ring
  have hT2_eq : ((T - 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by
    have : T - 2 = m + 2 := by omega
    rw [this]; push_cast; ring
  have hT1_eq : ((T - 1 : ℕ) : ℝ) = (m : ℝ) + 3 := by
    have : T - 1 = m + 3 := by omega
    rw [this]; push_cast; ring
  have htail5 : ∑ i ∈ Ico 5 T, orderWeight T c h i * (rParam c h (T - i) - rParam c h (T - i + 1)) =
      2 * h * (c - h) * ((m : ℝ) - 1) / (c + ((m : ℝ) + 1) * h) := by
    have h1 := sum_Ico_weighted_rDiff (T := T) (m := T - 5) hh hc (by omega)
    rw [show T - (T - 5) = 5 by omega, hT5_eq] at h1
    convert h1 using 2; ring
  -- 1. Intercept sum = denseLdrValue T c h.
  have hJ0 : ∑ i ∈ range T, orderWeight T c h i * minSuppA T c h i = denseLdrValue T c h := by
    have hsp : range T = {0, 1, 2, 3, 4} ∪ Ico 5 T := by
      ext i; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ico]; omega
    have hdj : Disjoint ({0, 1, 2, 3, 4} : Finset ℕ) (Ico 5 T) := by
      rw [disjoint_left]; intro i h1 h2
      simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
    rw [hsp, sum_union hdj]
    have ht : ∑ i ∈ Ico 5 T, orderWeight T c h i * minSuppA T c h i =
        2 * h * (c - h) * ((m : ℝ) - 1) / (c + ((m : ℝ) + 1) * h) := by
      rw [← htail5]
      apply sum_congr rfl; intro i hi; simp only [mem_Ico] at hi
      have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      have h2 : i ≠ 2 := by omega
      have h3 : i ≠ 3 := by omega
      have h4 : i ≠ 4 := by omega
      simp [minSuppA, h0, h1, h2, h3, h4, hi.2]
    rw [ht]
    simp only [sum_insert (show (0 : ℕ) ∉ ({1, 2, 3, 4} : Finset ℕ) by decide),
      sum_insert (show (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ) by decide),
      sum_insert (show (2 : ℕ) ∉ ({3, 4} : Finset ℕ) by decide),
      sum_insert (show (3 : ℕ) ∉ ({4} : Finset ℕ) by decide),
      sum_singleton, minSuppA]
    norm_num
    unfold orderWeight minA4 minA2 rParam denseLdrValue
    have hc0 : 0 < c := hh.trans hc
    rw [Nat.sub_zero, hT_eq, hT2_eq, hT3_eq, hT1_eq]
    rw [show (m : ℝ) + 4 - 1 = (m : ℝ) + 3 by ring,
        show (m : ℝ) + 4 - 3 = (m : ℝ) + 1 by ring]
    field_simp
    ring
  -- 2. Slope weights: 0 for k < T - 1, and -h for k = T - 1.
  have hwk : ∀ k ∈ range T,
      ((∑ i ∈ Ico (k + 1) T, orderWeight T c h i * minSuppSlope T c h i k) - ((T - k : ℕ) : ℝ) * h) =
        if k = T - 1 then -h else 0 := by
    intro k hk
    have hkT : k < T := mem_range.mp hk
    by_cases hlast : k = T - 1
    · subst hlast
      simp only [↓reduceIte, show T - 1 + 1 = T by omega, Ico_self, sum_empty, zero_sub,
        show T - (T - 1) = 1 by omega, Nat.cast_one, one_mul]
    · simp only [hlast, ↓reduceIte]
      have hk_lt : k < T - 1 := by omega
      have htail_k : ∀ k0 < 4, ∑ i ∈ Ico 5 T, orderWeight T c h i * minSuppSlope T c h i k0 =
          -(2 * h * (c - h) * ((m : ℝ) - 1) / (c + ((m : ℝ) + 1) * h)) / 2 := by
        intro k0 hk0
        have heq : ∑ i ∈ Ico 5 T, orderWeight T c h i * minSuppSlope T c h i k0 =
            (-1 / 2 : ℝ) * ∑ i ∈ Ico 5 T,
              orderWeight T c h i * (rParam c h (T - i) - rParam c h (T - i + 1)) := by
          rw [mul_sum]
          apply sum_congr rfl; intro i hi; simp only [mem_Ico] at hi
          have h1 : i ≠ 1 := by omega
          have h2 : i ≠ 2 := by omega
          have h3 : i ≠ 3 := by omega
          have h4 : i ≠ 4 := by omega
          have h5 : 5 ≤ i := hi.1
          have hlt : k0 < i - 1 := by omega
          simp only [minSuppSlope, h1, h2, h3, h4, false_and, ↓reduceIte, h5, hi.2, hlt, and_self]
          ring
        rw [heq, htail5]; ring
      rcases lt_or_ge k 4 with hk4 | hk4
      · interval_cases k
        · -- k = 0
          have hsp : Ico 1 T = {1, 2, 3, 4} ∪ Ico 5 T := by
            ext i; simp only [mem_Ico, mem_union, mem_insert, mem_singleton]; omega
          have hdj : Disjoint ({1, 2, 3, 4} : Finset ℕ) (Ico 5 T) := by
            rw [disjoint_left]; intro i h1 h2
            simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
          rw [hsp, sum_union hdj, htail_k 0 (by omega)]
          simp only [sum_insert (show (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ) by decide),
            sum_insert (show (2 : ℕ) ∉ ({3, 4} : Finset ℕ) by decide),
            sum_insert (show (3 : ℕ) ∉ ({4} : Finset ℕ) by decide),
            sum_singleton, minSuppSlope]
          norm_num
          unfold orderWeight minA4 minA2 rParam
          have hc0 : 0 < c := hh.trans hc
          rw [hT_eq, hT1_eq, hT2_eq, hT3_eq]
          field_simp; ring
        · -- k = 1
          have hsp : Ico 2 T = {2, 3, 4} ∪ Ico 5 T := by
            ext i; simp only [mem_Ico, mem_union, mem_insert, mem_singleton]; omega
          have hdj : Disjoint ({2, 3, 4} : Finset ℕ) (Ico 5 T) := by
            rw [disjoint_left]; intro i h1 h2
            simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
          rw [hsp, sum_union hdj, htail_k 1 (by omega)]
          simp only [sum_insert (show (2 : ℕ) ∉ ({3, 4} : Finset ℕ) by decide),
            sum_insert (show (3 : ℕ) ∉ ({4} : Finset ℕ) by decide),
            sum_singleton, minSuppSlope]
          norm_num
          unfold orderWeight minA4 minA2 rParam
          have hc0 : 0 < c := hh.trans hc
          rw [hT1_eq, hT2_eq, hT3_eq]
          field_simp; ring
        · -- k = 2
          have hsp : Ico 3 T = {3, 4} ∪ Ico 5 T := by
            ext i; simp only [mem_Ico, mem_union, mem_insert, mem_singleton]; omega
          have hdj : Disjoint ({3, 4} : Finset ℕ) (Ico 5 T) := by
            rw [disjoint_left]; intro i h1 h2
            simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
          rw [hsp, sum_union hdj, htail_k 2 (by omega)]
          simp only [sum_insert (show (3 : ℕ) ∉ ({4} : Finset ℕ) by decide),
            sum_singleton, minSuppSlope]
          norm_num
          unfold orderWeight minA4 minA2 rParam
          have hc0 : 0 < c := hh.trans hc
          rw [hT2_eq, hT3_eq, hT1_eq]
          field_simp; ring
        · -- k = 3
          have hsp : Ico 4 T = insert 4 (Ico 5 T) := by
            ext i; simp only [mem_Ico, mem_insert]; omega
          rw [hsp, sum_insert (by simp), htail_k 3 (by omega)]
          simp only [minSuppSlope]
          norm_num
          unfold orderWeight rParam
          have hc0 : 0 < c := hh.trans hc
          rw [hT3_eq]
          field_simp; ring
      · -- 4 ≤ k ≤ T - 2: identical to telescoping policy!
        have hsp : Ico (k + 1) T = insert (k + 1) (Ico (k + 2) T) := by
          ext i; simp only [mem_Ico, mem_insert]; omega
        rw [hsp, sum_insert (by simp)]
        have hfirst : minSuppSlope T c h (k + 1) k = 1 - rParam c h (T - (k + 1)) := by
          have h5 : 5 ≤ k + 1 := by omega
          have hne1 : k + 1 ≠ 1 := by omega
          have hne2 : k + 1 ≠ 2 := by omega
          have hne3 : k + 1 ≠ 3 := by omega
          have hne4 : k + 1 ≠ 4 := by omega
          simp only [minSuppSlope, hne1, hne2, hne3, hne4, false_and, ↓reduceIte, h5,
            show k + 1 < T by omega, Nat.add_sub_cancel, lt_self_iff_false, and_false, and_self]
        have htail : ∑ i ∈ Ico (k + 2) T, orderWeight T c h i * minSuppSlope T c h i k =
            -(2 * h * (c - h) * ((T - (k + 2) : ℕ) : ℝ) /
              (c + (((T - (k + 2) : ℕ) : ℝ) + 2) * h)) / 2 := by
          have heq : ∑ i ∈ Ico (k + 2) T, orderWeight T c h i * minSuppSlope T c h i k =
              (-1 / 2 : ℝ) * ∑ i ∈ Ico (T - (T - (k + 2))) T,
                orderWeight T c h i * (rParam c h (T - i) - rParam c h (T - i + 1)) := by
            rw [show T - (T - (k + 2)) = k + 2 by omega, mul_sum]
            apply sum_congr rfl
            intro i hi; simp only [mem_Ico] at hi
            have h1 : i ≠ 1 := by omega
            have h2 : i ≠ 2 := by omega
            have h3 : i ≠ 3 := by omega
            have h4 : i ≠ 4 := by omega
            have h5 : 5 ≤ i := by omega
            have hlt : k < i - 1 := by omega
            simp only [minSuppSlope, h1, h2, h3, h4, false_and, ↓reduceIte, h5, hi.2, hlt, and_self]
            ring
          rw [heq, sum_Ico_weighted_rDiff hh hc (by omega)]; ring
        rw [hfirst, htail]
        unfold orderWeight rParam
        have hc0 : 0 < c := hh.trans hc
        set d : ℕ := T - (k + 1)
        have hd1 : 1 ≤ d := by omega
        have hsub0 : T - k = d + 1 := by omega
        have hsub2 : T - (k + 2) = d - 1 := by omega
        rw [hsub0, hsub2]
        have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1]; norm_num
        rw [hd_sub]
        push_cast
        rw [show (d : ℝ) - 1 + 2 = (d : ℝ) + 1 by ring]
        field_simp; ring
  rw [hJ0]
  have hsum_z : ∑ k ∈ range T,
      ((∑ i ∈ Ico (k + 1) T, orderWeight T c h i * minSuppSlope T c h i k) - ((T - k : ℕ) : ℝ) * h) * z k =
      -h * z (T - 1) := by
    calc _ = ∑ k ∈ range T, (if k = T - 1 then -h else 0) * z k :=
            sum_congr rfl (fun k hk => by rw [hwk k hk])
      _ = ∑ k ∈ range T, if k = T - 1 then -h * z k else 0 :=
            sum_congr rfl (fun k _ => by split_ifs <;> ring)
      _ = -h * z (T - 1) := by simp [show T - 1 < T by omega]
  rw [hsum_z]; ring

lemma minSupp_support_card {T : ℕ} {c h : ℝ} (hT : 5 ≤ T) (hh : 0 < h) (hc : h < c) :
    (support T (minSuppSlope T c h)).card = T * (T - 1) / 2 - 2 := by
  let full := (range T ×ˢ range T).filter fun p => p.2 < p.1
  have heq : support T (minSuppSlope T c h) = full \ {(3, 0), (3, 1)} := by
    ext ⟨i, k⟩
    simp only [support, full, mem_sdiff, mem_filter, mem_product, mem_range, mem_insert,
      mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hi, hk⟩, hki, hne⟩
      refine ⟨⟨⟨hi, hk⟩, hki⟩, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [minSuppSlope] at hne
    · rintro ⟨⟨⟨hi, hk⟩, hki⟩, hnot⟩
      refine ⟨⟨hi, hk⟩, hki, ?_⟩
      rcases lt_or_ge i 5 with hi5 | hi5
      · interval_cases i
        · omega
        · have hk0 : k = 0 := by omega
          subst hk0; simp [minSuppSlope]
        · interval_cases k
          · simp only [minSuppSlope]; norm_num
            exact ne_of_gt (minA2_pos hT hh hc)
          · simp only [minSuppSlope]; norm_num
            exact ne_of_gt (sub_pos.mpr (minA2_lt_one hT hh hc))
        · interval_cases k
          · exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
          · exact (hnot (Or.inr ⟨rfl, rfl⟩)).elim
          · simp only [minSuppSlope]; norm_num
            exact ne_of_gt (sub_pos.mpr (minA2_lt_one hT hh hc))
        · interval_cases k
          · simp only [minSuppSlope]; norm_num
            have := minA4_pos hT hh hc; linarith
          · simp only [minSuppSlope]; norm_num
            have := minA4_pos hT hh hc; linarith
          · simp only [minSuppSlope]; norm_num
            have := minA4_pos hT hh hc; linarith
          · simp only [minSuppSlope]; norm_num
            exact ne_of_gt (sub_pos.mpr (rParam_lt_one hh hc (by omega)))
      · by_cases htop : k = i - 1
        · subst htop
          have h1 : i ≠ 1 := by omega
          have h2 : i ≠ 2 := by omega
          have h3 : i ≠ 3 := by omega
          have h4 : i ≠ 4 := by omega
          simp only [minSuppSlope, h1, h2, h3, h4, false_and, ↓reduceIte, hi5, hi,
            lt_self_iff_false, and_false, and_self]
          exact ne_of_gt (sub_pos.mpr (rParam_lt_one hh hc (by omega)))
        · have h1 : i ≠ 1 := by omega
          have h2 : i ≠ 2 := by omega
          have h3 : i ≠ 3 := by omega
          have h4 : i ≠ 4 := by omega
          have hlt : k < i - 1 := by omega
          simp only [minSuppSlope, h1, h2, h3, h4, false_and, ↓reduceIte, hi5, hi, hlt, and_self]
          have hdiff : 0 < rParam c h (T - i) - rParam c h (T - i + 1) :=
            sub_pos.mpr (rParam_strictAnti hh hc (by omega))
          linarith
  have hsub : ({(3, 0), (3, 1)} : Finset (ℕ × ℕ)) ⊆ full := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [full] <;> omega
  rw [heq, card_sdiff, Finset.inter_eq_left.mpr hsub, card_strict_lower_tri]
  have h2 : ({(3, 0), (3, 1)} : Finset (ℕ × ℕ)).card = 2 := by decide
  rw [h2]

/-- Combined Part IV & Upper Bound attainment for ALL `T ≥ 3` and `0 < h < c`. -/
theorem exists_sharp_optimal_ldr {T : ℕ} {c h : ℝ} (hT : 3 ≤ T) (hh : 0 < h) (hc : h < c) :
    ∃ (a : ℕ → ℝ) (A : ℕ → ℕ → ℝ),
      Feasible T 2 (affine a A) ∧
      Worst T 2 c h (affine a A) (denseLdrValue T c h) ∧
      (support T A).card = minOptimalSupport T := by
  by_cases hle4 : T ≤ 4
  · refine ⟨teleA T c h, teleSlope T c h, tele_feasible hT hh hc, ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      rw [tele_cost_exact hT hh hc z]
      have hz_nn : 0 ≤ z (T - 1) := (hz.1 (T - 1) (by omega)).1
      nlinarith
    · refine ⟨0, by simp [Adm, D], ?_⟩
      rw [tele_cost_exact hT hh hc 0]; simp
    · rw [tele_support_card hT hh hc]
      simp [minOptimalSupport, hle4]
  · have hT5 : 5 ≤ T := by omega
    refine ⟨minSuppA T c h, minSuppSlope T c h, minSupp_feasible hT5 hh hc, ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      rw [minSupp_cost_exact hT5 hh hc z]
      have hz_nn : 0 ≤ z (T - 1) := (hz.1 (T - 1) (by omega)).1
      nlinarith
    · refine ⟨0, by simp [Adm, D], ?_⟩
      rw [minSupp_cost_exact hT5 hh hc 0]; simp
    · rw [minSupp_support_card hT5 hh hc]
      simp [minOptimalSupport, hle4]

end Solution.PrimalPolicy
