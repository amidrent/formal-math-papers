import AroProofs.P7GeneratorHierarchy
import AroProofs.BridgeO8QuantifierGap
import AroProofs.BridgeP7CausalLiftingO8

/-!
# Track 1 Discovery 3 (P7 / O8): Causal Lifting Hierarchy Sparsity-Collapse Dichotomy,
Sharp `1/(k+1)²` Optimal-Knot Convergence Rate, and Multi-Stage Higher-Dimensional
Parametric Quantifier-Gap Law

Immutable Challenge specification advancing Program B Open Targets `P7` and `O8`
(`t1-p7-o8-causal-lifting-gap`) strictly over the frozen `BridgeFormalV2.Data`,
`AroProofs.P7GeneratorHierarchy`, `AroProofs.BridgeO8QuantifierGap`, and
`AroProofs.BridgeP7CausalLiftingO8` models:

1. **Part I (`P7` Order-`(d-1)` Parity Obstruction vs. Exact Rank-1 Full-Support Collapse):**
   For EVERY dimension `d ≥ 2`, on the frozen `BridgeFormalV2.Data` rank-1 bridge family
   `bridgeRank1Data d hd`:
   - Exact optimal values:
     `sInf aroLevels = sInf sourceLevels = 4*d - 2` (attained), while `sInf openLoopLevels = 4*d`.
   - **Infinite-Rank Order-`(d-1)` Stagnation Barrier:** EVERY additive combination of arbitrary
     (even discontinuous/nonlinear) `(d-1)`-junta functions — and in particular EVERY
     `P7GeneratorHierarchy.Dictionary d r` whose generator directions are `(d-1)`-sparse, for
     ARBITRARILY MANY directions `r : ℕ` and ARBITRARILY MANY knots `k : ℕ` — is trapped at
     `η ≥ 4*d = V(∅)`, suffering a strict unclosed gap `2 > 0` as `k → ∞`.
   - **Exact Rank-1 Full-Support Collapse (`r = 1, k = 1`):** Inside `P7GeneratorHierarchy.Dictionary d 1`,
     adding the SINGLE full-support generator `g = (1,...,1)` with `k = 1` knot `t = d - 2`
     collapses the infimum from `4*d` (at `k = 0`) to exact `4*d - 2 = V*_ARO` (attained on the
     entire continuous hypercube `[-1, 1]^d`, improving feature complexity from `d!` Kuhn simplices
     to `d + 1` features).

2. **Part II (`P7` Exact Sharp `1/(k+1)²` Optimal-Knot Convergence Rate in `P7GeneratorHierarchy`):**
   On the parabolic epigraph recourse problem `y(ξ) ≥ ξ²`, `cost(ξ, y) = y(ξ) - ξ²` on `[-1, 1]`
   (unrestricted optimum `V* = 0`), for EVERY `k : ℕ`:
   - **Universal Optimal-Knot Lower Bound:** For EVERY `G : P7GeneratorHierarchy.Dictionary 1 1`
     (arbitrary generator direction and arbitrary optimal knot placement!), every feasible level
     satisfies `1 / (k + 1)² ≤ η`.
   - **Exact Matching Attainment:** For the uniform `k`-knot dictionary `parabolaUniformDict k`,
     `1 / (k + 1)² ∈ levels` and `sInf levels = 1 / (k + 1)²`, giving strict infinite-hierarchy
     separation with exact sharp rate `1 / (k + 1)² → 0`.

3. **Part III (`O8` Exact Multi-Stage Higher-Dimensional Weighted-`ℓ₁` Parametric Quantifier-Gap Law):**
   For EVERY state dimension `n : ℕ`, EVERY prefix/suffix horizons `r q : ℕ`, arbitrary initial
   state `x0 : Vec n`, arbitrary modal gains `lam : Vec n`, and nonnegative weights `α`,
   disturbance radii `rho`, and prefix/suffix control authorities `uPre`, `uSuf`:
   - Exact closed-form epigraph infima for ALL FOUR hierarchy levels (`V(∅)`, `V({r})`,
     `V_mm^pre`, `V_mm^full`) under chronological multi-stage dynamics `x_{t+1,i} = λ_i x_{t,i} + u_{t,i} + w_{t,i}`.
   - Exact closed-form higher-dimensional prefix quantifier-gap identity:
     `V({r}) - V_mm^pre = ∑ i, α_i * min (max 0 (R_i - S_i)) (max 0 (P_i - |X_i|))`.
   - Exact vanishing dichotomy: `V({r}) = V_mm^pre` iff every active mode (`α_i > 0`) satisfies
     EITHER suffix coverage (`R_i ≤ S_i`) OR initial-drift prefix saturation (`P_i ≤ |X_i|`).
-/

noncomputable section

open scoped BigOperators
open BridgeFormalV2 BridgeFormalV2.Data AroProofs.P7GeneratorHierarchy
  AroProofs.BridgeO4ClosureValue AroProofs.BridgeP7CausalLiftingO8

namespace Challenge

/-! ## Part I Definitions: `d`-D Rank-1 Bridge in Frozen `BridgeFormalV2.Data` & `P7GeneratorHierarchy` -/

/-- `d`-dimensional rank-1 bridge system inside frozen `BridgeFormalV2.Data`:
`A = E = H = I_d`, `B = (1,...,1)^T`, `x0 = 0`, `u ∈ [-1, 1]`, `w ∈ [-1, 1]^d`,
`0 ≤ x_2 ≤ 4`, `c = (1,...,1)^T`. -/
def bridgeRank1Data (d : ℕ) (hd : 0 < d) : BridgeFormalV2.Data where
  n := d
  m := 1
  p := d
  rows := d
  r := 1
  q := 1
  n_pos := hd
  m_pos := Nat.zero_lt_one
  p_pos := hd
  r_pos := Nat.zero_lt_one
  q_pos := Nat.zero_lt_one
  A := LinearMap.id
  B :=
    { toFun := fun u _ => u 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  E := LinearMap.id
  x0 := 0
  umin := fun _ => -1
  umax := fun _ => 1
  control_nonempty := fun _ => by norm_num
  rho := 1
  rho_pos := zero_lt_one
  H := LinearMap.id
  gmin := fun _ => 0
  gmax := fun _ => 4
  c :=
    { toFun := fun x => ∑ i : Fin d, x i
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [Finset.mul_sum] }

/-- A function `f : Vec d → ℝ` has interaction order `< d` if it is a finite sum of arbitrary
(possibly nonlinear/discontinuous) functions each independent of at least one coordinate. -/
def OrderLtFunction (d : ℕ) (f : Vec d → ℝ) : Prop :=
  ∃ (L : ℕ) (g : Fin L → Vec d → ℝ),
    (∀ l : Fin L, ∃ skip : Fin d, ∀ x y : Vec d, (∀ i ≠ skip, x i = y i) → g l x = g l y) ∧
    ∀ x : Vec d, f x = ∑ l : Fin L, g l x

/-- A `P7GeneratorHierarchy.Dictionary d r` is `(d-1)`-sparse at the terminal stage `Fin.last d`
if every generator direction ignores at least one coordinate. -/
def SparseDictionary (d r : ℕ) (G : Dictionary d r) : Prop :=
  ∀ a : Fin r, ∃ skip : Fin d, ∀ x y : Vec d,
    (∀ i ≠ skip, x i = y i) → G.direction (Fin.last d) a x = G.direction (Fin.last d) a y

/-- F3-tightened path feasibility for `bridgeRank1Data d` inside `P7GeneratorHierarchy`:
stage `0` emits prefix control `a ∈ [-1, 1]` and stage `Fin.last d` emits suffix control `b(x) ∈ [-1, 1]`. -/
def bridgeOk (d : ℕ) (x : Vec d) (u : Block (d + 1) 1) : Prop :=
  (-1 ≤ u 0 0 ∧ u 0 0 ≤ 1) ∧
  (-1 ≤ u (Fin.last d) 0 ∧ u (Fin.last d) 0 ≤ 1) ∧
  ∀ i : Fin d, 1 ≤ u 0 0 + u (Fin.last d) 0 + x i ∧ u 0 0 + u (Fin.last d) 0 + x i ≤ 3

/-- F3-tightened worst-case cost for `bridgeRank1Data d` inside `P7GeneratorHierarchy`. -/
def bridgeCost (d : ℕ) (x : Vec d) (u : Block (d + 1) 1) : ℝ :=
  (d : ℝ) * (u 0 0 + u (Fin.last d) 0) + (∑ i : Fin d, x i) + (d : ℝ)

/-- Single full-support generator dictionary (`r = 1`) for `bridgeRank1Data d`:
direction `g(x) = ∑ i, x i` and knot `d - 2` at `b = 0`. -/
def fullSumDict (d : ℕ) : Dictionary d 1 where
  direction j _ :=
    { toFun := fun x => ∑ i : Fin j.val, x i
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [Finset.mul_sum] }
  knot _ _ _ := (d : ℝ) - 2

/-! ## Part II Definitions: Parabolic Epigraph Recourse & Optimal-Knot Convergence in `P7GeneratorHierarchy` -/

/-- Parabolic epigraph feasibility on `[-1, 1]`: `y(ξ) ≥ ξ²`. -/
def parabolaOk (x : Vec 1) (u : Block 2 1) : Prop :=
  (x 0) ^ 2 ≤ u (Fin.last 1) 0

/-- Parabolic epigraph excess cost `y(ξ) - ξ²` (unrestricted optimum `V* = 0`). -/
def parabolaCost (x : Vec 1) (u : Block 2 1) : ℝ :=
  u (Fin.last 1) 0 - (x 0) ^ 2

/-- Uniform `k`-knot generator dictionary in `P7GeneratorHierarchy.Dictionary 1 1`:
identity projection at `j = 1` and `k` interior knots `t_b = -1 + 2*(b + 1)/(k + 1)`. -/
def parabolaUniformDict (k : ℕ) : Dictionary 1 1 where
  direction j _ :=
    if h : j.val = 1 then
      { toFun := fun x => x ⟨0, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    else 0
  knot _ _ b := -1 + 2 * ((b : ℝ) + 1) / ((k : ℝ) + 1)

/-! ## Part III Definitions: Multi-Stage Higher-Dimensional Weighted-`ℓ₁` Quantifier-Gap Hierarchy -/

/-- Coordinatewise box admissibility for a length-`k` block in `ℝ^n`. -/
def BlockBoxOK {k n : ℕ} (bound : Vec n) (v : Block k n) : Prop :=
  ∀ (t : Fin k) (i : Fin n), |v t i| ≤ bound i

/-- Prefix state at closure time `r` under diagonal modal dynamics `x_{t+1,i} = λ_i x_{t,i} + u_{t,i} + w_{t,i}`. -/
def multiStagePrefixState {n r : ℕ} (lam x0 : Vec n) (up wp : Block r n) : Vec n :=
  fun i => lam i ^ r * x0 i + ∑ t : Fin r, lam i ^ (r - 1 - t.val) * (up t i + wp t i)

/-- Terminal state at horizon `r + q` under chronological multi-stage dynamics. -/
def multiStageTerminal {n r q : ℕ} (lam x0 : Vec n)
    (up wp : Block r n) (us ws : Block q n) : Vec n :=
  fun i =>
    lam i ^ q * multiStagePrefixState lam x0 up wp i +
      ∑ t : Fin q, lam i ^ (q - 1 - t.val) * (us t i + ws t i)

/-- Weighted `ℓ₁` terminal cost `∑ i, α_i * |x_{r+q, i}|`. -/
def weightedL1Cost {n : ℕ} (α x : Vec n) : ℝ :=
  ∑ i : Fin n, α i * |x i|

/-- Open-loop (`R = ∅`) epigraph levels for the `n`-D multi-stage `(r, q)` system. -/
def openLoopLevelsND {n r q : ℕ} (lam x0 α uPre uSuf rho : Vec n) : Set ℝ :=
  {eta | ∃ (up : Block r n) (us : Block q n),
    BlockBoxOK uPre up ∧ BlockBoxOK uSuf us ∧
    ∀ (wp : Block r n) (ws : Block q n),
      BlockBoxOK rho wp → BlockBoxOK rho ws →
        weightedL1Cost α (multiStageTerminal lam x0 up wp us ws) ≤ eta}

/-- Causal single-closure (`R = {r}`) state-feedback minimax epigraph levels. -/
def causalMinimaxLevelsND {n r q : ℕ} (lam x0 α uPre uSuf rho : Vec n) : Set ℝ :=
  {eta | ∃ (up : Block r n) (π : Vec n → Block q n),
    BlockBoxOK uPre up ∧ (∀ xr : Vec n, BlockBoxOK uSuf (π xr)) ∧
    ∀ (wp : Block r n) (ws : Block q n),
      BlockBoxOK rho wp → BlockBoxOK rho ws →
        weightedL1Cost α
          (multiStageTerminal lam x0 up wp (π (multiStagePrefixState lam x0 up wp)) ws) ≤ eta}

/-- Prefix-clairvoyant maximin (`V_mm^pre`) epigraph levels: `wp` revealed before `(up, us)`. -/
def prefixMaximinLevelsND {n r q : ℕ} (lam x0 α uPre uSuf rho : Vec n) : Set ℝ :=
  {eta | ∀ wp : Block r n, BlockBoxOK rho wp →
    ∃ (up : Block r n) (us : Block q n),
      BlockBoxOK uPre up ∧ BlockBoxOK uSuf us ∧
      ∀ ws : Block q n, BlockBoxOK rho ws →
        weightedL1Cost α (multiStageTerminal lam x0 up wp us ws) ≤ eta}

/-- Full-clairvoyant maximin (`V_mm^full`) epigraph levels: both `wp` and `ws` revealed before `(up, us)`. -/
def fullMaximinLevelsND {n r q : ℕ} (lam x0 α uPre uSuf rho : Vec n) : Set ℝ :=
  {eta | ∀ (wp : Block r n) (ws : Block q n), BlockBoxOK rho wp → BlockBoxOK rho ws →
    ∃ (up : Block r n) (us : Block q n),
      BlockBoxOK uPre up ∧ BlockBoxOK uSuf us ∧
      weightedL1Cost α (multiStageTerminal lam x0 up wp us ws) ≤ eta}

/-- Propagated terminal free-response drift `X_i = λ_i^(r+q) x0_i`. -/
def terminalDrift {n : ℕ} (r q : ℕ) (lam x0 : Vec n) (i : Fin n) : ℝ :=
  lam i ^ (r + q) * x0 i

/-- Propagated prefix reach amplification factor `∑_{t < r} |λ_i|^(r + q - 1 - t)`. -/
def prefixGainSum {n : ℕ} (r q : ℕ) (lam : Vec n) (i : Fin n) : ℝ :=
  ∑ t : Fin r, |lam i| ^ (r + q - 1 - t.val)

/-- Propagated suffix reach amplification factor `∑_{t < q} |λ_i|^(q - 1 - t)`. -/
def suffixGainSum {n : ℕ} (q : ℕ) (lam : Vec n) (i : Fin n) : ℝ :=
  ∑ t : Fin q, |lam i| ^ (q - 1 - t.val)

/-! ## Immutable Target Specification -/

/-- Immutable target specification for Track 1 Discovery 3 (`P7 / O8`). -/
def p7_o8_causal_lifting_collapse_and_multistage_gap : Prop :=
  -- Part I: P7 Order-(d-1) Parity Obstruction vs. Exact Rank-1 Full-Support Collapse for ALL d ≥ 2
  (∀ (d : ℕ) (hd : 2 ≤ d),
    let hd0 : 0 < d := by omega
    let D := bridgeRank1Data d hd0
    -- I.a: Exact ARO, OGU, and open-loop values
    (sInf D.aroLevels = 4 * (d : ℝ) - 2 ∧
     (4 * (d : ℝ) - 2) ∈ D.aroLevels ∧
     sInf D.sourceLevels = 4 * (d : ℝ) - 2 ∧
     sInf (openLoopLevels D) = 4 * (d : ℝ) ∧
     (4 * (d : ℝ)) ∈ openLoopLevels D) ∧
    -- I.b: Every order-(d-1) policy in BridgeFormalV2.Data is trapped at open-loop 4*d
    (∀ (a : D.ControlBlock D.r) (y : D.DeviationPolicy) (eta : ℝ),
      D.AROBound a y eta →
      (∃ f : Vec d → ℝ, OrderLtFunction d f ∧
        ∀ xi : D.Z, (y.rule xi).val ⟨0, D.q_pos⟩ ⟨0, D.m_pos⟩ = f xi.val) →
      4 * (d : ℝ) ≤ eta) ∧
    -- I.c: Every (d-1)-sparse P7GeneratorHierarchy.Dictionary suffers infinite-rank stagnation at 4*d
    (∀ (r k : ℕ) (G : Dictionary d r),
      SparseDictionary d r G →
      ∀ eta ∈ levels G k (boxND d) (bridgeOk d) (bridgeCost d), 4 * (d : ℝ) ≤ eta) ∧
    -- I.d: Exact rank-1 collapse with single full-support generator (k = 0 gives 4*d; k = 1 gives 4*d - 2)
    (sInf (levels (fullSumDict d) 0 (boxND d) (bridgeOk d) (bridgeCost d)) = 4 * (d : ℝ) ∧
     sInf (levels (fullSumDict d) 1 (boxND d) (bridgeOk d) (bridgeCost d)) = 4 * (d : ℝ) - 2 ∧
     (4 * (d : ℝ) - 2) ∈ levels (fullSumDict d) 1 (boxND d) (bridgeOk d) (bridgeCost d))) ∧
  -- Part II: P7 Exact Sharp 1/(k+1)² Optimal-Knot Convergence Rate for ALL k : ℕ
  (∀ k : ℕ,
    (∀ (G : Dictionary 1 1) (eta : ℝ),
      eta ∈ levels G k (boxND 1) parabolaOk parabolaCost →
      1 / ((k : ℝ) + 1) ^ 2 ≤ eta) ∧
    (1 / ((k : ℝ) + 1) ^ 2 ∈ levels (parabolaUniformDict k) k (boxND 1) parabolaOk parabolaCost ∧
     sInf (levels (parabolaUniformDict k) k (boxND 1) parabolaOk parabolaCost) =
       1 / ((k : ℝ) + 1) ^ 2)) ∧
  -- Part III: O8 Exact Multi-Stage Higher-Dimensional Weighted-ℓ₁ Parametric Quantifier-Gap Law
  (∀ (n r q : ℕ) (lam x0 α uPre uSuf rho : Vec n),
    (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ uPre i) → (∀ i, 0 ≤ uSuf i) → (∀ i, 0 ≤ rho i) →
    let X := terminalDrift r q lam x0
    let P := fun i => prefixGainSum r q lam i * uPre i
    let R := fun i => prefixGainSum r q lam i * rho i
    let S := fun i => suffixGainSum q lam i * uSuf i
    let F := fun i => suffixGainSum q lam i * rho i
    sInf (openLoopLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) =
      ∑ i : Fin n, α i * (max 0 (|X i| - P i - S i) + R i + F i) ∧
    sInf (causalMinimaxLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) =
      ∑ i : Fin n, α i * (max 0 (max 0 (|X i| - P i) + R i - S i) + F i) ∧
    sInf (prefixMaximinLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) =
      ∑ i : Fin n, α i * (max 0 (|X i| + R i - P i - S i) + F i) ∧
    sInf (fullMaximinLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) =
      ∑ i : Fin n, α i * max 0 (|X i| + R i + F i - P i - S i) ∧
    sInf (causalMinimaxLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) -
        sInf (prefixMaximinLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) =
      ∑ i : Fin n, α i * min (max 0 (R i - S i)) (max 0 (P i - |X i|)) ∧
    (sInf (causalMinimaxLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) =
        sInf (prefixMaximinLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) ↔
      ∀ i : Fin n, 0 < α i → R i ≤ S i ∨ P i ≤ |X i|))

end Challenge
