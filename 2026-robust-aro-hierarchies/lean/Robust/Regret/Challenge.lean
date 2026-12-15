import AroProofs.BridgeO8QuantifierGap

/-!
# Track 1 Discovery 4 (SOS / SDP Regret-Optimal Switched Linear Hybrid Control):
Exact Closed-Form Minimax Dynamic Regret, Explicit Rational Sum-of-Squares Dual Certificate,
and Sharp Non-Markovian Memory Phase Transition

Immutable Challenge specification resolving `t1-sos-sdp-regret-hybrid-control` for arbitrary
finite horizon `T ≥ 1`, arbitrary switched linear dynamics `x_{t+1} = a_t x_t + u_t + w_t`
(`x_0 = 0`, arbitrary mode-switching sequence `a : Fin T → ℝ`), and arbitrary terminal
quadratic penalty `q > 0`:

1. **Part I (Exact Clairvoyant Benchmark & Universal Nonlinear Causal Lower Bound):**
   - Exact closed-form clairvoyant optimal cost:
     `J*(w) = (q / (1 + q * A_T)) * (∑ t, α_t * w_t)²`, where `α_t = ∏_{s > t} a_s` are the
     switched mode-propagation gains and `A_T = ∑ t, α_t²`.
   - For EVERY strictly causal controller `π` (even arbitrarily nonlinear and full-history!),
     its worst-case dynamic regret against `J*` over `‖w‖₂ ≤ 1` satisfies
     `γ*(T, a, q) ≤ γ`, where
     `γ*(T, a, q) = max_{t < T} (q² * P_t * S_t) / ((1 + q * A_T) * (1 + q * S_{t+1}))`.

2. **Part II (Constructive 2-State Causal Linear Controller & Explicit `T`-Term Rational SOS Certificate):**
   There exists an explicit strictly causal linear controller `π*` (implemented via a 2-state
   augmented recursion `(x_t, y_t)` tracking closed-loop state and disturbance integral),
   nonnegative SOS weights `c_t ≥ 0` with `c_{t*} = 0` at a bottleneck stage `t*`, and linear
   forms `L_t` such that for EVERY disturbance sequence `w : Fin T → ℝ`:
     `γ*(T, a, q) * ∑_t w_t² - (J(π* w, w) - J*(w)) = ∑_t c_t * (L_t w)² ≥ 0`,
   certifying exact zero-residual attainment `Reg(π*) = γ*(T, a, q)`.

3. **Part III (Exact Two-Threshold Phase Diagram & Non-Markovian Memory Transition):**
   For the unit-gain integrator `a ≡ 1` at EVERY horizon `T ≥ 1` and EVERY penalty `q > 0`:
   - **Terminal-vs-Interior Bottleneck Bifurcation:**
     `γ*(T, 1, q) = q² * T / (1 + q * T) ↔ (T - 2) ≤ q * T` (equivalently `q ≥ (T - 2) / T`).
   - **Non-Markovian Memory Phase Transition:**
     Throughout the terminal-bottleneck regime `(T - 2) ≤ q * T`, a memoryless Markov linear
     state-feedback controller `u_t = -f_t * x_t` attains `γ*(T, 1, q)` **IF AND ONLY IF**
     `(T - 1)² ≤ 1 + q * T` (equivalently `q ≥ T - 2` for `T ≥ 2`). In particular, for every
     `T ≥ 3` and `(T - 2) / T ≤ q < T - 2`, memoryless state feedback suffers a strict
     dynamic-regret penalty relative to the 2-state causal controller.

4. **Part IV (Switched-Mode Bifurcation & Strict Separation from Certainty-Equivalent `H₂`/LQR Control):**
   For `T = 2`, arbitrary switched gain `a : Fin 2 → ℝ`, and `q > 0`:
   - Exact two-regime switched-gain bifurcation at `(a 1)² = 1 + q`:
     `γ*(2, a, q) = (q² * ((a 1)² + 1) / (1 + q * ((a 1)² + 1))) * max 1 ((a 1)² / (1 + q))`.
   - Whenever `a 1 ≠ 0`, the certainty-equivalent `H₂`/LQR causal controller
     `u_0 = 0, u_1 = -(q / (1 + q)) * a_1 * w_0` has strictly worse worst-case dynamic regret
     than `γ*(2, a, q)`.
-/

noncomputable section

open scoped BigOperators

namespace Challenge

/-- Chronological state trajectory of the switched linear system
`x_0 = 0`, `x_{t+1} = a_t * x_t + u_t + w_t`. -/
def switchedState {T : ℕ} (a u w : Fin T → ℝ) (k : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) 0
    (fun t prev =>
      if h : t < T then
        a ⟨t, h⟩ * prev + u ⟨t, h⟩ + w ⟨t, h⟩
      else
        prev)
    k

/-- Finite-horizon quadratic control-plus-terminal cost
`J(u, w) = ∑_{t < T} u_t² + q * x_T²`. -/
def switchedCost {T : ℕ} (a : Fin T → ℝ) (q : ℝ) (u w : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T, (u t) ^ 2) + q * (switchedState a u w T) ^ 2

/-- Clairvoyant offline optimal cost `J*(w) = inf_u J(u, w)`. -/
def clairvoyantOptCost {T : ℕ} (a : Fin T → ℝ) (q : ℝ) (w : Fin T → ℝ) : ℝ :=
  sInf { c : ℝ | ∃ u : Fin T → ℝ, c = switchedCost a q u w }

/-- Strict causality: action `π w t` depends solely on past disturbances `w s` (`s < t`). -/
def StrictlyCausal {T : ℕ} (π : (Fin T → ℝ) → (Fin T → ℝ)) : Prop :=
  ∀ (t : Fin T) (w₁ w₂ : Fin T → ℝ),
    (∀ s : Fin T, s.val < t.val → w₁ s = w₂ s) → π w₁ t = π w₂ t

/-- Switched mode-product propagation gain `α_t = ∏_{s > t} a_s` from step `t` to terminal time `T`. -/
def modeGain {T : ℕ} (a : Fin T → ℝ) (t : Fin T) : ℝ :=
  ∏ s ∈ Finset.univ.filter (fun s : Fin T => t.val < s.val), a s

/-- Cumulative prefix gain energy `P_t = ∑_{i ≤ t} α_i²`. -/
def prefixEnergy {T : ℕ} (a : Fin T → ℝ) (t : Fin T) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin T => i.val ≤ t.val), (modeGain a i) ^ 2

/-- Cumulative suffix gain energy `S_k = ∑_{i ≥ k} α_i²`. -/
def suffixEnergy {T : ℕ} (a : Fin T → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin T => k ≤ i.val), (modeGain a i) ^ 2

/-- Total switched gain energy `A_T = ∑_{i < T} α_i²`. -/
def totalEnergy {T : ℕ} (a : Fin T → ℝ) : ℝ :=
  ∑ i : Fin T, (modeGain a i) ^ 2

/-- Stage-`t` causal bottleneck regret `β_t = q² * P_t * S_t / ((1 + q * A_T) * (1 + q * S_{t+1}))`. -/
def bottleneckRegret {T : ℕ} (a : Fin T → ℝ) (q : ℝ) (t : Fin T) : ℝ :=
  q ^ 2 * prefixEnergy a t * suffixEnergy a t.val /
    ((1 + q * totalEnergy a) * (1 + q * suffixEnergy a (t.val + 1)))

/-- Exact closed-form minimax dynamic regret `γ*(T, a, q) = max_{t < T} β_t`. -/
def minimaxDynamicRegret {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (bottleneckRegret a q)

/-- Closed-loop state trajectory under memoryless Markov linear state feedback `u_t = -f_t * x_t`. -/
def markovState {T : ℕ} (a f w : Fin T → ℝ) (k : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) 0
    (fun t prev =>
      if h : t < T then
        (a ⟨t, h⟩ - f ⟨t, h⟩) * prev + w ⟨t, h⟩
      else
        prev)
    k

/-- Memoryless Markov linear state-feedback policy `u_t = -f_t * x_t`. -/
def markovPolicy {T : ℕ} (a f : Fin T → ℝ) (w : Fin T → ℝ) (t : Fin T) : ℝ :=
  -f t * markovState a f w t.val

/-- Certainty-equivalent `H₂`/LQR causal policy for `T = 2`: `u_0 = 0`, `u_1 = -(q/(1+q)) * a_1 * w_0`. -/
def lqrPolicy2 (a : Fin 2 → ℝ) (q : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun t => if t.val = 0 then 0 else -(q / (1 + q)) * a 1 * w 0

/-! ## Immutable Target Specification -/

/-- Immutable target specification for Track 1 Discovery 4 (SOS/SDP Switched Linear Dynamic Regret). -/
def sos_sdp_switched_linear_dynamic_regret : Prop :=
  -- Part I: Exact clairvoyant benchmark & universal nonlinear causal lower bound
  (∀ (T : ℕ) (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ), 0 < q →
    (∀ w : Fin T → ℝ,
      clairvoyantOptCost a q w =
        q / (1 + q * totalEnergy a) * (∑ t : Fin T, modeGain a t * w t) ^ 2 ∧
      ∃ u : Fin T → ℝ, switchedCost a q u w = clairvoyantOptCost a q w) ∧
    (∀ (π : (Fin T → ℝ) → (Fin T → ℝ)) (γ : ℝ),
      StrictlyCausal π →
      (∀ w : Fin T → ℝ,
        switchedCost a q (π w) w - clairvoyantOptCost a q w ≤ γ * ∑ t : Fin T, (w t) ^ 2) →
      minimaxDynamicRegret hT a q ≤ γ)) ∧
  -- Part II: Constructive 2-state causal linear controller & explicit T-term rational SOS certificate
  (∀ (T : ℕ) (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ), 0 < q →
    ∃ (π : (Fin T → ℝ) →ₗ[ℝ] (Fin T → ℝ))
      (c : Fin T → ℝ)
      (L : Fin T → ((Fin T → ℝ) →ₗ[ℝ] ℝ)),
      StrictlyCausal π ∧
      (∀ t : Fin T, 0 ≤ c t) ∧
      (∃ tStar : Fin T, c tStar = 0) ∧
      (∀ w : Fin T → ℝ,
        minimaxDynamicRegret hT a q * (∑ t : Fin T, (w t) ^ 2) -
            (switchedCost a q (π w) w - clairvoyantOptCost a q w) =
          ∑ t : Fin T, c t * (L t w) ^ 2) ∧
      (∀ w : Fin T → ℝ,
        switchedCost a q (π w) w - clairvoyantOptCost a q w ≤
          minimaxDynamicRegret hT a q * ∑ t : Fin T, (w t) ^ 2)) ∧
  -- Part III: Exact two-threshold phase diagram & non-Markovian memory transition (a ≡ 1)
  (∀ (T : ℕ) (hT : 0 < T) (q : ℝ), 0 < q →
    (minimaxDynamicRegret hT (fun _ => 1) q = q ^ 2 * (T : ℝ) / (1 + q * (T : ℝ)) ↔
      (T : ℝ) - 2 ≤ q * (T : ℝ)) ∧
    ((T : ℝ) - 2 ≤ q * (T : ℝ) →
      ((∃ f : Fin T → ℝ, ∀ w : Fin T → ℝ,
          switchedCost (fun _ => 1) q (markovPolicy (fun _ => 1) f w) w -
              clairvoyantOptCost (fun _ => 1) q w ≤
            minimaxDynamicRegret hT (fun _ => 1) q * ∑ t : Fin T, (w t) ^ 2) ↔
        ((T : ℝ) - 1) ^ 2 ≤ 1 + q * (T : ℝ)))) ∧
  -- Part IV: Switched-gain bifurcation & strict separation from certainty-equivalent H₂/LQR at T = 2
  (∀ (a : Fin 2 → ℝ) (q : ℝ), 0 < q →
    minimaxDynamicRegret (by omega : 0 < 2) a q =
      q ^ 2 * ((a 1) ^ 2 + 1) / (1 + q * ((a 1) ^ 2 + 1)) * max 1 ((a 1) ^ 2 / (1 + q)) ∧
    (a 1 ≠ 0 →
      ∃ w : Fin 2 → ℝ,
        minimaxDynamicRegret (by omega : 0 < 2) a q * (∑ t : Fin 2, (w t) ^ 2) <
          switchedCost a q (lqrPolicy2 a q w) w - clairvoyantOptCost a q w))

end Challenge
