import Robust.Lifting.Challenge

/-!
# Part I Proof: P7 Order-`(d-1)` Parity Obstruction vs. Exact Rank-1 Full-Support Collapse

Proves Part I of `Challenge.p7_o8_causal_lifting_collapse_and_multistage_gap`:
1. Boolean hypercube parity syzygy for arbitrary `(d-1)`-junta sums (`OrderLtFunction d`),
2. Exact F3 tightening and optimal values (`4*d - 2` ARO/OGU vs. `4*d` open-loop) for
   `bridgeRank1Data d hd` inside frozen `BridgeFormalV2.Data`,
3. Infinite-rank stagnation at `4*d` for ALL `(d-1)`-sparse `P7GeneratorHierarchy.Dictionary d r`
   (arbitrary `r, k : ℕ`) and all `OrderLtFunction d` suffix rules,
4. Exact rank-1 collapse (`k = 0 ↦ 4*d`, `k = 1 ↦ 4*d - 2`) for `fullSumDict d`.
-/

noncomputable section

open scoped BigOperators
open BridgeFormalV2 BridgeFormalV2.Data BridgeFormalV3
  AroProofs.P7GeneratorHierarchy AroProofs.BridgeO4ClosureValue
  AroProofs.BridgeP7CausalLiftingO8 Challenge MeasureTheory

namespace Solution.BridgeParityCollapse

/-! ## Section 1: Boolean Parity Syzygy for `OrderLtFunction d` -/

/-- Corner vector in `{-1, +1}^d` indexed by `b : Fin d → Bool`. -/
def cornerVec {d : ℕ} (b : Fin d → Bool) : Vec d :=
  fun i => if b i then 1 else -1

/-- Multiplicative parity sign `∏ i, (±1)` of a Boolean corner. -/
def paritySign {d : ℕ} (b : Fin d → Bool) : ℝ :=
  ∏ i : Fin d, if b i then (1 : ℝ) else -1

/-- Flip coordinate `skip` of a Boolean vector. -/
def flipAt {d : ℕ} (skip : Fin d) (b : Fin d → Bool) : Fin d → Bool :=
  Function.update b skip (!b skip)

lemma cornerVec_mem_boxND {d : ℕ} (b : Fin d → Bool) : cornerVec b ∈ boxND d := by
  intro i
  unfold cornerVec
  cases b i <;> norm_num

lemma paritySign_true {d : ℕ} : paritySign (fun _ : Fin d => true) = 1 := by
  simp [paritySign]

lemma flipAt_involutive {d : ℕ} (skip : Fin d) : Function.Involutive (flipAt skip) := by
  intro b
  funext i
  unfold flipAt
  by_cases h : i = skip
  · subst h; simp
  · simp [h]

lemma flipAt_ne {d : ℕ} (skip : Fin d) (b : Fin d → Bool) {i : Fin d} (hi : i ≠ skip) :
    cornerVec (flipAt skip b) i = cornerVec b i := by
  simp [cornerVec, flipAt, hi]

lemma paritySign_flipAt {d : ℕ} (skip : Fin d) (b : Fin d → Bool) :
    paritySign (flipAt skip b) = -paritySign b := by
  unfold paritySign
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ skip),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ skip)]
  have hrest :
      ∏ i ∈ Finset.univ.erase skip, (if flipAt skip b i then (1 : ℝ) else -1) =
      ∏ i ∈ Finset.univ.erase skip, (if b i then (1 : ℝ) else -1) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i ≠ skip := Finset.ne_of_mem_erase hi
    simp [flipAt, hne]
  rw [hrest]
  have hskip : (if flipAt skip b skip then (1 : ℝ) else -1) =
      -(if b skip then (1 : ℝ) else -1) := by
    simp only [flipAt, Function.update_self]
    cases b skip <;> norm_num
  rw [hskip, neg_mul]

lemma junta_parity_sum_zero {d : ℕ} (g : Vec d → ℝ) (skip : Fin d)
    (hskip : ∀ x y : Vec d, (∀ i ≠ skip, x i = y i) → g x = g y) :
    ∑ b : Fin d → Bool, paritySign b * g (cornerVec b) = 0 := by
  have heq :
      ∑ b : Fin d → Bool, paritySign b * g (cornerVec b) =
      ∑ b : Fin d → Bool, paritySign (flipAt skip b) * g (cornerVec (flipAt skip b)) := by
    symm
    exact Equiv.sum_comp (flipAt_involutive skip).toPerm
      (fun b => paritySign b * g (cornerVec b))
  have hneg :
      ∑ b : Fin d → Bool, paritySign (flipAt skip b) * g (cornerVec (flipAt skip b)) =
      -(∑ b : Fin d → Bool, paritySign b * g (cornerVec b)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [paritySign_flipAt skip b, hskip (cornerVec (flipAt skip b)) (cornerVec b)
      (fun i hi => flipAt_ne skip b hi)]
    ring
  linarith

lemma paritySign_sum_zero {d : ℕ} (hd : 0 < d) :
    ∑ b : Fin d → Bool, paritySign b = 0 := by
  have h := junta_parity_sum_zero (fun _ : Vec d => (1 : ℝ)) ⟨0, hd⟩ (fun _ _ _ => rfl)
  simpa using h

lemma orderLt_parity_sum_zero {d : ℕ} {f : Vec d → ℝ} (hf : OrderLtFunction d f) :
    ∑ b : Fin d → Bool, paritySign b * f (cornerVec b) = 0 := by
  rcases hf with ⟨L, g, hskip, hsum⟩
  simp_rw [hsum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  obtain ⟨skip, hs⟩ := hskip l
  exact junta_parity_sum_zero (g l) skip hs

lemma orderLt_add_const {d : ℕ} (hd : 0 < d) {f : Vec d → ℝ} (hf : OrderLtFunction d f) (c : ℝ) :
    OrderLtFunction d (fun x => c + f x) := by
  rcases hf with ⟨L, g, hskip, hsum⟩
  refine ⟨L + 1, Fin.cons (fun _ => c) g, ?_, ?_⟩
  · intro l
    refine Fin.cases ?_ ?_ l
    · exact ⟨⟨0, hd⟩, fun _ _ _ => rfl⟩
    · intro j; exact hskip j
  · intro x
    dsimp only
    rw [Fin.sum_univ_succ, hsum x]
    rfl

/-- If `s : Vec d → ℝ` has interaction order `< d` and equals `2` on every Boolean corner
except possibly the all-ones corner `(1,...,1)`, then `s (1,...,1) = 2` is forced. -/
lemma orderLt_forced_at_ones {d : ℕ} (hd : 0 < d) {s : Vec d → ℝ}
    (hs : OrderLtFunction d s)
    (hother : ∀ b : Fin d → Bool, b ≠ (fun _ => true) → s (cornerVec b) = 2) :
    s (cornerVec (fun _ => true)) = 2 := by
  have htot : ∑ b : Fin d → Bool, paritySign b * (s (cornerVec b) - 2) = 0 := by
    have h1 := orderLt_parity_sum_zero hs
    have h2 := paritySign_sum_zero hd
    calc ∑ b : Fin d → Bool, paritySign b * (s (cornerVec b) - 2)
        = (∑ b : Fin d → Bool, paritySign b * s (cornerVec b)) -
            2 * (∑ b : Fin d → Bool, paritySign b) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro b _; ring
      _ = 0 - 2 * 0 := by rw [h1, h2]
      _ = 0 := by ring
  have hsingle :
      ∑ b : Fin d → Bool, paritySign b * (s (cornerVec b) - 2) =
        paritySign (fun _ : Fin d => true) * (s (cornerVec (fun _ : Fin d => true)) - 2) := by
    apply Finset.sum_eq_single (fun _ : Fin d => true)
    · intro b _ hb
      rw [hother b hb]
      ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsingle, paritySign_true, one_mul] at htot
  linarith

/-! ## Section 2: `SparseDictionary` Policies Have Interaction Order `< d` -/

lemma linearMap_basis_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →ₗ[ℝ] ℝ) (v : ι → ℝ) :
    L v = ∑ i : ι, v i * L (Pi.single i (1 : ℝ)) := by
  have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [map_smul, smul_eq_mul]

lemma observedPrefix_last {d : ℕ} (x : Vec d) :
    observedPrefix (Fin.last d) x = x := by
  funext i
  rfl

lemma sparse_dictionary_policy_orderLt {d r k : ℕ} (hd : 2 ≤ d)
    (G : Dictionary d r) (hG : SparseDictionary d r G) (p : Rule d r k 1) :
    OrderLtFunction d (fun x => policy G p x (Fin.last d) 0) := by
  classical
  -- Decompose `policy G p x (Fin.last d) 0` into `1 + Fintype.card (Feature d r k)` terms
  let M : (Feature d r k → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => p.weight (Fin.last d) f 0
      map_add' := fun u v => by simp
      map_smul' := fun c u => by simp }
  let e := Fintype.equivFin (Feature d r k)
  let N := Fintype.card (Feature d r k)
  refine ⟨N + 1, Fin.cons (fun _ => p.bias (Fin.last d) 0)
    (fun idx x => phi G k (Fin.last d) x (e.symm idx) * M (Pi.single (e.symm idx) 1)), ?_, ?_⟩
  · intro l
    refine Fin.cases ?_ ?_ l
    · exact ⟨⟨0, by omega⟩, fun _ _ _ => rfl⟩
    · intro idx
      rcases hfeat : e.symm idx with i | ⟨a, b⟩
      · -- Raw coordinate `x i`: pick `skip ≠ i` (possible since `2 ≤ d`)
        let skip : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
        have hne : i ≠ skip := by
          intro heq
          have hv : i.val = (i.val + 1) % d := congrArg Fin.val heq
          have hi := i.isLt
          by_cases hlast : i.val + 1 < d
          · rw [Nat.mod_eq_of_lt hlast] at hv; omega
          · have : i.val + 1 = d := by omega
            rw [this, Nat.mod_self] at hv; omega
        refine ⟨skip, fun x y hxy => ?_⟩
        simp only [Fin.cons_succ, hfeat, phi, hxy i hne]
      · -- Generator hinge along `G.direction (Fin.last d) a`: uses `SparseDictionary`
        obtain ⟨skip, hskip⟩ := hG a
        refine ⟨skip, fun x y hxy => ?_⟩
        simp only [Fin.cons_succ, hfeat, phi, hskip x y hxy]
  · intro x
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, policy, Pi.add_apply, observedPrefix_last]
    congr 1
    change M (phi G k (Fin.last d) x) = _
    rw [linearMap_basis_expand M (phi G k (Fin.last d) x)]
    symm
    exact Equiv.sum_comp e.symm
      (fun feat => phi G k (Fin.last d) x feat * M (Pi.single feat 1))

lemma policy_stage0_const {d r k : ℕ} (G : Dictionary d r) (p : Rule d r k 1) (x y : Vec d) :
    policy G p x 0 0 = policy G p y 0 0 := by
  have h := lifted_policy_causal G p x y 0 (fun i hi => by simp at hi)
  exact congrFun h 0

/-! ## Section 3: Exact F3 Tightening & Optimal Values for `bridgeRank1Data d hd` -/

lemma bridge_deviation_eq {d : ℕ} (hd : 0 < d) (w : (bridgeRank1Data d hd).NoiseBlock 1) :
    (bridgeRank1Data d hd).deviation w = w.val 0 := by
  change ((bridgeRank1Data d hd).A 0 + (bridgeRank1Data d hd).B 0) +
    (bridgeRank1Data d hd).E (w.val 0) = w.val 0
  rw [map_zero, map_zero, zero_add, zero_add]
  rfl

lemma bridge_Z_eq_boxND {d : ℕ} (hd : 0 < d) :
    (bridgeRank1Data d hd).Z = boxND d := by
  ext ξ
  constructor
  · rintro ⟨wm, rfl⟩ i
    have hdev : (bridgeRank1Data d hd).deviation wm = wm.val ⟨0, Nat.zero_lt_one⟩ :=
      bridge_deviation_eq hd wm
    rw [hdev]
    exact wm.property ⟨0, Nat.zero_lt_one⟩ i
  · intro hξ
    let wm : (bridgeRank1Data d hd).NoiseBlock 1 := ⟨fun _ => ξ, fun _ i => hξ i⟩
    exact ⟨wm, bridge_deviation_eq hd wm⟩

lemma bridge_nominal_eq {d : ℕ} (hd : 0 < d) (a : (bridgeRank1Data d hd).ControlBlock 1) :
    (bridgeRank1Data d hd).nominal a = fun _ => a.val 0 ⟨0, (bridgeRank1Data d hd).m_pos⟩ := by
  change ((bridgeRank1Data d hd).A 0 + (bridgeRank1Data d hd).B (a.val 0)) +
    (bridgeRank1Data d hd).E 0 = fun _ => a.val 0 ⟨0, (bridgeRank1Data d hd).m_pos⟩
  rw [map_zero, map_zero, zero_add, add_zero]
  rfl

lemma bridge_futureNoiseColumn {d : ℕ} (hd : 0 < d)
    (t : Fin (bridgeRank1Data d hd).q) (j : Fin (bridgeRank1Data d hd).p) :
    (bridgeRank1Data d hd).futureNoiseColumn t j = basisVector j := by
  unfold Data.futureNoiseColumn
  have ht : t.val = 0 := by have := t.isLt; change t.val < 1 at this; omega
  have hexp : (bridgeRank1Data d hd).q - 1 - t.val = 0 := by change 1 - 1 - t.val = 0; omega
  rw [hexp, pow_zero, Module.End.one_apply]
  rfl

lemma bridge_futureRowSupport_pos {d : ℕ} (hd : 0 < d) (i : Fin d) :
    (bridgeRank1Data d hd).futureRowSupport ((bridgeRank1Data d hd).terminalRow i) = 1 := by
  unfold Data.futureRowSupport
  have hcol : ∀ (t : Fin (bridgeRank1Data d hd).q) (j : Fin (bridgeRank1Data d hd).p),
      |(bridgeRank1Data d hd).terminalRow i ((bridgeRank1Data d hd).futureNoiseColumn t j)| =
        |basisVector j i| := by
    intro t j
    rw [bridge_futureNoiseColumn hd t j]
    rfl
  simp_rw [hcol]
  change (1 : ℝ) * ∑ _t : Fin 1, ∑ j : Fin d, |basisVector j i| = 1
  simp only [one_mul, Fin.sum_univ_one]
  rw [Finset.sum_eq_single i]
  · simp [basisVector]
  · intro j _ hji; simp [basisVector, Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma bridge_futureRowSupport_neg {d : ℕ} (hd : 0 < d) (i : Fin d) :
    (bridgeRank1Data d hd).futureRowSupport (-((bridgeRank1Data d hd).terminalRow i)) = 1 := by
  unfold Data.futureRowSupport
  have hcol : ∀ (t : Fin (bridgeRank1Data d hd).q) (j : Fin (bridgeRank1Data d hd).p),
      |(-((bridgeRank1Data d hd).terminalRow i)) ((bridgeRank1Data d hd).futureNoiseColumn t j)| =
        |basisVector j i| := by
    intro t j
    rw [bridge_futureNoiseColumn hd t j]
    change |-((bridgeRank1Data d hd).terminalRow i (basisVector j))| = |basisVector j i|
    rw [abs_neg]
    rfl
  simp_rw [hcol]
  change (1 : ℝ) * ∑ _t : Fin 1, ∑ j : Fin d, |basisVector j i| = 1
  simp only [one_mul, Fin.sum_univ_one]
  rw [Finset.sum_eq_single i]
  · simp [basisVector]
  · intro j _ hji; simp [basisVector, Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma bridge_futureRowSupport_c {d : ℕ} (hd : 0 < d) :
    (bridgeRank1Data d hd).futureRowSupport (bridgeRank1Data d hd).c = (d : ℝ) := by
  unfold Data.futureRowSupport
  have hcol : ∀ (t : Fin (bridgeRank1Data d hd).q) (j : Fin (bridgeRank1Data d hd).p),
      |(bridgeRank1Data d hd).c ((bridgeRank1Data d hd).futureNoiseColumn t j)| =
        |∑ i : Fin d, basisVector j i| := by
    intro t j
    rw [bridge_futureNoiseColumn hd t j]
    rfl
  simp_rw [hcol]
  change (1 : ℝ) * ∑ _t : Fin 1, ∑ j : Fin d, |∑ i : Fin d, basisVector j i| = (d : ℝ)
  simp only [one_mul, Fin.sum_univ_one]
  have hterm : ∀ j : Fin d, |∑ i : Fin d, basisVector j i| = 1 := by
    intro j
    rw [Finset.sum_eq_single j]
    · simp [basisVector]
    · intro i _ hij; simp [basisVector, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp [hterm]

lemma bridge_aroNominalTerminal {d : ℕ} (hd : 0 < d)
    (a : (bridgeRank1Data d hd).ControlBlock 1)
    (y : (bridgeRank1Data d hd).DeviationPolicy)
    (xi : (bridgeRank1Data d hd).Z) (i : Fin d) :
    (bridgeRank1Data d hd).aroNominalTerminal a y xi i =
      a.val 0 ⟨0, (bridgeRank1Data d hd).m_pos⟩ +
        (y.rule xi).val ⟨0, (bridgeRank1Data d hd).q_pos⟩ ⟨0, (bridgeRank1Data d hd).m_pos⟩ + xi.val i := by
  have hnom := bridge_nominal_eq hd a
  unfold Data.aroNominalTerminal Data.expansion
  rw [hnom]
  have hq : (bridgeRank1Data d hd).q = 1 := rfl
  have hA1 : ((bridgeRank1Data d hd).A ^ (bridgeRank1Data d hd).q)
      ((fun _ => a.val 0 ⟨0, (bridgeRank1Data d hd).m_pos⟩) + xi.val) =
      (fun _ => a.val 0 ⟨0, (bridgeRank1Data d hd).m_pos⟩) + xi.val := by
    rw [hq, pow_one]; rfl
  rw [hA1]
  have hsum :
      (∑ t : Fin (bridgeRank1Data d hd).q,
        ((bridgeRank1Data d hd).A ^ ((bridgeRank1Data d hd).q - 1 - t.val))
          ((bridgeRank1Data d hd).B ((y.rule xi).val t) +
            (bridgeRank1Data d hd).E
              ((0 : Block (bridgeRank1Data d hd).q (bridgeRank1Data d hd).p) t))) =
        fun _ => (y.rule xi).val ⟨0, (bridgeRank1Data d hd).q_pos⟩ ⟨0, (bridgeRank1Data d hd).m_pos⟩ := by
    have huniq : Finset.univ = ({⟨0, (bridgeRank1Data d hd).q_pos⟩} : Finset (Fin (bridgeRank1Data d hd).q)) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Fin.ext; have := t.isLt; change t.val < 1 at this; omega
    rw [huniq, Finset.sum_singleton]
    have hexp : (bridgeRank1Data d hd).q - 1 - (⟨0, (bridgeRank1Data d hd).q_pos⟩ : Fin (bridgeRank1Data d hd).q).val = 0 := by
      change 1 - 1 - 0 = 0; omega
    rw [hexp, pow_zero, Module.End.one_apply]
    have he0 : (bridgeRank1Data d hd).E ((0 : Block (bridgeRank1Data d hd).q (bridgeRank1Data d hd).p)
        ⟨0, (bridgeRank1Data d hd).q_pos⟩) = 0 := map_zero _
    rw [he0, add_zero]
    rfl
  rw [hsum]
  change (a.val 0 ⟨0, (bridgeRank1Data d hd).m_pos⟩ + xi.val i) +
    (y.rule xi).val ⟨0, (bridgeRank1Data d hd).q_pos⟩ ⟨0, (bridgeRank1Data d hd).m_pos⟩ = _
  ring

/-- Exact equivalence between `AROBound` for `bridgeRank1Data d hd` and the F3-tightened bounds. -/
lemma bridge_aroBound_iff {d : ℕ} (hd : 0 < d)
    (a : (bridgeRank1Data d hd).ControlBlock 1)
    (y : (bridgeRank1Data d hd).DeviationPolicy) (eta : ℝ) :
    (bridgeRank1Data d hd).AROBound a y eta ↔
      ∀ xi : (bridgeRank1Data d hd).Z,
        (∀ i : Fin d,
          1 ≤ a.val 0 ⟨0, (bridgeRank1Data d hd).m_pos⟩ +
              (y.rule xi).val ⟨0, (bridgeRank1Data d hd).q_pos⟩ ⟨0, (bridgeRank1Data d hd).m_pos⟩ + xi.val i ∧
          a.val 0 ⟨0, (bridgeRank1Data d hd).m_pos⟩ +
              (y.rule xi).val ⟨0, (bridgeRank1Data d hd).q_pos⟩ ⟨0, (bridgeRank1Data d hd).m_pos⟩ + xi.val i ≤ 3) ∧
        (d : ℝ) * (a.val 0 ⟨0, (bridgeRank1Data d hd).m_pos⟩ +
            (y.rule xi).val ⟨0, (bridgeRank1Data d hd).q_pos⟩ ⟨0, (bridgeRank1Data d hd).m_pos⟩) +
          (∑ i : Fin d, xi.val i) + (d : ℝ) ≤ eta := by
  rw [BridgeFormalV3.Proofs.exact_tightening (bridgeRank1Data d hd) a y eta]
  apply forall_congr'
  intro xi
  have hrows :
      (∀ i : Fin d,
        (-((bridgeRank1Data d hd).terminalRow i)) ((bridgeRank1Data d hd).aroNominalTerminal a y xi) +
            (bridgeRank1Data d hd).futureRowSupport (-((bridgeRank1Data d hd).terminalRow i)) ≤
          -(bridgeRank1Data d hd).gmin i ∧
        ((bridgeRank1Data d hd).terminalRow i) ((bridgeRank1Data d hd).aroNominalTerminal a y xi) +
            (bridgeRank1Data d hd).futureRowSupport ((bridgeRank1Data d hd).terminalRow i) ≤
          (bridgeRank1Data d hd).gmax i) ↔
      (∀ i : Fin d,
        1 ≤ a.val 0 ⟨0, (bridgeRank1Data d hd).m_pos⟩ +
            (y.rule xi).val ⟨0, (bridgeRank1Data d hd).q_pos⟩ ⟨0, (bridgeRank1Data d hd).m_pos⟩ + xi.val i ∧
        a.val 0 ⟨0, (bridgeRank1Data d hd).m_pos⟩ +
            (y.rule xi).val ⟨0, (bridgeRank1Data d hd).q_pos⟩ ⟨0, (bridgeRank1Data d hd).m_pos⟩ + xi.val i ≤ 3) := by
    apply forall_congr'; intro i
    rw [bridge_futureRowSupport_neg hd i, bridge_futureRowSupport_pos hd i]
    have ht : (bridgeRank1Data d hd).terminalRow i ((bridgeRank1Data d hd).aroNominalTerminal a y xi) =
        a.val 0 ⟨0, (bridgeRank1Data d hd).m_pos⟩ +
          (y.rule xi).val ⟨0, (bridgeRank1Data d hd).q_pos⟩ ⟨0, (bridgeRank1Data d hd).m_pos⟩ + xi.val i := by
      exact bridge_aroNominalTerminal hd a y xi i
    change (-((bridgeRank1Data d hd).terminalRow i ((bridgeRank1Data d hd).aroNominalTerminal a y xi)) + 1 ≤ -0 ∧
      (bridgeRank1Data d hd).terminalRow i ((bridgeRank1Data d hd).aroNominalTerminal a y xi) + 1 ≤ 4) ↔ _
    rw [ht]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hcost :
      (bridgeRank1Data d hd).c ((bridgeRank1Data d hd).aroNominalTerminal a y xi) +
          (bridgeRank1Data d hd).futureRowSupport (bridgeRank1Data d hd).c ≤ eta ↔
      (d : ℝ) * (a.val 0 ⟨0, (bridgeRank1Data d hd).m_pos⟩ +
          (y.rule xi).val ⟨0, (bridgeRank1Data d hd).q_pos⟩ ⟨0, (bridgeRank1Data d hd).m_pos⟩) +
        (∑ i : Fin d, xi.val i) + (d : ℝ) ≤ eta := by
    rw [bridge_futureRowSupport_c hd]
    have hc : (bridgeRank1Data d hd).c ((bridgeRank1Data d hd).aroNominalTerminal a y xi) =
        (d : ℝ) * (a.val 0 ⟨0, (bridgeRank1Data d hd).m_pos⟩ +
            (y.rule xi).val ⟨0, (bridgeRank1Data d hd).q_pos⟩ ⟨0, (bridgeRank1Data d hd).m_pos⟩) +
          ∑ i : Fin d, xi.val i := by
      set s0 := a.val 0 ⟨0, (bridgeRank1Data d hd).m_pos⟩ +
        (y.rule xi).val ⟨0, (bridgeRank1Data d hd).q_pos⟩ ⟨0, (bridgeRank1Data d hd).m_pos⟩
      have hterm : ∀ i : Fin d,
          (bridgeRank1Data d hd).aroNominalTerminal a y xi i = s0 + xi.val i :=
        fun i => bridge_aroNominalTerminal hd a y xi i
      calc (bridgeRank1Data d hd).c ((bridgeRank1Data d hd).aroNominalTerminal a y xi)
          = ∑ i : Fin d, (bridgeRank1Data d hd).aroNominalTerminal a y xi i := rfl
        _ = ∑ i : Fin d, (s0 + xi.val i) := Finset.sum_congr rfl (fun i _ => hterm i)
        _ = (∑ _i : Fin d, s0) + ∑ i : Fin d, xi.val i := Finset.sum_add_distrib
        _ = (d : ℝ) * s0 + ∑ i : Fin d, xi.val i := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hc]
  exact and_congr hrows hcost

/-- Explicit rank-1 full-support hinge feasibility and `4*d - 2` cost bound on ALL of `[-1, 1]^d`. -/
lemma single_hinge_bridge_feasible_and_cost {d : ℕ} (hd : 2 ≤ d) (x : Vec d) (hx : x ∈ boxND d) :
    let h := max (0 : ℝ) ((∑ i : Fin d, x i) - ((d : ℝ) - 2))
    (-1 ≤ (1 - h) ∧ (1 - h) ≤ 1) ∧
    (∀ i : Fin d, 1 ≤ 1 + (1 - h) + x i ∧ 1 + (1 - h) + x i ≤ 3) ∧
    (d : ℝ) * (1 + (1 - h)) + (∑ i : Fin d, x i) + (d : ℝ) ≤ 4 * (d : ℝ) - 2 := by
  intro h
  have hsum_le : ∑ i : Fin d, x i ≤ (d : ℝ) := by
    calc ∑ i : Fin d, x i ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hx i).2)
      _ = (d : ℝ) := by simp
  have hh0 : 0 ≤ h := le_max_left _ _
  have hh2 : h ≤ 2 := max_le (by norm_num) (by linarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · intro i
    have hxi := hx i
    have hrest : ∑ j ∈ Finset.univ.erase i, x j ≤ (d : ℝ) - 1 := by
      calc ∑ j ∈ Finset.univ.erase i, x j
          ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := Finset.sum_le_sum (fun j _ => (hx j).2)
        _ = ((Finset.univ.erase i).card : ℝ) := by simp
        _ = (d : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          have : (1 : ℕ) ≤ d := by omega
          rw [Nat.cast_sub this]; simp
    have hsplit : ∑ j : Fin d, x j = x i + ∑ j ∈ Finset.univ.erase i, x j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hle : h ≤ 1 + x i := by
      apply max_le
      · linarith [hxi.1]
      · linarith
    exact ⟨by linarith, by linarith [hxi.2]⟩
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    rcases le_or_gt (∑ i : Fin d, x i) ((d : ℝ) - 2) with hle | hgt
    · have hh : h = 0 := max_eq_left (by linarith)
      rw [hh]; linarith
    · have hh : h = (∑ i : Fin d, x i) - ((d : ℝ) - 2) := max_eq_right (by linarith)
      rw [hh]
      have hprod : 0 ≤ ((d : ℝ) - 1) * ((∑ i : Fin d, x i) - ((d : ℝ) - 2)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith

/-- Single-corner lower bound: EVERY feasible policy on `boxND d` (`d ≥ 2`) has cost `≥ 4*d - 2`. -/
lemma bridge_universal_lower {d : ℕ} (hd : 2 ≤ d) (a b0 : ℝ) (eta : ℝ)
    (v0 : Vec d) (hv0 : v0 = fun i => if i.val = 0 then -1 else 1)
    (hrow0 : 1 ≤ a + b0 + v0 ⟨0, by omega⟩)
    (hcost : (d : ℝ) * (a + b0) + (∑ i : Fin d, v0 i) + (d : ℝ) ≤ eta) :
    4 * (d : ℝ) - 2 ≤ eta := by
  have hv0_0 : v0 ⟨0, by omega⟩ = -1 := by simp [hv0]
  have hs : 2 ≤ a + b0 := by linarith
  have hsum : ∑ i : Fin d, v0 i = (d : ℝ) - 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
    rw [hv0_0]
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), v0 i = (d : ℝ) - 1 := by
      have heq : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), v0 i = 1 := by
        intro i hi
        have hne : i ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hi
        have hval : i.val ≠ 0 := fun h0 => hne (Fin.ext h0)
        simp [hv0, hval]
      rw [Finset.sum_congr rfl heq]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have : (1 : ℕ) ≤ d := by omega
      rw [Nat.cast_sub this]; simp
    rw [hrest]; ring
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith

/-- Core parity-barrier lemma: any feasible `(a, f)` on `boxND d` with `OrderLtFunction d f`
must satisfy `4 * d ≤ eta`. -/
lemma bridge_orderLt_lower {d : ℕ} (hd : 2 ≤ d) (a : ℝ) (f : Vec d → ℝ) (eta : ℝ)
    (ha : -1 ≤ a ∧ a ≤ 1)
    (hf_ord : OrderLtFunction d f)
    (hf_bd : ∀ x ∈ boxND d, -1 ≤ f x ∧ f x ≤ 1)
    (hrows : ∀ x ∈ boxND d, ∀ i : Fin d, 1 ≤ a + f x + x i ∧ a + f x + x i ≤ 3)
    (hcost : ∀ x ∈ boxND d, (d : ℝ) * (a + f x) + (∑ i : Fin d, x i) + (d : ℝ) ≤ eta) :
    4 * (d : ℝ) ≤ eta := by
  have hd0 : 0 < d := by omega
  let s : Vec d → ℝ := fun x => a + f x
  have hs_ord : OrderLtFunction d s := orderLt_add_const hd0 hf_ord a
  have hs_other : ∀ b : Fin d → Bool, b ≠ (fun _ => true) → s (cornerVec b) = 2 := by
    intro b hb
    have hex : ∃ i : Fin d, b i = false := by
      by_contra hall
      push Not at hall
      apply hb
      funext i
      cases hbi : b i
      · exact absurd hbi (hall i)
      · rfl
    obtain ⟨i0, hi0⟩ := hex
    have hmem := cornerVec_mem_boxND b
    have hlow := (hrows (cornerVec b) hmem i0).1
    have hval : cornerVec b i0 = -1 := by simp [cornerVec, hi0]
    have hfb := (hf_bd (cornerVec b) hmem).2
    dsimp [s]
    linarith
  have hs1 : s (cornerVec (fun _ => true)) = 2 := orderLt_forced_at_ones hd0 hs_ord hs_other
  have h1_mem : cornerVec (fun _ => true) ∈ boxND d := cornerVec_mem_boxND _
  have hc1 := hcost (cornerVec (fun _ => true)) h1_mem
  have hsum1 : ∑ i : Fin d, cornerVec (fun _ => true) i = (d : ℝ) := by
    simp [cornerVec]
  dsimp [s] at hs1
  rw [hs1, hsum1] at hc1
  linarith

/-! ## Section 4: Assembly of Part I -/

/-- Exact constructive proof of Part I of `Challenge.p7_o8_causal_lifting_collapse_and_multistage_gap`. -/
theorem part1_p7_sparsity_collapse :
    ∀ (d : ℕ) (hd : 2 ≤ d),
      let hd0 : 0 < d := by omega
      let D := bridgeRank1Data d hd0
      (sInf D.aroLevels = 4 * (d : ℝ) - 2 ∧
       (4 * (d : ℝ) - 2) ∈ D.aroLevels ∧
       sInf D.sourceLevels = 4 * (d : ℝ) - 2 ∧
       sInf (openLoopLevels D) = 4 * (d : ℝ) ∧
       (4 * (d : ℝ)) ∈ openLoopLevels D) ∧
      (∀ (a : D.ControlBlock D.r) (y : D.DeviationPolicy) (eta : ℝ),
        D.AROBound a y eta →
        (∃ f : Vec d → ℝ, OrderLtFunction d f ∧
          ∀ xi : D.Z, (y.rule xi).val ⟨0, D.q_pos⟩ ⟨0, D.m_pos⟩ = f xi.val) →
        4 * (d : ℝ) ≤ eta) ∧
      (∀ (r k : ℕ) (G : Dictionary d r),
        SparseDictionary d r G →
        ∀ eta ∈ levels G k (boxND d) (bridgeOk d) (bridgeCost d), 4 * (d : ℝ) ≤ eta) ∧
      (sInf (levels (fullSumDict d) 0 (boxND d) (bridgeOk d) (bridgeCost d)) = 4 * (d : ℝ) ∧
       sInf (levels (fullSumDict d) 1 (boxND d) (bridgeOk d) (bridgeCost d)) = 4 * (d : ℝ) - 2 ∧
       (4 * (d : ℝ) - 2) ∈ levels (fullSumDict d) 1 (boxND d) (bridgeOk d) (bridgeCost d)) := by
  intro d hd
  have hd0 : 0 < d := by omega
  let D := bridgeRank1Data d hd0
  -- Helper: corner v0 = (-1, 1, ..., 1) ∈ boxND d
  let v0 : Vec d := fun i => if i.val = 0 then -1 else 1
  have hv0_mem : v0 ∈ boxND d := by
    intro i; dsimp [v0]; split_ifs <;> norm_num
  have hv0_Z : v0 ∈ D.Z := by rw [bridge_Z_eq_boxND hd0]; exact hv0_mem
  -- Helper: a1 = const 1 in D.ControlBlock 1
  let a1 : D.ControlBlock 1 := ⟨fun _ _ => 1, fun _ _ => by simp [D, bridgeRank1Data]⟩
  -- I.a.1: (4*d - 2) ∈ D.aroLevels via continuous single-hinge rule
  have h4d2_mem : (4 * (d : ℝ) - 2) ∈ D.aroLevels := by
    let bVal : D.Z → ℝ := fun xi =>
      1 - max (0 : ℝ) ((∑ i : Fin d, xi.val i) - ((d : ℝ) - 2))
    have hb_bd : ∀ xi : D.Z, -1 ≤ bVal xi ∧ bVal xi ≤ 1 := by
      intro xi
      have hxi : xi.val ∈ boxND d := by rw [← bridge_Z_eq_boxND hd0]; exact xi.property
      exact (single_hinge_bridge_feasible_and_cost hd xi.val hxi).1
    let yRule : D.Z → D.ControlBlock 1 := fun xi =>
      ⟨fun _ _ => bVal xi, fun _ _ => hb_bd xi⟩
    have hy_cont : Continuous bVal := by
      unfold bVal
      refine continuous_const.sub (continuous_const.max ?_)
      exact (continuous_finsetSum _ (fun i _ => (continuous_apply i).comp continuous_subtype_val)).sub
        continuous_const
    have hy_meas : Measurable yRule := by
      refine Continuous.measurable ?_
      exact Continuous.subtype_mk (continuous_pi fun _ => continuous_pi fun _ => hy_cont) _
    let yPol : D.DeviationPolicy := ⟨yRule, hy_meas⟩
    refine ⟨a1, yPol, (bridge_aroBound_iff hd0 a1 yPol (4 * (d : ℝ) - 2)).mpr ?_⟩
    intro xi
    have hxi : xi.val ∈ boxND d := by rw [← bridge_Z_eq_boxND hd0]; exact xi.property
    have hsc := single_hinge_bridge_feasible_and_cost hd xi.val hxi
    exact ⟨hsc.2.1, hsc.2.2⟩
  -- I.a.2: Universal lower bound 4*d - 2 ≤ eta for all eta ∈ D.aroLevels
  have haro_lb : ∀ eta ∈ D.aroLevels, 4 * (d : ℝ) - 2 ≤ eta := by
    rintro eta ⟨a, y, hy⟩
    have ht := (bridge_aroBound_iff hd0 a y eta).mp hy ⟨v0, hv0_Z⟩
    exact bridge_universal_lower hd (a.val ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
      ((y.rule ⟨v0, hv0_Z⟩).val ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩) eta v0 rfl
      (ht.1 ⟨0, hd0⟩).1 ht.2
  have hsInf_aro : sInf D.aroLevels = 4 * (d : ℝ) - 2 :=
    le_antisymm (csInf_le ⟨4 * (d : ℝ) - 2, haro_lb⟩ h4d2_mem)
      (le_csInf ⟨_, h4d2_mem⟩ haro_lb)
  have hsInf_src : sInf D.sourceLevels = 4 * (d : ℝ) - 2 := by
    rw [BridgeFormalV2.Proofs.epigraph_equality D]; exact hsInf_aro
  -- I.b: Order-(d-1) obstruction inside BridgeFormalV2.Data
  have hpart_Ib : ∀ (a : D.ControlBlock D.r) (y : D.DeviationPolicy) (eta : ℝ),
      D.AROBound a y eta →
      (∃ f : Vec d → ℝ, OrderLtFunction d f ∧
        ∀ xi : D.Z, (y.rule xi).val ⟨0, D.q_pos⟩ ⟨0, D.m_pos⟩ = f xi.val) →
      4 * (d : ℝ) ≤ eta := by
    intro a y eta hbound ⟨f, hf_ord, hf_eq⟩
    have ht := (bridge_aroBound_iff hd0 a y eta).mp hbound
    refine bridge_orderLt_lower hd (a.val ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩) f eta
      (a.property ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩) hf_ord ?_ ?_ ?_
    · intro x hx
      have hxZ : x ∈ D.Z := by rw [bridge_Z_eq_boxND hd0]; exact hx
      have heq : f x = (y.rule ⟨x, hxZ⟩).val ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ :=
        (hf_eq ⟨x, hxZ⟩).symm
      rw [heq]; exact (y.rule ⟨x, hxZ⟩).property ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
    · intro x hx i
      have hxZ : x ∈ D.Z := by rw [bridge_Z_eq_boxND hd0]; exact hx
      have heq : f x = (y.rule ⟨x, hxZ⟩).val ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ :=
        (hf_eq ⟨x, hxZ⟩).symm
      rw [heq]; exact (ht ⟨x, hxZ⟩).1 i
    · intro x hx
      have hxZ : x ∈ D.Z := by rw [bridge_Z_eq_boxND hd0]; exact hx
      have heq : f x = (y.rule ⟨x, hxZ⟩).val ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ :=
        (hf_eq ⟨x, hxZ⟩).symm
      rw [heq]; exact (ht ⟨x, hxZ⟩).2
  -- I.a.3: Open-loop value = 4*d
  have h4d_ol : (4 * (d : ℝ)) ∈ openLoopLevels D := by
    refine ⟨a1, a1, (bridge_aroBound_iff hd0 a1 (constPolicy D a1) (4 * (d : ℝ))).mpr ?_⟩
    intro xi
    have hxi : xi.val ∈ boxND d := by rw [← bridge_Z_eq_boxND hd0]; exact xi.property
    constructor
    · intro i
      have hi := hxi i
      change 1 ≤ (1 : ℝ) + 1 + xi.val i ∧ (1 : ℝ) + 1 + xi.val i ≤ 3
      exact ⟨by linarith, by linarith⟩
    · change (d : ℝ) * ((1 : ℝ) + 1) + (∑ i : Fin d, xi.val i) + (d : ℝ) ≤ 4 * (d : ℝ)
      have hsum : ∑ i : Fin d, xi.val i ≤ (d : ℝ) := by
        calc ∑ i : Fin d, xi.val i ≤ ∑ _i : Fin d, (1 : ℝ) :=
              Finset.sum_le_sum (fun i _ => (hxi i).2)
          _ = (d : ℝ) := by simp
      linarith
  have hol_lb : ∀ eta ∈ openLoopLevels D, 4 * (d : ℝ) ≤ eta := by
    rintro eta ⟨a, b, hb⟩
    apply hpart_Ib a (constPolicy D b) eta hb
    refine ⟨fun _ => b.val ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩,
      ⟨1, fun _ _ => b.val ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩,
        fun _ => ⟨⟨0, hd0⟩, fun _ _ _ => rfl⟩,
        fun _ => by simp⟩,
      fun _ => rfl⟩
  have hsInf_ol : sInf (openLoopLevels D) = 4 * (d : ℝ) :=
    le_antisymm (csInf_le ⟨4 * (d : ℝ), hol_lb⟩ h4d_ol) (le_csInf ⟨_, h4d_ol⟩ hol_lb)
  -- I.c: Every (d-1)-sparse P7GeneratorHierarchy.Dictionary is trapped at 4*d
  have hpart_Ic : ∀ (r k : ℕ) (G : Dictionary d r),
      SparseDictionary d r G →
      ∀ eta ∈ levels G k (boxND d) (bridgeOk d) (bridgeCost d), 4 * (d : ℝ) ≤ eta := by
    rintro r k G hG eta ⟨p, hp⟩
    let a0 : ℝ := policy G p 0 0 0
    have hconst : ∀ x : Vec d, policy G p x 0 0 = a0 := fun x => policy_stage0_const G p x 0
    have h0_mem : (0 : Vec d) ∈ boxND d := fun _ => by norm_num
    refine bridge_orderLt_lower hd a0 (fun x => policy G p x (Fin.last d) 0) eta
      (hp 0 h0_mem).1.1 (sparse_dictionary_policy_orderLt hd G hG p) ?_ ?_ ?_
    · intro x hx; exact (hp x hx).1.2.1
    · intro x hx i
      have := (hp x hx).1.2.2 i
      rwa [hconst x] at this
    · intro x hx
      have := (hp x hx).2
      unfold bridgeCost at this
      rwa [hconst x] at this
  -- I.d: fullSumDict d at k = 0 gives 4*d, at k = 1 gives 4*d - 2
  have hfull_k0_mem : (4 * (d : ℝ)) ∈
      levels (fullSumDict d) 0 (boxND d) (bridgeOk d) (bridgeCost d) := by
    let p0 : Rule d 1 0 1 := ⟨fun _ _ => 1, fun _ => 0⟩
    refine ⟨p0, fun x hx => ?_⟩
    have hp0 : ∀ j, policy (fullSumDict d) p0 x j 0 = 1 := fun j => by
      simp [policy, p0]
    refine ⟨⟨⟨by rw [hp0]; norm_num, by rw [hp0]⟩,
      ⟨by rw [hp0]; norm_num, by rw [hp0]⟩, fun i => ?_⟩, ?_⟩
    · rw [hp0, hp0]; have hi := hx i; exact ⟨by linarith, by linarith⟩
    · unfold bridgeCost
      rw [hp0, hp0]
      have hsum : ∑ i : Fin d, x i ≤ (d : ℝ) := by
        calc ∑ i : Fin d, x i ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hx i).2)
          _ = (d : ℝ) := by simp
      linarith
  have hfull_k0_lb : ∀ eta ∈ levels (fullSumDict d) 0 (boxND d) (bridgeOk d) (bridgeCost d),
      4 * (d : ℝ) ≤ eta := by
    rintro eta ⟨p, hp⟩
    -- At k = 0, no hinges exist, so `policy G p x (Fin.last d) 0` is affine (hence OrderLtFunction d)!
    let a0 : ℝ := policy (fullSumDict d) p 0 0 0
    have hconst : ∀ x : Vec d, policy (fullSumDict d) p x 0 0 = a0 :=
      fun x => policy_stage0_const (fullSumDict d) p x 0
    have h0_mem : (0 : Vec d) ∈ boxND d := fun _ => by norm_num
    have hord : OrderLtFunction d (fun x => policy (fullSumDict d) p x (Fin.last d) 0) := by
      -- Build a 0-direction sparse dictionary to reuse `sparse_dictionary_policy_orderLt`
      let G0 : Dictionary d 0 := ⟨fun _ a => Fin.elim0 a, fun _ a => Fin.elim0 a⟩
      have hG0 : SparseDictionary d 0 G0 := fun a => Fin.elim0 a
      let liftMap : (j : Fin (d + 1)) → (Feature j.val 0 0 → ℝ) →ₗ[ℝ] (Feature j.val 1 0 → ℝ) :=
        fun j =>
          { toFun := fun f feat =>
              match feat with
              | .inl i => f (.inl i)
              | .inr (_, b) => Fin.elim0 b
            map_add' := fun u v => by funext feat; cases feat with | inl i => rfl | inr ab => exact Fin.elim0 ab.2
            map_smul' := fun c u => by funext feat; cases feat with | inl i => rfl | inr ab => exact Fin.elim0 ab.2 }
      let p0 : Rule d 0 0 1 := ⟨p.bias, fun j => (p.weight j).comp (liftMap j)⟩
      have heq : (fun x => policy (fullSumDict d) p x (Fin.last d) 0) =
          (fun x => policy G0 p0 x (Fin.last d) 0) := by
        funext x
        change p.bias (Fin.last d) 0 + p.weight (Fin.last d) _ 0 =
          p.bias (Fin.last d) 0 + p.weight (Fin.last d) _ 0
        have hphi :
            phi (fullSumDict d) 0 (Fin.last d) (observedPrefix (Fin.last d) x) =
              liftMap (Fin.last d) (phi G0 0 (Fin.last d) (observedPrefix (Fin.last d) x)) := by
          funext feat
          cases feat with
          | inl i => rfl
          | inr ab => exact Fin.elim0 ab.2
        rw [hphi]
      rw [heq]
      exact sparse_dictionary_policy_orderLt hd G0 hG0 p0
    refine bridge_orderLt_lower hd a0 (fun x => policy (fullSumDict d) p x (Fin.last d) 0) eta
      (hp 0 h0_mem).1.1 hord (fun x hx => (hp x hx).1.2.1) ?_ ?_
    · intro x hx i; have := (hp x hx).1.2.2 i; rwa [hconst x] at this
    · intro x hx; have := (hp x hx).2; unfold bridgeCost at this; rwa [hconst x] at this
  have hsInf_k0 : sInf (levels (fullSumDict d) 0 (boxND d) (bridgeOk d) (bridgeCost d)) = 4 * (d : ℝ) :=
    le_antisymm (csInf_le ⟨4 * (d : ℝ), hfull_k0_lb⟩ hfull_k0_mem)
      (le_csInf ⟨_, hfull_k0_mem⟩ hfull_k0_lb)
  have hfull_k1_mem : (4 * (d : ℝ) - 2) ∈
      levels (fullSumDict d) 1 (boxND d) (bridgeOk d) (bridgeCost d) := by
    let wMap : (j : Fin (d + 1)) → (Feature j.val 1 1 → ℝ) →ₗ[ℝ] Vec 1 := fun j =>
      if j = Fin.last d then
        { toFun := fun f _ => -f (.inr (0, 0))
          map_add' := fun u v => by funext _; simp; ring
          map_smul' := fun c u => by funext _; simp }
      else 0
    let p1 : Rule d 1 1 1 := ⟨fun _ _ => 1, wMap⟩
    refine ⟨p1, fun x hx => ?_⟩
    have h0_ne : (0 : Fin (d + 1)) ≠ Fin.last d := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv; omega
    have hpol0 : policy (fullSumDict d) p1 x 0 0 = 1 := by
      simp only [policy, p1, wMap, h0_ne, ↓reduceIte, Pi.add_apply, LinearMap.zero_apply,
        Pi.zero_apply, add_zero]
    have hpold : policy (fullSumDict d) p1 x (Fin.last d) 0 =
        1 - max (0 : ℝ) ((∑ i : Fin d, x i) - ((d : ℝ) - 2)) := by
      simp [policy, p1, wMap, phi, fullSumDict, observedPrefix_last, sub_eq_add_neg]
    have hsc := single_hinge_bridge_feasible_and_cost hd x hx
    refine ⟨⟨⟨by rw [hpol0]; norm_num, by rw [hpol0]⟩,
      by rw [hpold]; exact hsc.1,
      fun i => by rw [hpol0, hpold]; exact hsc.2.1 i⟩, ?_⟩
    unfold bridgeCost
    rw [hpol0, hpold]
    exact hsc.2.2
  have hfull_k1_lb : ∀ eta ∈ levels (fullSumDict d) 1 (boxND d) (bridgeOk d) (bridgeCost d),
      4 * (d : ℝ) - 2 ≤ eta := by
    rintro eta ⟨p, hp⟩
    have hv := hp v0 hv0_mem
    exact bridge_universal_lower hd (policy (fullSumDict d) p v0 0 0)
      (policy (fullSumDict d) p v0 (Fin.last d) 0) eta v0 rfl
      (hv.1.2.2 ⟨0, hd0⟩).1 hv.2
  have hsInf_k1 : sInf (levels (fullSumDict d) 1 (boxND d) (bridgeOk d) (bridgeCost d)) =
      4 * (d : ℝ) - 2 :=
    le_antisymm (csInf_le ⟨4 * (d : ℝ) - 2, hfull_k1_lb⟩ hfull_k1_mem)
      (le_csInf ⟨_, hfull_k1_mem⟩ hfull_k1_lb)
  exact ⟨⟨hsInf_aro, h4d2_mem, hsInf_src, hsInf_ol, h4d_ol⟩,
    hpart_Ib, hpart_Ic, ⟨hsInf_k0, hsInf_k1, hfull_k1_mem⟩⟩

end Solution.BridgeParityCollapse
