import Library.GrainOfTruth.Paper1.Games.FiniteGames
import Library.GrainOfTruth.Paper2.H4MeasurePrior
import Library.GrainOfTruth.Paper3.ApproxBoundary
import Library.GrainOfTruth.Paper3.OracleMismatchImpossibility
import Library.GrainOfTruth.Paper3.RationalMetaGoT

namespace GrainOfTruth.Games.ZeroSumGen

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ApproxBoundary

/-- Myopic stage exploiter for any `G : RewardableZeroCounterGame m n`: picks a column capping
Player 1's immediate expected stage payoff at `≤ G.stageCap`. -/
noncomputable def stageExploiter {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (π₁ : Policy (Fin m) (Fin n)) (h : History (Fin m) (Fin n)) : Fin n :=
  Classical.choose (G.stageCap_bound (π₁ h))

/-- Pure row achieving at least `pureFloor` against opponent column `b`. -/
noncomputable def bestRow {m n : ℕ} (G : RewardableZeroCounterGame m n)
    {pureFloor : ℝ} (hpf : ∀ b : Fin n, ∃ a : Fin m, pureFloor ≤ (G.payoff a b : ℝ))
    (b : Fin n) : Fin m :=
  Classical.choose (hpf b)

/-- Coordinate map from Player 1's `m × n` history `(a, (b, r))` to Player 2's `n × m` zero-sum
history `(b, (a, 1 - r))`. -/
def toP2Gen {m n : ℕ} (h : History (Fin m) (Fin n)) : History (Fin n) (Fin m) :=
  h.map fun x => (x.2.observation, ⟨x.1, 1 - x.2.reward⟩)

/-- Inverse coordinate map `(b, (a, r')) ↦ (a, (b, 1 - r'))`. -/
def fromP2Gen {m n : ℕ} (g : History (Fin n) (Fin m)) : History (Fin m) (Fin n) :=
  g.map fun x => (x.2.observation, ⟨x.1, 1 - x.2.reward⟩)

/-- View Player 1's policy `π₁` as a `FiniteOpponentSemimeasure n m` in Player 2's coordinates. -/
noncomputable def p1AsOppGen {m n : ℕ} (π₁ : Policy (Fin m) (Fin n)) :
    FiniteOpponentSemimeasure n m where
  moveMass g a := π₁ (fromP2Gen g) a
  mass_le_one g := by
    have h1 : (∑ a : Fin m, π₁ (fromP2Gen g) a) = 1 := by
      simpa [tsum_fintype] using (π₁ (fromP2Gen g)).tsum_coe
    exact h1.le

/-- Prior `P` dominates pure opponent `opp` with constant `w > 0` on all `opp`-consistent
histories in game `G`. -/
def DominatesPureGame {m n : ℕ} {Index : Type} (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (opp : History (Fin m) (Fin n) → Fin n)
    (w : ℝ≥0∞) : Prop :=
  0 < w ∧ ∀ h : History (Fin m) (Fin n),
    G.historyMass (ofPureOpponent opp) h = 1 → w ≤ G.evidence P h

/-- Multiplicative dominance of an arbitrary opponent kernel `ν` by prior `P` with constant `w > 0`
in game `G`. -/
def DominatesKernelGame {m n : ℕ} {Index : Type} (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (ν : FiniteOpponentSemimeasure m n)
    (w : ℝ≥0∞) : Prop :=
  0 < w ∧ ∀ h : History (Fin m) (Fin n),
    w * G.historyMass ν h ≤ G.evidence P h

/-- On-path `ε`-Bayes-optimality in game `G`: `π` is `ε`-optimal at every `π`-reachable
positive-evidence history. -/
def EpsOptimalOnPathGame {m n : ℕ} {Index : Type} (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (δ ε : ℝ) (π : Policy (Fin m) (Fin n)) : Prop :=
  ∀ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
    0 < π.historyMass h → 0 < G.evidence P h →
      G.normalizedValue P ρ δ h ≤ G.normalizedValue P π δ h + ε

/-- Paper 3 M2 (`ZEROSUMGEN`): Quantitative game-invariant (`Δ := pureFloor - vStar`) GoT collapse
and pure-opponent mutual-GoT impossibility for general finite `RewardableZeroCounterGame m n`:
1. (1a — Persistent `γ < Δ` Nash failure) Against `stageExploiter G π₁`, Player 1 earns
   `≤ G.stageCap` while `bestRow` earns `≥ pureFloor`.
2. (1b — Quantitative `δ`-free GoT collapse, `ε < Δ`, explicit round bound with `m^L`)
   For every measure prior `P₁` dominating `stageExploiter G π₁` with weight `w > 0`, every
   `δ ∈ [0, 1)`, `ε ∈ [0, Δ)`, and `L ≥ 1` with `δ ^ L ≤ (Δ - ε) / 4`, there exist a
   positive-evidence history `h` of length `< (⌊log(1/w) / ((Δ - ε)/(8 m^L))⌋ + 1) * L`
   and a deviating policy `ρ` beating `π₁` by strictly more than `ε`.
3. (1c — On-policy `π₁`-reachable GoT collapse, `ε < (1 - δ) * Δ`) Given a mixed security strategy
   `p_sec` guaranteeing `≥ G.stageCap`, for every `ε ∈ [0, (1 - δ) * Δ)`, there exist a
   `π₁`-reachable positive-evidence history `h` and `ρ` beating `π₁` by strictly more than `ε`.
4. (Part 2 — General `m × n` rational-vs-rational pure-opponent mutual-GoT impossibility)
   Given paired zero-sum transpose `G₂` (`G₂.payoff b a = 1 - G.payoff a b`), mixed security
   strategies `p_sec` (`≥ vStar`) and `q_sec` (`≥ 1 - vStar`), `pureFloor > vStar`, common
   `δ ∈ [0, 1)`, `ε₁ + ε₂ < (1 - δ) * (pureFloor - vStar)`, on-path `ε₁`-optimal `π₁`, and pure
   on-path `ε₂`-optimal `π₂`, mutual kernel dominance is impossible. -/
def ZeroSumGenStatement : Prop :=
  (∀ (m n : ℕ) [NeZero m] [NeZero n] (G : RewardableZeroCounterGame m n)
    (pureFloor : ℝ) (hpf : ∀ b : Fin n, ∃ a : Fin m, pureFloor ≤ (G.payoff a b : ℝ))
    (π₁ : Policy (Fin m) (Fin n)) (h : History (Fin m) (Fin n)) (δ : ℝ),
    0 ≤ δ → δ < 1 →
    G.historyMass (ofPureOpponent (stageExploiter G π₁)) h = 1 →
    G.normalizedValue (pointPriorOf (ofPureOpponent (stageExploiter G π₁))) π₁ δ h ≤ G.stageCap ∧
    pureFloor ≤ G.normalizedValue (pointPriorOf (ofPureOpponent (stageExploiter G π₁)))
      (fun u => PMF.pure (bestRow G hpf (stageExploiter G π₁ u))) δ h) ∧
  (∀ (m n : ℕ) [NeZero m] [NeZero n] (G : RewardableZeroCounterGame m n)
    (pureFloor : ℝ) (_hpf : ∀ b : Fin n, ∃ a : Fin m, pureFloor ≤ (G.payoff a b : ℝ))
    (Index : Type) (P₁ : FiniteSemimeasurePrior m n Index)
    (π₁ : Policy (Fin m) (Fin n)) (δ ε : ℝ) (w : ℝ≥0∞) (L : ℕ),
    0 < pureFloor - G.stageCap →
    (∀ i, IsMeasureKernel (P₁.kernel i)) →
    0 ≤ δ → δ < 1 → 0 ≤ ε → ε < pureFloor - G.stageCap →
    DominatesPureGame G P₁ (stageExploiter G π₁) w →
    0 < L → δ ^ L ≤ ((pureFloor - G.stageCap) - ε) / 4 →
    ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
      h.length <
        (Nat.floor (Real.log (1 / w.toReal) /
          (((pureFloor - G.stageCap) - ε) / (8 * (m : ℝ) ^ L))) + 1) * L ∧
      0 < G.evidence P₁ h ∧
      G.normalizedValue P₁ π₁ δ h + ε < G.normalizedValue P₁ ρ δ h) ∧
  (∀ (m n : ℕ) [NeZero m] [NeZero n] (G : RewardableZeroCounterGame m n)
    (pureFloor : ℝ) (_hpf : ∀ b : Fin n, ∃ a : Fin m, pureFloor ≤ (G.payoff a b : ℝ))
    (p_sec : PMF (Fin m))
    (Index : Type) (P₁ : FiniteSemimeasurePrior m n Index)
    (π₁ : Policy (Fin m) (Fin n)) (δ ε : ℝ) (w : ℝ≥0∞),
    0 < pureFloor - G.stageCap →
    (∀ b : Fin n, G.stageCap ≤ ∑ a : Fin m, (p_sec a).toReal * (G.payoff a b : ℝ)) →
    (∀ i, IsMeasureKernel (P₁.kernel i)) →
    0 ≤ δ → δ < 1 → 0 ≤ ε → ε < (1 - δ) * (pureFloor - G.stageCap) →
    DominatesPureGame G P₁ (stageExploiter G π₁) w →
    ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
      0 < π₁.historyMass h ∧
      0 < G.evidence P₁ h ∧
      G.normalizedValue P₁ π₁ δ h + ε < G.normalizedValue P₁ ρ δ h) ∧
  (∀ (m n : ℕ) [NeZero m] [NeZero n]
    (G : RewardableZeroCounterGame m n) (G₂ : RewardableZeroCounterGame n m)
    (vStar pureFloor : ℝ)
    (Index₁ Index₂ : Type)
    (P₁ : FiniteSemimeasurePrior m n Index₁) (P₂ : FiniteSemimeasurePrior n m Index₂)
    (δ ε₁ ε₂ : ℝ) (π₁ : Policy (Fin m) (Fin n))
    (π₂ : History (Fin n) (Fin m) → Fin n) (w₁ w₂ : ℝ≥0∞),
    (∀ a b, G₂.payoff b a = 1 - G.payoff a b) →
    (∃ p_sec : PMF (Fin m), ∀ b : Fin n, vStar ≤ ∑ a : Fin m, (p_sec a).toReal * (G.payoff a b : ℝ)) →
    (∃ q_sec : PMF (Fin n), ∀ a : Fin m, 1 - vStar ≤ ∑ b : Fin n, (q_sec b).toReal * (G₂.payoff b a : ℝ)) →
    (∀ b : Fin n, ∃ a : Fin m, pureFloor ≤ (G.payoff a b : ℝ)) →
    0 < pureFloor - vStar →
    (∀ i, IsMeasureKernel (P₁.kernel i)) →
    (∀ j, IsMeasureKernel (P₂.kernel j)) →
    0 ≤ δ → δ < 1 → 0 ≤ ε₁ → 0 ≤ ε₂ → ε₁ + ε₂ < (1 - δ) * (pureFloor - vStar) →
    EpsOptimalOnPathGame G P₁ δ ε₁ π₁ →
    EpsOptimalOnPathGame G₂ P₂ δ ε₂ (fun g => PMF.pure (π₂ g)) →
    ¬ (DominatesKernelGame G P₁ (ofPureOpponent (fun h => π₂ (toP2Gen h))) w₁ ∧
       DominatesKernelGame G₂ P₂ (p1AsOppGen π₁) w₂))

namespace Proof

open RewardableZeroCounterGame Filter
open scoped Topology
open GrainOfTruth.Games.ApproxBoundary.Proof

variable {m n : ℕ} {I : Type}
local notation "Hist" => History (Fin m) (Fin n)
local notation "Pol" => Policy (Fin m) (Fin n)
variable {G : RewardableZeroCounterGame m n} {P : FiniteSemimeasurePrior m n I}
local notation "V" => normalizedValue
local notation "q" => predictReal
local notation "e" => evidenceReal

noncomputable def avg {A : Type*} [Fintype A] (p f : A → ℝ) : ℝ := ∑ a, p a * f a

theorem avg_const {A : Type*} [Fintype A] {p : A → ℝ} (hp : ∑ a, p a = 1) (c : ℝ) :
    avg p (fun _ => c) = c := by rw [avg, ← Finset.sum_mul, hp, one_mul]

theorem avg_mono {A : Type*} [Fintype A] {p f g : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (h : ∀ a, 0 < p a → f a ≤ g a) : avg p f ≤ avg p g := by
  apply Finset.sum_le_sum
  intro a _
  rcases (hp a).eq_or_lt with hz | ha
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (h a ha) (hp a)

theorem avg_congr {A : Type*} [Fintype A] {p f g : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (h : ∀ a, 0 < p a → f a = g a) : avg p f = avg p g :=
  le_antisymm (avg_mono hp fun a ha => (h a ha).le)
    (avg_mono hp fun a ha => (h a ha).ge)

theorem avg_add {A : Type*} [Fintype A] (p f g : A → ℝ) :
    avg p (fun a => f a + g a) = avg p f + avg p g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub {A : Type*} [Fintype A] (p f g : A → ℝ) :
    avg p (fun a => f a - g a) = avg p f - avg p g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_scale {A : Type*} [Fintype A] (p f : A → ℝ) (c : ℝ) :
    avg p (fun a => c * f a) = c * avg p f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

noncomputable def row (ρ : Pol) (h : Hist) (a : Fin m) : ℝ := (ρ h a).toReal

theorem row_sum (ρ : Pol) (h : Hist) : ∑ a, row ρ h a = 1 :=
  finite_policy_toReal_sum ρ h

theorem row_pure (a : Fin m) (h : Hist) (f : Fin m → ℝ) :
    avg (row (fun _ : Hist => PMF.pure a) h) f = f a := by
  classical
  rw [avg, Finset.sum_eq_single a]
  · simp [row]
  · intro b _ hb
    simp [row, PMF.pure_apply_of_ne _ _ hb]
  · simp

theorem policy_step (ρ : Pol) (h : Hist) (a : Fin m) (b : Fin n) :
    ρ.historyMass (finiteChild G h a b) = ρ.historyMass h * ρ h a := by
  simp [finiteChild, Policy.historyMass]

theorem normalized_bounds [NeZero m] [NeZero n] (ρ : Pol) {δ : ℝ}
    (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) :
    0 ≤ G.normalizedValue P ρ δ h ∧ G.normalizedValue P ρ δ h ≤ 1 :=
  ⟨le_of_tendsto_of_tendsto tendsto_const_nhds (trunc_tendsto ρ hd hd' h)
      (Eventually.of_forall fun k => (trunc_bounds ρ hd hd' k h).1),
   le_of_tendsto (trunc_tendsto ρ hd hd' h)
      (Eventually.of_forall fun k => (trunc_bounds ρ hd hd' k h).2)⟩

theorem bellman [NeZero m] [NeZero n] (ρ : Pol) {δ : ℝ}
    (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) :
    V G P ρ δ h = avg (row ρ h) (fun a => avg (q G P h) (fun b =>
      (1 - δ) * (G.payoff a b : ℝ) + δ * V G P ρ δ (finiteChild G h a b))) := by
  have H := (trunc_tendsto (G := G) (P := P) ρ hd hd' h).comp
    (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, trunc_step] at H
  exact tendsto_nhds_unique H (tendsto_finsetSum _ fun a _ =>
    tendsto_const_nhds.mul (tendsto_finsetSum _ fun b _ =>
      tendsto_const_nhds.mul (tendsto_const_nhds.add
        (tendsto_const_nhds.mul (trunc_tendsto ρ hd hd' _)))))

theorem stage_bounds {δ v : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hv : 0 ≤ v ∧ v ≤ 1) (a : Fin m) (b : Fin n) :
    0 ≤ (1 - δ) * (G.payoff a b : ℝ) + δ * v ∧
      (1 - δ) * (G.payoff a b : ℝ) + δ * v ≤ 1 := by
  have hp : (0 : ℝ) ≤ (G.payoff a b : ℝ) := by exact_mod_cast G.payoff_nonneg a b
  have hp' : (G.payoff a b : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one a b
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hd'.le) hp) (mul_nonneg hd hv.1),
    by linarith [mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr hd'.le),
      mul_le_mul_of_nonneg_left hv.2 hd]⟩

theorem pure_compare {A : Type*} [Fintype A] (p f : A → ℝ) (b : A)
    (ps : ∑ a, p a = 1) (pn : ∀ a, 0 ≤ p a) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    f b - (1 - p b) ≤ avg p f ∧ avg p f ≤ f b + (1 - p b) := by
  classical
  let S := Finset.univ.erase b
  have ht : (∑ a ∈ S, p a) + p b = 1 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _), ps]
  have hs : (∑ a ∈ S, p a * f a) + p b * f b = avg p f :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hl : 0 ≤ ∑ a ∈ S, p a * f a :=
    Finset.sum_nonneg fun a _ => mul_nonneg (pn a) (hf a).1
  have hu : (∑ a ∈ S, p a * f a) ≤ ∑ a ∈ S, p a :=
    Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (pn a) (hf a).2
  have pb : p b ≤ 1 := by linarith [Finset.sum_nonneg (s := S) fun a _ => pn a]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr pb) (hf b).1,
    mul_nonneg (sub_nonneg.mpr pb) (sub_nonneg.mpr (hf b).2)]

theorem evidence_finite (h : Hist) : G.evidence P h ≠ ⊤ :=
  ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne

theorem evidence_real_le (h : Hist) : e G P h ≤ 1 := by
  simpa only [evidenceReal, ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (finite_evidence_le_one G P h)

theorem evidence_real_pos {h : Hist} (he : 0 < G.evidence P h) : 0 < e G P h :=
  ENNReal.toReal_pos he.ne' (evidence_finite h)

theorem child_pos {h : Hist} (a : Fin m) {b : Fin n}
    (he : 0 < G.evidence P h) (hb : 0 < q G P h b) :
    0 < G.evidence P (finiteChild G h a b) := by
  apply (ENNReal.toReal_pos_iff.mp ?_).1
  change 0 < e G P (finiteChild G h a b)
  rw [← (finite_evidence_step G P h a).1 b]
  exact mul_pos (evidence_real_pos he) hb

variable [NeZero m] [NeZero n]

theorem security (p : PMF (Fin m)) {c δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hm : ∀ i, IsMeasureKernel (P.kernel i))
    (hs : ∀ b, c ≤ avg (row (fun _ : Hist => p) []) (fun a => (G.payoff a b : ℝ)))
    (h : Hist) (he : 0 < G.evidence P h) : c ≤ V G P (fun _ => p) δ h := by
  let ρ : Pol := fun _ => p
  have H (k : ℕ) (u : Hist) (hu : 0 < G.evidence P u) :
      c * (1 - δ ^ k) ≤ trunc G P ρ δ k u := by
    induction k generalizing u with
    | zero => simp [trunc, finiteValue]
    | succ k ih =>
      rw [trunc_step]
      change _ ≤ avg (row ρ u) (fun a => avg (q G P u) (fun b =>
        (1 - δ) * (G.payoff a b : ℝ) + δ * trunc G P ρ δ k (finiteChild G u a b)))
      have ht := predict_sum hm u hu
      calc
        _ = (1 - δ) * c + δ * (c * (1 - δ ^ k)) := by rw [pow_succ]; ring
        _ ≤ avg (q G P u) (fun b => (1 - δ) *
              avg (row ρ u) (fun a => (G.payoff a b : ℝ)) + δ * (c * (1 - δ ^ k))) := by
          rw [← avg_const ht ((1 - δ) * c + δ * (c * (1 - δ ^ k)))]
          exact avg_mono (fun _ => ENNReal.toReal_nonneg) fun b _ =>
            add_le_add_left (mul_le_mul_of_nonneg_left (hs b) (sub_nonneg.mpr hd'.le)) _
        _ = avg (row ρ u) (fun a => avg (q G P u) (fun b =>
            (1 - δ) * (G.payoff a b : ℝ) + δ * (c * (1 - δ ^ k)))) := by
          have hc (b : Fin n) : (1 - δ) *
              avg (row ρ u) (fun a => (G.payoff a b : ℝ)) + δ * (c * (1 - δ ^ k)) =
              avg (row ρ u) (fun a => (1 - δ) * (G.payoff a b : ℝ) +
                δ * (c * (1 - δ ^ k))) := by
            rw [avg_add, avg_scale, avg_const (row_sum ρ u)]
          simp_rw [hc]
          simp only [avg, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ ≤ _ := avg_mono (fun _ => ENNReal.toReal_nonneg) fun a _ =>
          avg_mono (fun _ => ENNReal.toReal_nonneg) fun b hb =>
            add_le_add_right (mul_le_mul_of_nonneg_left (ih _ (child_pos a hu hb)) hd) _
  have ht : Tendsto (fun k : ℕ => c * (1 - δ^k)) atTop (𝓝 c) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd').const_sub 1 |>.const_mul c
  exact le_of_tendsto_of_tendsto ht (trunc_tendsto ρ hd hd' h)
    (Eventually.of_forall fun k => H k h he)

theorem force_lower (p : PMF (Fin m)) {c floor δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hm : ∀ i, IsMeasureKernel (P.kernel i))
    (hs : ∀ b, c ≤ avg (row (fun _ : Hist => p) []) (fun a => (G.payoff a b : ℝ)))
    (h : Hist) (he : 0 < G.evidence P h) (a : Fin m) (b : Fin n)
    (hf : floor ≤ (G.payoff a b : ℝ)) :
    (1 - δ) * (q G P h b * floor) + δ * c ≤
      V G P (ChronologicalPrior.forceAction (fun _ => p) h a) δ h := by
  classical
  let ρ : Pol := ChronologicalPrior.forceAction (fun _ => p) h a
  let σ : Pol := fun _ => p
  have hc (k : ℕ) (u : Hist) (hu : h.length < u.length) :
      finiteValue G P ρ δ k u = finiteValue G P σ δ k u := by
    induction k generalizing u with
    | zero => rfl
    | succ k ih =>
      have hn : u ≠ h := fun H => (ne_of_gt hu) (congrArg List.length H)
      simp only [finiteValue, ρ, σ, ChronologicalPrior.forceAction, ite_eq_right hn]
      refine Finset.sum_congr rfl fun r _ => congrArg ((p r).toReal * ·) ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [ih _ (by simpa using Nat.lt_succ_of_lt hu)]
  have hchild (s : Fin n) :
      V G P ρ δ (finiteChild G h a s) = V G P σ δ (finiteChild G h a s) := by
    unfold normalizedValue discountedValue
    simp_rw [hc _ _ (by simp [finiteChild] : h.length < (finiteChild G h a s).length)]
  have hh : ρ h = PMF.pure a := by simp [ρ, ChronologicalPrior.forceAction]
  change _ ≤ V G P ρ δ h
  rw [bellman ρ hd hd', show row ρ h = row (fun _ : Hist => PMF.pure a) h by
    funext r; simp [row, hh], row_pure]
  simp_rw [hchild, avg_add, avg_scale]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hd'.le)
    apply (mul_le_mul_of_nonneg_left hf ENNReal.toReal_nonneg).trans
    exact Finset.single_le_sum (fun s _ =>
      mul_nonneg ENNReal.toReal_nonneg (by exact_mod_cast G.payoff_nonneg a s)) (Finset.mem_univ b)
  · apply mul_le_mul_of_nonneg_left _ hd
    rw [← avg_const (predict_sum hm h he) c]
    exact avg_mono (fun _ => ENNReal.toReal_nonneg) fun s hs' =>
      security p hd hd' hm hs _ (child_pos a he hs')

variable {opp : History (Fin m) (Fin n) → Fin n}

def Good (G : RewardableZeroCounterGame m n) (opp : Hist → Fin n) (h : Hist) : Prop :=
  G.historyMass (ofPureOpponent opp) h = 1

omit [NeZero m] [NeZero n] in
theorem good_nil : Good G opp [] := by simp [Good, historyMass]

omit [NeZero m] [NeZero n] in
theorem good_step {h : Hist} (hh : Good G opp h) (a : Fin m) :
    Good G opp (finiteChild G h a (opp h)) := by
  unfold Good at *
  rw [mass_step, hh]
  simp [ofPureOpponent]

noncomputable def stage (G : RewardableZeroCounterGame m n) (opp : Hist → Fin n)
    (ρ : Pol) (h : Hist) : ℝ := avg (row ρ h) fun a => (G.payoff a (opp h) : ℝ)

/-- Expected cumulative predictive error when actions follow the policy and columns follow the pure opponent. -/
noncomputable def loss (G : RewardableZeroCounterGame m n) (P : FiniteSemimeasurePrior m n I)
    (opp : Hist → Fin n) (ρ : Pol) : ℕ → Hist → ℝ
  | 0, _ => 0
  | k + 1, h => (1 - q G P h (opp h)) +
      avg (row ρ h) (fun a => loss G P opp ρ k (finiteChild G h a (opp h)))

omit [NeZero m] [NeZero n] in
theorem predict_le_one (h : Hist) (b : Fin n) : q G P h b ≤ 1 :=
  (Finset.single_le_sum (f := q G P h) (fun _ _ => ENNReal.toReal_nonneg)
    (Finset.mem_univ b)).trans (finite_predictReal_sum_le G P h)

omit [NeZero m] [NeZero n] in
theorem loss_nonneg (ρ : Pol) (k : ℕ) (h : Hist) : 0 ≤ loss G P opp ρ k h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    exact add_nonneg (sub_nonneg.mpr (predict_le_one h (opp h)))
      (Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (ih _))

theorem pure_bellman (ρ : Pol) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (h : Hist) (he : 0 < G.evidence P h)
    (b : Fin n) :
    let T := (1 - δ) * stage G (fun _ => b) ρ h +
      δ * avg (row ρ h) (fun a => V G P ρ δ (finiteChild G h a b))
    T - (1 - q G P h b) ≤ V G P ρ δ h ∧ V G P ρ δ h ≤ T + (1 - q G P h b) := by
  let f (a : Fin m) (s : Fin n) := (1 - δ) * (G.payoff a s : ℝ) +
    δ * V G P ρ δ (finiteChild G h a s)
  have H (a : Fin m) := pure_compare (q G P h) (f a) b (predict_sum hm h he)
    (fun _ => ENNReal.toReal_nonneg) fun s => stage_bounds hd hd' (normalized_bounds ρ hd hd' _) a s
  rw [bellman ρ hd hd']
  change _ ≤ avg (row ρ h) (fun a => avg (q G P h) (f a)) ∧ _ 
  have hf : avg (row ρ h) (fun a => f a b) =
      (1 - δ) * stage G (fun _ => b) ρ h +
        δ * avg (row ρ h) (fun a => V G P ρ δ (finiteChild G h a b)) := by
    simp only [f, stage, avg_add, avg_scale]
  constructor
  · have H' := avg_mono (p := row ρ h) (fun _ => ENNReal.toReal_nonneg) (fun a _ => (H a).1)
    rwa [avg_sub, avg_const (row_sum ρ h), hf] at H'
  · have H' := avg_mono (p := row ρ h) (fun _ => ENNReal.toReal_nonneg) (fun a _ => (H a).2)
    rwa [avg_add, avg_const (row_sum ρ h), hf] at H'

theorem value_window (ρ : Pol) {δ c : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hm : ∀ i, IsMeasureKernel (P.kernel i))
    (he : ∀ h, Good G opp h → 0 < G.evidence P h)
    (k : ℕ) (h : Hist) (hh : Good G opp h) :
    ((∀ u, stage G opp ρ u ≤ c) →
      V G P ρ δ h ≤ c * (1 - δ^k) + δ^k + loss G P opp ρ k h) ∧
    ((∀ u, c ≤ stage G opp ρ u) →
      c * (1 - δ^k) - loss G P opp ρ k h ≤ V G P ρ δ h) := by
  induction k generalizing h with
  | zero =>
    simpa [loss] using ⟨fun _ => (normalized_bounds ρ hd hd' h).2,
      fun _ => (normalized_bounds ρ hd hd' h).1⟩
  | succ k ih =>
    let next (a : Fin m) := finiteChild G h a (opp h)
    have H := pure_bellman ρ hd hd' hm h (he h hh) (opp h)
    change ((1 - δ) * stage G opp ρ h + δ * avg (row ρ h) (fun a => V G P ρ δ (next a))) -
      (1 - q G P h (opp h)) ≤ V G P ρ δ h ∧
      V G P ρ δ h ≤ (1 - δ) * stage G opp ρ h +
        δ * avg (row ρ h) (fun a => V G P ρ δ (next a)) + (1 - q G P h (opp h)) at H
    have Hloss : 0 ≤ avg (row ρ h) (fun a => loss G P opp ρ k (next a)) :=
      Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (loss_nonneg ρ k _)
    constructor
    · intro hs
      have Hc := avg_mono (p := row ρ h) (fun _ => ENNReal.toReal_nonneg)
        (fun a _ => (ih (next a) (good_step hh a)).1 hs)
      rw [avg_add, avg_const (row_sum ρ h)] at Hc
      rw [loss, pow_succ]
      change _ ≤ c * (1 - δ^k * δ) + δ^k * δ +
        (1 - q G P h (opp h) + avg (row ρ h) (fun a => loss G P opp ρ k (next a)))
      nlinarith only [H.2, mul_le_mul_of_nonneg_left Hc hd,
        mul_le_mul_of_nonneg_left (hs h) (sub_nonneg.mpr hd'.le),
        mul_le_mul_of_nonneg_right hd'.le Hloss]
    · intro hs
      have Hc := avg_mono (p := row ρ h) (fun _ => ENNReal.toReal_nonneg)
        (fun a _ => (ih (next a) (good_step hh a)).2 hs)
      rw [avg_sub, avg_const (row_sum ρ h)] at Hc
      rw [loss, pow_succ]
      change c * (1 - δ^k * δ) -
        (1 - q G P h (opp h) + avg (row ρ h) (fun a => loss G P opp ρ k (next a))) ≤ _
      nlinarith only [H.1, mul_le_mul_of_nonneg_left Hc hd,
        mul_le_mul_of_nonneg_left (hs h) (sub_nonneg.mpr hd'.le),
        mul_le_mul_of_nonneg_right hd'.le Hloss]

omit [NeZero m] [NeZero n] in
theorem point_loss (ρ : Pol) (k : ℕ) (h : Hist) (hh : Good G opp h) :
    loss G (pointPriorOf (ofPureOpponent opp)) opp ρ k h = 0 := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    have hp : q G (pointPriorOf (ofPureOpponent opp)) h (opp h) = 1 := by
      rw [point_predict (show 0 < G.historyMass (ofPureOpponent opp) h by
        rw [show G.historyMass (ofPureOpponent opp) h = 1 from hh]; exact zero_lt_one)]
      simp [ofPureOpponent]
    simp [loss, hp, avg, fun a => ih _ (good_step hh a)]

omit [NeZero m] [NeZero n] in
theorem stage_exploited (π : Pol) (h : Hist) :
    stage G (stageExploiter G π) π h ≤ G.stageCap :=
  Classical.choose_spec (G.stageCap_bound (π h))

omit [NeZero m] [NeZero n] in
theorem stage_best {floor : ℝ} (hf : ∀ b : Fin n, ∃ a : Fin m, floor ≤ (G.payoff a b : ℝ))
    (opp : Hist → Fin n) (h : Hist) :
    floor ≤ stage G opp (fun u => PMF.pure (bestRow G hf (opp u))) h := by
  unfold stage
  rw [show row (fun u => PMF.pure (bestRow G hf (opp u))) h =
      row (fun _ : Hist => PMF.pure (bestRow G hf (opp h))) h from rfl, row_pure]
  exact Classical.choose_spec (hf (opp h))

omit [NeZero n] in
theorem cap_nonneg (G : RewardableZeroCounterGame m n) : 0 ≤ G.stageCap := by
  obtain ⟨b, hb⟩ := G.stageCap_bound (PMF.pure (0 : Fin m))
  exact (Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
    (by exact_mod_cast G.payoff_nonneg a b)).trans hb

omit [NeZero m] in
theorem floor_le_one {floor : ℝ}
    (hf : ∀ b : Fin n, ∃ a : Fin m, floor ≤ (G.payoff a b : ℝ)) : floor ≤ 1 := by
  obtain ⟨a, ha⟩ := hf 0
  exact ha.trans (by exact_mod_cast G.payoff_le_one a 0)

theorem part_a {floor : ℝ} (hf : ∀ b : Fin n, ∃ a : Fin m, floor ≤ (G.payoff a b : ℝ))
    (π : Pol) (h : Hist) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hh : Good G (stageExploiter G π) h) :
    V G (pointPriorOf (ofPureOpponent (stageExploiter G π))) π δ h ≤ G.stageCap ∧
    floor ≤ V G (pointPriorOf (ofPureOpponent (stageExploiter G π)))
      (fun u => PMF.pure (bestRow G hf (stageExploiter G π u))) δ h := by
  let opp := stageExploiter G π
  let Q := pointPriorOf (ofPureOpponent opp)
  let ρ : Pol := fun u => PMF.pure (bestRow G hf (opp u))
  have hm (i : Unit) : IsMeasureKernel (Q.kernel i) := H4MeasurePrior.Proof.pure_measure opp
  have he (u : Hist) (hu : Good G opp u) : 0 < G.evidence Q u := by
    change 0 < G.evidence (pointPriorOf (ofPureOpponent opp)) u
    rw [point_evidence, show G.historyMass (ofPureOpponent opp) u = 1 from hu]
    exact zero_lt_one
  have H := value_window (P := Q) (c := G.stageCap) π hd hd' hm he
  have H' := value_window (P := Q) (c := floor) ρ hd hd' hm he
  change V G Q π δ h ≤ G.stageCap ∧ floor ≤ V G Q ρ δ h
  have lim (c : ℝ) : Tendsto (fun k : ℕ => c * (1 - δ ^ k)) atTop (𝓝 c) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd').const_sub 1 |>.const_mul c
  constructor
  · have ht : Tendsto (fun k : ℕ => G.stageCap * (1 - δ ^ k) + δ ^ k) atTop (𝓝 G.stageCap) := by
      simpa using (lim G.stageCap).add (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd')
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards with k
    have hz : loss G Q opp π k h = 0 := point_loss π k h hh
    simpa only [hz, add_zero, sub_zero] using (H k h hh).1 (stage_exploited π)
  · apply le_of_tendsto_of_tendsto (lim floor) tendsto_const_nhds
    filter_upwards with k
    have hz : loss G Q opp ρ k h = 0 := point_loss ρ k h hh
    simpa only [hz, add_zero, sub_zero] using (H' k h hh).2 (stage_best hf opp)

omit [NeZero m] [NeZero n] in
theorem dom_pos {w : ℝ≥0∞} (D : DominatesPureGame G P opp w) {h : Hist}
    (hh : Good G opp h) : 0 < G.evidence P h := D.1.trans_le (D.2 h hh)

omit [NeZero m] [NeZero n] in
theorem dom_real {w : ℝ≥0∞} (D : DominatesPureGame G P opp w) :
    0 < w.toReal ∧ ∀ h, Good G opp h → w.toReal ≤ e G P h := by
  refine ⟨ENNReal.toReal_pos D.1.ne' ?_, fun h hh =>
    ENNReal.toReal_mono (evidence_finite h) (D.2 h hh)⟩
  exact ne_top_of_le_ne_top (evidence_finite []) (D.2 [] good_nil)

omit [NeZero m] [NeZero n] in
theorem log_step {w : ℝ≥0∞} (D : DominatesPureGame G P opp w) {h : Hist}
    (hh : Good G opp h) (a : Fin m) :
    Real.log (e G P (finiteChild G h a (opp h))) + (1 - q G P h (opp h)) ≤
      Real.log (e G P h) := by
  have H := (finite_evidence_step G P h a).1 (opp h)
  have he := evidence_real_pos (dom_pos D hh)
  have he' := evidence_real_pos (dom_pos D (good_step hh a))
  have hq : 0 < q G P h (opp h) := by
    by_contra! hle
    rw [← H] at he'
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos he.le hle)) he'
  rw [← H, Real.log_mul he.ne' hq.ne']
  linarith [Real.log_le_sub_one_of_pos hq]

theorem avg_witness {A : Type*} [Fintype A] (p f : A → ℝ)
    (pn : ∀ a, 0 ≤ p a) (ps : ∑ a, p a = 1) : ∃ a, 0 < p a ∧ avg p f ≤ f a := by
  classical
  by_contra! H
  have hex : ∃ a, 0 < p a := by
    by_contra! hn
    simp [show ∀ a, p a = 0 from fun a => le_antisymm (hn a) (pn a)] at ps
  obtain ⟨a, ha⟩ := hex
  have hz : (∑ b, p b * (f b - avg p f)) = 0 := by
    change avg p (fun b => f b - avg p f) = 0
    rw [avg_sub, avg_const ps, sub_self]
  have hneg (b : A) : p b * (f b - avg p f) ≤ 0 := by
    rcases (pn b).eq_or_lt with hb | hb
    · simp [← hb]
    · exact mul_nonpos_of_nonneg_of_nonpos (pn b) (sub_nonpos.mpr (H b hb).le)
  have hlt : p a * (f a - avg p f) < 0 := mul_neg_of_pos_of_neg ha (sub_neg.mpr (H a ha))
  have := Finset.sum_lt_sum (fun b (_ : b ∈ (Finset.univ : Finset A)) => hneg b)
    ⟨a, Finset.mem_univ _, hlt⟩
  simp [hz] at this

-- A supported path whose log-evidence drop covers the policy’s expected cumulative error.
omit [NeZero m] [NeZero n] in
theorem descend {w : ℝ≥0∞} (D : DominatesPureGame G P opp w) (ρ : Pol)
    (Reach : Hist → Prop)
    (closed : ∀ h, Reach h → ∀ a, 0 < row ρ h a → Reach (finiteChild G h a (opp h)))
    (k : ℕ) (h : Hist) (hh : Good G opp h) (hr : Reach h) :
    ∃ u : Hist, Good G opp u ∧ Reach u ∧ u.length = h.length + k ∧
      Real.log (e G P u) + loss G P opp ρ k h ≤ Real.log (e G P h) := by
  induction k generalizing h with
  | zero => exact ⟨h, hh, hr, by simp, by simp [loss]⟩
  | succ k ih =>
    obtain ⟨a, ha, hmax⟩ := avg_witness (row ρ h)
      (fun a => loss G P opp ρ k (finiteChild G h a (opp h)))
      (fun _ => ENNReal.toReal_nonneg) (row_sum ρ h)
    obtain ⟨u, hu, hur, hlen, H⟩ :=
      ih (finiteChild G h a (opp h)) (good_step hh a) (closed h hr a ha)
    refine ⟨u, hu, hur, ?_, ?_⟩
    · simp [finiteChild] at hlen
      omega
    · rw [loss]
      linarith [log_step D hh a]

omit [NeZero m] [NeZero n] in
theorem block_search {w : ℝ≥0∞} (D : DominatesPureGame G P opp w)
    (Reach Hit : Hist → Prop) (root : Reach []) (L : ℕ) (hL : 0 < L)
    {η : ℝ} (hη : 0 < η)
    (step : ∀ h, Good G opp h → Reach h → ¬ Hit h →
      ∃ u : Hist, Good G opp u ∧ Reach u ∧ u.length = h.length + L ∧
        Real.log (e G P u) + η ≤ Real.log (e G P h)) :
    ∃ h : Hist, Good G opp h ∧ Reach h ∧
      h.length < (Nat.floor (Real.log (1 / w.toReal) / η) + 1) * L ∧ Hit h := by
  let C := Nat.floor (Real.log (1 / w.toReal) / η) + 1
  by_contra! no
  change ∀ h : Hist, Good G opp h → Reach h → h.length < C * L → ¬ Hit h at no
  have H (c : ℕ) (hc : c ≤ C) :
      ∃ h : Hist, Good G opp h ∧ Reach h ∧ h.length = c * L ∧
        Real.log (e G P h) ≤ Real.log (e G P []) - (c : ℝ) * η := by
    induction c with
    | zero => exact ⟨[], good_nil, root, by simp, by simp⟩
    | succ c ih =>
      obtain ⟨h, hh, hr, hlen, hlog⟩ := ih (by omega)
      have hlt : h.length < C * L := by
        rw [hlen]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hL
      obtain ⟨u, hu, hur, hul, H⟩ := step h hh hr (no h hh hr hlt)
      refine ⟨u, hu, hur, by rw [hul, hlen, Nat.succ_mul], ?_⟩
      push_cast
      linarith
  obtain ⟨h, hh, _, _, hlog⟩ := H C le_rfl
  have hw := (dom_real D).1
  have hlower := Real.log_le_log hw ((dom_real D).2 h hh)
  have hroot : Real.log (e G P []) ≤ 0 := by
    rw [← Real.log_one]
    exact Real.log_le_log (evidence_real_pos (dom_pos D good_nil)) (evidence_real_le [])
  have hfloor : Real.log (1 / w.toReal) / η < (C : ℝ) := by
    dsimp [C]
    push_cast
    exact Nat.lt_floor_add_one _
  have hstrict := (div_lt_iff₀ hη).mp hfloor
  rw [Real.log_div (by norm_num) hw.ne', Real.log_one] at hstrict
  linarith

theorem part_b {floor : ℝ}
    (hf : ∀ b : Fin n, ∃ a : Fin m, floor ≤ (G.payoff a b : ℝ))
    (π : Pol) {δ ε : ℝ} {w : ℝ≥0∞} {L : ℕ}
    (_hg : 0 < floor - G.stageCap) (hm : ∀ i, IsMeasureKernel (P.kernel i))
    (hd : 0 ≤ δ) (hd' : δ < 1) (hε : ε < floor - G.stageCap)
    (D : DominatesPureGame G P (stageExploiter G π) w) (hL : 0 < L)
    (hpow : δ ^ L ≤ ((floor - G.stageCap) - ε) / 4) :
    ∃ (h : Hist) (ρ : Pol),
      h.length < (Nat.floor (Real.log (1 / w.toReal) /
        (((floor - G.stageCap) - ε) / (8 * (m : ℝ) ^ L))) + 1) * L ∧
      0 < G.evidence P h ∧ V G P π δ h + ε < V G P ρ δ h := by
  let opp := stageExploiter G π
  let ρ : Pol := fun u => PMF.pure (bestRow G hf (opp u))
  let η := ((floor - G.stageCap) - ε) / (8 * (m : ℝ)^L)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (NeZero.pos m)
  have hη : 0 < η := div_pos (sub_pos.mpr hε) (by positivity)
  have hη' : η ≤ ((floor - G.stageCap) - ε) / 8 := by
    dsimp [η]
    exact div_le_div_of_nonneg_left (sub_pos.mpr hε).le (by norm_num)
      (by simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hm1 (n := L)) (show (0 : ℝ) ≤ 8 by norm_num))
  have H (h : Hist) (hh : Good G opp h) (hn : V G P ρ δ h ≤ V G P π δ h + ε) :
      η ≤ loss G P opp π L h ∨ η ≤ loss G P opp ρ L h := by
    by_contra! hb
    have hu := (value_window π hd hd' hm (fun _ => dom_pos D) L h hh).1 (stage_exploited π)
    have hl := (value_window ρ hd hd' hm (fun _ => dom_pos D) L h hh).2 (stage_best hf opp)
    have ht := mul_le_of_le_one_left (pow_nonneg hd L)
      (show floor - G.stageCap ≤ 1 by linarith [floor_le_one (G := G) hf, cap_nonneg G])
    linarith only [hu, hl, hn, hb.1, hb.2, ht, hpow, hη', hε]
  obtain ⟨h, hh, _, hlen, hhit⟩ := block_search D (fun _ => True)
    (fun h => V G P π δ h + ε < V G P ρ δ h) trivial L hL hη (fun h hh _ hn => by
      rcases H h hh (le_of_not_gt hn) with hp | hr
      · obtain ⟨u, hu, _, hl, ht⟩ := descend D π (fun _ => True)
          (fun _ _ _ _ => trivial) L h hh trivial
        exact ⟨u, hu, trivial, hl, by linarith⟩
      · obtain ⟨u, hu, _, hl, ht⟩ := descend D ρ (fun _ => True)
          (fun _ _ _ _ => trivial) L h hh trivial
        exact ⟨u, hu, trivial, hl, by linarith⟩)
  exact ⟨h, ρ, hlen, dom_pos D hh, hhit⟩

theorem part_c {floor : ℝ}
    (hf : ∀ b : Fin n, ∃ a : Fin m, floor ≤ (G.payoff a b : ℝ))
    (p : PMF (Fin m)) (π : Pol) {δ ε : ℝ} {w : ℝ≥0∞}
    (_hg : 0 < floor - G.stageCap)
    (hs : ∀ b, G.stageCap ≤ avg (row (fun _ : Hist => p) []) (fun a => (G.payoff a b : ℝ)))
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (hd : 0 ≤ δ) (hd' : δ < 1)
    (hε : ε < (1 - δ) * (floor - G.stageCap))
    (D : DominatesPureGame G P (stageExploiter G π) w) :
    ∃ (h : Hist) (ρ : Pol), 0 < π.historyMass h ∧
      0 < G.evidence P h ∧ V G P π δ h + ε < V G P ρ δ h := by
  classical
  let opp := stageExploiter G π
  let η := ((1 - δ) * (floor - G.stageCap) - ε) / 4
  let ρ (h : Hist) := ChronologicalPrior.forceAction (fun _ => p) h (bestRow G hf (opp h))
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hη hd'
  let L := k + 1
  have hL : 0 < L := Nat.succ_pos _
  have hpow : δ ^ L ≤ η :=
    (by rw [show L = k + 1 from rfl, pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hd _) hd'.le : δ ^ L ≤ δ ^ k).trans hk.le
  have closed (h : Hist) (hr : 0 < π.historyMass h) (a : Fin m) (ha : 0 < row π h a) :
      0 < π.historyMass (finiteChild G h a (opp h)) := by
    rw [policy_step]
    exact ENNReal.mul_pos hr.ne' (ENNReal.toReal_pos_iff.mp ha).1.ne'
  have H (h : Hist) (hh : Good G opp h) (hn : V G P (ρ h) δ h ≤ V G P π δ h + ε) :
      η ≤ loss G P opp π L h := by
    have hu := (value_window π hd hd' hm (fun _ => dom_pos D) L h hh).1 (stage_exploited π)
    have hl := force_lower p hd hd' hm hs h (dom_pos D hh) (bestRow G hf (opp h)) (opp h)
      (Classical.choose_spec (hf (opp h)))
    have hcap := mul_nonneg (cap_nonneg G) (pow_nonneg hd L)
    have he : 0 ≤ 1 - q G P h (opp h) := sub_nonneg.mpr (predict_le_one h (opp h))
    have herr : 1 - q G P h (opp h) ≤ loss G P opp π L h := by
      rw [show L = k + 1 from rfl, loss]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ =>
        mul_nonneg ENNReal.toReal_nonneg (loss_nonneg π k _))
    have hcoef : (1 - δ) * floor ≤ 1 :=
      (mul_le_mul_of_nonneg_left (floor_le_one (G := G) hf) (sub_nonneg.mpr hd'.le)).trans
        (by linarith)
    have he' := mul_le_of_le_one_left he hcoef
    change (1 - δ) * (q G P h (opp h) * floor) + δ * G.stageCap ≤ V G P (ρ h) δ h at hl
    dsimp [η] at *
    nlinarith only [hu, hl, hn, hcap, herr, he', hpow, hε]
  obtain ⟨h, hh, hr, _, hhit⟩ := block_search D (fun h => 0 < π.historyMass h)
    (fun h => V G P π δ h + ε < V G P (ρ h) δ h)
    (by simp [Policy.historyMass]) L hL hη (fun h hh hr hn => by
      obtain ⟨u, hu, hur, hul, H'⟩ := descend D π _ closed L h hh hr
      exact ⟨u, hu, hur, hul, by linarith [H h hh (le_of_not_gt hn)]⟩)
  exact ⟨h, ρ h, hr, dom_pos D hh, hhit⟩

omit [NeZero m] [NeZero n] in
theorem drift_impossible {p : Hist → Fin m → ℝ} {next : Hist → Fin m → Hist}
    {Reach : Hist → Prop} (root : Reach []) (ps : ∀ h, ∑ a, p h a = 1)
    (pn : ∀ h a, 0 ≤ p h a) (closed : ∀ h, Reach h → ∀ a, 0 < p h a → Reach (next h a))
    (W : Hist → ℝ) (lb : ℝ) (bounded : ∀ h, Reach h → lb ≤ W h)
    {κ : ℝ} (hk : 0 < κ)
    (drift : ∀ h, Reach h → κ ≤ W h - avg (p h) (fun a => W (next h a))) : False := by
  let S : Set ℝ := {x | ∃ h, Reach h ∧ W h = x}
  have hS : S.Nonempty := ⟨W [], [], root, rfl⟩
  have hB : BddBelow S := ⟨lb, by rintro _ ⟨h, hg, rfl⟩; exact bounded h hg⟩
  have hn : ∃ x ∈ S, x < sInf S + κ := by
    by_contra! hl
    have H := le_csInf hS hl
    linarith
  obtain ⟨_, ⟨h, hh, rfl⟩, hlt⟩ := hn
  have hc : sInf S ≤ avg (p h) (fun a => W (next h a)) := by
    rw [← avg_const (ps h) (sInf S)]
    exact avg_mono (pn h) fun a ha => csInf_le hB ⟨next h a, closed h hh a ha, rfl⟩
  linarith [drift h hh]

theorem ratio_sqrt_step {x y p' q' : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p') (hq : 0 ≤ q') :
    p' * Real.sqrt ((x * q') / (y * p')) =
      Real.sqrt (x / y) * (Real.sqrt p' * Real.sqrt q') := by
  rw [show (x * q') / (y * p') = (x / y) * (q' / p') by ring,
    Real.sqrt_mul (div_nonneg hx hy), Real.sqrt_div hq]
  have hs := Real.sq_sqrt hp.le
  have hsp := (Real.sqrt_pos.2 hp).ne'
  field_simp
  linear_combination Real.sqrt (x / y) * Real.sqrt q' * (-hs)

theorem affinity_error {A : Type*} [Fintype A] (p r : A → ℝ)
    (ps : ∑ a, p a = 1) (rs : ∑ a, r a = 1)
    (pn : ∀ a, 0 ≤ p a) (rn : ∀ a, 0 ≤ r a) {t : ℝ} (ht : 0 < t) :
    (∑ a, |r a - p a|) ≤ 2 / t * (1 - ∑ a, Real.sqrt (p a) * Real.sqrt (r a)) + t ∧
    0 ≤ 1 - ∑ a, Real.sqrt (p a) * Real.sqrt (r a) := by
  let x (a : A) := Real.sqrt (p a)
  let y (a : A) := Real.sqrt (r a)
  have xs (a : A) : x a ^ 2 = p a := Real.sq_sqrt (pn a)
  have ys (a : A) : y a ^ 2 = r a := Real.sq_sqrt (rn a)
  have hsum : (∑ a, (x a - y a)^2) = 2 * (1 - ∑ a, x a * y a) := by
    calc
      _ = ∑ a, (p a + r a - 2 * (x a * y a)) := by
        apply Finset.sum_congr rfl
        intro a _
        nlinarith only [xs a, ys a]
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ps, rs]; ring
  have hpt (a : A) : |r a - p a| ≤ (x a - y a)^2 / t + t * ((p a + r a) / 2) := by
    have hxy : 0 ≤ x a + y a := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hfactor : |r a - p a| = |x a - y a| * (x a + y a) := by
      rw [show r a - p a = -(x a - y a) * (x a + y a) by nlinarith only [xs a, ys a],
        abs_mul, abs_neg, abs_of_nonneg hxy]
    rw [hfactor, ← sq_abs (x a - y a)]
    have hh := sq_nonneg (|x a - y a| - t * (x a + y a) / 2)
    have hh' : (x a + y a)^2 / 4 ≤ (p a + r a) / 2 := by
      nlinarith only [sq_nonneg (x a - y a), xs a, ys a]
    have hh'' := mul_le_mul_of_nonneg_left hh' (sq_nonneg t)
    have hcancel := div_mul_cancel₀ (|x a - y a| ^ 2) ht.ne'
    apply le_of_mul_le_mul_right _ ht
    nlinarith only [hh, hh'', hcancel]
  constructor
  · calc
      _ ≤ ∑ a, ((x a - y a)^2 / t + t * ((p a + r a) / 2)) :=
        Finset.sum_le_sum fun a _ => hpt a
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hsum, ps, rs]
        ring
  · change 0 ≤ 1 - ∑ a, x a * y a
    linarith [Finset.sum_nonneg (s := Finset.univ) fun a _ => sq_nonneg (x a - y a)]

omit [NeZero m] [NeZero n] in
theorem from_to (h : Hist) : fromP2Gen (toP2Gen h) = h := by
  induction h with
  | nil => rfl
  | cons ar h ih =>
    rcases ar with ⟨a, b, r⟩
    simp only [toP2Gen, fromP2Gen, List.map_cons] at ih ⊢
    rw [ih, show 1 - (1 - r) = r by ring]

omit [NeZero m] [NeZero n] in
theorem transpose_child {G₂ : RewardableZeroCounterGame n m}
    (ht : ∀ a b, G₂.payoff b a = 1 - G.payoff a b) (h : Hist) (a : Fin m) (b : Fin n) :
    toP2Gen (finiteChild G h a b) = finiteChild G₂ (toP2Gen h) b a := by
  simp [toP2Gen, finiteChild, percept, ht]

omit [NeZero m] [NeZero n] in
theorem kernel_dom_pos {ν : FiniteOpponentSemimeasure m n} {w : ℝ≥0∞}
    (D : DominatesKernelGame G P ν w) : 0 < w.toReal := by
  have hb : w ≤ G.evidence P [] := by simpa [historyMass] using D.2 []
  exact ENNReal.toReal_pos D.1.ne' (ne_top_of_le_ne_top (evidence_finite []) hb)

omit [NeZero m] [NeZero n] in
theorem kernel_dom_real {ν : FiniteOpponentSemimeasure m n} {w : ℝ≥0∞}
    (D : DominatesKernelGame G P ν w) (h : Hist) :
    w.toReal * (G.historyMass ν h).toReal ≤ e G P h := by
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (evidence_finite h) (D.2 h)

omit [NeZero m] [NeZero n] in
theorem policy_finite (π : Pol) (h : Hist) : π.historyMass h ≠ ⊤ := by
  induction h using List.reverseRecOn with
  | nil => simp [Policy.historyMass]
  | append_singleton h ar ih =>
    simpa [Policy.historyMass] using ENNReal.mul_ne_top ih (PMF.apply_ne_top (π h) ar.1)

theorem part_two {J : Type} {G₂ : RewardableZeroCounterGame n m}
    (P₂ : FiniteSemimeasurePrior n m J) {v floor δ ε₁ ε₂ : ℝ} (π₁ : Pol)
    (π₂ : History (Fin n) (Fin m) → Fin n) {w₁ w₂ : ℝ≥0∞}
    (ht : ∀ a b, G₂.payoff b a = 1 - G.payoff a b)
    (p_sec : PMF (Fin m)) (q_sec : PMF (Fin n))
    (hs₁ : ∀ b : Fin n, v ≤ ∑ a : Fin m, (p_sec a).toReal * (G.payoff a b : ℝ))
    (hs₂ : ∀ a : Fin m, 1 - v ≤ ∑ b : Fin n, (q_sec b).toReal * (G₂.payoff b a : ℝ))
    (hf : ∀ b : Fin n, ∃ a : Fin m, floor ≤ (G.payoff a b : ℝ))
    (hm₁ : ∀ i, IsMeasureKernel (P.kernel i)) (hm₂ : ∀ i, IsMeasureKernel (P₂.kernel i))
    (hd : 0 ≤ δ) (hd' : δ < 1) (hε : ε₁ + ε₂ < (1 - δ) * (floor - v))
    (opt₁ : EpsOptimalOnPathGame G P δ ε₁ π₁)
    (opt₂ : EpsOptimalOnPathGame G₂ P₂ δ ε₂ (fun g => PMF.pure (π₂ g)))
    (dom₁ : DominatesKernelGame G P (ofPureOpponent (fun h => π₂ (toP2Gen h))) w₁)
    (dom₂ : DominatesKernelGame G₂ P₂ (p1AsOppGen π₁) w₂) : False := by
  let opp (h : Hist) := π₂ (toP2Gen h)
  let σ : Policy (Fin n) (Fin m) := fun g => PMF.pure (π₂ g)
  let next (h : Hist) (a : Fin m) := finiteChild G h a (opp h)
  let p := row π₁
  let mass (h : Hist) := (π₁.historyMass h).toReal
  let Reach (h : Hist) := 0 < π₁.historyMass h ∧ Good G opp h ∧
    σ.historyMass (toP2Gen h) = 1 ∧
    G₂.historyMass (p1AsOppGen π₁) (toP2Gen h) = π₁.historyMass h
  have ps (h : Hist) : ∑ a, p h a = 1 := row_sum π₁ h
  have pn (h : Hist) (a : Fin m) : 0 ≤ p h a := ENNReal.toReal_nonneg
  have hnext (h : Hist) (a : Fin m) :
      toP2Gen (next h a) = finiteChild G₂ (toP2Gen h) (opp h) a :=
    transpose_child ht h a (opp h)
  have root : Reach [] := by simp [Reach, Good, historyMass, Policy.historyMass, toP2Gen]
  have closed (h : Hist) (hh : Reach h) (a : Fin m) (ha : 0 < p h a) :
      Reach (next h a) := by
    refine ⟨?_, good_step hh.2.1 a, ?_, ?_⟩
    · change 0 < π₁.historyMass (finiteChild G h a (opp h))
      rw [policy_step]
      exact ENNReal.mul_pos hh.1.ne' (ENNReal.toReal_pos_iff.mp ha).1.ne'
    · rw [hnext, policy_step, hh.2.2.1]
      simp [σ, opp]
    · change G₂.historyMass (p1AsOppGen π₁) (toP2Gen (next h a)) =
        π₁.historyMass (finiteChild G h a (opp h))
      rw [hnext, mass_step, hh.2.2.2, policy_step]
      simp [p1AsOppGen, from_to]
  let x (h : Hist) := e G P h
  let y (h : Hist) := e G₂ P₂ (toP2Gen h)
  let q₁ (h : Hist) := q G P h (opp h)
  let q₂ (h : Hist) := q G₂ P₂ (toP2Gen h)
  have xs (h : Hist) (a : Fin m) : x (next h a) = x h * q₁ h :=
    ((finite_evidence_step G P h a).1 (opp h)).symm
  have ys (h : Hist) (a : Fin m) : y (next h a) = y h * q₂ h a := by
    simpa only [y, q₂, hnext] using ((finite_evidence_step G₂ P₂ (toP2Gen h) (opp h)).1 a).symm
  have ms (h : Hist) (a : Fin m) : mass (next h a) = mass h * p h a := by
    simp [mass, next, policy_step, ENNReal.toReal_mul, p, row]
  have xb (h : Hist) (hh : Reach h) : w₁.toReal ≤ x h := by
    have H := kernel_dom_real (ν := ofPureOpponent opp) dom₁ h
    have hk : G.historyMass (ofPureOpponent opp) h = 1 := hh.2.1
    simpa only [x, hk, ENNReal.toReal_one, mul_one] using H
  have yb (h : Hist) (hh : Reach h) : w₂.toReal * mass h ≤ y h := by
    simpa only [y, hh.2.2.2, mass] using kernel_dom_real dom₂ (toP2Gen h)
  have w₁pos := kernel_dom_pos dom₁
  have w₂pos := kernel_dom_pos dom₂
  have mp (h : Hist) (hh : Reach h) : 0 < mass h :=
    ENNReal.toReal_pos hh.1.ne' (policy_finite π₁ h)
  have he₁ (h : Hist) (hh : Reach h) : 0 < G.evidence P h :=
    (ENNReal.toReal_pos_iff.mp (w₁pos.trans_le (xb h hh))).1
  have he₂ (h : Hist) (hh : Reach h) : 0 < G₂.evidence P₂ (toP2Gen h) :=
    (ENNReal.toReal_pos_iff.mp ((mul_pos w₂pos (mp h hh)).trans_le (yb h hh))).1
  let err₁ (h : Hist) := 1 - q₁ h
  let err₂ (h : Hist) := ∑ a, |q₂ h a - p h a|
  have err₁n (h : Hist) : 0 ≤ err₁ h := sub_nonneg.mpr (predict_le_one h (opp h))
  let v₁ (h : Hist) := V G P π₁ δ h
  let v₂ (h : Hist) := V G₂ P₂ σ δ (toP2Gen h)
  let D (h : Hist) := v₁ h + v₂ h - 1
  let Δ := (1 - δ) * (floor - v) - (ε₁ + ε₂)
  have Δpos : 0 < Δ := sub_pos.mpr hε
  have Dl (h : Hist) (hh : Reach h) : Δ - err₁ h ≤ D h := by
    let a := bestRow G hf (opp h)
    have H₁ := opt₁ h (ChronologicalPrior.forceAction (fun _ => p_sec) h a) hh.1 (he₁ h hh)
    have H₁' := force_lower p_sec hd hd' hm₁ hs₁ h (he₁ h hh) a (opp h)
      (Classical.choose_spec (hf (opp h)))
    have H₂ := opt₂ (toP2Gen h) (fun _ => q_sec) (by rw [hh.2.2.1]; exact zero_lt_one) (he₂ h hh)
    have H₂' := security q_sec hd hd' hm₂ hs₂ _ (he₂ h hh)
    have Hcoef : (1 - δ) * floor ≤ 1 :=
      (mul_le_mul_of_nonneg_left (floor_le_one (G := G) hf) (sub_nonneg.mpr hd'.le)).trans
        (by linarith)
    have He := mul_le_of_le_one_left (err₁n h) Hcoef
    change (1 - δ) * (q₁ h * floor) + δ * v ≤
      V G P (ChronologicalPrior.forceAction (fun _ => p_sec) h a) δ h at H₁'
    change _ ≤ v₁ h + ε₁ at H₁
    change _ ≤ v₂ h + ε₂ at H₂
    change (1 - δ) * floor * (1 - q₁ h) ≤ 1 - q₁ h at He
    dsimp only [D, Δ, err₁]
    nlinarith only [H₁, H₁', H₂, H₂', He]
  have Du (h : Hist) : D h ≤ 1 := by
    have H₁ : v₁ h ≤ 1 := (normalized_bounds π₁ hd hd' h).2
    have H₂ : v₂ h ≤ 1 := (normalized_bounds σ hd hd' (toP2Gen h)).2
    dsimp only [D]
    linarith
  have Db (h : Hist) (hh : Reach h) :
      D h ≤ err₁ h + err₂ h + δ * avg (p h) (fun a => D (next h a)) := by
    let F (a : Fin m) := (1 - δ) * (G.payoff a (opp h) : ℝ) + δ * v₁ (next h a)
    let H (a : Fin m) := (1 - δ) * (G₂.payoff (opp h) a : ℝ) + δ * v₂ (next h a)
    have H₁ : v₁ h ≤ avg (p h) F + err₁ h := by
      simpa only [F, avg_add, avg_scale, stage, v₁, p, next, err₁, q₁] using
        (pure_bellman π₁ hd hd' hm₁ h (he₁ h hh) (opp h)).2
    have H₂ : v₂ h = avg (q₂ h) H := by
      dsimp only [v₂]
      rw [bellman σ hd hd', show row σ (toP2Gen h) =
        row (fun _ : History (Fin n) (Fin m) => PMF.pure (opp h)) (toP2Gen h) from rfl, row_pure]
      simp only [H, v₂, hnext, q₂]
    have Hb (a : Fin m) : 0 ≤ H a ∧ H a ≤ 1 :=
      stage_bounds hd hd' (normalized_bounds σ hd hd' _) _ _
    have H₂' : v₂ h ≤ avg (p h) H + err₂ h := by
      have Hv := GrainOfTruth.Games.ApproxBoundary.Proof.tv (q₂ h) (p h) H (err₂ h)
        ((predict_sum hm₂ _ (he₂ h hh)).trans (ps h).symm)
        (by dsimp only [err₂]; linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) =>
          abs_nonneg (q₂ h a - p h a)]) Hb
      change |avg (q₂ h) H - avg (p h) H| ≤ err₂ h at Hv
      rw [H₂]
      linarith [(abs_le.mp Hv).2]
    have Hsum : avg (p h) F + avg (p h) H = 1 + δ * avg (p h) (fun a => D (next h a)) := by
      rw [← avg_add]
      have hstage (a : Fin m) : F a + H a = 1 + δ * D (next h a) := by
        have hf' : (G₂.payoff (opp h) a : ℝ) = 1 - (G.payoff a (opp h) : ℝ) := by
          exact_mod_cast ht a (opp h)
        dsimp only [F, H, D]
        rw [hf']
        ring
      simp_rw [hstage, avg_add, avg_const (ps h), avg_scale]
    dsimp only [D]
    linarith
  let gap := (1 - δ) * Δ
  have gap_pos : 0 < gap := mul_pos (sub_pos.mpr hd') Δpos
  -- The square-root evidence ratios pay for the two predictive errors.
  let Z₁ (h : Hist) := Real.sqrt (x h)
  let Z₂ (h : Hist) := Real.sqrt (y h / mass h)
  let c₁ := Real.sqrt w₁.toReal / 2
  let c₂ := Real.sqrt w₂.toReal
  have c₁pos : 0 < c₁ := div_pos (Real.sqrt_pos.2 w₁pos) (by norm_num)
  have c₂pos : 0 < c₂ := Real.sqrt_pos.2 w₂pos
  have drift₁ (h : Hist) (hh : Reach h) :
      c₁ * err₁ h ≤ Z₁ h - avg (p h) (fun a => Z₁ (next h a)) := by
    have H (a : Fin m) : Z₁ (next h a) = Z₁ h * Real.sqrt (q₁ h) :=
      (congrArg Real.sqrt (xs h a)).trans (Real.sqrt_mul ENNReal.toReal_nonneg _)
    simp_rw [H, avg_const (ps h)]
    have hz : Real.sqrt w₁.toReal ≤ Z₁ h := Real.sqrt_le_sqrt (xb h hh)
    have hs : err₁ h / 2 ≤ 1 - Real.sqrt (q₁ h) := by
      dsimp only [err₁]
      nlinarith only [Real.sq_sqrt (show 0 ≤ q₁ h from ENNReal.toReal_nonneg),
        sq_nonneg (1 - Real.sqrt (q₁ h))]
    calc
      c₁ * err₁ h = Real.sqrt w₁.toReal * (err₁ h / 2) := by dsimp only [c₁]; ring
      _ ≤ Z₁ h * (err₁ h / 2) :=
        mul_le_mul_of_nonneg_right hz (div_nonneg (err₁n h) (by norm_num))
      _ ≤ Z₁ h * (1 - Real.sqrt (q₁ h)) := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
      _ = _ := by ring
  let t := gap / 2
  have tpos : 0 < t := by dsimp [t]; positivity
  let k₁ := 2 / c₁
  let k₂ := (2 / t) / c₂
  have k₁n : 0 ≤ k₁ := div_nonneg (by norm_num) c₁pos.le
  have k₂n : 0 ≤ k₂ := div_nonneg (div_nonneg (by norm_num) tpos.le) c₂pos.le
  have k₁c : k₁ * c₁ = 2 := div_mul_cancel₀ _ c₁pos.ne'
  have k₂c : k₂ * c₂ = 2 / t := div_mul_cancel₀ _ c₂pos.ne'
  have drift₂ (h : Hist) (hh : Reach h) :
      err₂ h - t ≤ k₂ * (Z₂ h - avg (p h) (fun a => Z₂ (next h a))) := by
    let A := ∑ a, Real.sqrt (p h a) * Real.sqrt (q₂ h a)
    have hA : avg (p h) (fun a => Z₂ (next h a)) = Z₂ h * A := by
      unfold avg A
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rcases (pn h a).eq_or_lt with hz | hp
      · simp [← hz]
      · simp only [Z₂, ys, ms]
        exact ratio_sqrt_step ENNReal.toReal_nonneg ENNReal.toReal_nonneg hp ENNReal.toReal_nonneg
    have hz : c₂ ≤ Z₂ h := Real.sqrt_le_sqrt ((le_div_iff₀ (mp h hh)).2 (yb h hh))
    have hb := affinity_error (p h) (q₂ h) (ps h) (predict_sum hm₂ _ (he₂ h hh))
      (pn h) (fun _ => ENNReal.toReal_nonneg) tpos
    have ha : 0 ≤ 1 - A := hb.2
    have he : err₂ h ≤ 2 / t * (1 - A) + t := hb.1
    have hZ : c₂ * (1 - A) ≤ Z₂ h - avg (p h) (fun a => Z₂ (next h a)) := by
      rw [hA]
      linarith only [mul_le_mul_of_nonneg_right hz ha]
    have hk := mul_le_mul_of_nonneg_left hZ k₂n
    rw [← mul_assoc, k₂c] at hk
    linarith
  let W (h : Hist) := k₁ * Z₁ h + k₂ * Z₂ h - δ * D h
  refine drift_impossible root ps pn closed W (-δ) (fun h _ => ?_) tpos (fun h hh => ?_)
  · have H := mul_le_mul_of_nonneg_left (Du h) hd
    have H₁ := mul_nonneg k₁n (Real.sqrt_nonneg (x h))
    have H₂ := mul_nonneg k₂n (Real.sqrt_nonneg (y h / mass h))
    change -δ ≤ k₁ * Real.sqrt (x h) + k₂ * Real.sqrt (y h / mass h) - δ * D h
    linarith only [H, H₁, H₂]
  · have Ha := mul_le_mul_of_nonneg_left (drift₁ h hh) k₁n
    rw [← mul_assoc, k₁c] at Ha
    have Hc := mul_le_mul_of_nonneg_left (Dl h hh) (sub_nonneg.mpr hd'.le)
    have Hd := mul_nonneg hd (err₁n h)
    have Hv : gap - 2 * err₁ h - err₂ h ≤
        δ * avg (p h) (fun a => D (next h a)) - δ * D h := by
      dsimp only [gap]
      nlinarith only [Hc, Hd, Db h hh]
    change t ≤ W h - avg (p h) (fun a => W (next h a))
    simp only [W, avg_sub, avg_add, avg_scale]
    have hgap : gap = 2 * t := by dsimp [t]; ring
    nlinarith only [Ha, drift₂ h hh, Hv, hgap]

end Proof

theorem zero_sum_gen : ZeroSumGenStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n _ _ G floor hf π h δ hd hd' hh
    exact Proof.part_a hf π h hd hd' hh
  · intro m n _ _ G floor hf I P π δ ε w L hg hm hd hd' _ hε D hL hpow
    exact Proof.part_b hf π hg hm hd hd' hε D hL hpow
  · intro m n _ _ G floor hf p I P π δ ε w hg hs hm hd hd' _ hε D
    exact Proof.part_c hf p π hg hs hm hd hd' hε D
  · intro m n _ _ G G₂ v floor I J P P₂ δ ε₁ ε₂ π₁ π₂ w₁ w₂ ht hp hq hf _
      hm₁ hm₂ hd hd' _ _ hε opt₁ opt₂ dom
    obtain ⟨p, hs₁⟩ := hp
    obtain ⟨q, hs₂⟩ := hq
    exact Proof.part_two P₂ π₁ π₂ ht p q hs₁ hs₂ hf hm₁ hm₂ hd hd' hε opt₁ opt₂ dom.1 dom.2

end GrainOfTruth.Games.ZeroSumGen
