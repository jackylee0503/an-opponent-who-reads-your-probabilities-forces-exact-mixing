import Library.GrainOfTruth.Paper1.Games.FiniteGames
import Library.GrainOfTruth.Paper2.H4MeasurePrior
import Library.GrainOfTruth.Paper3.MatchingPenniesDiscountCountability

namespace GrainOfTruth.Games.OracleMismatchImpossibility

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.MatchingPenniesDiscountCountability

/-- Deterministic myopic stage exploiter in 2×2 Matching Pennies: plays `1` whenever
Player 1 puts probability `≥ 1/2` on `0`, and `0` otherwise. -/
noncomputable def myopicExploiter (π₁ : Policy (Fin 2) (Fin 2)) :
    History (Fin 2) (Fin 2) → Fin 2 :=
  fun h => if (1 / 2 : ℝ) ≤ (π₁ h 0).toReal then 1 else 0

/-- Pure-opponent point prior giving weight `1` to `ofPureOpponent opp`; its `normalizedValue`
is the exact true normalized discounted value against `opp` on every `opp`-consistent history. -/
noncomputable def pointPrior (opp : History (Fin 2) (Fin 2) → Fin 2) :
    FiniteSemimeasurePrior 2 2 Unit where
  kernel _ := ofPureOpponent opp
  weight _ := 1
  total_le_one := by simp

/-- View a Player 1 policy `π` as a `FiniteOpponentSemimeasure 2 2` (measure kernel). -/
noncomputable def policyKernel (π : Policy (Fin 2) (Fin 2)) : FiniteOpponentSemimeasure 2 2 where
  moveMass h a := π h a
  mass_le_one h := by
    have h1 : (∑ a : Fin 2, π h a) = 1 := by
      simpa [tsum_fintype] using (π h).tsum_coe
    exact h1.le

/-- Prior `P` dominates pure opponent `opp` with constant `w > 0` on all `opp`-consistent
histories (in particular holds whenever `∃ i, P.weight i = w ∧ P.kernel i = ofPureOpponent opp`). -/
def DominatesPure {Index : Type} (P : FiniteSemimeasurePrior 2 2 Index)
    (opp : History (Fin 2) (Fin 2) → Fin 2) (w : ℝ≥0∞) : Prop :=
  0 < w ∧ ∀ h : History (Fin 2) (Fin 2),
    matchingPenniesGame.historyMass (ofPureOpponent opp) h = 1 →
      w ≤ matchingPenniesGame.evidence P h

/-- `ε`-Bayes-optimality at every positive-evidence history (Leike/Hutter AIXI convention). -/
def EpsOptimalAll {Index : Type} (P : FiniteSemimeasurePrior 2 2 Index)
    (δ ε : ℝ) (π : Policy (Fin 2) (Fin 2)) : Prop :=
  ∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
    0 < matchingPenniesGame.evidence P h →
      matchingPenniesGame.normalizedValue P ρ δ h ≤
        matchingPenniesGame.normalizedValue P π δ h + ε

/-- Axiomatic reflective-oracle system capturing Wyeth et al. (2025) Def. 7 (completed
measure kernels `λ̄^O_T`) and App. C ("Reflectivity on subsets", l.1803–1816, applied to
two never-halting programs `T₁, T₂`). -/
structure ReflectiveOracleSystem where
  Prog : Type
  Oracle : Type
  IsReflective : Oracle → Prop
  completion : Oracle → Prog → FiniteOpponentSemimeasure 2 2
  completion_isMeasure : ∀ O T, IsReflective O → IsMeasureKernel (completion O T)
  universalPrior : (O : Oracle) → IsReflective O → FiniteSemimeasurePrior 2 2 Prog
  universalPrior_kernel : ∀ O hO T, (universalPrior O hO).kernel T = completion O T
  universalPrior_weight_pos : ∀ O hO T, 0 < (universalPrior O hO).weight T
  pair_extension :
    ∀ (μ₁ μ₂ : FiniteOpponentSemimeasure 2 2),
      IsMeasureKernel μ₁ → IsMeasureKernel μ₂ →
      ∃ (O : Oracle) (_hO : IsReflective O) (T₁ T₂ : Prog),
        completion O T₁ = μ₁ ∧ completion O T₂ = μ₂

/-- Paper 3 Pillar 1 (Sharp Quantitative Oracle-Mismatch Impossibility in 2×2 Matching Pennies):
1. (Stage exploitation & persistent `γ < 1/2` Nash failure) For every `π₁`, letting
   `π₂ := myopicExploiter π₁`, at every `π₂`-consistent history `h` and every `δ ∈ [0, 1)`,
   Player 1's true normalized value against `π₂` is `≤ 1/2` while copying `π₂` earns `1`
   (true regret `≥ 1/2` everywhere).
2. (Sharp quantitative `δ`-free GoT collapse, `ε < 1/2`) For every measure prior `P₁`,
   policy `π₁`, `δ₁ ∈ [0, 1)`, `ε ∈ [0, 1/2)`, dominance constant `w`, and horizon `L ≥ 1`
   with `δ₁ ^ L ≤ (1/2 - ε) / 4`, if `DominatesPure P₁ (myopicExploiter π₁) w`, then there
   exist a positive-evidence history `h` of explicitly bounded length
   `h.length < (Nat.floor (Real.log (1 / w.toReal) / ((1/2 - ε) / (8 * (2 : ℝ) ^ L))) + 1) * L`
   and a policy `ρ` beating `π₁` by strictly more than `ε`.
3. (On-policy `π₁`-reachable GoT collapse, `ε < (1 - δ₁) / 2`) Under the same hypotheses
   for `0 ≤ ε < (1 - δ₁) / 2`, there exist a `π₁`-reachable positive-evidence history `h`
   and policy `ρ` beating `π₁` by strictly more than `ε`.
4. (Axiomatic `ReflectiveOracleSystem` mismatch, `O₁ ≠ O₂`) For every `S : ReflectiveOracleSystem`,
   every reflective oracle `O₁`, every `δ₁ ∈ [0, 1)`, every `ε ∈ [0, 1/2)`, and every
   `EpsOptimalAll (S.universalPrior O₁ hO₁) δ₁ ε π₁`, there exist a reflective oracle `O₂ ≠ O₁`
   and programs `T₁, T₂` such that `S.completion O₂ T₁ = policyKernel π₁`,
   `S.completion O₂ T₂ = ofPureOpponent (myopicExploiter π₁)`, yet
   `∀ T, S.completion O₁ T ≠ ofPureOpponent (myopicExploiter π₁)` (GoT collapse for Player 1). -/
def OracleMismatchStatement : Prop :=
  (∀ (π₁ : Policy (Fin 2) (Fin 2)) (h : History (Fin 2) (Fin 2)) (δ : ℝ),
    0 ≤ δ → δ < 1 →
    matchingPenniesGame.historyMass (ofPureOpponent (myopicExploiter π₁)) h = 1 →
    matchingPenniesGame.normalizedValue (pointPrior (myopicExploiter π₁)) π₁ δ h ≤ 1 / 2 ∧
    matchingPenniesGame.normalizedValue (pointPrior (myopicExploiter π₁))
      (fun u => PMF.pure (myopicExploiter π₁ u)) δ h = 1) ∧
  (∀ (Index : Type) (P₁ : FiniteSemimeasurePrior 2 2 Index)
    (π₁ : Policy (Fin 2) (Fin 2)) (δ₁ ε : ℝ) (w : ℝ≥0∞) (L : ℕ),
    (∀ i, IsMeasureKernel (P₁.kernel i)) →
    0 ≤ δ₁ → δ₁ < 1 → 0 ≤ ε → ε < 1 / 2 →
    DominatesPure P₁ (myopicExploiter π₁) w →
    0 < L → δ₁ ^ L ≤ (1 / 2 - ε) / 4 →
    ∃ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
      h.length <
        (Nat.floor (Real.log (1 / w.toReal) / ((1 / 2 - ε) / (8 * (2 : ℝ) ^ L))) + 1) * L ∧
      0 < matchingPenniesGame.evidence P₁ h ∧
      matchingPenniesGame.normalizedValue P₁ π₁ δ₁ h + ε <
        matchingPenniesGame.normalizedValue P₁ ρ δ₁ h) ∧
  (∀ (Index : Type) (P₁ : FiniteSemimeasurePrior 2 2 Index)
    (π₁ : Policy (Fin 2) (Fin 2)) (δ₁ ε : ℝ) (w : ℝ≥0∞),
    (∀ i, IsMeasureKernel (P₁.kernel i)) →
    0 ≤ δ₁ → δ₁ < 1 → 0 ≤ ε → ε < (1 - δ₁) / 2 →
    DominatesPure P₁ (myopicExploiter π₁) w →
    ∃ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
      0 < π₁.historyMass h ∧
      0 < matchingPenniesGame.evidence P₁ h ∧
      matchingPenniesGame.normalizedValue P₁ π₁ δ₁ h + ε <
        matchingPenniesGame.normalizedValue P₁ ρ δ₁ h) ∧
  (∀ (S : ReflectiveOracleSystem) (O₁ : S.Oracle) (hO₁ : S.IsReflective O₁)
    (δ₁ ε : ℝ) (π₁ : Policy (Fin 2) (Fin 2)),
    0 ≤ δ₁ → δ₁ < 1 → 0 ≤ ε → ε < 1 / 2 →
    EpsOptimalAll (S.universalPrior O₁ hO₁) δ₁ ε π₁ →
    ∃ (O₂ : S.Oracle) (_hO₂ : S.IsReflective O₂) (T₁ T₂ : S.Prog),
      O₂ ≠ O₁ ∧
      S.completion O₂ T₁ = policyKernel π₁ ∧
      S.completion O₂ T₂ = ofPureOpponent (myopicExploiter π₁) ∧
      (∀ T : S.Prog, S.completion O₁ T ≠ ofPureOpponent (myopicExploiter π₁)))

namespace Proof

open GrainOfTruth.Games.MatchingPenniesDiscountCountability.Proof

open RewardableZeroCounterGame

local notation "G" => matchingPenniesGame
local notation "child" => finiteChild matchingPenniesGame
local notation "V" => matchingPenniesGame.normalizedValue
local notation "q" => matchingPenniesGame.predictReal
local notation "E" => matchingPenniesGame.evidence
local notation "e" => evidenceReal matchingPenniesGame
local notation "pay" => matchingPenniesGame.payoff

variable {Index : Type}
variable (P : FiniteSemimeasurePrior 2 2 Index) (opp : Hist → Fin 2)

private abbrev good (h : Hist) := (G).historyMass (ofPureOpponent opp) h = 1

private theorem good_nil : good opp [] := by simp [good, historyMass]

private theorem good_step {h : Hist} (hh : good opp h) (a : Fin 2) :
    good opp (child h a (opp h)) := by
  change (G).historyMass (ofPureOpponent opp) (child h a (opp h)) = 1
  rw [mass_child, hh]
  simp [ofPureOpponent]

private theorem policy_step (ρ : Pol) (h : Hist) (a b : Fin 2) :
    ρ.historyMass (child h a b) = ρ.historyMass h * ρ h a := by
  simp [finiteChild, Policy.historyMass]

private theorem row_total (ρ : Pol) (h : Hist) :
    (ρ h 0).toReal + (ρ h 1).toReal = 1 := by
  simpa only [Fin.sum_univ_two] using finite_policy_toReal_sum ρ h

private theorem matching_score (ρ : Pol) (h : Hist) (b : Fin 2) :
    (∑ a : Fin 2, (ρ h a).toReal * (pay a b : ℝ)) = (ρ h b).toReal := by
  fin_cases b <;> simp [Fin.sum_univ_two, matchingPenniesGame]

private theorem exploited (π : Pol) (h : Hist) : (π h (myopicExploiter π h)).toReal ≤ 1 / 2 := by
  unfold myopicExploiter
  split_ifs with H
  · linarith [row_total π h]
  · linarith

private noncomputable def copy : Pol := fun h => PMF.pure (opp h)

private theorem copy_mass (h : Hist) : (copy opp h (opp h)).toReal = 1 := by
  simp [copy]

private theorem q_nonneg (h : Hist) (b : Fin 2) : 0 ≤ q P h b := ENNReal.toReal_nonneg

private theorem q_le_one (h : Hist) (b : Fin 2) : q P h b ≤ 1 :=
  (Finset.single_le_sum (fun j _ => q_nonneg P h j) (Finset.mem_univ b)).trans
    (finite_predictReal_sum_le G P h)

private noncomputable def rowAvg (ρ : Pol) (h : Hist) (f : Fin 2 → ℝ) : ℝ :=
  ∑ a, (ρ h a).toReal * f a

private theorem row_mono (ρ : Pol) (h : Hist) (f g : Fin 2 → ℝ) (H : ∀ a, f a ≤ g a) :
    rowAvg ρ h f ≤ rowAvg ρ h g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (H a) ENNReal.toReal_nonneg

private theorem row_const_add (ρ : Pol) (h : Hist) (c d : ℝ) (f : Fin 2 → ℝ) :
    rowAvg ρ h (fun a => c + d * f a) = c + d * rowAvg ρ h f := by
  unfold rowAvg
  simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
    finite_policy_toReal_sum, one_mul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem row_nonneg (ρ : Pol) (h : Hist) (f : Fin 2 → ℝ) (H : ∀ a, 0 ≤ f a) :
    0 ≤ rowAvg ρ h f :=
  Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (H a)

private theorem average_split (ρ : Pol) (h : Hist) (b : Fin 2)
    (he : ∑ j : Fin 2, q P h j = 1) (f : Fin 2 → Fin 2 → ℝ)
    (H : ∀ a j, 0 ≤ f a j ∧ f a j ≤ 1) :
    rowAvg ρ h (fun a => f a b) - (1 - q P h b) ≤ average P ρ h f ∧
      average P ρ h f ≤ rowAvg ρ h (fun a => f a b) + (1 - q P h b) := by
  have hb (a : Fin 2) :
      f a b - (1 - q P h b) ≤ ∑ j : Fin 2, q P h j * f a j ∧
        (∑ j : Fin 2, q P h j * f a j) ≤ f a b + (1 - q P h b) := by
    rw [Fin.sum_univ_two] at he ⊢
    fin_cases b
    · change f a 0 - (1 - q P h 0) ≤ _ ∧ _ ≤ f a 0 + (1 - q P h 0)
      rw [show 1 - q P h 0 = q P h 1 by linarith]
      constructor <;> nlinarith [mul_nonneg (q_nonneg P h 1) (H a 0).1,
        mul_nonneg (q_nonneg P h 1) (H a 1).1,
        mul_nonneg (q_nonneg P h 1) (sub_nonneg.mpr (H a 0).2),
        mul_nonneg (q_nonneg P h 1) (sub_nonneg.mpr (H a 1).2),
        congrArg (· * f a 0) he]
    · change f a 1 - (1 - q P h 1) ≤ _ ∧ _ ≤ f a 1 + (1 - q P h 1)
      rw [show 1 - q P h 1 = q P h 0 by linarith]
      constructor <;> nlinarith [mul_nonneg (q_nonneg P h 0) (H a 0).1,
        mul_nonneg (q_nonneg P h 0) (H a 1).1,
        mul_nonneg (q_nonneg P h 0) (sub_nonneg.mpr (H a 0).2),
        mul_nonneg (q_nonneg P h 0) (sub_nonneg.mpr (H a 1).2),
        congrArg (· * f a 1) he]
  change _ ≤ rowAvg ρ h (fun a => ∑ j, q P h j * f a j) ∧
    rowAvg ρ h (fun a => ∑ j, q P h j * f a j) ≤ _
  constructor
  · have Hlower := row_mono ρ h _ _ (fun a => (hb a).1)
    have Hr := row_const_add ρ h (-(1 - q P h b)) 1 (fun a => f a b)
    simp only [one_mul] at Hr
    rw [show (fun a => f a b - (1 - q P h b)) =
      (fun a => -(1 - q P h b) + f a b) by funext a; ring] at Hlower
    rw [Hr] at Hlower
    linarith
  · have Hupper := row_mono ρ h _ _ (fun a => (hb a).2)
    have Hr := row_const_add ρ h (1 - q P h b) 1 (fun a => f a b)
    simp only [one_mul] at Hr
    simp_rw [add_comm (f _ b) (1 - q P h b)] at Hupper
    rw [Hr] at Hupper
    linarith

private noncomputable def loss (ρ : Pol) : ℕ → Hist → ℝ
  | 0, _ => 0
  | n + 1, h => (1 - q P h (opp h)) +
      rowAvg ρ h (fun a => loss ρ n (child h a (opp h)))

private theorem loss_nonneg (ρ : Pol) (n : ℕ) (h : Hist) : 0 ≤ loss P opp ρ n h := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (sub_nonneg.mpr (q_le_one P h (opp h))) (row_nonneg ρ h _ fun a => ih _)

private theorem uniform_mass (h : Hist) (a : Fin 2) : (uniform h a).toReal = 1 / 2 := by
  simp [uniform, ENNReal.toReal_inv]

private theorem loss_compare (ρ : Pol) (n : ℕ) (h : Hist) :
    loss P opp ρ n h ≤ (2 : ℝ)^n * loss P opp uniform n h := by
  induction n generalizing h with
  | zero => simp [loss]
  | succ n ih =>
    rw [loss, loss, pow_succ]
    have H (a : Fin 2) :
        (ρ h a).toReal * loss P opp ρ n (child h a (opp h)) ≤
          ((2 : ℝ)^n * 2) *
            ((uniform h a).toReal * loss P opp uniform n (child h a (opp h))) := by
      rw [uniform_mass]
      have hρ : (ρ h a).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (ρ h) a)
      calc
        _ ≤ 1 * loss P opp ρ n (child h a (opp h)) :=
          mul_le_mul_of_nonneg_right hρ (loss_nonneg P opp ρ n _)
        _ ≤ _ := by convert ih (child h a (opp h)) using 1 <;> ring
    have Hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin 2))) => H a)
    rw [← Finset.mul_sum] at Hsum
    have Hbase : 1 - q P h (opp h) ≤ (2 : ℝ)^n * 2 * (1 - q P h (opp h)) := by
      have Hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      exact le_mul_of_one_le_left (sub_nonneg.mpr (q_le_one P h (opp h))) (by linarith)
    unfold rowAvg
    rw [mul_add]
    linarith

private theorem rowAffine (ρ : Pol) (h : Hist) (c d : ℝ) (f g : Fin 2 → ℝ) :
    rowAvg ρ h (fun a => c * f a + d * g a) =
      c * rowAvg ρ h f + d * rowAvg ρ h g := by
  unfold rowAvg
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem value_window (ρ : Pol) {δ s : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hm : ∀ i, IsMeasureKernel (P.kernel i))
    (he : ∀ h, good opp h → 0 < E P h) (n : ℕ) (h : Hist) (hh : good opp h) :
    ((∀ u, (ρ u (opp u)).toReal ≤ s) →
      V P ρ δ h ≤ s * (1 - δ^n) + δ^n + loss P opp ρ n h) ∧
    ((∀ u, s ≤ (ρ u (opp u)).toReal) →
      s * (1 - δ^n) - loss P opp ρ n h ≤ V P ρ δ h) := by
  induction n generalizing h with
  | zero =>
    simpa [loss] using ⟨fun _ => (normalized_bounds P ρ hd hd' h).2,
      fun _ => (normalized_bounds P ρ hd hd' h).1⟩
  | succ n ih =>
    let f (a b : Fin 2) := (1 - δ) * (pay a b : ℝ) + δ * V P ρ δ (child h a b)
    have hf (a b : Fin 2) : 0 ≤ f a b ∧ f a b ≤ 1 := by
      have H := normalized_bounds P ρ hd hd' (child h a b)
      have hlo : (0 : ℝ) ≤ pay a b := by exact_mod_cast (G).payoff_nonneg a b
      have hhi : (pay a b : ℝ) ≤ 1 := by exact_mod_cast (G).payoff_le_one a b
      dsimp [f]
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hd'.le) hlo) (mul_nonneg hd H.1)
      · nlinarith [mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hd'.le),
          mul_le_mul_of_nonneg_left H.2 hd]
    have H := average_split P ρ h (opp h) (predict_sum P hm h (he h hh)) f hf
    rw [bellman P ρ hd hd' h]
    change (_ → average P ρ h f ≤ _) ∧ (_ → _ ≤ average P ρ h f)
    -- Separate the immediate reward and the continuation on the consistent branch.
    have Hr : rowAvg ρ h (fun a => f a (opp h)) =
        (1 - δ) * (ρ h (opp h)).toReal +
          δ * rowAvg ρ h (fun a => V P ρ δ (child h a (opp h))) := by
      rw [show (fun a => f a (opp h)) =
        (fun a => (1 - δ) * (pay a (opp h) : ℝ) + δ * V P ρ δ (child h a (opp h))) from rfl,
        rowAffine]
      rw [show rowAvg ρ h (fun a => (pay a (opp h) : ℝ)) = (ρ h (opp h)).toReal from
        matching_score ρ h (opp h)]
    rw [Hr] at H
    constructor
    · intro hs
      have Hc := row_mono ρ h _ _ fun a => (ih _ (good_step opp hh a)).1 hs
      have Hr' := row_const_add ρ h (s * (1 - δ^n) + δ^n) 1
        (fun a => loss P opp ρ n (child h a (opp h)))
      simp only [one_mul] at Hr'
      rw [Hr'] at Hc
      have Hloss := row_nonneg ρ h _ fun a => loss_nonneg P opp ρ n (child h a (opp h))
      rw [loss, pow_succ]
      nlinarith [H.2, mul_le_mul_of_nonneg_left Hc hd,
        mul_le_mul_of_nonneg_left (hs h) (sub_nonneg.mpr hd'.le),
        mul_le_mul_of_nonneg_right hd'.le Hloss]
    · intro hs
      have Hc := row_mono ρ h _ _ fun a => (ih _ (good_step opp hh a)).2 hs
      have Hr' := row_const_add ρ h (s * (1 - δ^n)) (-1)
        (fun a => loss P opp ρ n (child h a (opp h)))
      simp only [neg_one_mul, ← sub_eq_add_neg] at Hr'
      rw [Hr'] at Hc
      have Hloss := row_nonneg ρ h _ fun a => loss_nonneg P opp ρ n (child h a (opp h))
      rw [loss, pow_succ]
      nlinarith [H.1, mul_le_mul_of_nonneg_left Hc hd,
        mul_le_mul_of_nonneg_left (hs h) (sub_nonneg.mpr hd'.le),
        mul_le_mul_of_nonneg_right hd'.le Hloss]


private theorem dome_pos {w : ℝ≥0∞} (D : DominatesPure P opp w) {h : Hist}
    (hh : good opp h) : 0 < E P h := D.1.trans_le (D.2 h hh)

private theorem domreal {w : ℝ≥0∞} (D : DominatesPure P opp w) :
    0 < w.toReal ∧ ∀ h, good opp h → w.toReal ≤ e P h := by
  refine ⟨ENNReal.toReal_pos D.1.ne' ?_, fun h hh => ENNReal.toReal_mono
    (evidence_finite P h) (D.2 h hh)⟩
  exact ne_top_of_le_ne_top (evidence_finite P []) (D.2 [] (good_nil opp))

private theorem log_step {w : ℝ≥0∞} (D : DominatesPure P opp w) {h : Hist}
    (hh : good opp h) (a : Fin 2) :
    Real.log (e P (child h a (opp h))) + (1 - q P h (opp h)) ≤ Real.log (e P h) := by
  have H := (finite_evidence_step G P h a).1 (opp h)
  have he := (domreal P opp D).1.trans_le ((domreal P opp D).2 h hh)
  have he' := (domreal P opp D).1.trans_le ((domreal P opp D).2 _ (good_step opp hh a))
  have hq : 0 < q P h (opp h) := by
    by_contra! hle
    rw [← H] at he'
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos he.le hle)) he'
  rw [← H, Real.log_mul he.ne' hq.ne']
  linarith [Real.log_le_sub_one_of_pos hq]

private theorem row_witness (ρ : Pol) (h : Hist) (f : Fin 2 → ℝ) :
    ∃ a : Fin 2, 0 < ρ h a ∧ rowAvg ρ h f ≤ f a := by
  by_contra! H
  have hsum : (∑ a : Fin 2, (ρ h a).toReal * (f a - rowAvg ρ h f)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, finite_policy_toReal_sum, one_mul]
    exact sub_self _
  obtain ⟨a, ha⟩ := exists_row ρ h
  have hneg (b : Fin 2) : (ρ h b).toReal * (f b - rowAvg ρ h f) ≤ 0 := by
    by_cases hb : 0 < ρ h b
    · exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (sub_nonpos.mpr (H b hb).le)
    · rw [show ρ h b = 0 from le_antisymm (le_of_not_gt hb) bot_le, ENNReal.toReal_zero, zero_mul]
  have ha' := ENNReal.toReal_pos ha.ne' (PMF.apply_ne_top (ρ h) a)
  have hlt : (ρ h a).toReal * (f a - rowAvg ρ h f) < 0 :=
    mul_neg_of_pos_of_neg ha' (sub_neg.mpr (H a ha))
  have := Finset.sum_lt_sum (fun b (_ : b ∈ (Finset.univ : Finset (Fin 2))) => hneg b)
    ⟨a, Finset.mem_univ _, hlt⟩
  simp [hsum] at this

private theorem descend {w : ℝ≥0∞} (D : DominatesPure P opp w) (ρ : Pol) (n : ℕ)
    (h : Hist) (hh : good opp h) (hρ : 0 < ρ.historyMass h) :
    ∃ u : Hist, good opp u ∧ 0 < ρ.historyMass u ∧ u.length = h.length + n ∧
      Real.log (e P u) + loss P opp ρ n h ≤ Real.log (e P h) := by
  induction n generalizing h with
  | zero => exact ⟨h, hh, hρ, by simp, by simp [loss]⟩
  | succ n ih =>
    obtain ⟨a, ha, hmax⟩ := row_witness ρ h (fun a => loss P opp ρ n (child h a (opp h)))
    have hmass : 0 < ρ.historyMass (child h a (opp h)) := by
      rw [policy_step]
      exact ENNReal.mul_pos hρ.ne' ha.ne'
    obtain ⟨u, hu, huρ, hlen, H⟩ :=
      ih (child h a (opp h)) (good_step opp hh a) hmass
    refine ⟨u, hu, huρ, ?_, ?_⟩
    · simp [finiteChild] at hlen
      omega
    · rw [loss]
      linarith [log_step P opp D hh a]

private theorem short_block {w : ℝ≥0∞} (D : DominatesPure P opp w) (ρ : Pol)
    (L : ℕ) (hL : 0 < L) {η : ℝ} (hη : 0 < η) :
    ∃ h : Hist, good opp h ∧ 0 < ρ.historyMass h ∧
      h.length < (Nat.floor (Real.log (1 / w.toReal) / η) + 1) * L ∧
      loss P opp ρ L h < η := by
  let C := Nat.floor (Real.log (1 / w.toReal) / η) + 1
  by_contra! no
  change ∀ h : Hist, good opp h → 0 < ρ.historyMass h → h.length < C * L →
    η ≤ loss P opp ρ L h at no
  have H (c : ℕ) (hc : c ≤ C) :
      ∃ h : Hist, good opp h ∧ 0 < ρ.historyMass h ∧ h.length = c * L ∧
        Real.log (e P h) ≤ Real.log (e P []) - (c : ℝ) * η := by
    induction c with
    | zero => exact ⟨[], good_nil opp, by simp [Policy.historyMass], by simp, by simp⟩
    | succ c ih =>
      obtain ⟨h, hh, hρ, hlen, hlog⟩ := ih (by omega)
      have hlt : h.length < C * L := by rw [hlen]; exact Nat.mul_lt_mul_of_pos_right (by omega) hL
      obtain ⟨u, hu, huρ, hul, H⟩ := descend P opp D ρ L h hh hρ
      refine ⟨u, hu, huρ, by rw [hul, hlen, Nat.succ_mul], ?_⟩
      push_cast
      linarith [no h hh hρ hlt]
  obtain ⟨h, hh, _, _, hlog⟩ := H C le_rfl
  have hw := (domreal P opp D).1
  have hlower := Real.log_le_log hw ((domreal P opp D).2 h hh)
  have hroot : Real.log (e P []) ≤ 0 := by
    rw [← Real.log_one]
    exact Real.log_le_log (hw.trans_le ((domreal P opp D).2 [] (good_nil opp))) (by
      simpa only [evidenceReal, ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (finite_evidence_le_one G P []))
  have hfloor : Real.log (1 / w.toReal) / η < (C : ℝ) := by
    dsimp [C]
    push_cast
    exact Nat.lt_floor_add_one _
  have hstrict := (div_lt_iff₀ hη).mp hfloor
  rw [Real.log_div (by norm_num) hw.ne', Real.log_one] at hstrict
  linarith


private theorem point_evidence (h : Hist) (hh : good opp h) : E (pointPrior opp) h = 1 := by
  simpa [evidence, pointPrior] using hh

private theorem point_loss (ρ : Pol) (n : ℕ) (h : Hist) (hh : good opp h) :
    loss (pointPrior opp) opp ρ n h = 0 := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have H := (finite_evidence_step G (pointPrior opp) h 0).1 (opp h)
    simp only [evidenceReal, point_evidence opp h hh,
      point_evidence opp _ (good_step opp hh 0), ENNReal.toReal_one, one_mul] at H
    simp [loss, H, rowAvg, fun a => ih _ (good_step opp hh a)]

private theorem pure_value (π : Pol) (h : Hist) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hh : good (myopicExploiter π) h) :
    V (pointPrior (myopicExploiter π)) π δ h ≤ 1 / 2 ∧
      V (pointPrior (myopicExploiter π)) (copy (myopicExploiter π)) δ h = 1 := by
  let opp := myopicExploiter π
  let P := pointPrior opp
  have hm (i : Unit) : IsMeasureKernel (P.kernel i) := H4MeasurePrior.Proof.pure_measure opp
  have he (u : Hist) (hu : good opp u) : 0 < E P u := by
    change 0 < E (pointPrior opp) u
    rw [point_evidence opp u hu]
    exact zero_lt_one
  change V P π δ h ≤ 1 / 2 ∧ V P (copy opp) δ h = 1
  constructor
  · by_contra! hbad
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hbad) hd'
    have H := (value_window P opp π hd hd' hm he n h hh).1 (exploited π)
    rw [show loss P opp π n h = 0 from point_loss opp π n h hh] at H
    linarith [pow_nonneg hd n]
  · apply le_antisymm (normalized_bounds P (copy opp) hd hd' h).2
    by_contra! hbad
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hbad) hd'
    have H := (value_window P opp (copy opp) hd hd' hm he n h hh).2
      (fun u => (copy_mass opp u).ge)
    rw [show loss P opp (copy opp) n h = 0 from point_loss opp (copy opp) n h hh] at H
    linarith

private theorem bounded_failure (π : Pol) {δ ε : ℝ} {w : ℝ≥0∞} {L : ℕ}
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (hd : 0 ≤ δ) (hd' : δ < 1) (hε : ε < 1 / 2)
    (D : DominatesPure P (myopicExploiter π) w) (hL : 0 < L)
    (hpow : δ^L ≤ (1 / 2 - ε) / 4) :
    ∃ (h : Hist) (ρ : Pol),
      h.length < (Nat.floor (Real.log (1 / w.toReal) / ((1 / 2 - ε) / (8 * (2 : ℝ)^L))) + 1) * L ∧
      0 < E P h ∧ V P π δ h + ε < V P ρ δ h := by
  let opp := myopicExploiter π
  let Δ := 1 / 2 - ε
  let η := Δ / (8 * (2 : ℝ)^L)
  have hΔ : 0 < Δ := sub_pos.mpr hε
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨h, hh, _, hlen, hloss⟩ := short_block P opp D uniform L hL hη
  refine ⟨h, copy opp, hlen, dome_pos P opp D hh, ?_⟩
  have H (ρ : Pol) : loss P opp ρ L h ≤ Δ / 8 := by
    have H := loss_compare P opp ρ L h
    apply H.trans
    have hhη := mul_le_mul_of_nonneg_left hloss.le (show 0 ≤ (2 : ℝ)^L by positivity)
    have hcancel : (2 : ℝ)^L * η = Δ / 8 := by dsimp [η]; field_simp
    rwa [hcancel] at hhη
  have Hπ := (value_window P opp π hd hd' hm
    (fun _ hu => dome_pos P opp D hu) L h hh).1 (exploited π)
  have Hcopy := (value_window P opp (copy opp) hd hd' hm
    (fun _ hu => dome_pos P opp D hu) L h hh).2 (fun u => (copy_mass opp u).ge)
  dsimp [Δ] at hΔ H
  linarith [H π, H (copy opp)]

private theorem force_value {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (h : Hist)
    (he : 0 < E P h) (a : Fin 2) :
    V P (ChronologicalPrior.forceAction uniform h a) δ h = (1 - δ) * q P h a + δ / 2 := by
  classical
  let ρ := ChronologicalPrior.forceAction uniform h a
  have hcont (n : ℕ) (u : Hist) (hu : h.length < u.length) :
      (G).finiteValue P ρ δ n u = (G).finiteValue P uniform δ n u := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih =>
      have hne : u ≠ h := fun H => (ne_of_gt hu) (congrArg List.length H)
      simp only [finiteValue, ρ, ChronologicalPrior.forceAction, ite_eq_right hne]
      refine Finset.sum_congr rfl fun r _ => congrArg ((uniform u r).toReal * ·) ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ih _ (by simpa using Nat.lt_succ_of_lt hu)]
  have hc (b : Fin 2) : V P ρ δ (child h a b) = V P uniform δ (child h a b) := by
    unfold normalizedValue discountedValue
    have H (n : ℕ) := hcont n (child h a b) (by simp [finiteChild])
    simp_rw [H]
  have hhere : ρ h = PMF.pure a := by simp [ρ, ChronologicalPrior.forceAction]
  change V P ρ δ h = _
  rw [bellman P ρ hd hd' h]
  unfold average
  rw [hhere, Finset.sum_eq_single a]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    have hb (b : Fin 2) :
        q P h b * ((1 - δ) * (pay a b : ℝ) + δ * V P ρ δ (child h a b)) =
          q P h b * ((1 - δ) * (pay a b : ℝ) + δ * (1 / 2)) := by
      by_cases hp : 0 < q P h b
      · rw [hc b, uniform_value P hm hd hd' _ (child_pos P a he hp)]
      · rw [show q P h b = 0 from le_antisymm (le_of_not_gt hp) (q_nonneg P h b), zero_mul,
          zero_mul]
    simp_rw [hb, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, predict_sum P hm h he, one_mul]
    fin_cases a <;> simp [Fin.sum_univ_two, matchingPenniesGame] <;> ring
  · intro r _ hne
    rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero, zero_mul]
  · simp

private theorem reachable_failure (π : Pol) {δ ε : ℝ} {w : ℝ≥0∞}
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (hd : 0 ≤ δ) (hd' : δ < 1)
    (hε : ε < (1 - δ) / 2) (D : DominatesPure P (myopicExploiter π) w) :
    ∃ (h : Hist) (ρ : Pol), 0 < π.historyMass h ∧ 0 < E P h ∧
      V P π δ h + ε < V P ρ δ h := by
  let opp := myopicExploiter π
  let Δ := (1 - δ) / 2 - ε
  let η := Δ / 8
  have hΔ : 0 < Δ := sub_pos.mpr hε
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < Δ / 2 by positivity) hd'
  have hpow : δ^(n + 1) < Δ / 2 := calc
    _ ≤ δ^n := by simpa [pow_succ] using mul_le_mul_of_nonneg_left hd'.le (pow_nonneg hd n)
    _ < _ := hn
  obtain ⟨h, hh, hρ, _, hloss⟩ := short_block P opp D π (n + 1) (by omega) hη
  have he := dome_pos P opp D hh
  refine ⟨h, ChronologicalPrior.forceAction uniform h (opp h), hρ, he, ?_⟩
  have Hp : 1 - q P h (opp h) ≤ loss P opp π (n + 1) h :=
    le_add_of_nonneg_right (row_nonneg π h _ fun a => loss_nonneg P opp π n _)
  have Hπ := (value_window P opp π hd hd' hm
    (fun _ hu => dome_pos P opp D hu) (n + 1) h hh).1 (exploited π)
  rw [force_value P hd hd' hm h he]
  have Hcomp := mul_le_mul_of_nonneg_left (Hp.trans hloss.le) (sub_nonneg.mpr hd'.le)
  have Hη := mul_le_mul_of_nonneg_right (show 1 - δ ≤ 1 by linarith) hη.le
  dsimp [η, Δ] at hη hpow hloss Hcomp Hη
  linarith

private theorem oracle_failure (S : ReflectiveOracleSystem) (O₁ : S.Oracle)
    (hO₁ : S.IsReflective O₁) {δ ε : ℝ} (π : Pol) (hd : 0 ≤ δ) (hd' : δ < 1)
    (hε : ε < 1 / 2) (H : EpsOptimalAll (S.universalPrior O₁ hO₁) δ ε π) :
    ∃ (O₂ : S.Oracle) (_hO₂ : S.IsReflective O₂) (T₁ T₂ : S.Prog),
      O₂ ≠ O₁ ∧ S.completion O₂ T₁ = policyKernel π ∧
      S.completion O₂ T₂ = ofPureOpponent (myopicExploiter π) ∧
      (∀ T : S.Prog, S.completion O₁ T ≠ ofPureOpponent (myopicExploiter π)) := by
  let opp := myopicExploiter π
  let P := S.universalPrior O₁ hO₁
  have hm (T : S.Prog) : IsMeasureKernel (P.kernel T) := by
    rw [S.universalPrior_kernel]
    exact S.completion_isMeasure O₁ T hO₁
  have hexcl (T : S.Prog) : S.completion O₁ T ≠ ofPureOpponent opp := by
    intro ht
    have hk : P.kernel T = ofPureOpponent opp := (S.universalPrior_kernel O₁ hO₁ T).trans ht
    have D : DominatesPure P opp (P.weight T) := by
      refine ⟨S.universalPrior_weight_pos O₁ hO₁ T, fun h hh => ?_⟩
      have Hterm := component_le P T h
      rw [hk, hh, mul_one] at Hterm
      exact Hterm
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (1 / 2 - ε) / 4 by linarith) hd'
    have hpow : δ^(n + 1) ≤ (1 / 2 - ε) / 4 := calc
      _ ≤ δ^n := by simpa [pow_succ] using mul_le_mul_of_nonneg_left hd'.le (pow_nonneg hd n)
      _ ≤ _ := hn.le
    obtain ⟨h, ρ, _, he, hv⟩ := bounded_failure P π hm hd hd' hε D (by omega) hpow
    exact (not_lt_of_ge (H h ρ he)) hv
  have hp : IsMeasureKernel (policyKernel π) := fun h => by
    simpa [policyKernel, tsum_fintype] using (π h).tsum_coe
  obtain ⟨O₂, hO₂, T₁, T₂, h₁, h₂⟩ := S.pair_extension (policyKernel π)
    (ofPureOpponent opp) hp (H4MeasurePrior.Proof.pure_measure opp)
  refine ⟨O₂, hO₂, T₁, T₂, ?_, h₁, h₂, hexcl⟩
  intro heq
  subst O₂
  exact hexcl T₂ h₂

end Proof

/-- Paper 3 Pillar 1 (Sharp Quantitative Oracle-Mismatch Impossibility):
Proves all 4 parts: (1) persistent γ < 1/2 Nash failure against myopicExploiter,
(2) sharp δ-free ε < 1/2 quantitative GoT collapse with explicit round bound,
(3) on-policy π₁-reachable ε < (1 - δ₁)/2 GoT collapse, and
(4) axiomatic ReflectiveOracleSystem O₁ ≠ O₂ mismatch corollary. -/
theorem oracle_mismatch_impossibility : OracleMismatchStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro π h δ hd hd' hh
    exact Proof.pure_value π h hd hd' hh
  · intro Index P π δ ε w L hm hd hd' _ hε D hL hpow
    exact Proof.bounded_failure P π hm hd hd' hε D hL hpow
  · intro Index P π δ ε w hm hd hd' _ hε D
    exact Proof.reachable_failure P π hm hd hd' hε D
  · intro S O₁ hO₁ δ ε π hd hd' _ hε H
    exact Proof.oracle_failure S O₁ hO₁ π hd hd' hε H


end GrainOfTruth.Games.OracleMismatchImpossibility
