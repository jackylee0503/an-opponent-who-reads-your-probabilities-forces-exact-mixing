import Library.GrainOfTruth.Paper3.ActualPlayTie

/-! Paper 3, Section 5: above the critical error `(1-δ)/2` she can lean in a fixed share of the rounds, although she knows her
opponent (`w = 1`). The construction and most of the proof are those of `ActualPlaySharp`, whose last line says only that the
expected number of leans is unbounded. -/

namespace AboveTheCriticalError

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability

/-- For every `0 ≤ δ < 1` and every `ε > (1 - δ)/2` there are a strategy `π` and a reader `ν` with threshold `1/2` such that `π`
is `ε`-optimal at every possible history for the prior that contains only `ν`, and the expected number of leans among the first
`k` rounds is at least `c * k`, for some `c > 0` and every `k`. -/
def Statement : Prop :=
  ∀ (δ ε : ℝ), 0 ≤ δ → δ < 1 → (1 - δ) / 2 < ε →
    ∃ (π : Policy (Fin 2) (Fin 2)) (ν : FiniteOpponentSemimeasure 2 2),
      IsMeasureKernel ν ∧
      GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf π ν ∧
      DominatesKernelGame matchingPenniesGame (GrainOfTruth.Games.ApproxBoundary.pointPriorOf ν) ν 1 ∧
      (∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
        0 < matchingPenniesGame.evidence (GrainOfTruth.Games.ApproxBoundary.pointPriorOf ν) h →
        matchingPenniesGame.normalizedValue (GrainOfTruth.Games.ApproxBoundary.pointPriorOf ν) ρ δ h ≤
          matchingPenniesGame.normalizedValue (GrainOfTruth.Games.ApproxBoundary.pointPriorOf ν) π δ h + ε) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * k ≤ GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame ν π
        ({h | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) k []

namespace Proof

open GrainOfTruth.Games.ApproxBoundary
open GrainOfTruth.Games.ApproxBoundary.Proof
open GrainOfTruth.Games.ActualPlayCount (pathSum)
open RewardableZeroCounterGame Filter
open scoped Topology

local notation "MP" => matchingPenniesGame
local notation "Hist" => History (Fin 2) (Fin 2)
local notation "Pol" => Policy (Fin 2) (Fin 2)
local notation "child" => finiteChild matchingPenniesGame

private theorem child_length (h : Hist) (a b : Fin 2) :
    (child h a b).length = h.length + 1 := by
  simp [finiteChild]

private noncomputable def cap (M d : ℕ) : ℝ := if d % M = 0 then 1 else 1 / 2
private noncomputable def gap (M : ℕ) (η : ℝ) (d : ℕ) : ℝ :=
  if d % M = 0 then 1 / 2 + η else 0
private def wait (M d : ℕ) : ℕ := if d % M = 0 then 0 else M - d % M

private theorem wait_tilt {M d : ℕ} (hM : 0 < M) (hd : d % M = 0) :
    wait M (d + 1) = M - 1 := by
  have hn : (d + 1) % M = 1 % M := by rw [Nat.add_mod, hd, zero_add, Nat.mod_mod]
  by_cases hm : M = 1
  · simp [wait, hm, Nat.mod_one]
  · have hlt : 1 < M := by omega
    simp [wait, hn, Nat.mod_eq_of_lt hlt]

private theorem wait_other {M d : ℕ} (hM : 0 < M) (hd : d % M ≠ 0) :
    wait M d = wait M (d + 1) + 1 := by
  have hr := Nat.mod_lt d hM
  have hlt : 1 < M := by omega
  have hn : (d + 1) % M = (d % M + 1) % M := by
    conv_lhs => rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]
  by_cases he : d % M + 1 = M
  · simp [wait, hd, hn, he]
    omega
  · have hh : d % M + 1 < M := by omega
    simp only [wait, ite_eq_right hd, hn, Nat.mod_eq_of_lt hh, Nat.add_one_ne_zero, ite_false]
    omega

private theorem coin_nonneg {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (b : Fin 2) :
    0 ≤ coin p b := by
  fin_cases b <;> simp [coin, h₀, sub_nonneg.mpr h₁]

private theorem coin_total {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    ∑ b : Fin 2, ENNReal.ofReal (coin p b) = 1 := by
  rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (coin_nonneg h₀ h₁ 0) (coin_nonneg h₀ h₁ 1)]
  simp [coin]

private theorem weighted_const (ρ : Pol) (h : Hist) (q : Fin 2 → ℝ)
    (hq : ∑ b, q b = 1) (x : ℝ) :
    (∑ a : Fin 2, (ρ h a).toReal * ∑ b, q b * x) = x := by
  simp_rw [← Finset.sum_mul, hq, one_mul]
  rw [finite_policy_toReal_sum, one_mul]

private theorem trunc_split {ν : FiniteOpponentSemimeasure 2 2} (ρ : Pol) (δ : ℝ)
    (k : ℕ) (h : Hist) (hh : 0 < (MP).historyMass ν h) :
    trunc MP (pointPriorOf ν) ρ δ (k + 1) h =
      (1 - δ) * (∑ a : Fin 2, (ρ h a).toReal * (ν.moveMass h a).toReal) +
        δ * (∑ a : Fin 2, (ρ h a).toReal * ∑ b : Fin 2, (ν.moveMass h b).toReal *
          trunc MP (pointPriorOf ν) ρ δ k (child h a b)) := by
  have stage (a : Fin 2) :
      (∑ b : Fin 2, (ν.moveMass h b).toReal * ((MP).payoff a b : ℝ)) =
        (ν.moveMass h a).toReal := by
    fin_cases a <;> norm_num [Fin.sum_univ_two, matchingPenniesGame]
  have split_column (a : Fin 2) :
      (∑ b : Fin 2, (ν.moveMass h b).toReal *
        ((1 - δ) * ((MP).payoff a b : ℝ) +
          δ * trunc MP (pointPriorOf ν) ρ δ k (child h a b))) =
      (1 - δ) * (ν.moveMass h a).toReal + δ *
        (∑ b : Fin 2, (ν.moveMass h b).toReal *
          trunc MP (pointPriorOf ν) ρ δ k (child h a b)) := by
    rw [← stage a]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> (apply Finset.sum_congr rfl; intro b _; ring_nf)
  rw [trunc_step]
  simp_rw [point_predict hh, split_column, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> (apply Finset.sum_congr rfl; intro a _; ring_nf)

private noncomputable def profile (M : ℕ) (η δ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, d => (1 - δ) * (cap M d - gap M η d) + δ * profile M η δ k (d + 1)

private theorem prove : Statement := by
  intro δ ε hδ hδ' hε
  have hden : 0 < 1 - δ := sub_pos.mpr hδ'
  have hε₀ : 0 < ε := by linarith
  let η := min (1 / 2 : ℝ) ((ε - (1 - δ) / 2) / (2 * (1 - δ)))
  have hη : 0 < η := lt_min (by norm_num) (div_pos (sub_pos.mpr hε) (by positivity))
  have hη' : η ≤ 1 / 2 := min_le_left _ _
  let A := (1 - δ) * (1 / 2 + η)
  have hA : 0 < A := mul_pos hden (by positivity)
  have hAε : A < ε := by
    have H := (le_div_iff₀ (show 0 < 2 * (1 - δ) by positivity)).mp
      (min_le_right (1 / 2 : ℝ) ((ε - (1 - δ) / 2) / (2 * (1 - δ))))
    dsimp [A]
    nlinarith
  have hratio : A / ε < 1 := (div_lt_iff₀ hε₀).mpr (by simpa using hAε)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hratio) hδ'
  let M := n + 1
  have hM : 0 < M := Nat.succ_pos _
  have hp : δ ^ M < 1 - A / ε := by
    calc
      δ ^ M = δ ^ n * δ := pow_succ _ _
      _ ≤ δ ^ n := mul_le_of_le_one_right (pow_nonneg hδ _) hδ'.le
      _ < _ := hn
  have hpow : 0 < 1 - δ ^ M := by
    linarith [div_pos hA hε₀]
  let C := A / (1 - δ ^ M)
  have hC : 0 ≤ C := (div_pos hA hpow).le
  have hCε : C ≤ ε := by
    apply (div_le_iff₀ hpow).mpr
    have H := mul_lt_mul_of_pos_right hp hε₀
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hε₀.ne'] at H
    nlinarith
  have hCeq : C * (1 - δ ^ M) = A := div_mul_cancel₀ _ hpow.ne'
  -- The potential discounts the cyclic regret by the time until the next tilt.
  let Γ (d : ℕ) := C * δ ^ wait M d
  have hΓ (d : ℕ) : 0 ≤ Γ d ∧ Γ d ≤ C :=
    ⟨mul_nonneg hC (pow_nonneg hδ _),
      mul_le_of_le_one_right hC (pow_le_one₀ hδ hδ'.le)⟩
  have hΓstep (d : ℕ) : Γ d = (1 - δ) * gap M η d + δ * Γ (d + 1) := by
    by_cases hd : d % M = 0
    · have hMs : M - 1 + 1 = M := by omega
      have hz : wait M d = 0 := by simp [wait, hd]
      simp only [Γ, gap, hd, ite_true, wait_tilt hM hd, hz, pow_zero, mul_one]
      calc
        C = A + C * δ ^ M := by linarith [hCeq]
        _ = _ := by
          conv_lhs => rw [← hMs, pow_succ]
          change A + C * (δ ^ (M - 1) * δ) = A + δ * (C * δ ^ (M - 1))
          ring
    · have hwait := wait_other hM hd
      simp only [Γ, gap, hd, ite_false, mul_zero, zero_add]
      rw [hwait, pow_succ]
      ring
  let p (d : ℕ) := if d % M = 0 then 1 / 2 - η else (1 / 2 : ℝ)
  have hp₀ (d : ℕ) : 0 ≤ p d := by dsimp [p]; split_ifs <;> linarith
  have hp₁ (d : ℕ) : p d ≤ 1 := by dsimp [p]; split_ifs <;> linarith
  have hcap₀ (d : ℕ) : 0 ≤ cap M d := by unfold cap; split_ifs <;> norm_num
  have hcap₁ (d : ℕ) : cap M d ≤ 1 := by unfold cap; split_ifs <;> norm_num
  let π : Pol := fun h =>
    PMF.ofFintype (fun a => ENNReal.ofReal (coin (p h.length) a)) (coin_total (hp₀ _) (hp₁ _))
  let ν : FiniteOpponentSemimeasure 2 2 :=
    { moveMass := fun h b => ENNReal.ofReal (coin (cap M h.length) b)
      mass_le_one := fun h => (coin_total (hcap₀ h.length) (hcap₁ h.length)).le }
  have hν : IsMeasureKernel ν := fun h => coin_total (hcap₀ h.length) (hcap₁ h.length)
  have row (h : Hist) (a : Fin 2) : (π h a).toReal = coin (p h.length) a := by
    simp [π, ENNReal.toReal_ofReal (coin_nonneg (hp₀ _) (hp₁ _) _)]
  have col (h : Hist) (b : Fin 2) : (ν.moveMass h b).toReal = coin (cap M h.length) b :=
    ENNReal.toReal_ofReal (coin_nonneg (hcap₀ _) (hcap₁ _) _)
  have col_sum (h : Hist) : ∑ b : Fin 2, (ν.moveMass h b).toReal = 1 := by
    simp [Fin.sum_univ_two, col, coin]
  have row_one (h : Hist) :
      (π h 1).toReal = if h.length % M = 0 then 1 / 2 + η else 1 / 2 := by
    rw [row]
    by_cases hd : h.length % M = 0 <;> simp [coin, p, hd] <;> ring
  have stage_π (h : Hist) :
      (∑ a : Fin 2, (π h a).toReal * (ν.moveMass h a).toReal) =
        cap M h.length - gap M η h.length := by
    by_cases hd : h.length % M = 0 <;>
      simp [Fin.sum_univ_two, row, col, coin, p, cap, gap, hd] <;> ring
  have stage_bound (ρ : Pol) (h : Hist) :
      (∑ a : Fin 2, (ρ h a).toReal * (ν.moveMass h a).toReal) ≤ cap M h.length := by
    calc
      _ ≤ ∑ a : Fin 2, (ρ h a).toReal * cap M h.length := by
        apply Finset.sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        rw [col]
        fin_cases a
        · simp [coin]
        · by_cases hd : h.length % M = 0 <;> norm_num [coin, cap, hd]
      _ = _ := by rw [← Finset.sum_mul, finite_policy_toReal_sum, one_mul]
  have continuation (h : Hist) (hh : 0 < (MP).historyMass ν h) (ρ : Pol)
      (F : Hist → ℝ) (x : ℝ)
      (H : ∀ a b, 0 < (MP).historyMass ν (child h a b) → F (child h a b) ≤ x) :
      (∑ a : Fin 2, (ρ h a).toReal * ∑ b : Fin 2, (ν.moveMass h b).toReal *
        F (child h a b)) ≤ x := by
    rw [← weighted_const ρ h _ (col_sum h) x]
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    apply Finset.sum_le_sum
    intro b _
    by_cases hb : (ν.moveMass h b).toReal = 0
    · simp [hb]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    apply H
    rw [mass_step]
    have hb' : 0 < (ν.moveMass h b).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb)
    exact ENNReal.mul_pos hh.ne' (ENNReal.toReal_pos_iff.mp hb').1.ne'
  have exact_π (k : ℕ) (h : Hist) (hh : 0 < (MP).historyMass ν h) :
      trunc MP (pointPriorOf ν) π δ k h = profile M η δ k h.length := by
    induction k generalizing h with
    | zero => simp [trunc, finiteValue, profile]
    | succ k ih =>
        rw [trunc_split π δ k h hh, stage_π, profile]
        congr 2
        apply le_antisymm
        · exact continuation h hh π _ _ fun a b hab => by rw [ih _ hab, child_length]
        · have H := continuation h hh π
            (fun u => -trunc MP (pointPriorOf ν) π δ k u)
            (-profile M η δ k (h.length + 1)) fun a b hab => by rw [ih _ hab, child_length]
          simp only [mul_neg, Finset.sum_neg_distrib] at H
          exact neg_le_neg_iff.mp H
  have upper (ρ : Pol) (k : ℕ) (h : Hist) (hh : 0 < (MP).historyMass ν h) :
      trunc MP (pointPriorOf ν) ρ δ k h ≤ profile M η δ k h.length + Γ h.length := by
    induction k generalizing h with
    | zero => simpa [trunc, finiteValue, profile] using (hΓ h.length).1
    | succ k ih =>
        rw [trunc_split ρ δ k h hh, profile, hΓstep h.length]
        have H := continuation h hh ρ (trunc MP (pointPriorOf ν) ρ δ k)
          (profile M η δ k (h.length + 1) + Γ (h.length + 1)) fun a b hab => by
            simpa only [child_length] using ih (child h a b) hab
        nlinarith [mul_le_mul_of_nonneg_left H hδ,
          mul_le_mul_of_nonneg_left (stage_bound ρ h) hden.le]
  refine ⟨π, ν, hν, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [row_one]
    by_cases hd : h.length % M = 0
    · simp only [hd, ite_true]
      constructor
      · intro _
        change ENNReal.ofReal (coin (cap M h.length) 0) = 1
        simp [cap, hd, coin]
      · intro H
        linarith
    · simp [hd]
  · exact ⟨zero_lt_one, fun h => by rw [one_mul, point_evidence]⟩
  · intro h ρ hh
    rw [point_evidence] at hh
    have H := le_of_tendsto_of_tendsto
      (trunc_tendsto (G := MP) (P := pointPriorOf ν) ρ hδ hδ' h)
      ((trunc_tendsto (G := MP) (P := pointPriorOf ν) π hδ hδ' h).add_const (Γ h.length))
      (Eventually.of_forall fun k => by
        dsimp only
        rw [exact_π k h hh]
        exact upper ρ k h hh)
    exact H.trans (add_le_add_right ((hΓ h.length).2.trans hCε) _)
  · let φ (d : ℕ) : ℝ := if d % M = 0 then 1 else 0
    let f := {h : Hist | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))
    have hf (h : Hist) : f h = φ h.length := by
      by_cases hd : h.length % M = 0
      · have hn : (π h 1).toReal ≠ 1 / 2 := by rw [row_one, ite_eq_left hd]; linarith
        rw [show f h = 1 from Set.indicator_of_mem hn _]
        simp [φ, hd]
      · simp [f, φ, row_one, hd]
    have count (k : ℕ) (h : Hist) :
        pathSum MP ν π f k h = ∑ d ∈ Finset.range k, φ (h.length + d) := by
      induction k generalizing h with
      | zero => simp [pathSum]
      | succ k ih =>
          rw [pathSum, hf, Finset.sum_range_succ']
          simp_rw [ih, child_length, mul_assoc, ← Finset.mul_sum]
          rw [weighted_const π h _ (col_sum h), Nat.add_zero, add_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro d _
          congr 1
          omega
    have blocks (k : ℕ) : k ≤ M * ∑ d ∈ Finset.range k, (if d % M = 0 then 1 else 0) := by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, mul_add]
          by_cases hd : k % M = 0
          · rw [ite_eq_left hd]
            omega
          · rw [ite_eq_right hd]
            have hne : k ≠ M * ∑ d ∈ Finset.range k, (if d % M = 0 then 1 else 0) := fun h => hd (by rw [h, Nat.mul_mod_right])
            omega
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    refine ⟨1 / M, by positivity, fun k => ?_⟩
    change _ ≤ pathSum MP ν π f k []
    have h1 : pathSum MP ν π f k [] = ((∑ d ∈ Finset.range k, (if d % M = 0 then 1 else 0) : ℕ) : ℝ) := by
      rw [count]
      push_cast
      simp [φ]
    have h2 : (k : ℝ) ≤ M * ((∑ d ∈ Finset.range k, (if d % M = 0 then 1 else 0) : ℕ) : ℝ) := by exact_mod_cast blocks k
    rw [h1, one_div, inv_mul_le_iff₀ hM']
    exact h2

end Proof

theorem leans_in_a_fixed_share : Statement := Proof.prove

end AboveTheCriticalError

#print axioms AboveTheCriticalError.leans_in_a_fixed_share
