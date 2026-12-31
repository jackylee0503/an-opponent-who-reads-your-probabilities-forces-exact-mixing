import Library.ExactMixing.HowFarTheLearnerLeans

/-! Paper 3, Section 5: against the reader with threshold `t`, for every `t` between `0` and `1`, a learner who is
optimal up to a small error plays exactly `t` in all but finitely many rounds. The import is the file next to this one. -/

namespace Leaning

open scoped ENNReal BigOperators Topology
open GrainOfTruth GrainOfTruth.Games GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open ActualPlayCount (pathSum)
open ActualPlayLocal (tvPred)
open GrainOfTruth.Games.ApproxBoundary (pointPriorOf)
open GrainOfTruth.Games.ApproxBoundary.Proof (predict_sum trunc trunc_step trunc_tendsto)
open GrainOfTruth.Games.MatchingPenniesDiscountCountability.Proof
open RewardableZeroCounterGame Filter
open Count.Aux_target

local notation "MP" => matchingPenniesGame
local notation "child" => finiteChild matchingPenniesGame
local notation "Hist" => History (Fin 2) (Fin 2)
local notation "Pol" => Policy (Fin 2) (Fin 2)

section EveryThreshold

variable {Index : Type} {P : FiniteSemimeasurePrior 2 2 Index}
variable {ν : FiniteOpponentSemimeasure 2 2} {π : Pol} {δ ε t : ℝ}

/-- The value of playing `a` now and going on with `π`. -/
noncomputable def now (P : FiniteSemimeasurePrior 2 2 Index) (π : Pol) (δ : ℝ) (h : Hist) (a : Fin 2) : ℝ :=
  ∑ b, (MP).predictReal P h b * ((1 - δ) * ((MP).payoff a b : ℝ) + δ * (MP).normalizedValue P π δ (child h a b))

theorem now_value (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) (a : Fin 2) :
    (MP).normalizedValue P (ChronologicalPrior.forceAction π h a) δ h = now P π δ h a := by
  classical
  let ρ := ChronologicalPrior.forceAction π h a
  have hafter (k : ℕ) (u : Hist) (hu : h.length < u.length) : trunc MP P ρ δ k u = trunc MP P π δ k u := by
    induction k generalizing u with
    | zero => simp [trunc, finiteValue]
    | succ k ih =>
      have hne : u ≠ h := fun e => (Nat.ne_of_lt hu) (congrArg List.length e.symm)
      rw [trunc_step, trunc_step]
      simp only [ρ, ChronologicalPrior.forceAction, ite_eq_right hne]
      refine Finset.sum_congr rfl fun a _ => congrArg ((π u a).toReal * ·) ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ih _ (by simpa [finiteChild] using Nat.lt_succ_of_lt hu)]
  have hvalue (u : Hist) (hu : h.length < u.length) :
      (MP).normalizedValue P ρ δ u = (MP).normalizedValue P π δ u := by
    have hl := trunc_tendsto (G := MP) (P := P) ρ hd hd' u
    simp_rw [hafter _ u hu] at hl
    exact tendsto_nhds_unique hl (trunc_tendsto π hd hd' u)
  have hhere : ρ h = PMF.pure a := by simp [ρ, ChronologicalPrior.forceAction]
  change (MP).normalizedValue P ρ δ h = _
  rw [bellman P ρ hd hd' h, average, Finset.sum_eq_single a]
  · rw [hhere, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    exact Finset.sum_congr rfl fun c _ => by rw [hvalue _ (by simp [finiteChild])]
  · intro c _ hc
    rw [hhere, PMF.pure_apply_of_ne _ _ hc, ENNReal.toReal_zero, zero_mul]
  · simp

/-- An action that an `ε`-optimal learner plays with probability at least `m` costs her little. -/
theorem played_is_good (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) {m : ℝ} (hm : 0 < m)
    (hopt : ∀ ρ : Pol, (MP).normalizedValue P ρ δ h ≤ (MP).normalizedValue P π δ h + ε)
    (a : Fin 2) (ha : m ≤ (π h a).toReal) :
    (MP).normalizedValue P π δ h + ε ≤ now P π δ h a + ε / m := by
  have hle (c : Fin 2) : now P π δ h c ≤ (MP).normalizedValue P π δ h + ε := by
    rw [← now_value hd hd' h c]; exact hopt _
  have hb : (MP).normalizedValue P π δ h = ∑ c, (π h c).toReal * now P π δ h c := bellman P π hd hd' h
  have hs : (∑ c, (π h c).toReal * ((MP).normalizedValue P π δ h + ε - now P π δ h c)) = ε := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← hb, ← Finset.sum_mul, finite_policy_toReal_sum]
    ring
  have h1 : (π h a).toReal * ((MP).normalizedValue P π δ h + ε - now P π δ h a) ≤ ε :=
    (Finset.single_le_sum (f := fun c => (π h c).toReal * ((MP).normalizedValue P π δ h + ε - now P π δ h c))
      (fun c _ => mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hle c))) (Finset.mem_univ a)).trans_eq hs
  have h2 : m * ((MP).normalizedValue P π δ h + ε - now P π δ h a) ≤ ε :=
    (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (hle a))).trans h1
  have h3 : (MP).normalizedValue P π δ h + ε - now P π δ h a ≤ ε / m := by
    rw [le_div_iff₀ hm]; linarith
  linarith

/-- The prediction and the truth give expectations that differ by at most their distance. -/
theorem predict_le (hν : IsMeasureKernel ν) (hP : ∀ i, IsMeasureKernel (P.kernel i)) (h : Hist)
    (he : 0 < (MP).evidence P h) (f : Fin 2 → ℝ) (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) :
    (∑ b, (MP).predictReal P h b * f b) ≤ (∑ b, (ν.moveMass h b).toReal * f b) + tvPred MP P ν h := by
  have hc := move_sum hν h
  have hp := predict_sum hP h he
  rw [Fin.sum_univ_two] at hp
  unfold tvPred
  simp only [Fin.sum_univ_two]
  obtain ⟨h0, h0'⟩ := hf 0
  obtain ⟨h1, h1'⟩ := hf 1
  have e : (MP).predictReal P h 1 - (ν.moveMass h 1).toReal = -((MP).predictReal P h 0 - (ν.moveMass h 0).toReal) := by linarith
  have e0 : |(ν.moveMass h 0).toReal - (MP).predictReal P h 0| = |(MP).predictReal P h 0 - (ν.moveMass h 0).toReal| := abs_sub_comm _ _
  have e1 : |(ν.moveMass h 1).toReal - (MP).predictReal P h 1| = |(MP).predictReal P h 0 - (ν.moveMass h 0).toReal| := by
    rw [abs_sub_comm, e, abs_neg]
  rw [e0, e1]
  set x := (MP).predictReal P h 0 - (ν.moveMass h 0).toReal
  have : x * (f 0 - f 1) ≤ |x| := by
    calc x * (f 0 - f 1) ≤ |x * (f 0 - f 1)| := le_abs_self _
      _ = |x| * |f 0 - f 1| := abs_mul _ _
      _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
      _ = |x| := mul_one _
  have e2 : (MP).predictReal P h 0 = (ν.moveMass h 0).toReal + x := by simp [x]
  have e3 : (MP).predictReal P h 1 = (ν.moveMass h 1).toReal - x := by linarith
  rw [e2, e3]
  linarith

theorem now_le (hν : IsMeasureKernel ν) (hP : ∀ i, IsMeasureKernel (P.kernel i)) (hd : 0 ≤ δ) (hd' : δ < 1)
    (h : Hist) (he : 0 < (MP).evidence P h) (a : Fin 2) :
    now P π δ h a ≤ (1 - δ) * (MP).predictReal P h a +
      δ * ((∑ b, (ν.moveMass h b).toReal * (MP).normalizedValue P π δ (child h a b)) + tvPred MP P ν h) := by
  have h1 : now P π δ h a = (1 - δ) * (∑ b, (MP).predictReal P h b * ((MP).payoff a b : ℝ)) +
      δ * ∑ b, (MP).predictReal P h b * (MP).normalizedValue P π δ (child h a b) := by
    unfold now
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h1, pure_reward]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (predict_le hν hP h he _ fun b => normalized_bounds P π hd hd' _) hd) _

/-- The reader with threshold `t`. -/
def ReaderAt (t : ℝ) (π : Pol) (ν : FiniteOpponentSemimeasure 2 2) : Prop :=
  ∀ h : Hist, (t < (π h 1).toReal → ν.moveMass h 0 = 1) ∧ ((π h 1).toReal < t → ν.moveMass h 1 = 1)

/-- What the learner hopes to win above the fair coin. -/
noncomputable def hope (P : FiniteSemimeasurePrior 2 2 Index) (π : Pol) (δ ε : ℝ) (h : Hist) : ℝ :=
  (MP).normalizedValue P π δ h + ε - 1 / 2

/-- One round: the hope is carried on, and it grows by `(1-δ)/2` when she misses `t`. -/
theorem hope_step (hν : IsMeasureKernel ν) (hP : ∀ i, IsMeasureKernel (P.kernel i)) (hd : 0 ≤ δ) (hd' : δ < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hr : ReaderAt t π ν) (hε : 0 ≤ ε) (h : Hist) (he : 0 < (MP).evidence P h)
    (hopt : ∀ ρ : Pol, (MP).normalizedValue P ρ δ h ≤ (MP).normalizedValue P π δ h + ε) :
    ∃ σ : Fin 2 → ℝ, (∀ a, 0 ≤ σ a) ∧ ∑ a, σ a = 1 ∧ (∀ a, min t (1 - t) * σ a ≤ (π h a).toReal) ∧
      hope P π δ ε h + (if (π h 1).toReal ≠ t then (1 - δ) / 2 else 0) ≤
        tvPred MP P ν h + δ * (∑ a, σ a * ∑ b, (ν.moveMass h b).toReal * hope P π δ ε (child h a b)) + ε / min t (1 - t) := by
  have hm : 0 < min t (1 - t) := lt_min ht0 (sub_pos.mpr ht1)
  have hmt := min_le_left t (1 - t)
  have hmt' := min_le_right t (1 - t)
  have hpi := finite_policy_toReal_sum π h
  have hc := move_sum hν h
  have hp := predict_sum hP h he
  rw [Fin.sum_univ_two] at hpi hp
  have hdn : 0 ≤ tvPred MP P ν h := by unfold tvPred; positivity
  have hsum (a : Fin 2) : (∑ b, (ν.moveMass h b).toReal * hope P π δ ε (child h a b)) =
      (∑ b, (ν.moveMass h b).toReal * (MP).normalizedValue P π δ (child h a b)) + ε - 1 / 2 := by
    unfold hope
    simp only [Fin.sum_univ_two]
    linear_combination (ε - 1 / 2) * hc
  have hδε : 0 ≤ δ * ε := mul_nonneg hd hε
  by_cases hne : (π h 1).toReal ≠ t
  · obtain ⟨a, c, hac, hνc, hπa⟩ : ∃ a c : Fin 2, (a = 0 ∧ c = 1 ∨ a = 1 ∧ c = 0) ∧ ν.moveMass h c = 1 ∧
        min t (1 - t) ≤ (π h a).toReal := by
      rcases lt_or_gt_of_ne hne with hlo | hhi
      · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, (hr h).2 hlo, by linarith⟩
      · exact ⟨1, 0, Or.inr ⟨rfl, rfl⟩, (hr h).1 hhi, by linarith⟩
    have hq : (MP).predictReal P h a = tvPred MP P ν h := by
      have h1 := pure_tv hν hP h he c hνc
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    refine ⟨fun b => if b = a then 1 else 0, fun b => by beta_reduce; split_ifs <;> norm_num, by simp, fun b => ?_, ?_⟩
    · beta_reduce
      split_ifs with hb
      · rw [hb, mul_one]; exact hπa
      · rw [mul_zero]; exact ENNReal.toReal_nonneg
    · have h1 := played_is_good hd hd' h hm hopt a hπa
      have h2 := now_le (π := π) hν hP hd hd' h he a
      rw [hq] at h2
      rw [ite_eq_left hne]
      have h3 : (∑ x, (if x = a then (1 : ℝ) else 0) * ∑ b, (ν.moveMass h b).toReal * hope P π δ ε (child h x b)) =
          ∑ b, (ν.moveMass h b).toReal * hope P π δ ε (child h a b) := by simp
      rw [h3, hsum a]
      unfold hope
      nlinarith only [h1, h2, hδε]
  · have heq := not_not.mp hne
    have h0 : min t (1 - t) ≤ (π h 0).toReal := by linarith
    have h1 : min t (1 - t) ≤ (π h 1).toReal := by linarith
    refine ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num, fun a => ?_, ?_⟩
    · have : min t (1 - t) ≤ (π h a).toReal := by
        have ha : a = 0 ∨ a = 1 := by fin_cases a <;> decide
        rcases ha with rfl | rfl
        · exact h0
        · exact h1
      linarith
    · have g0 := played_is_good hd hd' h hm hopt 0 h0
      have g1 := played_is_good hd hd' h hm hopt 1 h1
      have l0 := now_le (π := π) hν hP hd hd' h he 0
      have l1 := now_le (π := π) hν hP hd hd' h he 1
      rw [ite_eq_right hne, Fin.sum_univ_two, hsum 0, hsum 1]
      unfold hope
      have hδd : δ * tvPred MP P ν h ≤ tvPred MP P ν h := mul_le_of_le_one_left hdn hd'.le
      have hpp : (1 - δ) * (MP).predictReal P h 0 + (1 - δ) * (MP).predictReal P h 1 = 1 - δ := by rw [← mul_add, hp, mul_one]
      nlinarith only [g0, g1, l0, l1, hδd, hδε, hpp]

/-- The prediction errors of the next `n` rounds, with the weight `(δ/m)^i` after `i` rounds. -/
noncomputable def errors (P : FiniteSemimeasurePrior 2 2 Index) (ν : FiniteOpponentSemimeasure 2 2) (π : Pol) (r : ℝ) :
    ℕ → Hist → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun h => tvPred MP P ν h + r * expect ν π (errors P ν π r n) h

/-- The squares of the prediction errors of the next `n` rounds. -/
noncomputable def squares (P : FiniteSemimeasurePrior 2 2 Index) (ν : FiniteOpponentSemimeasure 2 2) (π : Pol) :
    ℕ → Hist → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun h => tvPred MP P ν h ^ 2 + expect ν π (squares P ν π n) h

theorem weight_nonneg (h : Hist) (a b : Fin 2) : 0 ≤ stepWeight ν π h a b :=
  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem weight_sum (hν : IsMeasureKernel ν) (h : Hist) : ∑ a, ∑ b, stepWeight ν π h a b = 1 := by
  have hpi := finite_policy_toReal_sum π h
  have hc := move_sum hν h
  unfold stepWeight
  simp only [Fin.sum_univ_two] at hpi ⊢
  linear_combination ((π h 0).toReal + (π h 1).toReal) * hc + hpi

theorem expect_nonneg {f : Hist → ℝ} (hf : ∀ h, 0 ≤ f h) (h : Hist) : 0 ≤ expect ν π f h :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (weight_nonneg h a b) (hf _)

theorem tv_nonneg (h : Hist) : 0 ≤ tvPred MP P ν h := by unfold tvPred; positivity

theorem errors_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (h : Hist) : 0 ≤ errors P ν π r n h := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (tv_nonneg h) (mul_nonneg hr (expect_nonneg ih h))

theorem squares_nonneg (n : ℕ) (h : Hist) : 0 ≤ squares P ν π n h := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (sq_nonneg _) (expect_nonneg ih h)

/-- The square of a mean is at most the mean of the squares. -/
theorem expect_sq (hν : IsMeasureKernel ν) (f : Hist → ℝ) (h : Hist) :
    expect ν π f h ^ 2 ≤ expect ν π (fun u => f u ^ 2) h := by
  set e := expect ν π f h with he
  have hs : 0 ≤ ∑ a, ∑ b, stepWeight ν π h a b * (f (child h a b) - e) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (weight_nonneg h a b) (sq_nonneg _)
  have h1 : (∑ a, ∑ b, stepWeight ν π h a b * (f (child h a b) - e) ^ 2) =
      expect ν π (fun u => f u ^ 2) h - 2 * e * expect ν π f h + e ^ 2 * ∑ a, ∑ b, stepWeight ν π h a b := by
    unfold expect
    simp only [Fin.sum_univ_two]
    ring
  rw [h1, weight_sum hν, ← he] at hs
  linarith

theorem errors_sq (hν : IsMeasureKernel ν) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (h : Hist) :
    errors P ν π r n h ^ 2 ≤ (∑ i ∈ Finset.range n, r ^ (2 * i)) * squares P ν π n h := by
  induction n generalizing h with
  | zero => simp [errors, squares]
  | succ n ih =>
    set Sn := ∑ i ∈ Finset.range n, r ^ (2 * i) with hSn
    have hSn0 : 0 ≤ Sn := Finset.sum_nonneg fun i _ => by positivity
    have hS : (∑ i ∈ Finset.range (n + 1), r ^ (2 * i)) = 1 + r ^ 2 * Sn := by
      rw [Finset.sum_range_succ', hSn, Finset.mul_sum, add_comm]
      simp only [mul_zero, pow_zero]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [← pow_add]; ring_nf)
    rw [hS]
    change (tvPred MP P ν h + r * expect ν π (errors P ν π r n) h) ^ 2 ≤
      (1 + r ^ 2 * Sn) * (tvPred MP P ν h ^ 2 + expect ν π (squares P ν π n) h)
    set d := tvPred MP P ν h
    set a := expect ν π (errors P ν π r n) h
    set β := expect ν π (squares P ν π n) h
    have hβ : 0 ≤ β := expect_nonneg (squares_nonneg n) h
    have ha : a ^ 2 ≤ Sn * β := by
      refine (expect_sq hν _ h).trans ?_
      have : expect ν π (fun u => errors P ν π r n u ^ 2) h ≤ expect ν π (fun u => Sn * squares P ν π n u) h :=
        expect_mono fun x y _ => ih _
      refine this.trans_eq ?_
      simp only [expect, Fin.sum_univ_two, β]
      ring
    have hkey : 2 * (d * (r * a)) ≤ β + r ^ 2 * Sn * d ^ 2 := by
      have h1 : (2 * (d * (r * a))) ^ 2 ≤ (β + r ^ 2 * Sn * d ^ 2) ^ 2 := by
        have h2 : (d * r) ^ 2 * a ^ 2 ≤ (d * r) ^ 2 * (Sn * β) := mul_le_mul_of_nonneg_left ha (sq_nonneg _)
        nlinarith only [h2, sq_nonneg (β - r ^ 2 * Sn * d ^ 2)]
      exact abs_le_of_sq_le_sq' h1 (by positivity) |>.2
    have h3 : r ^ 2 * a ^ 2 ≤ r ^ 2 * (Sn * β) := mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    nlinarith only [hkey, h3]

theorem squares_sum {L : ℝ} (hL : ∀ k, pathSum MP ν π (fun h => tvPred MP P ν h ^ 2) k [] ≤ L) (n k : ℕ) :
    pathSum MP ν π (squares P ν π n) k [] ≤ n * L := by
  induction n generalizing k with
  | zero =>
    have : pathSum MP ν π (squares P ν π 0) k [] = 0 := by
      simpa [squares] using path_scale (ν := ν) (π := π) 0 (fun _ => 0) k []
    simp [this]
  | succ n ih =>
    have h1 : pathSum MP ν π (squares P ν π (n + 1)) k [] =
        pathSum MP ν π (fun h => tvPred MP P ν h ^ 2) k [] + pathSum MP ν π (expect ν π (squares P ν π n)) k [] := by
      simpa only [one_mul, squares] using
        path_linear (ν := ν) (π := π) 1 1 (fun h => tvPred MP P ν h ^ 2) (expect ν π (squares P ν π n)) k []
    have h2 : pathSum MP ν π (expect ν π (squares P ν π n)) k [] ≤ pathSum MP ν π (squares P ν π n) (k + 1) [] := by
      rw [path_expect]
      change _ ≤ squares P ν π n [] + expect ν π (pathSum MP ν π (squares P ν π n) k) []
      linarith [squares_nonneg (P := P) (ν := ν) (π := π) n []]
    have h3 := ih (k + 1)
    rw [h1]
    push_cast
    linarith [hL k]

/-- Against the reader with threshold `t`, the learner plays exactly `t` in all but finitely many rounds, for every `t`
between `0` and `1` and every error `ε` that is small enough for the last condition. -/
theorem every_threshold (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (ν : FiniteOpponentSemimeasure 2 2)
    (π : Pol) (w : ℝ≥0∞) (t δ ε : ℝ) (hν : IsMeasureKernel ν) (hP : ∀ i, IsMeasureKernel (P.kernel i))
    (hdom : DominatesKernelGame MP P ν w) (ht0 : 0 < t) (ht1 : t < 1) (hr : ReaderAt t π ν)
    (hd : 0 ≤ δ) (hd' : δ < 1) (hε : 0 ≤ ε) (hopt : EpsOptimalOnPathGame MP P δ ε π)
    (n : ℕ) (g : ℝ) (hg : g = (1 - δ) / 2 - δ ^ n * (1 / 2 + ε) - ε / (min t (1 - t) * (1 - δ))) (hg0 : 0 < g) (k : ℕ) :
    pathSum MP ν π ({h | (π h 1).toReal ≠ t}.indicator (fun _ => (1 : ℝ))) k [] ≤
      n * (∑ i ∈ Finset.range n, (δ / min t (1 - t)) ^ (2 * i)) / (2 * g ^ 2) * Real.log (1 / w.toReal) := by
  set m := min t (1 - t) with hmdef
  have hm : 0 < m := lt_min ht0 (sub_pos.mpr ht1)
  have hb : 0 < 1 - δ := sub_pos.mpr hd'
  set r := δ / m with hrdef
  have hr0 : 0 ≤ r := div_nonneg hd hm.le
  set K := ε / (m * (1 - δ)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hKm : ε / m = (1 - δ) * K := by rw [hK]; field_simp
  let Good (h : Hist) := 0 < π.historyMass h ∧ 0 < (MP).historyMass ν h
  have hroot : Good [] := by simp [Good, Policy.historyMass, nil_mass]
  have hclosed (h : Hist) (a b : Fin 2) (hh : Good h) (hp : 0 < stepWeight ν π h a b) : Good (child h a b) := by
    refine ⟨?_, true_child hh.2 hp⟩
    rw [GrainOfTruth.Games.ZeroSumGen.Proof.policy_step]
    have ha : 0 < (π h a).toReal := pos_of_mul_pos_left hp ENNReal.toReal_nonneg
    exact ENNReal.mul_pos hh.1.ne' (ENNReal.toReal_pos_iff.mp ha).1.ne'
  -- one round, with the hope of the next round replaced by a bound
  have hstep (h : Hist) (hh : Good h) (n : ℕ)
      (ih : ∀ u, Good u → hope P π δ ε u ≤ errors P ν π r n u + δ ^ n * (1 / 2 + ε) + K) :
      hope P π δ ε h + (if (π h 1).toReal ≠ t then (1 - δ) / 2 else 0) ≤
        errors P ν π r (n + 1) h + δ ^ (n + 1) * (1 / 2 + ε) + K := by
    have he := dom_evidence hdom hh.2
    obtain ⟨σ, hσ0, hσ1, hσπ, hσ⟩ := hope_step hν hP hd hd' ht0 ht1 hr hε h he (fun ρ => hopt h ρ hh.1 he)
    rw [← hmdef] at hσπ hσ
    set κ := δ ^ n * (1 / 2 + ε) + K
    have h1 : (∑ a, σ a * ∑ b, (ν.moveMass h b).toReal * hope P π δ ε (child h a b)) ≤
        (1 / m) * expect ν π (errors P ν π r n) h + κ := by
      have hterm (a b : Fin 2) : σ a * ((ν.moveMass h b).toReal * hope P π δ ε (child h a b)) ≤
          (1 / m) * (stepWeight ν π h a b * errors P ν π r n (child h a b)) + σ a * (ν.moveMass h b).toReal * κ := by
        have hν0 : 0 ≤ (ν.moveMass h b).toReal := ENNReal.toReal_nonneg
        have hE := errors_nonneg (P := P) (ν := ν) (π := π) hr0 n (child h a b)
        have hσ' : σ a ≤ (1 / m) * (π h a).toReal := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hm]; linarith [hσπ a]
        rcases (mul_nonneg (hσ0 a) hν0).eq_or_lt with hz | hpos
        · have : σ a * ((ν.moveMass h b).toReal * hope P π δ ε (child h a b)) = 0 := by rw [← mul_assoc, ← hz, zero_mul]
          rw [this, ← hz, zero_mul, add_zero]
          exact mul_nonneg (by positivity) (mul_nonneg (weight_nonneg h a b) hE)
        · have hσa : 0 < σ a := pos_of_mul_pos_left hpos hν0
          have hνb : 0 < (ν.moveMass h b).toReal := pos_of_mul_pos_right hpos (hσ0 a)
          have hπa : 0 < (π h a).toReal := (mul_pos hm hσa).trans_le (hσπ a)
          have h2 := ih _ (hclosed h a b hh (mul_pos hπa hνb))
          have h3 : hope P π δ ε (child h a b) ≤ errors P ν π r n (child h a b) + κ := by
            simp only [κ]; linarith
          have h4 := mul_le_mul_of_nonneg_left h3 hpos.le
          have h5 := mul_le_mul_of_nonneg_right hσ' (mul_nonneg hν0 hE)
          unfold stepWeight
          nlinarith only [h4, h5]
      calc
        _ = ∑ a, ∑ b, σ a * ((ν.moveMass h b).toReal * hope P π δ ε (child h a b)) := by simp_rw [Finset.mul_sum]
        _ ≤ ∑ a, ∑ b, ((1 / m) * (stepWeight ν π h a b * errors P ν π r n (child h a b)) +
              σ a * (ν.moveMass h b).toReal * κ) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
        _ = _ := by
          have hc := move_sum hν h
          unfold expect
          simp only [Fin.sum_univ_two] at hσ1 ⊢
          linear_combination κ * (σ 0 + σ 1) * hc + κ * hσ1
    have h2 := mul_le_mul_of_nonneg_left h1 hd
    have h3 : errors P ν π r (n + 1) h = tvPred MP P ν h + r * expect ν π (errors P ν π r n) h := rfl
    have h4 : δ * ((1 / m) * expect ν π (errors P ν π r n) h + κ) + ε / m =
        r * expect ν π (errors P ν π r n) h + δ ^ (n + 1) * (1 / 2 + ε) + K := by
      simp only [κ, hrdef]
      rw [hKm, pow_succ]
      ring
    rw [h3]
    linarith
  have hbound (n : ℕ) : ∀ h, Good h → hope P π δ ε h ≤ errors P ν π r n h + δ ^ n * (1 / 2 + ε) + K := by
    induction n with
    | zero =>
      intro h _
      have := (normalized_bounds P π hd hd' h).2
      simp only [errors, hope, pow_zero, one_mul]
      linarith
    | succ n ih =>
      intro h hh
      refine le_trans ?_ (hstep h hh n ih)
      split_ifs <;> linarith
  obtain _ | n := n
  · rw [pow_zero] at hg
    linarith
  have hmiss (h : Hist) (hh : Good h) (hne : (π h 1).toReal ≠ t) : g ≤ errors P ν π r (n + 1) h := by
    have h1 := hstep h hh n (hbound n)
    rw [ite_eq_left hne] at h1
    have he := dom_evidence hdom hh.2
    have h2 := hopt h uniform hh.1 he
    rw [uniform_value P hP hd hd' h he] at h2
    have h3 : 0 ≤ hope P π δ ε h := by unfold hope; linarith
    rw [hg]
    linarith
  have hbudget (k : ℕ) : pathSum MP ν π (fun h => tvPred MP P ν h ^ 2) k [] ≤ Real.log (1 / w.toReal) / 2 := by
    rw [← mergeSqSum_eq_pathSum P ν π k []]
    exact (ActualPlayMerge.kl_merge 2 MP Index P ν π w k hν hP hdom).2
  set Sn := ∑ i ∈ Finset.range (n + 1), r ^ (2 * i)
  have hSn0 : 0 ≤ Sn := Finset.sum_nonneg fun i _ => by positivity
  have hmain : pathSum MP ν π (fun h => g ^ 2 * {h | (π h 1).toReal ≠ t}.indicator (fun _ => (1 : ℝ)) h) k [] ≤
      pathSum MP ν π (fun h => Sn * squares P ν π (n + 1) h) k [] := by
    refine path_mono hclosed (fun h hh => ?_) k [] hroot
    by_cases hne : (π h 1).toReal ≠ t
    · rw [Set.indicator_of_mem (show h ∈ {j | (π j 1).toReal ≠ t} from hne), mul_one]
      exact (pow_le_pow_left₀ hg0.le (hmiss h hh hne) 2).trans (errors_sq hν hr0 (n + 1) h)
    · rw [Set.indicator_of_notMem (show h ∉ {j | (π j 1).toReal ≠ t} from hne), mul_zero]
      exact mul_nonneg hSn0 (squares_nonneg _ h)
  rw [path_scale, path_scale] at hmain
  have hfin := mul_le_mul_of_nonneg_left (squares_sum hbudget (n + 1) k) hSn0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- The case `ε = 0`. -/
theorem every_threshold_optimal (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index)
    (ν : FiniteOpponentSemimeasure 2 2) (π : Pol) (w : ℝ≥0∞) (t δ : ℝ) (hν : IsMeasureKernel ν)
    (hP : ∀ i, IsMeasureKernel (P.kernel i)) (hdom : DominatesKernelGame MP P ν w) (ht0 : 0 < t) (ht1 : t < 1)
    (hr : ReaderAt t π ν) (hd : 0 ≤ δ) (hd' : δ < 1) (hopt : EpsOptimalOnPathGame MP P δ 0 π)
    (n : ℕ) (hn : δ ^ n < 1 - δ) (k : ℕ) :
    pathSum MP ν π ({h | (π h 1).toReal ≠ t}.indicator (fun _ => (1 : ℝ))) k [] ≤
      2 * n * (∑ i ∈ Finset.range n, (δ / min t (1 - t)) ^ (2 * i)) / (1 - δ - δ ^ n) ^ 2 * Real.log (1 / w.toReal) := by
  have hg : 0 < 1 - δ - δ ^ n := by linarith
  refine (every_threshold Index P ν π w t δ 0 hν hP hdom ht0 ht1 hr hd hd' le_rfl hopt n ((1 - δ - δ ^ n) / 2)
    (by ring) (by linarith) k).trans_eq ?_
  field_simp

end EveryThreshold

end Leaning

#print axioms Leaning.every_threshold
#print axioms Leaning.every_threshold_optimal
