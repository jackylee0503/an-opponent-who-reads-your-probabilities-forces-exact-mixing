import Library.ExactMixing.EveryThreshold

/-! Paper 3, Section 5: at the critical error `(1-δ)/2`, for `0 < δ < 1`, at most of the order `k / log k` among the first `k`
rounds are leans. The import is the file next to this one. -/

namespace Leaning

open scoped ENNReal BigOperators Topology
open GrainOfTruth GrainOfTruth.Games GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open ActualPlayCount (pathSum)
open ActualPlayLocal (ThresholdHalf simGap tvPred)
open GrainOfTruth.Games.ApproxBoundary (pointPriorOf)
open GrainOfTruth.Games.ApproxBoundary.Proof (predict_sum trunc trunc_step trunc_tendsto)
open GrainOfTruth.Games.MatchingPenniesDiscountCountability.Proof
open RewardableZeroCounterGame Filter
open Count.Aux_target

local notation "MP" => matchingPenniesGame
local notation "child" => finiteChild matchingPenniesGame
local notation "Hist" => History (Fin 2) (Fin 2)
local notation "Pol" => Policy (Fin 2) (Fin 2)

section Rate

variable {Index : Type} {P : FiniteSemimeasurePrior 2 2 Index}
variable {ν : FiniteOpponentSemimeasure 2 2} {π : Pol} {δ : ℝ}

/-- The value at `u` depends only on what a strategy does after `u`. -/
theorem value_local (hd : 0 ≤ δ) (hd' : δ < 1) {ρ ρ' : Pol} (u : Hist) (hu : ∀ v, u <+: v → ρ v = ρ' v) :
    (MP).normalizedValue P ρ δ u = (MP).normalizedValue P ρ' δ u := by
  have hk (k : ℕ) : ∀ u : Hist, (∀ v, u <+: v → ρ v = ρ' v) → trunc MP P ρ δ k u = trunc MP P ρ' δ k u := by
    induction k with
    | zero => intro u _; simp [trunc, finiteValue]
    | succ k ih =>
      intro u hu
      rw [trunc_step, trunc_step, hu u (List.prefix_refl u)]
      refine Finset.sum_congr rfl fun a _ => congrArg ((ρ' u a).toReal * ·) ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ih (child u a c) fun v hv => hu v ((List.prefix_append u _).trans hv)]
  have hl := trunc_tendsto (G := MP) (P := P) ρ hd hd' u
  simp_rw [hk _ u hu] at hl
  exact tendsto_nhds_unique hl (trunc_tendsto ρ' hd hd' u)

/-- Strategies for the four next histories and a mixed action for now make one strategy. -/
theorem splice (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) (μ : PMF (Fin 2)) (ρ : Fin 2 → Fin 2 → Pol) :
    ∃ ρ' : Pol, (MP).normalizedValue P ρ' δ h = ∑ a, (μ a).toReal * ∑ b, (MP).predictReal P h b *
      ((1 - δ) * ((MP).payoff a b : ℝ) + δ * (MP).normalizedValue P (ρ a b) δ (child h a b)) := by
  classical
  let ρ' : Pol := fun u => match u[h.length]? with
    | none => μ
    | some x => ρ x.1 x.2.observation u
  have hhere : ρ' h = μ := by simp [ρ']
  refine ⟨ρ', ?_⟩
  rw [bellman P ρ' hd hd' h, average, hhere]
  refine Finset.sum_congr rfl fun a _ => congrArg ((μ a).toReal * ·) ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [value_local hd hd' (ρ := ρ') (ρ' := ρ a b) (child h a b)]
  intro v hv
  obtain ⟨s, rfl⟩ := hv
  simp only [ρ', finiteChild, List.append_assoc, List.singleton_append, List.getElem?_append_right le_rfl,
    Nat.sub_self, List.getElem?_cons_zero]
  rfl

theorem predict_ge (hν : IsMeasureKernel ν) (hP : ∀ i, IsMeasureKernel (P.kernel i)) (h : Hist)
    (he : 0 < (MP).evidence P h) (f : Fin 2 → ℝ) (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) :
    (∑ b, (ν.moveMass h b).toReal * f b) - tvPred MP P ν h ≤ ∑ b, (MP).predictReal P h b * f b := by
  have h1 := predict_le hν hP h he (fun b => 1 - f b) fun b => ⟨by linarith [(hf b).2], by linarith [(hf b).1]⟩
  have hc := move_sum hν h
  have hp := predict_sum hP h he
  simp only [Fin.sum_univ_two] at h1 hp ⊢
  linarith

/-- The mean of `δ ^ τ`, where `τ` is the time until she leans, if that happens in the next `n` rounds. -/
noncomputable def soon (ν : FiniteOpponentSemimeasure 2 2) (π : Pol) (δ : ℝ) : ℕ → Hist → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun h => open Classical in if (π h 1).toReal ≠ 1 / 2 then 1 else δ * expect ν π (soon ν π δ n) h

/-- The probability that she does not lean in the next `n` rounds. -/
noncomputable def never (ν : FiniteOpponentSemimeasure 2 2) (π : Pol) : ℕ → Hist → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun h => open Classical in if (π h 1).toReal ≠ 1 / 2 then 0 else expect ν π (never ν π n) h

theorem soon_nonneg (hd : 0 ≤ δ) (n : ℕ) (h : Hist) : 0 ≤ soon ν π δ n h := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [soon]
    split_ifs
    · exact zero_le_one
    · exact mul_nonneg hd (expect_nonneg ih h)

theorem never_nonneg (n : ℕ) (h : Hist) : 0 ≤ never ν π n h := by
  induction n generalizing h with
  | zero => exact zero_le_one
  | succ n ih =>
    simp only [never]
    split_ifs
    · exact le_rfl
    · exact expect_nonneg ih h

theorem expect_le_const (hν : IsMeasureKernel ν) {f : Hist → ℝ} {c : ℝ} (h : Hist)
    (hf : ∀ a b, 0 < stepWeight ν π h a b → f (child h a b) ≤ c) : expect ν π f h ≤ c := by
  refine (expect_mono (g := fun _ => c) hf).trans_eq ?_
  unfold expect
  simp_rw [← Finset.sum_mul]
  rw [weight_sum hν, one_mul]

theorem never_le_one (hν : IsMeasureKernel ν) (n : ℕ) (h : Hist) : never ν π n h ≤ 1 := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [never]
    split_ifs
    · exact zero_le_one
    · exact expect_le_const hν h fun a b _ => ih _

theorem soon_ge (hν : IsMeasureKernel ν) (hd : 0 ≤ δ) (hd' : δ < 1) (n : ℕ) (h : Hist) :
    δ ^ n * (1 - never ν π n h) ≤ soon ν π δ n h := by
  induction n generalizing h with
  | zero => simp [never, soon]
  | succ n ih =>
    simp only [never, soon]
    split_ifs
    · rw [sub_zero, mul_one]
      exact pow_le_one₀ hd hd'.le
    · have h1 : expect ν π (fun u => δ ^ n * (1 - never ν π n u)) h ≤ expect ν π (soon ν π δ n) h :=
        expect_mono fun a b _ => ih _
      have h2 : expect ν π (fun u => δ ^ n * (1 - never ν π n u)) h = δ ^ n * (1 - expect ν π (never ν π n) h) := by
        have hw := weight_sum (π := π) hν h
        unfold expect
        simp only [Fin.sum_univ_two] at hw ⊢
        linear_combination δ ^ n * hw
      rw [h2] at h1
      calc _ = δ * (δ ^ n * (1 - expect ν π (never ν π n) h)) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hd

/-- A strategy that plays a fair coin until `π` leans and then takes the sure win of that round, once, in the next `n` rounds. -/
theorem soon_plan (hν : IsMeasureKernel ν) (hP : ∀ i, IsMeasureKernel (P.kernel i)) (hd : 0 ≤ δ) (hd' : δ < 1)
    (ht : ThresholdHalf π ν) {w : ℝ≥0∞} (hdom : DominatesKernelGame MP P ν w) (n : ℕ) (h : Hist)
    (hh : 0 < (MP).historyMass ν h) :
    ∃ ρ : Pol, 1 / 2 + (1 - δ) / 2 * soon ν π δ n h - errors P ν π δ n h ≤ (MP).normalizedValue P ρ δ h := by
  induction n generalizing h with
  | zero =>
    refine ⟨uniform, ?_⟩
    rw [uniform_value P hP hd hd' h (dom_evidence hdom hh)]
    simp [soon, errors]
  | succ n ih =>
    have he := dom_evidence hdom hh
    have hE : 0 ≤ δ * expect ν π (errors P ν π δ n) h := mul_nonneg hd (expect_nonneg (errors_nonneg hd n) h)
    have herr : errors P ν π δ (n + 1) h = tvPred MP P ν h + δ * expect ν π (errors P ν π δ n) h := rfl
    have hdn := tv_nonneg (P := P) (ν := ν) h
    by_cases hne : (π h 1).toReal ≠ 1 / 2
    · obtain ⟨c, hc⟩ : ∃ c : Fin 2, ν.moveMass h c = 1 := by
        rcases lt_or_gt_of_ne hne with hlo | hhi
        · exact ⟨1, (ht h).2 hlo⟩
        · exact ⟨0, (ht h).1 hhi⟩
      refine ⟨ChronologicalPrior.forceAction uniform h c, ?_⟩
      rw [deviation_value hP hd hd' h he c, pure_tv hν hP h he c hc, herr]
      simp only [soon, ite_eq_left hne]
      nlinarith only [hE, hdn, mul_nonneg hd hdn]
    · have h1 : (π h 1).toReal = 1 / 2 := not_not.mp hne
      have h0 : (π h 0).toReal = 1 / 2 := by
        have := finite_policy_toReal_sum π h
        rw [Fin.sum_univ_two] at this
        linarith
      have hpi (a : Fin 2) : (π h a).toReal = 1 / 2 := by
        have ha : a = 0 ∨ a = 1 := by fin_cases a <;> decide
        rcases ha with rfl | rfl
        · exact h0
        · exact h1
      have hex (a b : Fin 2) : ∃ ρ : Pol, 0 < (ν.moveMass h b).toReal →
          1 / 2 + (1 - δ) / 2 * soon ν π δ n (child h a b) - errors P ν π δ n (child h a b) ≤
            (MP).normalizedValue P ρ δ (child h a b) := by
        by_cases hb : 0 < (ν.moveMass h b).toReal
        · have hx : 0 < stepWeight ν π h a b := mul_pos (by rw [hpi a]; norm_num) hb
          obtain ⟨ρ, hρ⟩ := ih _ (true_child hh hx)
          exact ⟨ρ, fun _ => hρ⟩
        · exact ⟨uniform, fun h => (hb h).elim⟩
      choose ρ hρ using hex
      obtain ⟨ρ', hρ'⟩ := splice (P := P) hd hd' h (π h) ρ
      refine ⟨ρ', ?_⟩
      rw [hρ', herr]
      simp only [soon, ite_eq_right hne]
      have hrow (a : Fin 2) : (∑ b, (MP).predictReal P h b * ((1 - δ) * ((MP).payoff a b : ℝ) +
            δ * (MP).normalizedValue P (ρ a b) δ (child h a b))) ≥ (1 - δ) * (MP).predictReal P h a +
          δ * ((∑ b, (ν.moveMass h b).toReal * (1 / 2 + (1 - δ) / 2 * soon ν π δ n (child h a b) -
            errors P ν π δ n (child h a b))) - tvPred MP P ν h) := by
        have e1 : (∑ b, (MP).predictReal P h b * ((1 - δ) * ((MP).payoff a b : ℝ) +
            δ * (MP).normalizedValue P (ρ a b) δ (child h a b))) =
            (1 - δ) * (∑ b, (MP).predictReal P h b * ((MP).payoff a b : ℝ)) +
              δ * ∑ b, (MP).predictReal P h b * (MP).normalizedValue P (ρ a b) δ (child h a b) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [e1, pure_reward]
        have e2 := predict_ge hν hP h he (fun b => (MP).normalizedValue P (ρ a b) δ (child h a b))
          fun b => normalized_bounds P _ hd hd' _
        have e3 : (∑ b, (ν.moveMass h b).toReal * (1 / 2 + (1 - δ) / 2 * soon ν π δ n (child h a b) -
            errors P ν π δ n (child h a b))) ≤
            ∑ b, (ν.moveMass h b).toReal * (MP).normalizedValue P (ρ a b) δ (child h a b) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rcases (show 0 ≤ (ν.moveMass h b).toReal from ENNReal.toReal_nonneg).eq_or_lt with hz | hp
          · rw [← hz, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hρ a b hp) hp.le
        exact add_le_add_right (mul_le_mul_of_nonneg_left ((sub_le_sub_right e3 _).trans e2) hd) _
      have hp := predict_sum hP h he
      have hc := move_sum hν h
      have r0 := hrow 0
      have r1 := hrow 1
      have hδd : δ * tvPred MP P ν h ≤ tvPred MP P ν h := mul_le_of_le_one_left hdn hd'.le
      unfold expect stepWeight
      simp only [Fin.sum_univ_two, h0, h1] at hp r0 r1 ⊢
      have key : (1 - δ) * (MP).predictReal P h 0 + (1 - δ) * (MP).predictReal P h 1 = 1 - δ := by rw [← mul_add, hp, mul_one]
      linear_combination (1 / 2) * r0 + (1 / 2) * r1 + hδd - (1 / 2) * key - (δ / 2) * hc

/-- One leaning round, when the lean is small: the reward that she gives up is paid for by prediction errors. -/
theorem lean_step (hν : IsMeasureKernel ν) (hP : ∀ i, IsMeasureKernel (P.kernel i)) (hd : 0 ≤ δ) (hd' : δ < 1)
    (ht : ThresholdHalf π ν) {w : ℝ≥0∞} (hdom : DominatesKernelGame MP P ν w) (n : ℕ) (h : Hist)
    (hh : 0 < (MP).historyMass ν h)
    (hopt : ∀ ρ : Pol, (MP).normalizedValue P ρ δ h ≤ (MP).normalizedValue P π δ h + (1 - δ) / 2)
    (hne : (π h 1).toReal ≠ 1 / 2) (hnear : |(π h 1).toReal - 1 / 2| < 1 / 4) :
    ∃ c : Fin 2, 1 / 4 ≤ stepWeight ν π h c c ∧ δ * ((1 - δ) / 2) * soon ν π δ n (child h c c) ≤
      tvPred MP P ν h + simGap P ν π δ h + δ * errors P ν π δ n (child h c c) := by
  have he := dom_evidence hdom hh
  have hdn := tv_nonneg (P := P) (ν := ν) h
  have hpi := finite_policy_toReal_sum π h
  rw [Fin.sum_univ_two] at hpi
  obtain ⟨l1, l2⟩ := abs_lt.mp hnear
  obtain ⟨c, hc, hπc⟩ : ∃ c : Fin 2, ν.moveMass h c = 1 ∧ 1 / 4 ≤ (π h c).toReal := by
    rcases lt_or_gt_of_ne hne with hlo | hhi
    · exact ⟨1, (ht h).2 hlo, by linarith⟩
    · exact ⟨0, (ht h).1 hhi, by linarith⟩
  have hx : stepWeight ν π h c c = (π h c).toReal := by rw [stepWeight, hc, ENNReal.toReal_one, mul_one]
  refine ⟨c, by rw [hx]; exact hπc, ?_⟩
  have hx0 : 0 < stepWeight ν π h c c := by rw [hx]; linarith
  obtain ⟨ρ, hρ⟩ := soon_plan hν hP hd hd' ht hdom n _ (true_child hh hx0)
  obtain ⟨ρ', hρ'⟩ := splice (P := P) hd hd' h (PMF.pure c) (fun _ _ => ρ)
  have hrow : (MP).normalizedValue P ρ' δ h = (1 - δ) * (MP).predictReal P h c +
      δ * ∑ b, (MP).predictReal P h b * (MP).normalizedValue P ρ δ (child h c b) := by
    rw [hρ', Finset.sum_eq_single c, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
      ← pure_reward ((MP).predictReal P h) c, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    · exact Finset.sum_congr rfl fun b _ => by ring
    · intro b _ hb
      rw [PMF.pure_apply_of_ne _ _ hb, ENNReal.toReal_zero, zero_mul]
    · simp
  have e2 := predict_ge hν hP h he (fun b => (MP).normalizedValue P ρ δ (child h c b))
    fun b => normalized_bounds P _ hd hd' _
  have hcs := move_sum hν h
  have e3 : (∑ b, (ν.moveMass h b).toReal * (MP).normalizedValue P ρ δ (child h c b)) =
      (MP).normalizedValue P ρ δ (child h c c) := by
    have hcc : (ν.moveMass h c).toReal = 1 := by rw [hc, ENNReal.toReal_one]
    have hc2 : c = 0 ∨ c = 1 := by fin_cases c <;> decide
    rw [Fin.sum_univ_two]
    rcases hc2 with rfl | rfl
    · have : (ν.moveMass h 1).toReal = 0 := by linarith
      rw [hcc, this]; ring
    · have : (ν.moveMass h 0).toReal = 0 := by linarith
      rw [hcc, this]; ring
  have e4 := hopt ρ'
  rw [hrow, pure_tv hν hP h he c hc] at e4
  rw [e3] at e2
  have e5 := threshold_value hν ht hd hd' h
  have e6 := le_abs_self ((MP).normalizedValue P π δ h - (MP).normalizedValue (pointPriorOf ν) π δ h)
  change _ ≤ simGap P ν π δ h at e6
  have e7 := mul_le_mul_of_nonneg_left ((sub_le_sub_right hρ _).trans e2) hd
  linarith

theorem path_const (hν : IsMeasureKernel ν) (c : ℝ) (k : ℕ) (h : Hist) :
    pathSum MP ν π (fun _ => c) k h = k * c := by
  induction k generalizing h with
  | zero => simp [pathSum]
  | succ k ih =>
    change c + expect ν π (pathSum MP ν π (fun _ => c) k) h = _
    rw [funext ih]
    unfold expect
    simp_rw [← Finset.sum_mul]
    rw [weight_sum hν, one_mul]
    push_cast
    ring

theorem path_shift {f : Hist → ℝ} (hf : 0 ≤ f []) (k : ℕ) :
    pathSum MP ν π (expect ν π f) k [] ≤ pathSum MP ν π f (k + 1) [] := by
  rw [path_expect]
  change _ ≤ f [] + expect ν π (pathSum MP ν π f k) []
  linarith

/-- Leans that are followed by `n` rounds without a lean are at most `k/n + 1` among `k` rounds. -/
theorem lonely (hν : IsMeasureKernel ν) (n : ℕ) (hn : 0 < n) (k : ℕ) : ∀ (r : ℕ) (h : Hist), r ≤ n →
    never ν π r h + pathSum MP ν π ({h | (π h 1).toReal ≠ 1 / 2}.indicator (expect ν π (never ν π n))) k h ≤
      (k + (n - r : ℝ)) / n + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction k with
  | zero =>
    intro r h hr
    have h1 := never_le_one (π := π) hν r h
    have h2 : (r : ℝ) ≤ n := by exact_mod_cast hr
    have h3 : 0 ≤ ((0 : ℕ) + (n - r : ℝ)) / n := div_nonneg (by push_cast; linarith) hn'.le
    simp only [pathSum, add_zero]
    linarith
  | succ k ih =>
    set f := ({h : Hist | (π h 1).toReal ≠ 1 / 2}.indicator (expect ν π (never ν π n)))
    have hstep (h : Hist) : pathSum MP ν π f (k + 1) h = f h + expect ν π (pathSum MP ν π f k) h := rfl
    -- the sum alone
    have hadd (g : Hist → ℝ) (h : Hist) : expect ν π g h + expect ν π (pathSum MP ν π f k) h =
        expect ν π (fun u => g u + pathSum MP ν π f k u) h := by
      simpa only [one_mul] using (expect_linear (ν := ν) (π := π) 1 1 g (pathSum MP ν π f k) h).symm
    have halone (h : Hist) : pathSum MP ν π f (k + 1) h ≤ ((k + 1 : ℕ) : ℝ) / n + 1 := by
      rw [hstep]
      by_cases hl : (π h 1).toReal ≠ 1 / 2
      · have hfh : f h = expect ν π (never ν π n) h := Set.indicator_of_mem (show h ∈ {j : Hist | (π j 1).toReal ≠ 1 / 2} from hl) _
        rw [hfh, hadd]
        refine (expect_le_const hν h fun a b _ => ih n _ le_rfl).trans ?_
        rw [sub_self, add_zero]
        push_cast
        gcongr
        linarith
      · have hfh : f h = 0 := Set.indicator_of_notMem (show h ∉ {j : Hist | (π j 1).toReal ≠ 1 / 2} from hl) _
        rw [hfh, zero_add]
        refine expect_le_const hν h fun a b _ => ?_
        have h1 := ih n (child h a b) le_rfl
        have h2 := never_nonneg (ν := ν) (π := π) n (child h a b)
        rw [sub_self, add_zero] at h1
        have h3 : (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n := by push_cast; gcongr; linarith
        linarith
    intro r h hr
    obtain _ | r := r
    · have h1 := halone h
      have h2 : (((k + 1 : ℕ) : ℝ) + (n - (0 : ℕ))) / n = ((k + 1 : ℕ) : ℝ) / n + 1 := by
        push_cast; field_simp; ring_nf
      rw [h2]
      simp only [never]
      linarith
    · by_cases hl : (π h 1).toReal ≠ 1 / 2
      · have h1 := halone h
        have h2 : ((k + 1 : ℕ) : ℝ) / n ≤ (((k + 1 : ℕ) : ℝ) + (n - ((r + 1 : ℕ) : ℝ))) / n := by
          have : ((r + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hr
          gcongr
          linarith
        simp only [never, ite_eq_left hl]
        linarith
      · have hfh : f h = 0 := Set.indicator_of_notMem (show h ∉ {j : Hist | (π j 1).toReal ≠ 1 / 2} from hl) _
        rw [hstep, hfh, zero_add]
        simp only [never, ite_eq_right hl]
        rw [hadd]
        refine (expect_le_const hν h fun a b _ => ih r _ (Nat.le_of_succ_le hr)).trans_eq ?_
        push_cast
        ring

/-- At the critical error, a bound on the number of leaning rounds among the first `k`, for every choice of `n`. -/
theorem rate_bound (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (ν : FiniteOpponentSemimeasure 2 2)
    (π : Pol) (w : ℝ≥0∞) (δ : ℝ) (hν : IsMeasureKernel ν) (hP : ∀ i, IsMeasureKernel (P.kernel i))
    (hdom : DominatesKernelGame MP P ν w) (ht : ThresholdHalf π ν) (hd : 0 < δ) (hd' : δ < 1)
    (hopt : EpsOptimalOnPathGame MP P δ ((1 - δ) / 2) π) (n : ℕ) (hn : 0 < n) (k : ℕ) :
    pathSum MP ν π ({h | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) k [] ≤
      16 * ((1 + 1 / (1 - δ) ^ 3) * Real.log (1 / w.toReal)) + 4 * (k / n + 1) + k / n +
        3 * n / (4 * (δ ^ (n + 1) * ((1 - δ) / 2)) ^ 2) * (Real.log (1 / w.toReal) / 2 +
          Real.log (1 / w.toReal) / (2 * (1 - δ)) + 4 * n * (n * (Real.log (1 / w.toReal) / 2))) := by
  have hb : 0 < 1 - δ := sub_pos.mpr hd'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set L := Real.log (1 / w.toReal)
  set q := δ ^ (n + 1) * ((1 - δ) / 2) with hq
  have hq0 : 0 < q := by positivity
  let Good (h : Hist) := 0 < π.historyMass h ∧ 0 < (MP).historyMass ν h
  have hroot : Good [] := by simp [Good, Policy.historyMass, nil_mass]
  have hclosed (h : Hist) (a b : Fin 2) (hh : Good h) (hp : 0 < stepWeight ν π h a b) : Good (child h a b) := by
    refine ⟨?_, true_child hh.2 hp⟩
    rw [GrainOfTruth.Games.ZeroSumGen.Proof.policy_step]
    have ha : 0 < (π h a).toReal := pos_of_mul_pos_left hp ENNReal.toReal_nonneg
    exact ENNReal.mul_pos hh.1.ne' (ENNReal.toReal_pos_iff.mp ha).1.ne'
  let d := tvPred MP P ν
  let D := simGap P ν π δ
  let far : Hist → ℝ := fun h => ((π h 1).toReal - 1 / 2) ^ 2
  let lone : Hist → ℝ := {h : Hist | (π h 1).toReal ≠ 1 / 2}.indicator (expect ν π (never ν π n))
  let sq : Hist → ℝ := expect ν π (squares P ν π n)
  let M := 3 * n / (4 * q ^ 2)
  have hM : 0 ≤ M := by positivity
  have hbudget (k : ℕ) : pathSum MP ν π (fun h => d h ^ 2) k [] ≤ L / 2 := by
    rw [← mergeSqSum_eq_pathSum P ν π k []]
    exact (ActualPlayMerge.kl_merge 2 MP Index P ν π w k hν hP hdom).2
  have hD := simulation_energy (π := π) hdom hν hP hd.le hd' k
  have hfar := boundary Index P ν π w δ hν hP hdom ht hd.le hd' hopt k
  have hlone : pathSum MP ν π lone k [] ≤ k / n + 1 := by
    have h1 := lonely (π := π) hν n hn k n [] le_rfl
    rw [sub_self, add_zero] at h1
    linarith [never_nonneg (ν := ν) (π := π) n []]
  have hsq : pathSum MP ν π sq k [] ≤ n * (L / 2) :=
    (path_shift (squares_nonneg n []) k).trans (squares_sum hbudget n (k + 1))
  have hexp {f : Hist → ℝ} (hf : ∀ u, 0 ≤ f u) (h : Hist) (c : Fin 2) (hc : 1 / 4 ≤ stepWeight ν π h c c) :
      f (child h c c) ≤ 4 * expect ν π f h := by
    have h1 : stepWeight ν π h c c * f (child h c c) ≤ expect ν π f h := by
      unfold expect
      refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, stepWeight ν π h a b * f (child h a b))
        (fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (weight_nonneg h a b) (hf _)) (Finset.mem_univ c))
      exact Finset.single_le_sum (f := fun b => stepWeight ν π h c b * f (child h c b))
        (fun b _ => mul_nonneg (weight_nonneg h c b) (hf _)) (Finset.mem_univ c)
    nlinarith only [h1, mul_le_mul_of_nonneg_right hc (hf (child h c c))]
  have hSn : (∑ i ∈ Finset.range n, δ ^ (2 * i)) ≤ n := by
    refine (Finset.sum_le_sum fun i _ => pow_le_one₀ hd.le hd'.le).trans_eq ?_
    simp
  have hround (h : Hist) (hh : Good h) : ({h : Hist | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) h ≤
      (16 * far h + 4 * lone h) + (1 / n + M * ((d h ^ 2 + D h ^ 2) + 4 * n * sq h)) := by
    have hlone0 : 0 ≤ lone h := Set.indicator_nonneg (fun u _ => expect_nonneg (never_nonneg n) u) h
    have hsq0 : 0 ≤ sq h := expect_nonneg (squares_nonneg n) h
    have hfar0 : 0 ≤ far h := sq_nonneg _
    have hrest : 0 ≤ M * ((d h ^ 2 + D h ^ 2) + 4 * n * sq h) := by positivity
    have h1n : 0 ≤ 1 / (n : ℝ) := by positivity
    by_cases hl : (π h 1).toReal ≠ 1 / 2
    · rw [Set.indicator_of_mem (show h ∈ {j : Hist | (π j 1).toReal ≠ 1 / 2} from hl)]
      by_cases hnear : |(π h 1).toReal - 1 / 2| < 1 / 4
      · have he := dom_evidence hdom hh.2
        obtain ⟨c, hc, hgap⟩ := lean_step hν hP hd.le hd' ht hdom n h hh.2 (fun ρ => hopt h ρ hh.1 he) hl hnear
        have hlo : lone h = expect ν π (never ν π n) h :=
          Set.indicator_of_mem (show h ∈ {j : Hist | (π j 1).toReal ≠ 1 / 2} from hl) _
        have h1 := hexp (never_nonneg (ν := ν) (π := π) n) h c hc
        have h2 := hexp (squares_nonneg (P := P) (ν := ν) (π := π) n) h c hc
        rw [← hlo] at h1
        set u := child h c c
        set y := 1 - never ν π n u
        have hy : 0 ≤ y := sub_nonneg.mpr (never_le_one hν n u)
        have hErr := errors_nonneg (P := P) (ν := ν) (π := π) hd.le n u
        have hd0 : 0 ≤ d h := tv_nonneg h
        have hD0 : 0 ≤ D h := abs_nonneg _
        have h3 : q * y ≤ d h + D h + errors P ν π δ n u := by
          have h4 := mul_le_mul_of_nonneg_left (soon_ge (π := π) hν hd.le hd' n u) (show 0 ≤ δ * ((1 - δ) / 2) by positivity)
          have h5 : q * y = δ * ((1 - δ) / 2) * (δ ^ n * (1 - never ν π n u)) := by rw [hq, pow_succ]; ring
          have h6 : δ * errors P ν π δ n u ≤ errors P ν π δ n u := mul_le_of_le_one_left hErr hd'.le
          rw [h5]
          exact h4.trans (hgap.trans (by linarith))
        have h7 : errors P ν π δ n u ^ 2 ≤ 4 * n * sq h := by
          refine (errors_sq hν hd.le n u).trans ?_
          calc _ ≤ (n : ℝ) * squares P ν π n u := mul_le_mul_of_nonneg_right hSn (squares_nonneg n u)
            _ ≤ n * (4 * sq h) := mul_le_mul_of_nonneg_left h2 hn'.le
            _ = _ := by ring
        have h8 : (q * y) ^ 2 ≤ 3 * ((d h ^ 2 + D h ^ 2) + 4 * n * sq h) := by
          refine (pow_le_pow_left₀ (mul_nonneg hq0.le hy) h3 2).trans ?_
          nlinarith only [h7, sq_nonneg (d h - D h), sq_nonneg (d h - errors P ν π δ n u), sq_nonneg (D h - errors P ν π δ n u)]
        have h9 : y ≤ 1 / n + n / 4 * y ^ 2 := by
          have : 0 ≤ (1 - n * y / 2) ^ 2 / n := by positivity
          have e : (1 - n * y / 2) ^ 2 / n = 1 / n - y + n / 4 * y ^ 2 := by field_simp; ring_nf
          linarith
        have h10 : n / 4 * y ^ 2 ≤ M * ((d h ^ 2 + D h ^ 2) + 4 * n * sq h) := by
          have e : n / 4 * y ^ 2 = n / (4 * q ^ 2) * (q * y) ^ 2 := by field_simp
          rw [e]
          refine (mul_le_mul_of_nonneg_left h8 (by positivity)).trans_eq ?_
          simp only [M]
          ring
        have h11 : (1 : ℝ) = never ν π n u + y := by simp [y]
        linarith
      · have h1 : (1 / 4 : ℝ) ^ 2 ≤ far h := by
          simp only [far]
          rw [← sq_abs ((π h 1).toReal - 1 / 2)]
          exact pow_le_pow_left₀ (by norm_num) (not_lt.mp hnear) 2
        linarith
    · rw [Set.indicator_of_notMem (show h ∉ {j : Hist | (π j 1).toReal ≠ 1 / 2} from hl)]
      linarith
  have e1 (f g : Hist → ℝ) : pathSum MP ν π (fun h => f h + g h) k [] = pathSum MP ν π f k [] + pathSum MP ν π g k [] := by
    simpa only [one_mul] using path_linear (ν := ν) (π := π) 1 1 f g k []
  refine (path_mono hclosed hround k [] hroot).trans ?_
  rw [e1 (fun h => 16 * far h + 4 * lone h), path_linear, e1 (fun _ => 1 / (n : ℝ)), path_const hν, path_scale,
    e1 (fun h => d h ^ 2 + D h ^ 2), path_scale, e1 (fun h => d h ^ 2)]
  have hD' : pathSum MP ν π (fun h => D h ^ 2) k [] ≤ L / (2 * (1 - δ)) := hD
  have h1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hbudget k) hD')
    (mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 4 * n by positivity))) hM
  have h2 : (k : ℝ) * (1 / n) = k / n := by ring
  rw [h2]
  simp only [M] at h1
  linarith

/-- At the critical error, for `0 < δ < 1`, at most of the order `k / log k` among the first `k` rounds are leans. -/
theorem rate (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1) (w : ℝ≥0∞) : ∃ C : ℝ, ∀ (Index : Type)
    (P : FiniteSemimeasurePrior 2 2 Index) (ν : FiniteOpponentSemimeasure 2 2) (π : Pol), IsMeasureKernel ν →
    (∀ i, IsMeasureKernel (P.kernel i)) → DominatesKernelGame MP P ν w → ThresholdHalf π ν →
    EpsOptimalOnPathGame MP P δ ((1 - δ) / 2) π → ∀ k : ℕ, 2 ≤ k →
    pathSum MP ν π ({h | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) k [] ≤ C * (k / Real.log k) := by
  have hb : 0 < 1 - δ := sub_pos.mpr hd'
  set b := 1 - δ with hbdef
  set L := Real.log (1 / w.toReal)
  set a := Real.log (1 / δ) with ha
  have ha0 : 0 < a := Real.log_pos (by rw [lt_div_iff₀ hd]; linarith)
  set A := |L| / 2 + |L| / (2 * b) + 2 * |L| / b ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨16 * ((1 + 1 / b ^ 3) * |L|) + 4 + 50 * a + 3 / (δ ^ 2 * b ^ 3) * A * (Real.exp (5 * a) * 2), ?_⟩
  intro Index P ν π hν hP hdom ht hopt k hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hlog : 0 < Real.log k := Real.log_pos (by linarith)
  set x := (k : ℝ) / Real.log k with hx
  have hx1 : 1 ≤ x := by
    rw [hx, le_div_iff₀ hlog]
    linarith [Real.log_le_sub_one_of_pos hk0]
  set n := ⌊Real.log k / (10 * a)⌋₊ + 1 with hn
  have hn0 : 0 < n := Nat.succ_pos _
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : Real.log k / (10 * a) ≤ n := by rw [hn]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hn2 : (n : ℝ) ≤ Real.log k / (10 * a) + 1 := by
    rw [hn]; push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) 1
  have hkn : (k : ℝ) / n ≤ 10 * a * x := by
    rw [div_le_iff₀ hn0', hx]
    calc (k : ℝ) = 10 * a * (k / Real.log k) * (Real.log k / (10 * a)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hn1 (by positivity)
  set R := (1 / δ) ^ n with hR
  have hR1 : 1 ≤ R := one_le_pow₀ (by rw [le_div_iff₀ hd]; linarith)
  have hnR : (n : ℝ) ≤ R / b := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ b by linarith) n
    have h2 : (1 + b) ^ n ≤ R := by
      refine pow_le_pow_left₀ (by linarith) ?_ n
      rw [le_div_iff₀ hd, hbdef]
      nlinarith only [sq_nonneg (1 - δ)]
    rw [le_div_iff₀ hb]
    linarith
  have hR5 : R ^ 5 ≤ Real.exp (5 * a) * (2 * x) := by
    have h1 : R ^ 5 = Real.exp (5 * (n * a)) := by
      rw [hR, ha, ← Real.log_pow, ← Real.exp_log (show 0 < R ^ 5 by positivity), hR, Real.log_pow]
      norm_num
    have h2 : Real.exp (5 * (n * a)) ≤ Real.exp (5 * a) * Real.sqrt k := by
      have h3 : Real.sqrt k = Real.exp (Real.log k / 2) := by
        rw [← Real.log_sqrt hk0.le, Real.exp_log (Real.sqrt_pos.mpr hk0)]
      rw [h3, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h4 := mul_le_mul_of_nonneg_right hn2 ha0.le
      have h5 : (Real.log k / (10 * a) + 1) * a = Real.log k / 10 + a := by field_simp
      linarith
    have h6 : Real.sqrt k ≤ 2 * x := by
      have h7 : Real.log k ≤ 2 * Real.sqrt k := by
        have h8 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hk0)
        rw [Real.log_sqrt hk0.le] at h8
        linarith
      rw [hx, ← mul_div_assoc, le_div_iff₀ hlog]
      calc Real.sqrt k * Real.log k ≤ Real.sqrt k * (2 * Real.sqrt k) := mul_le_mul_of_nonneg_left h7 (Real.sqrt_nonneg _)
        _ = 2 * k := by rw [mul_left_comm, Real.mul_self_sqrt hk0.le]
    rw [h1]
    exact h2.trans (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le)
  have hLabs : L ≤ |L| := le_abs_self L
  have hlast : 3 * n / (4 * (δ ^ (n + 1) * (b / 2)) ^ 2) * (L / 2 + L / (2 * b) + 4 * n * (n * (L / 2))) ≤
      3 / (δ ^ 2 * b ^ 3) * A * R ^ 5 := by
    have e1 : 3 * n / (4 * (δ ^ (n + 1) * (b / 2)) ^ 2) = 3 * n * R ^ 2 / (δ ^ 2 * b ^ 2) := by
      rw [hR, one_div, inv_pow]; field_simp; ring_nf
    have h1 : L / 2 + L / (2 * b) + 4 * n * (n * (L / 2)) ≤ A * R ^ 2 := by
      have h2 : (n : ℝ) ^ 2 ≤ (R / b) ^ 2 := pow_le_pow_left₀ hn0'.le hnR 2
      have h3 : L / 2 ≤ |L| / 2 * R ^ 2 := by
        have : |L| / 2 ≤ |L| / 2 * R ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR1)
        linarith
      have h4 : L / (2 * b) ≤ |L| / (2 * b) * R ^ 2 :=
        (div_le_div_of_nonneg_right hLabs (by positivity)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR1))
      have h5 : 4 * n * (n * (L / 2)) ≤ 2 * |L| / b ^ 2 * R ^ 2 := by
        calc _ = 2 * L * (n : ℝ) ^ 2 := by ring
          _ ≤ 2 * |L| * (n : ℝ) ^ 2 := by gcongr
          _ ≤ 2 * |L| * (R / b) ^ 2 := by gcongr
          _ = _ := by ring
      rw [hA, add_mul, add_mul]
      linarith
    rw [e1]
    calc _ ≤ 3 * n * R ^ 2 / (δ ^ 2 * b ^ 2) * (A * R ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 3 * (R / b) * R ^ 2 / (δ ^ 2 * b ^ 2) * (A * R ^ 2) := by gcongr
      _ = _ := by field_simp
  have hmain := rate_bound Index P ν π w δ hν hP hdom ht hd hd' hopt n hn0 k
  rw [← hbdef] at hmain
  have h1 : 16 * ((1 + 1 / b ^ 3) * L) ≤ 16 * ((1 + 1 / b ^ 3) * |L|) * x := by
    have : 16 * ((1 + 1 / b ^ 3) * |L|) ≤ 16 * ((1 + 1 / b ^ 3) * |L|) * x := le_mul_of_one_le_right (by positivity) hx1
    have h2 : 16 * ((1 + 1 / b ^ 3) * L) ≤ 16 * ((1 + 1 / b ^ 3) * |L|) := by gcongr
    linarith
  have h3 : 3 / (δ ^ 2 * b ^ 3) * A * R ^ 5 ≤ 3 / (δ ^ 2 * b ^ 3) * A * (Real.exp (5 * a) * (2 * x)) :=
    mul_le_mul_of_nonneg_left hR5 (by positivity)
  calc _ ≤ _ := hmain
    _ ≤ 16 * ((1 + 1 / b ^ 3) * |L|) * x + 4 * (10 * a * x + x) + 10 * a * x +
        3 / (δ ^ 2 * b ^ 3) * A * (Real.exp (5 * a) * (2 * x)) := by linarith
    _ = _ := by ring

end Rate
end Leaning

#print axioms Leaning.rate_bound
#print axioms Leaning.rate
