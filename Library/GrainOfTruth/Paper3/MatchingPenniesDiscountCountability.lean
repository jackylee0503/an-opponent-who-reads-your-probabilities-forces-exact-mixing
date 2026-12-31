import Library.GrainOfTruth.Paper1.Games.FiniteGames
import Library.GrainOfTruth.Paper2.H4MeasurePrior
import Library.GrainOfTruth.Paper3.OffSupportDiscountCounterexample

namespace GrainOfTruth.Games.MatchingPenniesDiscountCountability

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.OffSupportDiscountCounterexample

/-- Standard 2×2 Matching Pennies as a `RewardableZeroCounterGame 2 2`:
Player 1 wins `1` when matching Player 2 (`a = b`) and `0` otherwise, with `stageCap = 1/2`
and `rewardGap = 1/2`. -/
noncomputable def matchingPenniesGame : RewardableZeroCounterGame 2 2 where
  payoff a b := if a = b then 1 else 0
  payoff_nonneg a b := by split_ifs <;> norm_num
  payoff_le_one a b := by split_ifs <;> norm_num
  counterMove a := ⟨1 - a.val, by omega⟩
  counter_zero a := by
    have hne : a ≠ ⟨1 - a.val, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    simp [hne]
  counter_best_pos a := by
    refine ⟨⟨1 - a.val, by omega⟩, ?_⟩
    simp
  stageCap := 1 / 2
  stageCap_bound p := by
    by_cases h : (p 0).toReal ≤ 1 / 2
    · refine ⟨0, ?_⟩
      simp [Fin.sum_univ_two]
      linarith
    · refine ⟨1, ?_⟩
      have hsum : (p 0).toReal + (p 1).toReal = 1 := by
        have h1 : p 0 + p 1 = 1 := by
          simpa [tsum_fintype, Fin.sum_univ_two] using p.tsum_coe
        rw [← ENNReal.toReal_add (PMF.apply_ne_top p 0) (PMF.apply_ne_top p 1), h1,
          ENNReal.toReal_one]
      simp [Fin.sum_univ_two]
      linarith
  rewardGap := 1 / 2
  rewardGap_pos := by norm_num
  row_rewardable a := by
    refine ⟨a, ?_⟩
    norm_num

/-- Paper 3 Pillar 2B (Matching Pennies + Measure-Prior Lemma T + Theorem R1):
In 2×2 Matching Pennies under any measure-valued mixture prior `P` (`∀ i, IsMeasureKernel (P.kernel i)`):
1. (Lemma T for 2×2 Matching Pennies) For every policy `π` whose counter-block opponents are
   covered by `P`, the set `OptimalDiscounts matchingPenniesGame P π` of discount factors
   `δ ∈ [0, 1)` at which `π` is exactly Bayes-optimal is countable.
2. (Theorem R1 for 2×2 Matching Pennies) For any countable policy class `Π` (such as
   almost-surely halting `O`-samplers for a fixed reflective oracle `O`) whose members all
   have their counter-block opponents covered by `P`, the set of discount factors `δ ∈ [0, 1)`
   admitting an exactly Bayes-optimal policy in `Π` is countable, and in particular does not
   cover all `δ ∈ [0, 1)`. -/
def LemmaT2x2Statement : Prop :=
  (∀ (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index)
    (π : Policy (Fin 2) (Fin 2)),
    (∀ i, IsMeasureKernel (P.kernel i)) →
    CoversCounterBlock matchingPenniesGame P π →
    (OptimalDiscounts matchingPenniesGame P π).Countable) ∧
  (∀ (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index)
    (PiClass : Set (Policy (Fin 2) (Fin 2))),
    (∀ i, IsMeasureKernel (P.kernel i)) →
    PiClass.Countable →
    (∀ π ∈ PiClass, CoversCounterBlock matchingPenniesGame P π) →
      ({δ : ℝ | 0 ≤ δ ∧ δ < 1 ∧ ∃ π ∈ PiClass,
          ExactlyOptimal matchingPenniesGame P δ π}.Countable ∧
       ¬ ∀ δ : ℝ, 0 ≤ δ → δ < 1 → ∃ π ∈ PiClass,
          ExactlyOptimal matchingPenniesGame P δ π))

namespace Proof

open RewardableZeroCounterGame Filter
open scoped Topology

local notation "G" => matchingPenniesGame
abbrev Hist := History (Fin 2) (Fin 2)
abbrev Pol := Policy (Fin 2) (Fin 2)
local notation "child" => finiteChild G

variable {Index : Type} (P : FiniteSemimeasurePrior 2 2 Index)

theorem mass_child (ν : FiniteOpponentSemimeasure 2 2) (h : Hist) (a b : Fin 2) :
    (G).historyMass ν (child h a b) = (G).historyMass ν h * ν.moveMass h b := by
  simp [finiteChild, historyMass, percept]

theorem evidence_finite (h : Hist) : (G).evidence P h ≠ ⊤ :=
  ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne

theorem predict_sum (hm : ∀ i, IsMeasureKernel (P.kernel i)) (h : Hist)
    (he : 0 < (G).evidence P h) : (∑ b, (G).predictReal P h b) = 1 := by
  have hs : (∑ b, (G).nextMass P h b) = (G).evidence P h := by
    unfold nextMass evidence
    calc
      _ = ∑' b : Fin 2, ∑' i, P.weight i * (G).historyMass (P.kernel i) h *
          (P.kernel i).moveMass h b := by rw [tsum_fintype]
      _ = ∑' i, ∑' b : Fin 2, P.weight i * (G).historyMass (P.kernel i) h *
          (P.kernel i).moveMass h b := tsum_comm
      _ = _ := ?_
    exact tsum_congr fun i => by rw [tsum_fintype, ← Finset.mul_sum, hm i h, mul_one]
  have hq : (∑ b, (G).nextMass P h b / (G).evidence P h) = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hs, ← div_eq_mul_inv, ENNReal.div_self he.ne' (evidence_finite P h)]
  unfold predictReal
  rw [← ENNReal.toReal_sum, hq, ENNReal.toReal_one]
  intro b hb
  exact ((Finset.single_le_sum (fun _ _ => zero_le) hb |>.trans_eq hq).trans_lt
    ENNReal.one_lt_top).ne

theorem child_pos {h : Hist} (a : Fin 2) {b : Fin 2}
    (he : 0 < (G).evidence P h) (hb : 0 < (G).predictReal P h b) :
    0 < (G).evidence P (child h a b) := by
  have hstep := (finite_evidence_step G P h a).1 b
  have hp : 0 < evidenceReal G P (child h a b) := by
    rw [← hstep]
    exact mul_pos (ENNReal.toReal_pos he.ne' (evidence_finite P _)) hb
  exact (ENNReal.toReal_pos_iff.mp hp).1

noncomputable def average (ρ : Pol) (h : Hist) (f : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ a, (ρ h a).toReal * ∑ b, (G).predictReal P h b * f a b

theorem average_bounds (ρ : Pol) (h : Hist) (f : Fin 2 → Fin 2 → ℝ)
    (hf : ∀ a b, 0 ≤ f a b ∧ f a b ≤ 1) :
    0 ≤ average P ρ h f ∧ average P ρ h f ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg (hf a b).1)
  · calc
      _ ≤ ∑ a : Fin 2, (ρ h a).toReal * 1 := by
        apply Finset.sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        calc
          _ ≤ ∑ b : Fin 2, (G).predictReal P h b * 1 :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hf a b).2 ENNReal.toReal_nonneg
          _ ≤ 1 := by simpa using finite_predictReal_sum_le G P h
      _ = 1 := by simp [finite_policy_toReal_sum]

-- The coefficient at degree j is the expected reward j rounds after the current history.
noncomputable def reward (ρ : Pol) : ℕ → Hist → ℝ
  | 0, h => average P ρ h (fun a b => (G).payoff a b)
  | j + 1, h => average P ρ h (fun a b => reward ρ j (child h a b))

theorem reward_bounds (ρ : Pol) (j : ℕ) (h : Hist) :
    0 ≤ reward P ρ j h ∧ reward P ρ j h ≤ 1 := by
  induction j generalizing h with
  | zero =>
    exact average_bounds P ρ h _ fun a b => ⟨by exact_mod_cast (G).payoff_nonneg a b,
      by exact_mod_cast (G).payoff_le_one a b⟩
  | succ j ih => exact average_bounds P ρ h _ fun a b => ih (child h a b)

theorem finite_increment (ρ : Pol) (δ : ℝ) (k : ℕ) (h : Hist) :
    (G).finiteValue P ρ δ (k + 1) h - (G).finiteValue P ρ δ k h =
      δ ^ k * reward P ρ k h := by
  induction k generalizing h with
  | zero => simp [finiteValue, reward, average]
  | succ k ih =>
    rw [finiteValue, finiteValue, ← Finset.sum_sub_distrib, reward, average, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have H := ih (h ++ [(a, (G).percept a b)])
    rw [← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, H]
    unfold finiteChild
    ring

theorem finite_series (ρ : Pol) (δ : ℝ) (k : ℕ) (h : Hist) :
    (G).finiteValue P ρ δ k h = ∑ j ∈ Finset.range k, δ ^ j * reward P ρ j h := by
  induction k with
  | zero => simp [finiteValue]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    linarith [finite_increment P ρ δ k h]

theorem discounted_limit (ρ : Pol) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) :
    Tendsto (fun k => (G).finiteValue P ρ δ k h) atTop
      (𝓝 ((G).discountedValue P ρ δ h)) := by
  obtain ⟨_, hm, hb⟩ := finite_value_bounds G P ρ δ hd hd'
  exact tendsto_atTop_ciSup (hm h) ⟨_, by rintro _ ⟨k, rfl⟩; exact hb k h⟩

theorem normalized_bounds (ρ : Pol) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) :
    0 ≤ (G).normalizedValue P ρ δ h ∧ (G).normalizedValue P ρ δ h ≤ 1 := by
  simpa [finiteValue] using finite_to_infinite_window G P ρ δ hd hd' 0 h

theorem bellman (ρ : Pol) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) :
    (G).normalizedValue P ρ δ h =
      average P ρ h (fun a b => (1 - δ) * ((G).payoff a b : ℝ) +
        δ * (G).normalizedValue P ρ δ (child h a b)) := by
  have H := discounted_limit P ρ hd hd' h
  have Hs := H.comp (tendsto_add_atTop_nat 1)
  have Hw : Tendsto (fun k : ℕ => ∑ a : Fin 2, (ρ h a).toReal *
      ∑ b : Fin 2, (G).predictReal P h b * (((G).payoff a b : ℝ) +
        δ * (G).finiteValue P ρ δ k (child h a b))) atTop
      (𝓝 (∑ a : Fin 2, (ρ h a).toReal * ∑ b : Fin 2, (G).predictReal P h b *
        (((G).payoff a b : ℝ) + δ * (G).discountedValue P ρ δ (child h a b)))) :=
    tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul <|
      tendsto_finsetSum _ fun b _ => tendsto_const_nhds.mul <|
        tendsto_const_nhds.add (tendsto_const_nhds.mul (discounted_limit P ρ hd hd' _))
  have Hval := tendsto_nhds_unique Hs Hw
  unfold normalizedValue average
  rw [Hval]
  simp_rw [Finset.mul_sum, mul_add]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

noncomputable def uniform : Pol := fun _ =>
  PMF.ofFintype (fun _ => (2 : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

theorem uniform_reward (hm : ∀ i, IsMeasureKernel (P.kernel i)) (j : ℕ) (h : Hist)
    (he : 0 < (G).evidence P h) : reward P uniform j h = 1 / 2 := by
  induction j generalizing h with
  | zero =>
    have hq := predict_sum P hm h he
    simp [reward, average, uniform, Fin.sum_univ_two, matchingPenniesGame, ENNReal.toReal_inv]
    rw [Fin.sum_univ_two] at hq
    change (2 : ℝ)⁻¹ * (G).predictReal P h 0 + 2⁻¹ * (G).predictReal P h 1 = 2⁻¹
    rw [← mul_add, hq, mul_one]
  | succ j ih =>
    rw [reward]
    unfold average
    have H (a b : Fin 2) : (G).predictReal P h b * reward P uniform j (child h a b) =
        (G).predictReal P h b * (1 / 2) := by
      by_cases hb : 0 < (G).predictReal P h b
      · rw [ih _ (child_pos P a he hb)]
      · rw [le_antisymm (le_of_not_gt hb) ENNReal.toReal_nonneg, zero_mul, zero_mul]
    simp_rw [H, ← Finset.sum_mul, predict_sum P hm h he, finite_policy_toReal_sum, one_mul]

theorem uniform_value (hm : ∀ i, IsMeasureKernel (P.kernel i)) {δ : ℝ}
    (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) (he : 0 < (G).evidence P h) :
    (G).normalizedValue P uniform δ h = 1 / 2 := by
  have H := (hasSum_geometric_of_lt_one hd hd').mul_right (1 / 2 : ℝ)
  have H' := H.tendsto_sum_nat
  have Hk (k : ℕ) : (G).finiteValue P uniform δ k h =
      ∑ j ∈ Finset.range k, δ ^ j * (1 / 2 : ℝ) := by
    rw [finite_series]
    simp_rw [uniform_reward P hm _ h he]
  simp_rw [← Hk] at H'
  have hv := tendsto_nhds_unique (discounted_limit P uniform hd hd' h) H'
  unfold normalizedValue
  rw [hv]
  field_simp

open FormalMultilinearSeries

-- Factor out the first nonzero Taylor coefficient’s power to isolate the zero.
theorem analytic_local_zero {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    (∀ᶠ z in 𝓝 x, f z = 0) ∨ ∀ᶠ z in 𝓝 x, z ≠ x → f z ≠ 0 := by
  obtain ⟨p, r, hp⟩ := hf
  by_cases hz : p = 0
  · left
    subst p
    filter_upwards [hp.eventually_hasSum_sub] with z h
    simpa using h.unique (hasSum_zero (β := ℕ) (α := ℝ))
  · right
    let n := p.order
    let q := fslope^[n] p
    obtain ⟨s, hs₀, hsr⟩ := exists_between hp.r_pos
    lift s to NNReal using (hsr.trans_le le_top).ne
    have hs : (0 : ℝ) < s := by exact_mod_cast hs₀
    have hrad : (s : ℝ≥0∞) ≤ q.radius := by
      apply q.le_radius_of_summable
      have H := p.summable_norm_mul_pow (hsr.trans_le hp.r_le)
      have H' := ((summable_nat_add_iff n).mpr H).mul_right ((s : ℝ) ^ n)⁻¹
      convert H' using 1
      funext j
      simp only [q, norm_apply_eq_norm_coef, coeff_iterate_fslope, pow_add]
      field_simp
    have hq := q.hasFPowerSeriesOnBall (hs₀.trans_le hrad)
    have hq0 : q.sum 0 ≠ 0 := by
      rw [← hq.coeff_zero (1 : Fin 0 → ℝ)]
      change q.coeff 0 ≠ 0
      rw [show q.coeff 0 = p.coeff n by simp [q]]
      exact fun he => p.apply_order_ne_zero hz (coeff_eq_zero.mp he)
    have hc : ContinuousAt (fun z : ℝ => q.sum (z - x)) x :=
      hq.hasFPowerSeriesAt.continuousAt.comp_of_eq (continuousAt_id.sub continuousAt_const) (sub_self x)
    have hev : ∀ᶠ z in 𝓝 x, z - x ∈ Metric.eball (0 : ℝ) s :=
      (continuousAt_id.sub continuousAt_const : ContinuousAt (fun z : ℝ => z - x) x).eventually
        (show ∀ᶠ y in 𝓝 (x - x), y ∈ Metric.eball (0 : ℝ) s from by
          rw [sub_self]
          exact Metric.eball_mem_nhds _ hs₀)
    filter_upwards [hev, hc.eventually_ne (by simpa using hq0)] with z hz' hne hzx
    have hpz := hp.hasSum (y := z - x) (Metric.eball_subset_eball hsr.le hz')
    have hqz := hq.hasSum (y := z - x) (Metric.eball_subset_eball hrad hz')
    rw [add_sub_cancel] at hpz
    have hzsum : (∑ j ∈ Finset.range n, p j (fun _ => z - x)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [p.apply_eq_zero_of_lt_order (Finset.mem_range.mp hj)]
        rfl
    have htail := (hasSum_nat_add_iff' n).mpr hpz
    rw [hzsum, sub_zero] at htail
    rw [zero_add] at hqz
    have hfac := hqz.mul_left ((z - x) ^ n)
    have hfz : f z = (z - x) ^ n * q.sum (z - x) := by
      apply htail.unique
      convert hfac using 1
      funext j
      simp only [q, apply_eq_pow_smul_coeff, smul_eq_mul, coeff_iterate_fslope, pow_add]
      ring
    exact hfz ▸ mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hzx)) hne

theorem analytic_countable_zeros {f : ℝ → ℝ} {U D : Set ℝ}
    (hu : IsPreconnected U) (hf : AnalyticOnNhd ℝ f U) (hd : D ⊆ U)
    (hz : ∀ x ∈ D, f x = 0) {x : ℝ} (hx : x ∈ U) (hx0 : f x ≠ 0) : D.Countable := by
  classical
  let V := interior {z | f z = 0}
  have hv : closure V ∩ U ⊆ V := by
    intro z hz'
    rcases analytic_local_zero (hf z hz'.2) with H | H
    · exact mem_interior_iff_mem_nhds.mpr H
    · by_contra hn
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.mp hz'.1 _ H
      exact hw (fun e => hn (e ▸ hw')) (interior_subset hw')
  have hv' : (U ∩ V).Nonempty → False := by
    intro hn
    exact hx0 (interior_subset (hu.subset_of_closure_inter_subset isOpen_interior hn hv hx))
  have hi : ∀ z ∈ D, ({z} : Set ℝ) ∈ 𝓝[D] z := by
    intro z hz'
    rcases analytic_local_zero (hf z (hd hz')) with H | H
    · exact (hv' ⟨z, hd hz', mem_interior_iff_mem_nhds.mpr H⟩).elim
    · filter_upwards [H.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw'
      exact Set.mem_singleton_iff.mpr (not_ne_iff.mp (fun h => hw h (hz w hw')))
  let E (p : ℚ × ℚ) := D ∩ Set.Ioo (p.1 : ℝ) (p.2 : ℝ)
  let A (p : ℚ × ℚ) := if (E p).Subsingleton then E p else ∅
  have hc : (⋃ p, A p).Countable := Set.countable_iUnion fun p => by
    by_cases h : (E p).Subsingleton
    · simpa [A, h] using h.countable
    · simp [A, h]
  apply hc.mono
  intro z hz'
  obtain ⟨s, hs, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hi z hz')
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨l, hl, hlz⟩ := exists_rat_btwn (show z - ε < z by linarith)
  obtain ⟨u, hzu, hu⟩ := exists_rat_btwn (show z < z + ε by linarith)
  have he : E (l, u) ⊆ {z} := by
    rintro w ⟨hwD, hwl, hwu⟩
    apply hsub
    refine ⟨hb ?_, hwD⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact Set.mem_iUnion.mpr ⟨(l, u), by
    simp only [A, ite_eq_left (Set.subsingleton_singleton.anti he)]
    exact ⟨hz', hlz, hzu⟩⟩

noncomputable def series (c : ℕ → ℝ) : ℝ → ℝ := ofScalarsSum c

theorem series_radius (c : ℕ → ℝ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    (1 : ℝ≥0∞) ≤ (ofScalars ℝ c).radius := by
  simpa using (ofScalars ℝ c).le_radius_of_bound 1 (r := 1) (by simpa [ofScalars_norm] using hc)

theorem series_analytic (c : ℕ → ℝ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    AnalyticOnNhd ℝ (series c) (Set.Ioo (-1) 1) := by
  have hr := series_radius c hc
  have H := ((ofScalars ℝ c).hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).analyticOnNhd
  intro x hx
  apply H
  apply Metric.eball_subset_eball hr
  change edist x 0 < (1 : ℝ≥0∞)
  rw [← ENNReal.coe_one, edist_dist, ENNReal.ofReal_lt_coe_iff]
  · simpa [Real.dist_eq, abs_lt] using hx
  · exact dist_nonneg

theorem series_discounted (ρ : Pol) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) :
    series (fun j => reward P ρ j h) δ = (G).discountedValue P ρ δ h := by
  have Hs : Summable (fun j : ℕ => δ ^ j * reward P ρ j h) :=
    (summable_geometric_of_lt_one hd hd').of_nonneg_of_le
      (fun j => mul_nonneg (pow_nonneg hd _) (reward_bounds P ρ j h).1)
      (fun j => mul_le_of_le_one_right (pow_nonneg hd _) (reward_bounds P ρ j h).2)
  have Hv := Hs.hasSum.tendsto_sum_nat
  simp_rw [← finite_series P ρ δ _ h] at Hv
  rw [series, ofScalars_sum_eq]
  simpa only [smul_eq_mul, mul_comm] using tendsto_nhds_unique Hv (discounted_limit P ρ hd hd' h)

theorem mixed_predict (π : Pol) (hD : ¬ (OptimalDiscounts G P π).Countable)
    (h : Hist) (hp : 0 < π.historyMass h) (he : 0 < (G).evidence P h)
    (h0 : 0 < π h 0) (h1 : 0 < π h 1) :
    (G).predictReal P h 0 = (G).predictReal P h 1 := by
  let ρ := ChronologicalPrior.forceAction π h
  let c (a : Fin 2) (j : ℕ) := reward P (ρ a) j h
  let F (δ : ℝ) := series (c 0) δ - series (c 1) δ
  have hc (a : Fin 2) (j : ℕ) : ‖c a j‖ ≤ 1 := by
    obtain ⟨hlo, hhi⟩ := reward_bounds P (ρ a) j h
    simpa [c, Real.norm_of_nonneg hlo] using hhi
  have hf : AnalyticOnNhd ℝ F (Set.Ioo (-1) 1) :=
    (series_analytic (c 0) (hc 0)).sub (series_analytic (c 1) (hc 1))
  have hz : ∀ δ ∈ OptimalDiscounts G P π, F δ = 0 := by
    rintro δ ⟨hd, hd', ho⟩
    have H := normalized_first_action G P π h δ hd hd'
    rw [Fin.sum_univ_two] at H
    change (G).normalizedValue P π δ h = (π h 0).toReal * (G).normalizedValue P (ρ 0) δ h +
        (π h 1).toReal * (G).normalizedValue P (ρ 1) δ h at H
    have hv (a : Fin 2) := ho h (ρ a) hp he
    have hsum := finite_policy_toReal_sum π h
    rw [Fin.sum_univ_two] at hsum
    have H0 := ENNReal.toReal_pos h0.ne' ((π h).apply_ne_top 0)
    have H1 := ENNReal.toReal_pos h1.ne' ((π h).apply_ne_top 1)
    have hEq : (G).normalizedValue P (ρ 0) δ h = (G).normalizedValue P (ρ 1) δ h := by
      by_contra! hne
      rcases lt_or_gt_of_ne hne with hh | hh
      · nlinarith [mul_pos H0 (sub_pos.mpr hh), congrArg
          (fun w : ℝ => w * (G).normalizedValue P (ρ 1) δ h) hsum, hv 1]
      · nlinarith [mul_pos H1 (sub_pos.mpr hh), congrArg
          (fun w : ℝ => w * (G).normalizedValue P (ρ 0) δ h) hsum, hv 0]
    unfold normalizedValue at hEq
    exact sub_eq_zero.mpr (by
      dsimp [F, c]
      rw [series_discounted P _ hd hd', series_discounted P _ hd hd']
      exact mul_left_cancel₀ (sub_ne_zero.mpr hd'.ne') hEq)
  have hF0 : F 0 = 0 := by
    by_contra hn
    apply hD
    refine analytic_countable_zeros isPreconnected_Ioo hf ?_ hz (x := 0) (by norm_num) hn
    rintro δ ⟨hd, hd', _⟩
    exact ⟨by linarith, hd'⟩
  have h0val (a : Fin 2) : series (c a) 0 = (G).predictReal P h a := by
    fin_cases a <;>
      simp [series, c, ρ, reward, average, ChronologicalPrior.forceAction, Fin.sum_univ_two,
        PMF.pure_apply, matchingPenniesGame]
  exact sub_eq_zero.mp (by simpa only [F, h0val] using hF0)

theorem pure_of_unbalanced (π : Pol) (hD : ¬ (OptimalDiscounts G P π).Countable)
    (h : Hist) (hp : 0 < π.historyMass h) (he : 0 < (G).evidence P h)
    {a b : Fin 2} (ha : 0 < π h a) (hb : ¬ (G).predictReal P h b = 1 / 2)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) : π h = PMF.pure a := by
  have hne : (G).predictReal P h 0 ≠ (G).predictReal P h 1 := by
    intro heq
    have hs := predict_sum P hm h he
    rw [Fin.sum_univ_two] at hs
    apply hb
    have H : b = 0 ∨ b = 1 := by fin_cases b <;> decide
    rcases H with rfl | rfl <;> linarith
  have hz (r : Fin 2) (hr : r ≠ a) : π h r = 0 := by
    by_contra hpos
    have hr' : 0 < π h r := bot_lt_iff_ne_bot.mpr hpos
    apply hne
    fin_cases a <;> fin_cases r
    · exact (hr rfl).elim
    · exact mixed_predict P π hD h hp he ha hr'
    · exact mixed_predict P π hD h hp he hr' ha
    · exact (hr rfl).elim
  have hsum : ∑ r : Fin 2, π h r = 1 := by simpa [tsum_fintype] using (π h).tsum_coe
  rw [Finset.sum_eq_single a (fun r _ hr => hz r hr) (by simp)] at hsum
  ext r
  by_cases hr : r = a
  · subst r
    simpa using hsum
  · rw [PMF.pure_apply_of_ne _ _ hr, hz r hr]

theorem component_le (i : Index) (h : Hist) :
    P.weight i * (G).historyMass (P.kernel i) h ≤ (G).evidence P h :=
  le_tsum (fun j => P.weight j * (G).historyMass (P.kernel j) h) i

theorem component_evidence_pos (i : Index) (hi : 0 < P.weight i) (h : Hist)
    (hh : 0 < (G).historyMass (P.kernel i) h) : 0 < (G).evidence P h :=
  (ENNReal.mul_pos hi.ne' hh.ne').trans_le (component_le P i h)

theorem move_finite (ν : FiniteOpponentSemimeasure 2 2) (h : Hist) (b : Fin 2) :
    ν.moveMass h b ≠ ⊤ :=
  ((Finset.single_le_sum (f := ν.moveMass h) (fun _ _ => zero_le) (Finset.mem_univ b)).trans_lt
    ((ν.mass_le_one h).trans_lt ENNReal.one_lt_top)).ne

theorem exists_column (i : Index) (hm : ∀ i, IsMeasureKernel (P.kernel i)) (h : Hist)
    (he : 0 < (G).evidence P h) :
    ∃ b, 0 < (P.kernel i).moveMass h b ∧
      (G).predictReal P h b ≤ ((P.kernel i).moveMass h b).toReal := by
  have hn : (∑ b, ((P.kernel i).moveMass h b).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun b _ => move_finite (P.kernel i) h b),
      hm i h, ENNReal.toReal_one]
  have hq := predict_sum P hm h he
  by_contra! H
  have hl (b : Fin 2) : ((P.kernel i).moveMass h b).toReal ≤ (G).predictReal P h b := by
    by_cases hb : 0 < (P.kernel i).moveMass h b
    · exact (H b hb).le
    · rw [le_antisymm (le_of_not_gt hb) bot_le, ENNReal.toReal_zero]
      exact ENNReal.toReal_nonneg
  rw [Fin.sum_univ_two] at hn hq
  have hz (b : Fin 2) : ((P.kernel i).moveMass h b).toReal = (G).predictReal P h b := by
    have h0 := hl 0
    have h1 := hl 1
    have H : b = 0 ∨ b = 1 := by fin_cases b <;> decide
    rcases H with rfl | rfl <;> linarith
  have hex : ∃ b, 0 < ((P.kernel i).moveMass h b).toReal := by
    by_contra! h
    linarith [h 0, h 1]
  obtain ⟨b, hb⟩ := hex
  exact (H b (ENNReal.toReal_pos_iff.mp hb).1).ne (hz b)

noncomputable def posterior (i : Index) (h : Hist) : ℝ :=
  (P.weight i * (G).historyMass (P.kernel i) h).toReal / ((G).evidence P h).toReal

theorem posterior_bounds (i : Index) (hi : 0 < P.weight i) (h : Hist)
    (hh : 0 < (G).historyMass (P.kernel i) h) :
    0 < posterior P i h ∧ posterior P i h ≤ 1 := by
  have he := component_evidence_pos P i hi h hh
  have hfin := evidence_finite P h
  have hw := component_le P i h
  have hpos := ENNReal.toReal_pos he.ne' hfin
  exact ⟨div_pos (ENNReal.toReal_pos (ENNReal.mul_pos hi.ne' hh.ne').ne'
    (ne_top_of_le_ne_top hfin hw)) hpos, (div_le_one hpos).mpr (ENNReal.toReal_mono hfin hw)⟩

theorem posterior_step (i : Index) (h : Hist) (a b : Fin 2)
    (he : 0 < (G).evidence P h) (he' : 0 < (G).evidence P (child h a b)) :
    posterior P i (child h a b) * (G).predictReal P h b =
      posterior P i h * ((P.kernel i).moveMass h b).toReal := by
  have H := (finite_evidence_step G P h a).1 b
  unfold evidenceReal at H
  have he0 := (ENNReal.toReal_pos he.ne' (evidence_finite P _)).ne'
  have he1 := (ENNReal.toReal_pos he'.ne' (evidence_finite P _)).ne'
  unfold posterior
  rw [mass_child, ← mul_assoc, ENNReal.toReal_mul, ← H]
  have hq : (G).predictReal P h b ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at H
    exact he1 H.symm
  field_simp [he0, hq]

-- Each history on the spine has positive mass under both the policy and the chosen component.
abbrev Live (π : Pol) (ν : FiniteOpponentSemimeasure 2 2) :=
  {h : Hist // 0 < π.historyMass h ∧ 0 < (G).historyMass ν h}

theorem exists_row (π : Pol) (h : Hist) : ∃ a : Fin 2, 0 < π h a := by
    have H : π h 0 + π h 1 = 1 := by simpa [tsum_fintype, Fin.sum_univ_two] using (π h).tsum_coe
    by_contra! hz
    rw [le_antisymm (hz 0) bot_le, le_antisymm (hz 1) bot_le, zero_add] at H
    exact zero_ne_one H

noncomputable def row (π : Pol) (h : Hist) : Fin 2 := Classical.choose (exists_row π h)

theorem row_pos (π : Pol) (h : Hist) : 0 < π h (row π h) :=
  Classical.choose_spec (exists_row π h)

noncomputable def column (π : Pol) (i : Index) (hi : 0 < P.weight i)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (h : Live π (P.kernel i)) : Fin 2 :=
  Classical.choose (exists_column P i hm h (component_evidence_pos P i hi h h.property.2))

theorem column_spec (π : Pol) (i : Index) (hi : 0 < P.weight i)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (h : Live π (P.kernel i)) :
    0 < (P.kernel i).moveMass h (column P π i hi hm h) ∧
      (G).predictReal P h (column P π i hi hm h) ≤
        ((P.kernel i).moveMass h (column P π i hi hm h)).toReal :=
  Classical.choose_spec (exists_column P i hm h (component_evidence_pos P i hi h h.property.2))

noncomputable def spine (π : Pol) (i : Index) (hi : 0 < P.weight i)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) : ℕ → Live π (P.kernel i)
  | 0 => ⟨[], by simp [Policy.historyMass, historyMass]⟩
  | t + 1 =>
    let h := spine π i hi hm t
    let a := row π h
    let b := column P π i hi hm h
    ⟨child h a b, by
      constructor
      · change 0 < π.historyMass (h.val ++ [(a, (G).percept a b)])
        simp only [Policy.historyMass, List.reverseRecOn_concat]
        exact ENNReal.mul_pos h.property.1.ne' (row_pos π h).ne'
      · rw [mass_child]
        exact ENNReal.mul_pos h.property.2.ne' (column_spec P π i hi hm h).1.ne'⟩

theorem spine_length (π : Pol) (i : Index) (hi : 0 < P.weight i)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (t : ℕ) :
    (spine P π i hi hm t).val.length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [spine, finiteChild, ih]

theorem spine_record (π : Pol) (i : Index) (hi : 0 < P.weight i)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) {c t : ℕ} (ht : c < t) :
    ((spine P π i hi hm t).val[c]'(by rw [spine_length]; exact ht)).1 =
      row π (spine P π i hi hm c) := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [spine, finiteChild]
    by_cases h : c < t
    · rw [List.getElem_append_left (by rw [spine_length]; exact h)]
      exact ih h
    · have hct : c = t := by omega
      subst c
      rw [List.getElem_append_right (by rw [spine_length])]
      simp [spine_length]

theorem inactive_move (π : Pol) (L : ℕ) (hL : 0 < L)
    (h : Hist) (c j s : ℕ) (hj : j < 2) (hs : s < L)
    (ht : h.length = c * (1 + 2 * L) + (1 + j * L + s))
    (ha : (h[c * (1 + 2 * L)]'(by omega)).1.val ≠ j) (b : Fin 2) :
    (counterBlockKernel G π 1 L (by decide) hL).moveMass h b =
      if b = capColumn G π h then 1 else 0 := by
  have hj' : j = 0 ∨ j = 1 := by omega
  have hr : h.length % (1 + 2 * L) = 1 + j * L + s := by
    rw [ht, Nat.mul_comm c, Nat.mul_add_mod, Nat.mod_eq_of_lt]
    rcases hj' with rfl | rfl <;> simp <;> omega
  have hdiv : ((1 + j * L + s) - 1) / L = j := by
    rw [show 1 + j * L + s - 1 = j * L + s by omega, Nat.mul_comm j,
      Nat.mul_add_div hL, Nat.div_eq_of_lt hs, add_zero]
  have hidx : j / 2 = 0 := Nat.div_eq_of_lt hj
  have hmod : j % 2 = j := Nat.mod_eq_of_lt hj
  simp only [counterBlockKernel, Nat.one_mul, hr, show ¬ 1 + j * L + s < 1 by omega,
    ite_false, hdiv, hidx, hmod, Nat.add_zero]
  have hc : h.length - (1 + j * L + s) = c * (1 + 2 * L) := by omega
  simp [hc, ha]

theorem cap_payoff_zero (π : Pol) (h : Hist) (a : Fin 2) (hπ : π h = PMF.pure a) :
    (G).payoff a (capColumn G π h) = 0 := by
  have hc := Classical.choose_spec ((G).stageCap_bound (π h))
  change (∑ r : Fin 2, (π h r).toReal * ((G).payoff r (capColumn G π h) : ℝ)) ≤
    (1 / 2 : ℝ) at hc
  rw [hπ, Finset.sum_eq_single a] at hc
  · have hne : a ≠ capColumn G π h := by
      intro he
      change (PMF.pure a a).toReal * ((if a = capColumn G π h then 1 else 0 : ℚ) : ℝ) ≤ _ at hc
      norm_num [he] at hc
    change (if a = capColumn G π h then 1 else 0 : ℚ) = 0
    exact ite_eq_right hne
  · intro r _ hr
    simp [PMF.pure_apply_of_ne _ _ hr]
  · simp

theorem value_step_bound (π : Pol) {δ η : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (h : Hist) (a b : Fin 2) (ha : π h = PMF.pure a)
    (hu : (G).payoff a b = 0) (hq : 1 - η ≤ (G).predictReal P h b) :
    (G).normalizedValue P π δ h ≤ δ * (G).normalizedValue P π δ (child h a b) + η := by
  rw [bellman P π hd hd', average, ha, Finset.sum_eq_single a]
  · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    let V := (G).normalizedValue P π δ
    let q := (G).predictReal P h
    have hsum : q 0 + q 1 ≤ 1 := by
      simpa [Fin.sum_univ_two, q] using finite_predictReal_sum_le G P h
    have hbranch (r : Fin 2) :
        (1 - δ) * ((G).payoff a r : ℝ) + δ * V (child h a r) ≤ 1 := by
      have hp : ((G).payoff a r : ℝ) ≤ 1 := by exact_mod_cast (G).payoff_le_one a r
      nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hd'.le),
        mul_le_mul_of_nonneg_left (normalized_bounds P π hd hd' (child h a r)).2 hd]
    have hqb : q b ≤ 1 :=
      (Finset.single_le_sum (f := q) (fun _ _ => ENNReal.toReal_nonneg)
        (Finset.mem_univ b)).trans (finite_predictReal_sum_le G P h)
    have hterm : q b * (δ * V (child h a b)) ≤ δ * V (child h a b) :=
      mul_le_of_le_one_left (mul_nonneg hd (normalized_bounds P π hd hd' _).1) hqb
    change 1 - η ≤ q b at hq
    change (∑ r, q r * ((1 - δ) * ((G).payoff a r : ℝ) + δ * V (child h a r))) ≤
      δ * V (child h a b) + η
    rw [Fin.sum_univ_two]
    have H : b = 0 ∨ b = 1 := by fin_cases b <;> decide
    rcases H with rfl | rfl
    · simp only [hu, Rat.cast_zero, mul_zero, zero_add]
      have hn : 0 ≤ q 1 := ENNReal.toReal_nonneg
      linarith [mul_le_mul_of_nonneg_left (hbranch 1) hn]
    · simp only [hu, Rat.cast_zero, mul_zero, zero_add]
      have hn : 0 ≤ q 0 := ENNReal.toReal_nonneg
      linarith [mul_le_mul_of_nonneg_left (hbranch 0) hn]
  · intro r _ hr
    simp [PMF.pure_apply_of_ne _ _ hr]
  · simp

theorem policy_countable (π : Pol) (hm : ∀ i, IsMeasureKernel (P.kernel i))
    (hcover : CoversCounterBlock G P π) : (OptimalDiscounts G P π).Countable := by
  classical
  by_contra hD
  have hn : (OptimalDiscounts G P π).Nonempty := by
    contrapose! hD
    simp [hD]
  obtain ⟨δ, hd, hd', hopt⟩ := hn
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 4 by norm_num) hd'
  let L := n + 1
  have hL : 0 < L := Nat.succ_pos _
  have hpow : δ ^ L < 1 / 4 :=
    (by simpa [L, pow_succ] using mul_le_of_le_one_right (pow_nonneg hd n) hd'.le :
      δ ^ L ≤ δ ^ n).trans_lt hn
  obtain ⟨i, hi, hν⟩ := hcover 1 L (by decide) hL
  let S := spine P π i hi hm
  let h (t : ℕ) : Hist := (S t).val
  let a (t : ℕ) := row π (h t)
  let b (t : ℕ) := column P π i hi hm (S t)
  let p (t : ℕ) := posterior P i (h t)
  let V (t : ℕ) := (G).normalizedValue P π δ (h t)
  have he (t : ℕ) : 0 < (G).evidence P (h t) :=
    component_evidence_pos P i hi _ (S t).property.2
  have hp (t : ℕ) : 0 < p t ∧ p t ≤ 1 :=
    posterior_bounds P i hi _ (S t).property.2
  have hc (t : ℕ) := column_spec P π i hi hm (S t)
  have hchild (t : ℕ) : h (t + 1) = child (h t) (a t) (b t) := by
    simp [h, S, spine, a, b]
  have hpost (t : ℕ) :
      p (t + 1) * (G).predictReal P (h t) (b t) =
        p t * ((P.kernel i).moveMass (h t) (b t)).toReal := by
    have H := he (t + 1)
    rw [hchild] at H
    have H' := posterior_step P i (h t) (a t) (b t) (he t) H
    simpa only [p, ← hchild] using H'
  have hmono : Monotone p := monotone_nat_of_le_succ fun t => by
    have hq : 0 < (G).predictReal P (h t) (b t) := by
      have H := (finite_evidence_step G P (h t) (a t)).1 (b t)
      rw [← hchild] at H
      have hnext : 0 < evidenceReal G P (h (t + 1)) :=
        ENNReal.toReal_pos (he (t + 1)).ne' (evidence_finite P _)
      by_contra! hle
      exact hnext.not_ge (H ▸ mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg hle)
    have Hc : (G).predictReal P (h t) (b t) ≤ ((P.kernel i).moveMass (h t) (b t)).toReal :=
      (hc t).2
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left Hc (hp t).1.le).trans_eq
      (hpost t).symm) hq
  let η : ℝ := 1 / (8 * (L : ℝ))
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hη : 0 < η := by positivity
  have hηL : (L : ℝ) * η = 1 / 8 := by dsimp [η]; field_simp
  have hη' : η ≤ 1 / 8 := by
    have H : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hbd : BddAbove (Set.range p) := ⟨1, by rintro _ ⟨t, rfl⟩; exact (hp t).2⟩
  let u := ⨆ t, p t
  obtain ⟨T, hT⟩ : ∃ T, u - η * p 0 < p T :=
    (lt_ciSup_iff hbd).mp (sub_lt_self _ (mul_pos hη (hp 0).1))
  have hlarge (t : ℕ) (ht : T ≤ t) (hdet : (P.kernel i).moveMass (h t) (b t) = 1) :
      1 - η ≤ (G).predictReal P (h t) (b t) := by
    have Hd := hpost t
    rw [hdet, ENNReal.toReal_one, mul_one] at Hd
    have H1 : p (t + 1) ≤ u := le_ciSup hbd _
    have H2 := hmono ht
    have H3 := mul_le_mul_of_nonneg_left (hmono (Nat.zero_le (t + 1))) hη.le
    apply le_of_mul_le_mul_left _ (hp (t + 1)).1
    nlinarith
  -- The block indexed by the opposite of the recorded row uses the stage-cap column.
  let K := 1 + 2 * L
  let start := T * K
  let j := (G).counterMove (a start)
  let t₀ := start + (1 + j.val * L)
  have hstart : T ≤ start := by
    have hK : 1 ≤ K := by simp [K]
    simpa [start] using Nat.mul_le_mul_left T hK
  have hj : (a start).val ≠ j.val := by
    change (a start).val ≠ 1 - (a start).val
    have H := (a start).isLt
    omega
  have Hstep (s : ℕ) (hs : s < L) :
      V (t₀ + s) ≤ δ * V (t₀ + s + 1) + η := by
    let t := t₀ + s
    have ht : (h t).length = T * (1 + 2 * L) + (1 + j.val * L + s) := by
      change (S t).val.length = _
      rw [show (S t).val.length = t from spine_length P π i hi hm t]
      simp [t, t₀, start, K, Nat.add_assoc]
    have hst : start < t := by dsimp [t, t₀]; omega
    have hindex : start < (h t).length := by
      change start < (S t).val.length
      rw [spine_length]
      exact hst
    have hr : ((h t)[start]'hindex).1 = a start := spine_record P π i hi hm hst
    have hrow : ((h t)[start]'hindex).1.val ≠ j.val := by rw [hr]; exact hj
    have hmove := inactive_move π L hL (h t) T j.val s j.isLt hs ht hrow (b t)
    have hk : (P.kernel i).moveMass (h t) (b t) =
        if b t = capColumn G π (h t) then 1 else 0 := by rw [hν]; exact hmove
    have hb : b t = capColumn G π (h t) := by
      by_contra hh
      have H : 0 < (P.kernel i).moveMass (h t) (b t) := (hc t).1
      rw [hk, ite_eq_right hh] at H
      exact (lt_irrefl _ H)
    have hq := hlarge t (by omega) (by rw [hk, ite_eq_left hb])
    have hπ := pure_of_unbalanced P π hD (h t) (S t).property.1 (he t)
      (row_pos π (h t)) (b := b t) (by intro H; linarith) hm
    have hu : (G).payoff (a t) (b t) = 0 := by rw [hb]; exact cap_payoff_zero π _ _ hπ
    have Hv := value_step_bound P π hd hd' (h t) (a t) (b t) hπ hu hq
    simpa only [V, ← hchild] using Hv
  have Hiter (k : ℕ) (hk : k ≤ L) : V t₀ ≤ δ ^ k * V (t₀ + k) + (k : ℝ) * η := by
    induction k with
    | zero => simp
    | succ k ih =>
      have H := mul_le_mul_of_nonneg_left (Hstep k (by omega)) (pow_nonneg hd k)
      have Hη := mul_le_of_le_one_left hη.le (pow_le_one₀ hd hd'.le (n := k))
      rw [pow_succ, Nat.cast_succ, ← Nat.add_assoc]
      nlinarith [ih (by omega)]
  have Hb := mul_le_mul_of_nonneg_left (normalized_bounds P π hd hd' (h (t₀ + L))).2
    (pow_nonneg hd L)
  have Hopt := hopt (h t₀) uniform (S t₀).property.1 (he t₀)
  rw [uniform_value P hm hd hd' _ (he t₀)] at Hopt
  change 1 / 2 ≤ V t₀ at Hopt
  change δ ^ L * V (t₀ + L) ≤ δ ^ L * 1 at Hb
  linarith [Hiter L le_rfl]

theorem interval_uncountable : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
  intro hc
  obtain ⟨f, hf⟩ := hc.exists_eq_range (Set.nonempty_Ioo.mpr zero_lt_one)
  have he : Set.Ioo (0 : ℝ) 1 = ⋃ n : ℕ, {f n} := by
    rw [hf]
    ext x
    simp [eq_comm]
  have H : interior (Set.Ioo (0 : ℝ) 1) = ∅ := by
    rw [he]
    apply interior_iUnion_of_isClosed (fun _ => isClosed_singleton)
    intro k
    change interior (closure ({f k} : Set ℝ)) = ∅
    rw [isClosed_singleton.closure_eq, interior_singleton]
  rw [isOpen_Ioo.interior_eq] at H
  exact (Set.nonempty_Ioo.mpr (show (0 : ℝ) < 1 from zero_lt_one)).ne_empty H

end Proof

/-- Paper 3 Pillar 2B (Matching Pennies + Measure-Prior Discount Countability):
In 2×2 Matching Pennies under any measure-valued mixture prior `P` covering all
`counterBlockKernel matchingPenniesGame P π`, the set `OptimalDiscounts` is countable
(and hence no countable policy class `Π`, such as `O`-samplers for a fixed reflective
oracle `O`, can cover all discount factors `δ ∈ [0, 1)`). -/
theorem matching_pennies_discount_countability : LemmaT2x2Statement := by
  constructor
  · intro Index P π hm hc
    exact Proof.policy_countable P π hm hc
  · intro Index P PiClass hm hcount hcover
    have hU : (⋃ π ∈ PiClass, OptimalDiscounts matchingPenniesGame P π).Countable :=
      hcount.biUnion fun π hπ => Proof.policy_countable P π hm (hcover π hπ)
    have hset : {δ : ℝ | 0 ≤ δ ∧ δ < 1 ∧ ∃ π ∈ PiClass,
        ExactlyOptimal matchingPenniesGame P δ π} =
        ⋃ π ∈ PiClass, OptimalDiscounts matchingPenniesGame P π := by
      ext δ
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, OptimalDiscounts]
      aesop
    refine ⟨hset ▸ hU, ?_⟩
    intro h
    apply Proof.interval_uncountable
    apply hU.mono
    intro δ hδ
    obtain ⟨π, hπ, ho⟩ := h δ hδ.1.le hδ.2
    exact Set.mem_iUnion.mpr ⟨π, Set.mem_iUnion.mpr ⟨hπ, hδ.1.le, hδ.2, ho⟩⟩


end GrainOfTruth.Games.MatchingPenniesDiscountCountability
