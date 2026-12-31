import Library.GrainOfTruth.Paper3.ActualPlaySharp

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability

namespace Paper3.EndpointRate

/-- Expected number of non-tie rounds (`π(1|h) ≠ 1/2`) among the first `k` rounds of actual play. -/
noncomputable def ntCount (ν : FiniteOpponentSemimeasure 2 2) (π : Policy (Fin 2) (Fin 2))
    (k : ℕ) : ℝ :=
  GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame ν π
    ({h | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) k []

/-- `EPLUS` (Paper 3 continuation, target E+, optional strengthening of E2). At the boundary
`ε = (1 − δ)/2`, for every `0 ≤ δ < 1` and `0 < w < 1` there is an instance of all of Theorem 4.1's
hypotheses (point measure prior `δ_μ`, `μ` and `π` with full support, `ν` the threshold-`1/2`
opponent, dominance constant `w`, not attained as `1`, GLOBAL `(1−δ)/2`-optimality) whose expected
non-tie count grows like `k / log k`: there are `c > 0` and `K` with
`c · k / log(k + 2) ≤ E[#non-ties in the first k rounds]` for all `k ≥ K`. At `δ = 0` the count is
`k` exactly (every round is a non-tie). No optimality of the rate is claimed. -/
def EPlusStatement : Prop :=
  ∀ (δ w : ℝ), 0 ≤ δ → δ < 1 → 0 < w → w < 1 →
    ∃ (π : Policy (Fin 2) (Fin 2)) (μ ν : FiniteOpponentSemimeasure 2 2),
      IsMeasureKernel μ ∧ IsMeasureKernel ν ∧
      (∀ (h : History (Fin 2) (Fin 2)) (b : Fin 2), 0 < μ.moveMass h b) ∧
      (∀ (h : History (Fin 2) (Fin 2)) (a : Fin 2), 0 < π h a) ∧
      GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf π ν ∧
      DominatesKernelGame matchingPenniesGame
        (GrainOfTruth.Games.ApproxBoundary.pointPriorOf μ) ν (ENNReal.ofReal w) ∧
      (∃ h : History (Fin 2) (Fin 2), matchingPenniesGame.historyMass ν h = 1 ∧
        matchingPenniesGame.evidence (GrainOfTruth.Games.ApproxBoundary.pointPriorOf μ) h < 1) ∧
      (∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
        0 < matchingPenniesGame.evidence (GrainOfTruth.Games.ApproxBoundary.pointPriorOf μ) h →
        matchingPenniesGame.normalizedValue (GrainOfTruth.Games.ApproxBoundary.pointPriorOf μ)
            ρ δ h ≤
          matchingPenniesGame.normalizedValue (GrainOfTruth.Games.ApproxBoundary.pointPriorOf μ)
            π δ h + (1 - δ) / 2) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        c * k / Real.log (k + 2) ≤ ntCount ν π k) ∧
      (δ = 0 → ∀ k : ℕ, ntCount ν π k = k)

namespace Proof

open GrainOfTruth.Games.ApproxBoundary
open GrainOfTruth.Games.ApproxBoundary.Proof
open GrainOfTruth.Games.ActualPlayCount (pathSum)
open RewardableZeroCounterGame Filter

local notation "MP" => matchingPenniesGame
local notation "Hist" => History (Fin 2) (Fin 2)
local notation "Pol" => Policy (Fin 2) (Fin 2)
local notation "Kernel" => FiniteOpponentSemimeasure 2 2
local notation "child" => finiteChild matchingPenniesGame

private theorem child_length (h : Hist) (a b : Fin 2) :
    (child h a b).length = h.length + 1 := by
  simp [finiteChild]

private noncomputable def q (a : ℝ) (j : ℕ) : ℝ := a / ((j + 1) * (j + 2))

private theorem q_pos {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 < q a j := by
  unfold q
  positivity

private theorem q_le {a : ℝ} (ha : 0 ≤ a) (j : ℕ) : q a j ≤ a / 2 := by
  unfold q
  apply div_le_div_of_nonneg_left ha (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

private theorem budget_step (a : ℝ) (j : ℕ) :
    a / ((j : ℝ) + 1) - q a j = a / ((j + 1 : ℕ) + 1 : ℝ) := by
  simp only [q, Nat.cast_add, Nat.cast_one]
  have h₁ : (j : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (j : ℝ) + 2 ≠ 0 := by positivity
  have h₃ : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp
  ring

private noncomputable def spacing (δ a : ℝ) (j : ℕ) : ℕ :=
  if δ = 0 then 1 else ⌈Real.log (q a j) / Real.log δ⌉₊ + 1

private theorem spacing_pos (δ a : ℝ) (j : ℕ) : 0 < spacing δ a j := by
  unfold spacing
  split_ifs <;> omega

private theorem spacing_pow {δ a : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1) (ha : 0 < a)
    (j : ℕ) : δ ^ spacing δ a j ≤ q a j := by
  by_cases hz : δ = 0
  · simpa [spacing, hz] using (q_pos ha j).le
  have hdpos : 0 < δ := lt_of_le_of_ne hd (Ne.symm hz)
  have hl := Real.log_neg hdpos hd'
  have hc : Real.log (q a j) / Real.log δ ≤ (spacing δ a j : ℝ) := by
    exact (Nat.le_ceil _).trans (by simp [spacing, hz, Nat.cast_add])
  have hh := (div_le_iff_of_neg hl).mp hc
  rw [← Real.log_le_log_iff (pow_pos hdpos _) (q_pos ha j), Real.log_pow]
  exact hh

private theorem spacing_bound {δ a : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1) (ha : 0 < a)
    (ha' : a ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ 1 ≤ C * Real.log 2 ∧
      ∀ j : ℕ, (spacing δ a j : ℝ) ≤ C * Real.log (j + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog (j : ℕ) : Real.log 2 ≤ Real.log ((j : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  by_cases hz : δ = 0
  · refine ⟨1 / Real.log 2, by positivity, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hlog2.ne']
    · intro j
      simp only [spacing, hz, ite_true, Nat.cast_one]
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hlog2, one_mul]
      exact hlog j
  have hL : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg (lt_of_le_of_ne hd (Ne.symm hz)) hd')
  have hA : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos ha.le (by linarith))
  let C := (2 + (-Real.log a) / (-Real.log δ)) / Real.log 2 + 2 / (-Real.log δ)
  have hbase : 0 < (2 + (-Real.log a) / (-Real.log δ)) / Real.log 2 := by
    positivity
  have hC : 0 < C := add_pos hbase (by positivity)
  refine ⟨C, hC, ?_, ?_⟩
  · dsimp [C]
    rw [add_mul, div_mul_cancel₀ _ hlog2.ne']
    linarith [div_nonneg hA hL.le, mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL.le) hlog2.le]
  · intro j
    have hq : q a j < 1 := by linarith [q_le ha.le j]
    have hratio : 0 ≤ Real.log (q a j) / Real.log δ := by
      exact div_nonneg_of_nonpos (Real.log_neg (q_pos ha j) hq).le (neg_pos.mp hL).le
    have hceil := (Nat.ceil_lt_add_one hratio).le
    have h₁ : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h₂ : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hlogj := Real.log_le_log h₁ (show (j : ℝ) + 1 ≤ (j : ℝ) + 2 by linarith)
    have hlogq : -Real.log (q a j) ≤ -Real.log a + 2 * Real.log ((j : ℝ) + 2) := by
      rw [q, Real.log_div ha.ne' (mul_ne_zero h₁.ne' h₂.ne'), Real.log_mul h₁.ne' h₂.ne']
      linarith
    have H := div_le_div_of_nonneg_right hlogq hL.le
    rw [neg_div_neg_eq, add_div, mul_comm (2 : ℝ), mul_div_assoc] at H
    have Hb := mul_le_mul_of_nonneg_left (hlog j) hbase.le
    rw [div_mul_cancel₀ _ hlog2.ne'] at Hb
    simp only [spacing, hz, ite_false, Nat.cast_add, Nat.cast_one]
    dsimp [C]
    rw [add_mul, mul_comm (2 / -Real.log δ)]
    linarith

private def eventDepth (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => eventDepth m j + m j

private theorem event_strict {m : ℕ → ℕ} (hm : ∀ j, 0 < m j) :
    StrictMono (eventDepth m) :=
  strictMono_nat_of_lt_succ fun j => by
    rw [eventDepth]
    exact Nat.lt_add_of_pos_right (hm j)

private theorem event_ge {m : ℕ → ℕ} (hm : ∀ j, 0 < m j) (j : ℕ) :
    j ≤ eventDepth m j := by
  induction j with
  | zero => simp [eventDepth]
  | succ j ih =>
    rw [eventDepth]
    have := hm j
    omega

private def nextIndex (m : ℕ → ℕ) (hm : ∀ j, 0 < m j) (n : ℕ) : ℕ :=
  Nat.find (show ∃ j, n ≤ eventDepth m j from ⟨n, event_ge hm n⟩)

private theorem next_spec {m : ℕ → ℕ} {hm : ∀ j, 0 < m j} (n : ℕ) :
    n ≤ eventDepth m (nextIndex m hm n) := by
  unfold nextIndex
  exact Nat.find_spec (p := fun j => n ≤ eventDepth m j) _

private theorem next_min {m : ℕ → ℕ} {hm : ∀ j, 0 < m j} {n i : ℕ}
    (hi : n ≤ eventDepth m i) : nextIndex m hm n ≤ i := Nat.find_min' _ hi

private theorem next_at {m : ℕ → ℕ} {hm : ∀ j, 0 < m j} (j : ℕ) :
    nextIndex m hm (eventDepth m j) = j :=
  le_antisymm (next_min le_rfl) ((event_strict hm).le_iff_le.mp (next_spec _))

private theorem next_step {m : ℕ → ℕ} {hm : ∀ j, 0 < m j} (n : ℕ) :
    nextIndex m hm (n + 1) =
      if eventDepth m (nextIndex m hm n) = n then nextIndex m hm n + 1
      else nextIndex m hm n := by
  have hle : nextIndex m hm n ≤ nextIndex m hm (n + 1) :=
    next_min (Nat.le_trans (Nat.le_succ _) (next_spec (n + 1)))
  have hs := next_spec (m := m) (hm := hm) n
  by_cases he : eventDepth m (nextIndex m hm n) = n
  · rw [ite_eq_left he]
    have hstrict : eventDepth m (nextIndex m hm n) < eventDepth m (nextIndex m hm n + 1) :=
      event_strict hm (Nat.lt_succ_self _)
    have hup : nextIndex m hm (n + 1) ≤ nextIndex m hm n + 1 :=
      next_min (by omega)
    have hnext := next_spec (m := m) (hm := hm) (n + 1)
    by_contra hn
    have heq : nextIndex m hm (n + 1) = nextIndex m hm n := by omega
    rw [heq, he] at hnext
    omega
  · rw [ite_eq_right he]
    exact le_antisymm (next_min (by omega)) hle

private theorem event_bound {m : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ j, (m j : ℝ) ≤ C * Real.log (j + 2)) (j : ℕ) :
    (eventDepth m j : ℝ) ≤ C * j * Real.log (j + 1) := by
  induction j with
  | zero => simp [eventDepth]
  | succ j ih =>
    simp only [eventDepth, Nat.cast_add, Nat.cast_succ]
    have hl := Real.log_le_log (show (0 : ℝ) < (j : ℝ) + 1 by positivity)
      (show (j : ℝ) + 1 ≤ (j : ℝ) + 2 by linarith)
    have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ C * (j : ℝ) by positivity)
    rw [show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring]
    linarith [hm j]

private theorem coin_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : Fin 2) :
    0 ≤ coin p b := by
  fin_cases b <;> simp [coin, hp.1, sub_nonneg.mpr hp.2]

private theorem coin_total {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∑ b : Fin 2, ENNReal.ofReal (coin p b) = 1 := by
  rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (coin_nonneg hp 0) (coin_nonneg hp 1)]
  simp [coin]

private noncomputable def depthKernel (p : ℕ → ℝ)
    (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1) : Kernel where
  moveMass h b := ENNReal.ofReal (coin (p h.length) b)
  mass_le_one h := (coin_total (hp h.length)).le

private noncomputable def depthPolicy (p : ℕ → ℝ)
    (hp : ∀ n, p n ∈ Set.Ioo (0 : ℝ) 1) : Pol := fun h =>
  PMF.ofFintype (fun a => ENNReal.ofReal (coin (p h.length) a))
    (coin_total ⟨(hp _).1.le, (hp _).2.le⟩)

private theorem depth_row {p : ℕ → ℝ} {hp : ∀ n, p n ∈ Set.Ioo (0 : ℝ) 1}
    (h : Hist) (a : Fin 2) : (depthPolicy p hp h a).toReal = coin (p h.length) a := by
  simp [depthPolicy, ENNReal.toReal_ofReal (coin_pos (hp _) _).le]

private theorem depth_col {p : ℕ → ℝ} {hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1}
    (h : Hist) (b : Fin 2) :
    ((depthKernel p hp).moveMass h b).toReal = coin (p h.length) b :=
  ENNReal.toReal_ofReal (coin_nonneg (hp _) _)

private theorem depth_col_sum {p : ℕ → ℝ} {hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1}
    (h : Hist) : ∑ b : Fin 2, ((depthKernel p hp).moveMass h b).toReal = 1 := by
  simp [Fin.sum_univ_two, depth_col, coin]

private theorem weighted_const (ρ : Pol) (h : Hist) (p : Fin 2 → ℝ)
    (hp : ∑ b, p b = 1) (x : ℝ) :
    (∑ a : Fin 2, (ρ h a).toReal * ∑ b, p b * x) = x := by
  simp_rw [← Finset.sum_mul, hp, one_mul]
  rw [finite_policy_toReal_sum, one_mul]

private theorem weighted_le (ρ : Pol) (h : Hist) (p : Fin 2 → ℝ)
    (hp : ∑ b, p b = 1) (hp₀ : ∀ b, 0 ≤ p b) (F : Fin 2 → Fin 2 → ℝ) (x : ℝ)
    (hF : ∀ a b, F a b ≤ x) :
    (∑ a : Fin 2, (ρ h a).toReal * ∑ b, p b * F a b) ≤ x := by
  calc
    _ ≤ ∑ a : Fin 2, (ρ h a).toReal * ∑ b, p b * x :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hF a b) (hp₀ b))
        ENNReal.toReal_nonneg
    _ = _ := weighted_const ρ h p hp x

private theorem trunc_split {μ : Kernel} (ρ : Pol) (δ : ℝ) (k : ℕ) (h : Hist)
    (hh : 0 < (MP).historyMass μ h) :
    trunc MP (pointPriorOf μ) ρ δ (k + 1) h =
      (1 - δ) * (∑ a : Fin 2, (ρ h a).toReal * (μ.moveMass h a).toReal) +
        δ * (∑ a : Fin 2, (ρ h a).toReal * ∑ b : Fin 2, (μ.moveMass h b).toReal *
          trunc MP (pointPriorOf μ) ρ δ k (child h a b)) := by
  have stage (a : Fin 2) :
      (∑ b : Fin 2, (μ.moveMass h b).toReal * ((MP).payoff a b : ℝ)) =
        (μ.moveMass h a).toReal := by
    fin_cases a <;> norm_num [Fin.sum_univ_two, matchingPenniesGame]
  have split_column (a : Fin 2) :
      (∑ b : Fin 2, (μ.moveMass h b).toReal *
        ((1 - δ) * ((MP).payoff a b : ℝ) +
          δ * trunc MP (pointPriorOf μ) ρ δ k (child h a b))) =
      (1 - δ) * (μ.moveMass h a).toReal + δ *
        (∑ b : Fin 2, (μ.moveMass h b).toReal *
          trunc MP (pointPriorOf μ) ρ δ k (child h a b)) := by
    rw [← stage a]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> (apply Finset.sum_congr rfl; intro b _; ring_nf)
  rw [trunc_step]
  simp_rw [point_predict hh, split_column, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> (apply Finset.sum_congr rfl; intro a _; ring_nf)

private theorem depth_dominance {μ ν : Kernel} (B : ℕ → ℝ≥0∞)
    (step : ∀ (h : Hist) b, B (h.length + 1) * ν.moveMass h b ≤ B h.length * μ.moveMass h b)
    (hB : B 0 ≤ 1) (h : Hist) : B h.length * (MP).historyMass ν h ≤ (MP).historyMass μ h := by
  induction h using List.reverseRecOn with
  | nil => simpa [historyMass] using hB
  | append_singleton h r ih =>
    simp only [historyMass, List.reverseRecOn_concat, List.length_append, List.length_singleton]
    split_ifs
    · calc
        _ = (MP).historyMass ν h * (B (h.length + 1) * ν.moveMass h r.2.observation) := by
          unfold historyMass
          ac_rfl
        _ ≤ (MP).historyMass ν h * (B h.length * μ.moveMass h r.2.observation) :=
          mul_le_mul_right (step h _) _
        _ = (B h.length * (MP).historyMass ν h) * μ.moveMass h r.2.observation := by ac_rfl
        _ ≤ _ := mul_le_mul_left ih _
    · simp

private noncomputable def profile (δ : ℝ) (s : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, n => (1 - δ) * s n + δ * profile δ s k (n + 1)

private theorem count_depth {ν : Kernel} (π : Pol)
    (hs : ∀ h : Hist, ∑ b : Fin 2, (ν.moveMass h b).toReal = 1)
    (φ : ℕ → ℝ) (k : ℕ) (h : Hist) :
    pathSum MP ν π (fun h => φ h.length) k h = ∑ n ∈ Finset.range k, φ (h.length + n) := by
  induction k generalizing h with
  | zero => simp [pathSum]
  | succ k ih =>
    rw [pathSum, Finset.sum_range_succ']
    simp_rw [ih, child_length, mul_assoc, ← Finset.mul_sum]
    rw [weighted_const π h _ (hs h), Nat.add_zero, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    omega

private theorem count_lower {m : ℕ → ℕ} {hm : ∀ j, 0 < m j} {J k : ℕ}
    (hJ : eventDepth m J < k) :
    (J : ℝ) + 1 ≤ ∑ n ∈ Finset.range k,
      (if eventDepth m (nextIndex m hm n) = n then 1 else 0 : ℝ) := by
  let f (n : ℕ) : ℝ := if eventDepth m (nextIndex m hm n) = n then 1 else 0
  let emb : ℕ ↪ ℕ := ⟨eventDepth m, (event_strict hm).injective⟩
  have hsub : (Finset.range (J + 1)).map emb ⊆ Finset.range k := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hn
    apply Finset.mem_range.mpr
    exact lt_of_le_of_lt ((event_strict hm).monotone (by
      have := Finset.mem_range.mp hj
      omega : j ≤ J)) hJ
  calc
    (J : ℝ) + 1 = ∑ n ∈ (Finset.range (J + 1)).map emb, f n := by
      rw [Finset.sum_map]
      simp [emb, f, next_at]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by
      unfold f
      split_ifs <;> norm_num

private theorem optimal {μ : Kernel} (π : Pol) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hμ : ∀ h b, 0 < μ.moveMass h b)
    (hsum : ∀ h, ∑ b : Fin 2, (μ.moveMass h b).toReal = 1)
    (s r U : ℕ → ℝ)
    (stage_π : ∀ h : Hist, (∑ a : Fin 2, (π h a).toReal * (μ.moveMass h a).toReal) = s h.length)
    (stage_le : ∀ (ρ : Pol) (h : Hist),
      (∑ a : Fin 2, (ρ h a).toReal * (μ.moveMass h a).toReal) ≤ s h.length + r h.length)
    (hU : ∀ n, 0 ≤ U n ∧ U n ≤ 1 / 2)
    (hstep : ∀ n, r n + δ * U (n + 1) ≤ U n)
    (h : Hist) (ρ : Pol) (hh : 0 < (MP).evidence (pointPriorOf μ) h) :
    (MP).normalizedValue (pointPriorOf μ) ρ δ h ≤
      (MP).normalizedValue (pointPriorOf μ) π δ h + (1 - δ) / 2 := by
  rw [point_evidence] at hh
  have hd₁ := sub_nonneg.mpr hd'.le
  have live {u : Hist} (hu : 0 < (MP).historyMass μ u) (a b : Fin 2) :
      0 < (MP).historyMass μ (child u a b) := by
    rw [mass_step]
    exact ENNReal.mul_pos hu.ne' (hμ u b).ne'
  have exact_π (k : ℕ) (u : Hist) (hu : 0 < (MP).historyMass μ u) :
      trunc MP (pointPriorOf μ) π δ k u = profile δ s k u.length := by
    induction k generalizing u with
    | zero => simp [trunc, finiteValue, profile]
    | succ k ih =>
      rw [trunc_split π δ k u hu, stage_π, profile]
      simp_rw [fun a b => ih (child u a b) (live hu a b), child_length]
      rw [weighted_const π u _ (hsum u)]
  have upper (k : ℕ) (u : Hist) (hu : 0 < (MP).historyMass μ u) :
      trunc MP (pointPriorOf μ) ρ δ k u ≤ profile δ s k u.length + (1 - δ) * U u.length := by
    induction k generalizing u with
    | zero => simpa [trunc, finiteValue, profile] using mul_nonneg hd₁ (hU u.length).1
    | succ k ih =>
      rw [trunc_split ρ δ k u hu, profile]
      have hcont := weighted_le ρ u _ (hsum u) (fun _ => ENNReal.toReal_nonneg)
        (fun a b => trunc MP (pointPriorOf μ) ρ δ k (child u a b))
        (profile δ s k (u.length + 1) + (1 - δ) * U (u.length + 1)) fun a b => by
          simpa only [child_length] using ih (child u a b) (live hu a b)
      linarith [mul_le_mul_of_nonneg_left hcont hd,
        mul_le_mul_of_nonneg_left (stage_le ρ u) hd₁,
        mul_le_mul_of_nonneg_left (hstep u.length) hd₁]
  have H := le_of_tendsto_of_tendsto
    (trunc_tendsto (G := MP) (P := pointPriorOf μ) ρ hd hd' h)
    ((trunc_tendsto (G := MP) (P := pointPriorOf μ) π hd hd' h).add_const ((1 - δ) * U h.length))
    (Eventually.of_forall fun k => by
      dsimp only
      rw [exact_π k h hh]
      exact upper k h hh)
  linarith [mul_le_mul_of_nonneg_left (hU h.length).2 hd₁]

private theorem prove : EPlusStatement := by
  intro δ w hd hd' hw hw'
  let a := min (1 / 8 : ℝ) ((1 - w) / 2)
  have ha : 0 < a := lt_min (by norm_num) (by linarith)
  have ha' : a ≤ 1 / 8 := min_le_left _ _
  have haw : a ≤ (1 - w) / 2 := min_le_right _ _
  let m := spacing δ a
  have hm : ∀ j, 0 < m j := spacing_pos δ a
  let e := eventDepth m
  let i := nextIndex m hm
  let event (n : ℕ) : Prop := e (i n) = n
  have event_step (n : ℕ) : i (n + 1) = if event n then i n + 1 else i n :=
    next_step n
  have event_at (j : ℕ) : event (e j) := by
    dsimp [event, i, e]
    rw [next_at]
  have event_zero : event 0 := event_at 0
  let x (n : ℕ) : ℝ := q a (i n)
  have hx (n : ℕ) : 0 < x n := q_pos ha _
  have hx' (n : ℕ) : x n ≤ 1 / 16 := by linarith [q_le ha.le (i n)]
  let p (n : ℕ) : ℝ := if event n then 1 / 2 - x n / 2 else 1 / 2
  let u (n : ℕ) : ℝ := if event n then 1 - x n else 1 / 2
  let v (n : ℕ) : ℝ := if event n then 1 else 1 / 2
  have hp (n : ℕ) : p n ∈ Set.Ioo (0 : ℝ) 1 := by
    change 0 < p n ∧ p n < 1
    dsimp [p]
    split_ifs <;> constructor <;> linarith [hx n, hx' n]
  have hu (n : ℕ) : u n ∈ Set.Ioo (0 : ℝ) 1 := by
    change 0 < u n ∧ u n < 1
    dsimp [u]
    split_ifs <;> constructor <;> linarith [hx n, hx' n]
  have hu' (n : ℕ) : u n ∈ Set.Icc (0 : ℝ) 1 := ⟨(hu n).1.le, (hu n).2.le⟩
  have hv (n : ℕ) : v n ∈ Set.Icc (0 : ℝ) 1 := by
    change 0 ≤ v n ∧ v n ≤ 1
    dsimp [v]
    split_ifs <;> norm_num
  let π := depthPolicy p hp
  let μ := depthKernel u hu'
  let ν := depthKernel v hv
  have hμ : ∀ h b, 0 < μ.moveMass h b :=
    fun h b => ENNReal.ofReal_pos.mpr (coin_pos (hu h.length) b)
  have hrow (h : Hist) (b : Fin 2) : (π h b).toReal = coin (p h.length) b := depth_row h b
  have hcol (h : Hist) (b : Fin 2) : (μ.moveMass h b).toReal = coin (u h.length) b :=
    depth_col h b
  have hrow1 (h : Hist) :
      (π h 1).toReal = if event h.length then 1 / 2 + x h.length / 2 else 1 / 2 := by
    rw [hrow]
    by_cases hn : event h.length <;> simp [coin, p, hn] <;> ring
  -- The remaining dominance budget telescopes as the event index advances.
  let B (n : ℕ) : ℝ := 1 - a + a / ((i n : ℝ) + 1)
  have hB (n : ℕ) : w ≤ B n ∧ B n ≤ 1 := by
    have hden : 0 < (i n : ℝ) + 1 := by positivity
    have hlo := div_nonneg ha.le hden.le
    have hup : a / ((i n : ℝ) + 1) ≤ a :=
      (div_le_iff₀ hden).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (i n)])
    dsimp [B]
    constructor <;> linarith
  have hBstep (n : ℕ) : B (n + 1) = if event n then B n - x n else B n := by
    dsimp [B]
    rw [event_step]
    by_cases hn : event n
    · simp only [hn, ite_true]
      have H := budget_step a (i n)
      dsimp [x]
      linarith
    · simp [hn]
  have hdom (h : Hist) :
      ENNReal.ofReal (B h.length) * (MP).historyMass ν h ≤ (MP).historyMass μ h := by
    refine depth_dominance (fun n => ENNReal.ofReal (B n)) (fun h b => ?_) ?_ h
    · change ENNReal.ofReal (B (h.length + 1)) * ENNReal.ofReal (coin (v h.length) b) ≤
        ENNReal.ofReal (B h.length) * ENNReal.ofReal (coin (u h.length) b)
      rw [← ENNReal.ofReal_mul (hw.le.trans (hB _).1), ← ENNReal.ofReal_mul (hw.le.trans (hB _).1)]
      apply ENNReal.ofReal_le_ofReal
      rw [hBstep]
      by_cases hn : event h.length
      · fin_cases b
        · simp [hn, u, v, coin]
          nlinarith [mul_nonneg (sub_nonneg.mpr (hB h.length).2) (hx h.length).le]
        · simp [hn, u, v, coin]
          positivity [hw.le.trans (hB h.length).1, hx h.length]
      · simp [hn, u, v]
    · simpa using ENNReal.ofReal_le_ofReal (hB 0).2
  let s (n : ℕ) : ℝ := p n * u n + (1 - p n) * (1 - u n)
  let r (n : ℕ) : ℝ := if event n then 1 / 2 - x n / 2 - (x n)^2 else 0
  have hstage (h : Hist) :
      (∑ b : Fin 2, (π h b).toReal * (μ.moveMass h b).toReal) = s h.length := by
    simp [Fin.sum_univ_two, hrow, hcol, coin, s]
  have hr (n : ℕ) : u n = s n + r n := by
    by_cases hn : event n <;> simp [hn, u, p, s, r] <;> ring
  have hstage_le (ρ : Pol) (h : Hist) :
      (∑ b : Fin 2, (ρ h b).toReal * (μ.moveMass h b).toReal) ≤ s h.length + r h.length := by
    rw [← hr]
    calc
      _ ≤ ∑ b : Fin 2, (ρ h b).toReal * u h.length := by
        apply Finset.sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        rw [hcol]
        fin_cases b
        · simp [coin]
        · by_cases hn : event h.length <;> simp [coin, u, hn] <;> linarith [hx' h.length]
      _ = _ := by rw [← Finset.sum_mul, finite_policy_toReal_sum, one_mul]
  let U (n : ℕ) : ℝ := δ ^ (e (i n) - n) / 2
  have hU (n : ℕ) : 0 ≤ U n ∧ U n ≤ 1 / 2 :=
    ⟨div_nonneg (pow_nonneg hd _) (by norm_num),
      div_le_div_of_nonneg_right (pow_le_one₀ hd hd'.le) (by norm_num)⟩
  have hUstep (n : ℕ) : r n + δ * U (n + 1) ≤ U n := by
    have hs : n ≤ e (i n) := next_spec n
    by_cases hn : event n
    · have he : e (i n) = n := hn
      have hnext : e (i (n + 1)) = n + m (i n) := by
        rw [event_step, ite_eq_left hn]
        change e (i n) + m (i n) = _
        rw [he]
      have hexp : e (i (n + 1)) - (n + 1) + 1 = m (i n) := by
        have := hm (i n)
        omega
      have hpw := spacing_pow hd hd' ha (i n)
      change δ ^ m (i n) ≤ x n at hpw
      rw [← hexp, pow_succ] at hpw
      simp only [U, he, Nat.sub_self, pow_zero, r, hn, ite_true]
      nlinarith [sq_nonneg (x n)]
    · have hnot : e (i n) ≠ n := hn
      have hexp : e (i n) - n = e (i n) - (n + 1) + 1 := by omega
      simp only [U, r, hn, ite_false, event_step, zero_add]
      rw [hexp, pow_succ]
      ring_nf
      exact le_rfl
  let φ (n : ℕ) : ℝ := if event n then 1 else 0
  have hcount (k : ℕ) : ntCount ν π k = ∑ n ∈ Finset.range k, φ n := by
    have hf :
        {h : Hist | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ)) =
          fun h => φ h.length := by
      funext h
      by_cases hn : event h.length
      · have ht : (π h 1).toReal ≠ 1 / 2 := by
          rw [hrow1, ite_eq_left hn]
          linarith [hx h.length]
        rw [Set.indicator_of_mem ht]
        simp [φ, hn]
      · simp [φ, hrow1, hn]
    rw [ntCount, hf, count_depth π (fun h => depth_col_sum h)]
    simp
  refine ⟨π, μ, ν, fun h => coin_total (hu' h.length), fun h => coin_total (hv h.length),
    hμ, fun h b => ENNReal.ofReal_pos.mpr (coin_pos (hp h.length) b), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [hrow1]
    by_cases hn : event h.length
    · rw [ite_eq_left hn]
      constructor
      · intro _
        change ENNReal.ofReal (coin (v h.length) 0) = 1
        simp [v, hn, coin]
      · intro H
        linarith [hx h.length]
    · simp [hn]
  · refine ⟨ENNReal.ofReal_pos.mpr hw, fun h => ?_⟩
    rw [point_evidence]
    calc
      _ ≤ ENNReal.ofReal (B h.length) * (MP).historyMass ν h := by
        gcongr
        exact (hB h.length).1
      _ ≤ _ := hdom h
  · refine ⟨child [] 0 0, ?_, ?_⟩
    · rw [mass_step]
      simp only [historyMass, List.reverseRecOn_nil, one_mul]
      change ENNReal.ofReal (coin (v 0) 0) = 1
      simp [v, event_zero, coin]
    · rw [point_evidence, mass_step]
      simp only [historyMass, List.reverseRecOn_nil, one_mul]
      change ENNReal.ofReal (coin (u 0) 0) < 1
      simp only [u, event_zero, ite_true, coin, eq_self]
      exact ENNReal.ofReal_lt_one.mpr (by linarith [hx 0])
  · exact fun h ρ hh =>
      optimal π hd hd' hμ (fun h => depth_col_sum h) s r U hstage hstage_le hU hUstep h ρ hh
  · obtain ⟨C, hC, hC2, hCm⟩ := spacing_bound hd hd' ha ha'
    refine ⟨1 / (2 * C), by positivity, 0, fun k _ => ?_⟩
    by_cases hk : k = 0
    · simp [hk, hcount]
    have hkpos : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hl : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
    have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ k + 2 by linarith)
    have hCl : 1 ≤ C * Real.log (k + 2) :=
      hC2.trans (mul_le_mul_of_nonneg_left hlog2 hC.le)
    let y := (k : ℝ) / (2 * C * Real.log (k + 2))
    let J := ⌊y⌋₊
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hJy : (J : ℝ) ≤ y := Nat.floor_le hy
    have hyk : y ≤ (k : ℝ) / 2 := by
      dsimp [y]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hCl hkpos.le]
    have hlogJ : Real.log ((J : ℝ) + 1) ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have heJ : (e J : ℝ) ≤ (k : ℝ) / 2 := by
      calc
        _ ≤ C * J * Real.log (J + 1) := event_bound hC.le hCm J
        _ ≤ C * J * Real.log (k + 2) := mul_le_mul_of_nonneg_left hlogJ (by positivity)
        _ ≤ C * y * Real.log (k + 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJy hC.le) hl.le
        _ = _ := by
          dsimp [y]
          field_simp
    have hJk : e J < k := by exact_mod_cast (show (e J : ℝ) < k by linarith)
    rw [hcount]
    calc
      _ = y := by dsimp [y]; ring
      _ ≤ (J : ℝ) + 1 := (Nat.lt_floor_add_one y).le
      _ ≤ _ := count_lower (hm := hm) hJk
  · intro hz k
    have he (j : ℕ) : e j = j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        change e j + m j = j + 1
        rw [ih]
        simp [m, spacing, hz]
    have hφ (n : ℕ) : φ n = 1 := by
      have hn := event_at n
      rw [he n] at hn
      simp [φ, hn]
    simp [hcount, hφ]

end Proof

theorem endpoint_rate : EPlusStatement := Proof.prove

end Paper3.EndpointRate
