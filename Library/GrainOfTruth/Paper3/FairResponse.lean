import Library.GrainOfTruth.Paper3.ActualPlaySharp

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability

namespace Paper3.FairResponse

/-- `FAIR` (Paper 3 continuation, target F: the fair-response problem of §9). Same hypotheses as
A3 (`actual_play_tie`) but with ANY `ε`. Let `r(h) = ν(1|h)` (the TRUE column's mixing),
`z = |r − 1/2|`, `b = 1 − δ`.
(i) `E Σ_{t<k} [b·z(H_t) − ε]_+² ≤ (b² + b⁻²)·ln(1/w)` at every horizon `k`.
(ii) At `ε = 0`: `E Σ_{t<k} (r(H_t) − 1/2)² ≤ (1 + b⁻⁴)·ln(1/w)` at every horizon.
(The a.s. convergence `r(H_t) → 1/2` is a corollary via finite expected energy; NOT eventual
exact equality of `r`.) -/
def FairStatement : Prop :=
  ∀ (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (ν : FiniteOpponentSemimeasure 2 2)
    (π : Policy (Fin 2) (Fin 2)) (w : ℝ≥0∞) (δ ε : ℝ),
    IsMeasureKernel ν → (∀ i, IsMeasureKernel (P.kernel i)) →
    DominatesKernelGame matchingPenniesGame P ν w →
    GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf π ν →
    0 ≤ δ → δ < 1 →
    EpsOptimalOnPathGame matchingPenniesGame P δ ε π →
    (∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame ν π
        (fun h => (max 0 ((1 - δ) * |(ν.moveMass h 1).toReal - 1 / 2| - ε)) ^ 2) k [] ≤
      ((1 - δ) ^ 2 + 1 / (1 - δ) ^ 2) * Real.log (1 / w.toReal)) ∧
    (ε = 0 → ∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame ν π
        (fun h => ((ν.moveMass h 1).toReal - 1 / 2) ^ 2) k [] ≤
      (1 + 1 / (1 - δ) ^ 4) * Real.log (1 / w.toReal))

namespace Proof

open GrainOfTruth.Games ActualPlayLocal ActualPlayCount
open GrainOfTruth.Games.ApproxBoundary (pointPriorOf)
open RewardableZeroCounterGame Filter
open scoped Topology
open GrainOfTruth.Games.ApproxBoundary.Proof (point_evidence point_predict predict_sum
  trunc trunc_step trunc_tendsto)
open GrainOfTruth.Games.MatchingPenniesDiscountCountability.Proof
  (average bellman normalized_bounds uniform uniform_value child_pos move_finite)

local notation "MP" => matchingPenniesGame
local notation "child" => finiteChild matchingPenniesGame
local notation "Hist" => History (Fin 2) (Fin 2)
local notation "Pol" => Policy (Fin 2) (Fin 2)

variable {Index : Type} {P : FiniteSemimeasurePrior 2 2 Index}
variable {ν : FiniteOpponentSemimeasure 2 2} {π : Pol} {δ : ℝ}

-- The stage cap and forced-action value use the same formulas as ActualPlayLocal.
private theorem move_sum (hν : IsMeasureKernel ν) (h : Hist) :
    (ν.moveMass h 0).toReal + (ν.moveMass h 1).toReal = 1 := by
  have hs : (∑ b : Fin 2, (ν.moveMass h b).toReal) = 1 := by
    rw [← ENNReal.toReal_sum, hν h, ENNReal.toReal_one]
    exact fun b _ => move_finite ν h b
  simpa only [Fin.sum_univ_two] using hs

private theorem threshold_reward (hν : IsMeasureKernel ν) (ht : ThresholdHalf π ν) (h : Hist) :
    average (pointPriorOf ν) π h (fun a b => ((MP).payoff a b : ℝ)) ≤ 1 / 2 := by
  have hr := finite_policy_toReal_sum π h
  rw [Fin.sum_univ_two] at hr
  have hc := move_sum hν h
  simp [average, Fin.sum_univ_two, matchingPenniesGame]
  change (π h 0).toReal * (MP).predictReal (pointPriorOf ν) h 0 +
    (π h 1).toReal * (MP).predictReal (pointPriorOf ν) h 1 ≤ _
  by_cases hh : 0 < (MP).historyMass ν h
  · rw [point_predict hh 0, point_predict hh 1]
    rcases lt_trichotomy (π h 1).toReal (1 / 2 : ℝ) with hlo | heq | hhi
    · have h1 : (ν.moveMass h 1).toReal = 1 := by rw [(ht h).2 hlo, ENNReal.toReal_one]
      have h0 : (ν.moveMass h 0).toReal = 0 := by linarith
      simpa [h0, h1] using hlo.le
    · rw [heq]
      have hr0 : (π h 0).toReal = 1 / 2 := by linarith
      rw [hr0, ← mul_add, hc, mul_one]
      norm_num
    · have h0 : (ν.moveMass h 0).toReal = 1 := by rw [(ht h).1 hhi, ENNReal.toReal_one]
      have h1 : (ν.moveMass h 1).toReal = 0 := by linarith
      simp only [h0, h1, mul_one, mul_zero, add_zero]
      linarith
  · have hz : (MP).historyMass ν h = 0 := le_antisymm (le_of_not_gt hh) bot_le
    have hq (b : Fin 2) : (MP).predictReal (pointPriorOf ν) h b = 0 := by
      rw [predictReal, point_evidence, hz, div_eq_mul_inv, ENNReal.toReal_mul]
      simp
    rw [hq, hq]
    norm_num

private theorem threshold_value (hν : IsMeasureKernel ν) (ht : ThresholdHalf π ν)
    (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) :
    (MP).normalizedValue (pointPriorOf ν) π δ h ≤ 1 / 2 := by
  let Q := pointPriorOf ν
  have htrunc (k : ℕ) (u : Hist) : trunc MP Q π δ k u ≤ 1 / 2 := by
    induction k generalizing u with
    | zero => norm_num [trunc, finiteValue]
    | succ k ih =>
      rw [trunc_step]
      calc
        _ ≤ ∑ a : Fin 2, (π u a).toReal * ∑ b : Fin 2, (MP).predictReal Q u b *
              ((1 - δ) * ((MP).payoff a b : ℝ) + δ * (1 / 2 : ℝ)) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact add_le_add_right (mul_le_mul_of_nonneg_left (ih (child u a b)) hd) _
        _ = (1 - δ) * average Q π u (fun a b => ((MP).payoff a b : ℝ)) +
              δ / 2 * ∑ b, (MP).predictReal Q u b := by
          unfold average
          simp only [Fin.sum_univ_two]
          have hr : (π u 0).toReal + (π u 1).toReal = 1 := by
            simpa only [Fin.sum_univ_two] using finite_policy_toReal_sum π u
          linear_combination
            (δ / 2 * ((MP).predictReal Q u 0 + (MP).predictReal Q u 1)) * hr
        _ ≤ 1 / 2 := by
          linarith [mul_le_mul_of_nonneg_left (threshold_reward hν ht u) (sub_nonneg.mpr hd'.le),
            mul_le_mul_of_nonneg_left (finite_predictReal_sum_le MP Q u)
              (div_nonneg hd (by norm_num : (0 : ℝ) ≤ 2))]
  exact le_of_tendsto (trunc_tendsto (G := MP) (P := Q) π hd hd' h)
    (Eventually.of_forall fun k => htrunc k h)

private theorem pure_reward (p : Fin 2 → ℝ) (b : Fin 2) :
    (∑ c : Fin 2, p c * ((MP).payoff b c : ℝ)) = p b := by
  rw [Finset.sum_eq_single b]
  · simp [matchingPenniesGame]
  · intro c _ hc
    simp [matchingPenniesGame, Ne.symm hc]
  · simp

private theorem deviation_value (hm : ∀ i, IsMeasureKernel (P.kernel i))
    (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) (he : 0 < (MP).evidence P h) (b : Fin 2) :
    (MP).normalizedValue P (ChronologicalPrior.forceAction uniform h b) δ h =
      (1 - δ) * (MP).predictReal P h b + δ / 2 := by
  classical
  let ρ := ChronologicalPrior.forceAction uniform h b
  have hafter (k : ℕ) (u : Hist) (hu : h.length < u.length) :
      trunc MP P ρ δ k u = trunc MP P uniform δ k u := by
    induction k generalizing u with
    | zero => simp [trunc, finiteValue]
    | succ k ih =>
      have hne : u ≠ h := fun e => (Nat.ne_of_lt hu) (congrArg List.length e.symm)
      rw [trunc_step, trunc_step]
      simp only [ρ, ChronologicalPrior.forceAction, ite_eq_right hne]
      refine Finset.sum_congr rfl fun a _ => congrArg ((uniform u a).toReal * ·) ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ih _ (by simpa [finiteChild] using Nat.lt_succ_of_lt hu)]
  have hvalue (u : Hist) (hu : h.length < u.length) :
      (MP).normalizedValue P ρ δ u = (MP).normalizedValue P uniform δ u := by
    have hl := trunc_tendsto (G := MP) (P := P) ρ hd hd' u
    simp_rw [hafter _ u hu] at hl
    exact tendsto_nhds_unique hl (trunc_tendsto uniform hd hd' u)
  have hhere : ρ h = PMF.pure b := by simp [ρ, ChronologicalPrior.forceAction]
  change (MP).normalizedValue P ρ δ h = _
  rw [bellman P ρ hd hd' h, average, Finset.sum_eq_single b]
  · rw [hhere, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    have hq := predict_sum hm h he
    calc
      _ = ∑ c : Fin 2, (MP).predictReal P h c *
            ((1 - δ) * ((MP).payoff b c : ℝ) + δ * (1 / 2 : ℝ)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rcases (show 0 ≤ (MP).predictReal P h c from ENNReal.toReal_nonneg).eq_or_lt with hz | hc
        · rw [← hz, zero_mul, zero_mul]
        · rw [hvalue _ (by simp [finiteChild]), uniform_value P hm hd hd' _ (child_pos P b he hc)]
      _ = (1 - δ) * (MP).predictReal P h b + δ / 2 := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm ((MP).predictReal P h _)
          (1 - δ), mul_assoc (1 - δ)]
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, hq, one_mul]
        rw [pure_reward]
        ring
  · intro a _ ha
    rw [hhere, PMF.pure_apply_of_ne _ _ ha, ENNReal.toReal_zero, zero_mul]
  · simp

private theorem weighted_square {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i ≤ 1) :
    (∑ i, w i * x i) ^ 2 ≤ ∑ i, w i * x i ^ 2 := by
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg (x i))) ?_).trans ?_
  · intro i _
    exact le_of_eq (by ring)
  · exact mul_le_of_le_one_left
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg (x i))) hmass

private theorem bounded_recursion (s : ℕ → ℝ) {δ C : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hC : 0 ≤ C)
    (hsize : ∀ k, s k ≤ k)
    (hrec : ∀ k, s k ≤ (1 - δ) * C + δ * s (k + 1)) (k : ℕ) : s k ≤ C := by
  have hiter (N : ℕ) : ∀ j : ℕ, s j ≤ C + δ ^ N * ((j : ℝ) + N) := by
    induction N with
    | zero =>
      intro j
      simpa using (hsize j).trans (le_add_of_nonneg_left hC)
    | succ N ih =>
      intro j
      calc
        s j ≤ (1 - δ) * C + δ * s (j + 1) := hrec j
        _ ≤ (1 - δ) * C + δ * (C + δ ^ N * (((j + 1 : ℕ) : ℝ) + N)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih (j + 1)) hδ)
        _ = C + δ ^ (N + 1) * ((j : ℝ) + (N + 1 : ℕ)) := by
          push_cast
          rw [pow_succ]
          ring
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ1).mul_const (k : ℝ)
  have hprod := tendsto_self_mul_const_pow_of_lt_one hδ hδ1
  have hlim : Filter.Tendsto (fun N : ℕ => C + δ ^ N * ((k : ℝ) + N))
      Filter.atTop (nhds C) := by
    simpa only [mul_add, mul_comm (a := (↑(_ : ℕ) : ℝ)) (b := δ ^ _),
      zero_mul, zero_add, add_zero]
      using (hpow.add hprod).const_add C
  exact ge_of_tendsto' hlim (fun N => hiter N k)

-- Generalize the energy estimate from ActualPlayCount to a real-valued stage loss.
private theorem energy_bound {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (ν : FiniteOpponentSemimeasure m n) (π : Policy (Fin m) (Fin n))
    (Good : Set (History (Fin m) (Fin n))) (d D f : History (Fin m) (Fin n) → ℝ)
    (δ B : ℝ) (h₀ : History (Fin m) (Fin n))
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (h₀good : h₀ ∈ Good)
    (hclosed : ∀ h a b, h ∈ Good → 0 < (π h a).toReal → 0 < (ν.moveMass h b).toReal →
      finiteChild G h a b ∈ Good)
    (hD : ∀ h ∈ Good, 0 ≤ D h ∧ D h ≤ 1)
    (hrec : ∀ h ∈ Good, D h ≤ d h + δ * ∑ a : Fin m, ∑ b : Fin n,
      (π h a).toReal * (ν.moveMass h b).toReal * D (finiteChild G h a b))
    (hf : ∀ h ∈ Good, 0 ≤ f h ∧ f h ≤ (1 - δ) * d h + D h)
    (hbudget : ∀ k : ℕ, pathSum G ν π (fun h => d h ^ 2) k h₀ ≤ B) :
    ∀ k : ℕ, pathSum G ν π (fun h => f h ^ 2) k h₀ ≤
      2 * B * ((1 - δ) ^ 2 + 1 / (1 - δ) ^ 2) := by
  let H := History (Fin m) (Fin n)
  let w (h : H) (a : Fin m) (b : Fin n) : ℝ := (π h a).toReal * (ν.moveMass h b).toReal
  let E (f : H → ℝ) (h : H) : ℝ := ∑ a, ∑ b, w h a b * f (finiteChild G h a b)
  let P (f : H → ℝ) := pathSum G ν π f
  have step (f : H → ℝ) (k : ℕ) (h : H) : P f (k + 1) h = f h + E (P f k) h := rfl
  have hw (h : H) (a : Fin m) (b : Fin n) : 0 ≤ w h a b :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hmass (h : H) : ∑ a, ∑ b, w h a b ≤ 1 := by
    have hν : (∑ b : Fin n, (ν.moveMass h b).toReal) ≤ 1 := by
      have hfinite (b : Fin n) : ν.moveMass h b ≠ ⊤ := by
        have hle : ν.moveMass h b ≤ 1 :=
          (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans
            (ν.mass_le_one h)
        exact (hle.trans_lt ENNReal.one_lt_top).ne
      rw [← ENNReal.toReal_sum (fun b _ => hfinite b), ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (ν.mass_le_one h)
    have hπ : (∑ a : Fin m, (π h a).toReal) = 1 := by
      have htotal : (∑ a : Fin m, π h a) = 1 := by
        simpa only [tsum_fintype] using (π h).tsum_coe
      rw [← ENNReal.toReal_sum (fun a _ => (π h).apply_ne_top a), htotal, ENNReal.toReal_one]
    calc
      _ = (∑ a : Fin m, (π h a).toReal) * (∑ b : Fin n, (ν.moveMass h b).toReal) := by
        rw [Finset.sum_mul]
        simp only [w, Finset.mul_sum]
      _ ≤ 1 := by simpa only [hπ, one_mul] using hν
  have e_mono {f u : H → ℝ} (hle : ∀ h ∈ Good, f h ≤ u h) {h : H} (hh : h ∈ Good) :
      E f h ≤ E u h := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    rcases (hw h a b).eq_or_lt with hz | hp
    · simp [← hz]
    · have hpos : 0 < (π h a).toReal * (ν.moveMass h b).toReal := hp
      have ha := pos_of_mul_pos_left hpos ENNReal.toReal_nonneg
      have hb := pos_of_mul_pos_right hpos ENNReal.toReal_nonneg
      exact mul_le_mul_of_nonneg_left (hle _ (hclosed h a b hh ha hb)) (hw h a b)
  have e_add (f u : H → ℝ) (h : H) :
      E (fun j => f j + u j) h = E f h + E u h := by
    simp only [E, mul_add, Finset.sum_add_distrib]
  have e_mul (c : ℝ) (f : H → ℝ) (h : H) :
      E (fun j => c * f j) h = c * E f h := by
    simp only [E, Finset.mul_sum, mul_left_comm]
  have p_mono {f u : H → ℝ} (hle : ∀ h ∈ Good, f h ≤ u h) (k : ℕ) :
      ∀ h ∈ Good, P f k h ≤ P u k h := by
    induction k with
    | zero => intro h hh; exact le_rfl
    | succ k ih =>
      intro h hh
      rw [step, step]
      exact add_le_add (hle h hh) (e_mono ih hh)
  have p_linear (c e : ℝ) (f u : H → ℝ) (k : ℕ) (h : H) :
      P (fun j => c * f j + e * u j) k h = c * P f k h + e * P u k h := by
    induction k generalizing h with
    | zero => change (0 : ℝ) = c * 0 + e * 0; simp
    | succ k ih =>
      rw [step, step, step]
      rw [show P (fun j => c * f j + e * u j) k =
        (fun j => c * P f k j + e * P u k j) from funext ih,
        e_add (fun j => c * P f k j) (fun j => e * P u k j), e_mul, e_mul]
      ring
  let q := 1 - δ
  have hq : 0 < q := sub_pos.mpr hδ1
  let S := P (fun h => D h ^ 2)
  let T := P (fun h => d h ^ 2)
  have hsize (k : ℕ) : ∀ h ∈ Good, S k h ≤ (k : ℝ) := by
    induction k with
    | zero => intro h hh; exact le_rfl
    | succ k ih =>
      intro h hh
      have hd : D h ^ 2 ≤ 1 := by nlinarith [(hD h hh).1, (hD h hh).2]
      have hconst : E (fun _ => (k : ℝ)) h ≤ (k : ℝ) := by
        simp only [E, ← Finset.sum_mul]
        exact mul_le_of_le_one_left (Nat.cast_nonneg k) (hmass h)
      change P (fun j => D j ^ 2) (k + 1) h ≤ _
      rw [step, Nat.cast_succ]
      exact (add_le_add hd ((e_mono ih hh).trans hconst)).trans_eq (add_comm _ _)
  have hsq (h : H) (hh : h ∈ Good) :
      D h ^ 2 ≤ q⁻¹ * d h ^ 2 + δ * E (fun j => D j ^ 2) h := by
    have hjensen : E D h ^ 2 ≤ E (fun j => D j ^ 2) h := by
      simpa only [E, Fintype.sum_prod_type] using
        (weighted_square (fun p : Fin m × Fin n => w h p.1 p.2)
          (fun p => D (finiteChild G h p.1 p.2))
          (fun p => hw h p.1 p.2) (by rw [Fintype.sum_prod_type]; exact hmass h))
    have hle : D h ≤ d h + δ * E D h := hrec h hh
    have hd := (hD h hh).1
    have hsquared := pow_le_pow_left₀ hd hle 2
    have hidentity :
        q * (q⁻¹ * d h ^ 2 + δ * E D h ^ 2 - (d h + δ * E D h) ^ 2) =
          δ * (d h - q * E D h) ^ 2 := by
      field_simp [hq.ne']
      dsimp [q]
      ring
    have hweighted : (d h + δ * E D h) ^ 2 ≤ q⁻¹ * d h ^ 2 + δ * E D h ^ 2 := by
      have hnonneg := mul_nonneg hδ (sq_nonneg (d h - q * E D h))
      rw [← hidentity] at hnonneg
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnonneg hq)
    exact hsquared.trans (hweighted.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hjensen hδ)))
  have hacc (k : ℕ) : ∀ h ∈ Good, S k h ≤ q⁻¹ * T k h + δ * E (S k) h := by
    induction k with
    | zero =>
      intro h hh
      change (0 : ℝ) ≤ q⁻¹ * 0 + δ * E (fun _ => 0) h
      simp [E]
    | succ k ih =>
      intro h hh
      have hchild := e_mono ih hh
      rw [e_add (fun j => q⁻¹ * T k j) (fun j => δ * E (S k) j), e_mul, e_mul] at hchild
      have hS (j : H) : S (k + 1) j = D j ^ 2 + E (S k) j := step _ _ _
      have hT : T (k + 1) h = d h ^ 2 + E (T k) h := step _ _ _
      have hES : E (S (k + 1)) h = E (fun j => D j ^ 2) h + E (E (S k)) h := by
        rw [funext hS]
        exact e_add (fun j => D j ^ 2) (E (S k)) h
      rw [hS, hT, hES]
      linarith only [hsq h hh, hchild]
  have hB : 0 ≤ B := hbudget 0
  have hroot (k : ℕ) : S k h₀ ≤ q * (B / q ^ 2) + δ * S (k + 1) h₀ := by
    have hstep : S (k + 1) h₀ = D h₀ ^ 2 + E (S k) h₀ := step _ _ _
    have hE : E (S k) h₀ ≤ S (k + 1) h₀ := by rw [hstep]; exact le_add_of_nonneg_left (sq_nonneg _)
    have hscale : q⁻¹ * B = q * (B / q ^ 2) := by field_simp [hq.ne']
    calc
      _ ≤ q⁻¹ * T k h₀ + δ * E (S k) h₀ := hacc k h₀ h₀good
      _ ≤ q⁻¹ * B + δ * S (k + 1) h₀ :=
        add_le_add (mul_le_mul_of_nonneg_left (hbudget k) (inv_nonneg.mpr hq.le))
          (mul_le_mul_of_nonneg_left hE hδ)
      _ = _ := by rw [hscale]
  intro k
  have hSbound : S k h₀ ≤ B / q ^ 2 :=
    bounded_recursion (fun j => S j h₀) hδ hδ1 (div_nonneg hB (sq_nonneg _))
      (fun j => hsize j h₀ h₀good) hroot k
  have hsqf (h : H) (hh : h ∈ Good) :
      f h ^ 2 ≤ (2 * q ^ 2) * d h ^ 2 + 2 * D h ^ 2 := by
    calc
      _ ≤ (q * d h + D h) ^ 2 := pow_le_pow_left₀ (hf h hh).1 (hf h hh).2 2
      _ ≤ _ := by nlinarith only [sq_nonneg (q * d h - D h)]
  calc
    _ ≤ P (fun h => (2 * q ^ 2) * d h ^ 2 + 2 * D h ^ 2) k h₀ :=
      p_mono hsqf k h₀ h₀good
    _ = (2 * q ^ 2) * T k h₀ + 2 * S k h₀ := p_linear _ _ _ _ k h₀
    _ ≤ (2 * q ^ 2) * B + 2 * (B / q ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (hbudget k) (by positivity))
        (mul_le_mul_of_nonneg_left hSbound (by norm_num))
    _ = 2 * B * (q ^ 2 + 1 / q ^ 2) := by ring

private theorem pathSum_scale (ν : FiniteOpponentSemimeasure 2 2) (π : Pol)
    (c : ℝ) (f : Hist → ℝ) (k : ℕ) (h : Hist) :
    pathSum MP ν π (fun u => c * f u) k h = c * pathSum MP ν π f k h := by
  induction k generalizing h with
  | zero => simp [pathSum]
  | succ k ih =>
    simp only [pathSum, ih, mul_add, Finset.mul_sum, mul_left_comm]

private theorem mergeSqSum_eq_pathSum {Index : Type} (P : FiniteSemimeasurePrior 2 2 Index)
    (ν : FiniteOpponentSemimeasure 2 2) (π : Policy (Fin 2) (Fin 2))
    (k : ℕ) (h : History (Fin 2) (Fin 2)) :
    ActualPlayMerge.mergeSqSum matchingPenniesGame P ν π k h =
      ActualPlayCount.pathSum matchingPenniesGame ν π
        (fun h => ActualPlayLocal.tvPred matchingPenniesGame P ν h ^ 2) k h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
      simp only [ActualPlayMerge.mergeSqSum, ActualPlayCount.pathSum, ih]
      rfl

private theorem prove : FairStatement := by
  intro Index P ν π w δ ε hν hP hdom hthreshold hδ0 hδ1 hopt
  let Good : Set (History (Fin 2) (Fin 2)) :=
    {h | 0 < π.historyMass h ∧ 0 < matchingPenniesGame.historyMass ν h ∧
      0 < matchingPenniesGame.evidence P h}
  let d := ActualPlayLocal.tvPred matchingPenniesGame P ν
  let D := ActualPlayLocal.simGap P ν π δ
  let B := Real.log (1 / w.toReal) / 2
  have hroot : [] ∈ Good := by
    refine ⟨?_, ?_, hdom.1.trans_le ?_⟩
    · simpa only [Policy.historyMass, List.reverseRecOn_nil] using (zero_lt_one : (0 : ℝ≥0∞) < 1)
    · simpa only [RewardableZeroCounterGame.historyMass, List.reverseRecOn_nil]
        using (zero_lt_one : (0 : ℝ≥0∞) < 1)
    · simpa only [RewardableZeroCounterGame.historyMass, List.reverseRecOn_nil, mul_one]
        using hdom.2 []
  have hchild (h : History (Fin 2) (Fin 2)) (a b : Fin 2) (hh : h ∈ Good)
      (ha : 0 < (π h a).toReal) (hb : 0 < (ν.moveMass h b).toReal) :
      finiteChild matchingPenniesGame h a b ∈ Good := by
    have hπ : 0 < π.historyMass (finiteChild matchingPenniesGame h a b) := by
      rw [GrainOfTruth.Games.ZeroSumGen.Proof.policy_step]
      exact ENNReal.mul_pos hh.1.ne' (ENNReal.toReal_pos_iff.mp ha).1.ne'
    have hmass : 0 < matchingPenniesGame.historyMass ν
        (finiteChild matchingPenniesGame h a b) := by
      rw [GrainOfTruth.Games.ApproxBoundary.Proof.mass_step]
      exact ENNReal.mul_pos hh.2.1.ne' (ENNReal.toReal_pos_iff.mp hb).1.ne'
    exact ⟨hπ, hmass, (ENNReal.mul_pos hdom.1.ne' hmass.ne').trans_le (hdom.2 _)⟩
  have hbounds (h : History (Fin 2) (Fin 2)) : 0 ≤ D h ∧ D h ≤ 1 := by
    have hp := GrainOfTruth.Games.MatchingPenniesDiscountCountability.Proof.normalized_bounds
      P π hδ0 hδ1 h
    have hq := GrainOfTruth.Games.MatchingPenniesDiscountCountability.Proof.normalized_bounds
      (pointPriorOf ν) π hδ0 hδ1 h
    refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [hp.1, hq.2]
    · linarith [hp.2, hq.1]
  have hlocal := ActualPlayLocal.actual_play_local Index P ν π δ hν hP hδ0 hδ1
  have hbudget (k : ℕ) :
      ActualPlayCount.pathSum matchingPenniesGame ν π (fun h => d h ^ 2) k [] ≤ B := by
    change ActualPlayCount.pathSum matchingPenniesGame ν π
      (fun h => ActualPlayLocal.tvPred matchingPenniesGame P ν h ^ 2) k [] ≤ B
    rw [← mergeSqSum_eq_pathSum P ν π k []]
    exact (ActualPlayMerge.kl_merge 2 matchingPenniesGame Index P ν π w k hν hP hdom).2
  let b := 1 - δ
  have hb : 0 < b := sub_pos.mpr hδ1
  let f (h : Hist) := max 0 (b * |(ν.moveMass h 1).toReal - 1 / 2| - ε)
  -- The true majority column gives a deviation profitable up to the two prediction gaps.
  have hlocal_f (h : Hist) (hh : h ∈ Good) : 0 ≤ f h ∧ f h ≤ b * d h + D h := by
    have hr := move_sum hν h
    have hq := predict_sum hP h hh.2.2
    rw [Fin.sum_univ_two] at hq
    have hdiff : (ν.moveMass h 0).toReal - (MP).predictReal P h 0 =
        -((ν.moveMass h 1).toReal - (MP).predictReal P h 1) := by linarith
    have htv : d h = |(ν.moveMass h 1).toReal - (MP).predictReal P h 1| := by
      dsimp [d, tvPred]
      rw [Fin.sum_univ_two, hdiff, abs_neg]
      ring
    obtain ⟨a, ha⟩ : ∃ a : Fin 2, (ν.moveMass h a).toReal =
        1 / 2 + |(ν.moveMass h 1).toReal - 1 / 2| := by
      by_cases hhalf : (1 / 2 : ℝ) ≤ (ν.moveMass h 1).toReal
      · exact ⟨1, by rw [abs_of_nonneg (sub_nonneg.mpr hhalf)]; ring⟩
      · exact ⟨0, by rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hhalf))]; linarith⟩
    have hpred (a : Fin 2) : (ν.moveMass h a).toReal - (MP).predictReal P h a ≤ d h := by
      fin_cases a
      · change (ν.moveMass h 0).toReal - (MP).predictReal P h 0 ≤ d h
        rw [hdiff, htv, ← abs_neg ((ν.moveMass h 1).toReal - (MP).predictReal P h 1)]
        exact le_abs_self _
      · change (ν.moveMass h 1).toReal - (MP).predictReal P h 1 ≤ d h
        rw [htv]
        exact le_abs_self _
    have hlower := mul_le_mul_of_nonneg_left (hpred a) hb.le
    rw [ha] at hlower
    have hdev := hopt h (ChronologicalPrior.forceAction uniform h a) hh.1 hh.2.2
    rw [deviation_value hP hδ0 hδ1 h hh.2.2 a] at hdev
    have hcap := threshold_value hν hthreshold hδ0 hδ1 h
    have hgap := le_abs_self ((MP).normalizedValue P π δ h -
      (MP).normalizedValue (pointPriorOf ν) π δ h)
    change _ ≤ D h at hgap
    refine ⟨le_max_left _ _, max_le ?_ ?_⟩
    · exact add_nonneg (mul_nonneg hb.le (htv ▸ abs_nonneg _)) (hbounds h).1
    · change b * |(ν.moveMass h 1).toReal - 1 / 2| - ε ≤ _
      have hsum : b * (1 / 2 : ℝ) + δ / 2 = 1 / 2 := by dsimp [b]; ring
      change b * (MP).predictReal P h a + δ / 2 ≤ _ at hdev
      linarith only [hlower, hdev, hcap, hgap, hsum]
  have henergy := energy_bound MP ν π Good d D f δ B [] hδ0 hδ1 hroot hchild
    (fun h _ => hbounds h) (fun h hh => hlocal.1 h hh.2.1 hh.2.2) hlocal_f hbudget
  have hfirst (k : ℕ) : pathSum MP ν π (fun h => f h ^ 2) k [] ≤
      (b ^ 2 + 1 / b ^ 2) * Real.log (1 / w.toReal) := by
    have hscale : 2 * B = Real.log (1 / w.toReal) := by dsimp [B]; ring
    simpa only [hscale, mul_comm (Real.log (1 / w.toReal))] using henergy k
  refine ⟨hfirst, ?_⟩
  intro hε k
  have hsq (h : Hist) : f h ^ 2 = b ^ 2 * ((ν.moveMass h 1).toReal - 1 / 2) ^ 2 := by
    dsimp [f]
    rw [hε, sub_zero, max_eq_right (mul_nonneg hb.le (abs_nonneg _)), mul_pow, sq_abs]
  have hk := hfirst k
  simp_rw [hsq] at hk
  rw [pathSum_scale] at hk
  have hcoeff : b ^ 2 * ((1 + 1 / b ^ 4) * Real.log (1 / w.toReal)) =
      (b ^ 2 + 1 / b ^ 2) * Real.log (1 / w.toReal) := by
    field_simp [hb.ne']
  rw [← hcoeff] at hk
  exact le_of_mul_le_mul_left hk (pow_pos hb 2)

end Proof

theorem fair_response : FairStatement := Proof.prove

end Paper3.FairResponse
