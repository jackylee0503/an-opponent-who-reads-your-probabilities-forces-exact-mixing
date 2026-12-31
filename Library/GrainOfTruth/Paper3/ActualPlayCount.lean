import Library.GrainOfTruth.Paper1.Games.FiniteGames

/-! Packaged from `Library/got-batch19/A3COUNT/root.lean` (proof verbatim; only namespaced and the
headline `target` renamed to `actual_play_count`). Paper 3 directive. -/

namespace GrainOfTruth.Games.ActualPlayCount

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite

/-- Expected `k`-round path sum of a history functional `f`, starting at `h`, under the true process
`π × ν` (row policy `π`, column semimeasure `ν`; missing column mass = termination). Same recursion
shape as `mergeSqSum` in `KLMERGE`: `mergeSqSum G P ν π k h = pathSum G ν π (tvPred G P ν · ^ 2) k h`. -/
noncomputable def pathSum {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (ν : FiniteOpponentSemimeasure m n) (π : Policy (Fin m) (Fin n))
    (f : History (Fin m) (Fin n) → ℝ) : ℕ → History (Fin m) (Fin n) → ℝ
  | 0, _ => 0
  | k + 1, h => f h +
      ∑ a : Fin m, ∑ b : Fin n, (π h a).toReal * (ν.moveMass h b).toReal *
        pathSum G ν π f k (finiteChild G h a b)

/-- `A3COUNT` (Paper 3, directive A3 step L5, the counting step). Abstract tree-counting lemma.
Let `Good` be a set of histories closed under positive-weight children, `0 ≤ δ < 1`, `g > 0`. Suppose,
on `Good` histories, a nonnegative gap `D ≤ 1` obeys the one-step recursion `D ≤ d + δ·E[D(child)]`
(A3LOCAL part 1 shape) and every history in `NT` obeys `g ≤ (1 − δ)·d + D` (A3LOCAL part 2 shape),
and the expected squared-`d` path sum from `h₀` is at most `B` at every horizon (KLMERGE shape).
Then the expected number of `NT` rounds from `h₀` is at most `2·B·((1−δ)² + (1−δ)⁻²)/g²` at every
horizon. With `B = log(1/w)/2` this is the directive's `ln(1/w)((1−δ)² + (1−δ)⁻²)/g²`. -/
def A3CountStatement : Prop :=
  ∀ (m n : ℕ) (G : RewardableZeroCounterGame m n) (ν : FiniteOpponentSemimeasure m n)
    (π : Policy (Fin m) (Fin n)) (Good NT : Set (History (Fin m) (Fin n)))
    (d D : History (Fin m) (Fin n) → ℝ) (δ g B : ℝ) (h₀ : History (Fin m) (Fin n)),
    0 ≤ δ → δ < 1 → 0 < g → h₀ ∈ Good →
    (∀ h a b, h ∈ Good → 0 < (π h a).toReal → 0 < (ν.moveMass h b).toReal →
      finiteChild G h a b ∈ Good) →
    (∀ h ∈ Good, 0 ≤ D h ∧ D h ≤ 1) →
    (∀ h ∈ Good, D h ≤ d h + δ * ∑ a : Fin m, ∑ b : Fin n,
      (π h a).toReal * (ν.moveMass h b).toReal * D (finiteChild G h a b)) →
    (∀ h ∈ Good, h ∈ NT → g ≤ (1 - δ) * d h + D h) →
    (∀ k : ℕ, pathSum G ν π (fun h => d h ^ 2) k h₀ ≤ B) →
    ∀ k : ℕ, pathSum G ν π (NT.indicator (fun _ => (1 : ℝ))) k h₀ ≤
      2 * B * ((1 - δ) ^ 2 + 1 / (1 - δ) ^ 2) / g ^ 2

namespace Proof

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

private theorem prove : A3CountStatement := by
  intro m n G ν π Good NT d D δ g B h₀ hδ hδ1 hg h₀good hclosed hD hrec hNT hbudget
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
  let c := 2 * q ^ 2 / g ^ 2
  let e := 2 / g ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hcount (h : H) (hh : h ∈ Good) :
      NT.indicator (fun _ => (1 : ℝ)) h ≤ c * d h ^ 2 + e * D h ^ 2 := by
    by_cases hmem : h ∈ NT
    · rw [Set.indicator_of_mem hmem]
      have hsqg : g ^ 2 ≤ (q * d h + D h) ^ 2 := pow_le_pow_left₀ hg.le (hNT h hh hmem) 2
      have htwo : (q * d h + D h) ^ 2 ≤ 2 * q ^ 2 * d h ^ 2 + 2 * D h ^ 2 := by
        nlinarith only [sq_nonneg (q * d h - D h)]
      calc
        (1 : ℝ) = g ^ 2 / g ^ 2 := (div_self (pow_ne_zero _ hg.ne')).symm
        _ ≤ (2 * q ^ 2 * d h ^ 2 + 2 * D h ^ 2) / g ^ 2 :=
          div_le_div_of_nonneg_right (hsqg.trans htwo) (sq_nonneg _)
        _ = _ := by dsimp [c, e]; ring
    · rw [Set.indicator_of_notMem hmem]
      exact add_nonneg (mul_nonneg hc (sq_nonneg _)) (mul_nonneg he (sq_nonneg _))
  calc
    _ ≤ P (fun h => c * d h ^ 2 + e * D h ^ 2) k h₀ := p_mono hcount k h₀ h₀good
    _ = c * T k h₀ + e * S k h₀ := p_linear c e _ _ k h₀
    _ ≤ c * B + e * (B / q ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (hbudget k) hc) (mul_le_mul_of_nonneg_left hSbound he)
    _ = _ := by change c * B + e * (B / q ^ 2) = 2 * B * (q ^ 2 + 1 / q ^ 2) / g ^ 2
                dsimp [c, e]
                ring

end Proof

theorem actual_play_count : A3CountStatement := Proof.prove

end GrainOfTruth.Games.ActualPlayCount
