import Library.GrainOfTruth.Paper3.ActualPlaySharp
import Library.GrainOfTruth.Paper3.FairResponse
import Library.GrainOfTruth.Paper3.EqualityBoundary
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

open scoped ENNReal BigOperators Topology
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open MeasureTheory ProbabilityTheory Finset Filter

namespace Paper3.PathMeasure

namespace PathAS

/-- One round of matching pennies on the path space: (row action, column action). -/
abbrev Rd : Type := Fin 2 × Fin 2

/-- The column player as a PMF policy, read as a (measure) opponent kernel. -/
noncomputable def kernelOfPMF (σ : Policy (Fin 2) (Fin 2)) : FiniteOpponentSemimeasure 2 2 where
  moveMass h b := σ h b
  mass_le_one h := by
    have h1 := PMF.tsum_coe (σ h)
    rw [tsum_fintype] at h1
    exact h1.le

/-- History of the first `n` rounds of a trajectory `ω`. Coordinate `0` is a dummy start point;
round `j` (0-based) is coordinate `j + 1`. Percepts are the matching-pennies percepts, so every
such history is reward-consistent. -/
noncomputable def histOf (ω : ℕ → Rd) (n : ℕ) : History (Fin 2) (Fin 2) :=
  List.ofFn (fun j : Fin n => ((ω (j.val + 1)).1,
    matchingPenniesGame.percept (ω (j.val + 1)).1 (ω (j.val + 1)).2))

/-- The same history read off a finite trajectory `x₀, …, xₙ`. -/
noncomputable def histFin (n : ℕ) (x : Π _ : Iic n, Rd) : History (Fin 2) (Fin 2) :=
  List.ofFn (fun j : Fin n =>
    let r := x ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩
    (r.1, matchingPenniesGame.percept r.1 r.2))

/-- Joint law of one round after history `h`: row `a ~ π(·|h)`, column `b ~ σ(·|h)`,
independent (simultaneous moves). -/
noncomputable def stepLaw (π σ : Policy (Fin 2) (Fin 2)) (h : History (Fin 2) (Fin 2)) : PMF Rd :=
  (π h).bind fun a => (σ h).map fun b => (a, b)

/-- Transition kernel from the first `n + 1` coordinates to coordinate `n + 1`. -/
noncomputable def stepKernel (π σ : Policy (Fin 2) (Fin 2)) (n : ℕ) :
    Kernel (Π _ : Iic n, Rd) Rd :=
  Kernel.ofFunOfCountable fun x => (stepLaw π σ (histFin n x)).toMeasure

instance (π σ : Policy (Fin 2) (Fin 2)) (n : ℕ) : IsMarkovKernel (stepKernel π σ n) :=
  ⟨fun x => by
    simp only [stepKernel, Kernel.ofFunOfCountable, Kernel.coe_mk]
    infer_instance⟩

/-- Law of the infinite play of `π` (row) against `σ` (column) — Ionescu-Tulcea. -/
noncomputable def pathMeasure (π σ : Policy (Fin 2) (Fin 2)) : Measure (ℕ → Rd) :=
  Kernel.trajMeasure (X := fun _ => Rd) (Measure.dirac ((0 : Fin 2), (0 : Fin 2))) (stepKernel π σ)


/-- `PATHAS` (Paper 3 continuation, Q4 path-measure corollaries). Matching pennies; row policy `π`,
column PMF policy `σ` (true opponent `ν = kernelOfPMF σ`, a measure kernel by construction), measure
prior `P` dominating `ν` with constant `w`, `ν` the threshold-`1/2` opponent of `π`, `0 ≤ δ < 1`,
`π` on-path `ε`-Bayes-optimal under `P`, `b = 1 − δ`. Under the Ionescu-Tulcea law of actual play:
(a) Cor 4.2: if `ε < b/2`, almost surely only finitely many rounds are non-ties (`π(1|H_n) ≠ 1/2`);
(b) F, every `ε`: almost surely `[b·|σ(1|H_n) − 1/2| − ε]_+ → 0`;
(c) F at `ε = 0`: almost surely `σ(1|H_n) → 1/2`;
(d) E1+ at the boundary `ε = b/2`: almost surely `π(1|H_n) → 1/2`.
(Convergence, NOT eventual exact equality, in (b)–(d).) -/
def PathASStatement : Prop :=
  ∀ (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (π σ : Policy (Fin 2) (Fin 2))
    (w : ℝ≥0∞) (δ ε : ℝ),
    (∀ i, IsMeasureKernel (P.kernel i)) →
    DominatesKernelGame matchingPenniesGame P (kernelOfPMF σ) w →
    GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf π (kernelOfPMF σ) →
    0 ≤ δ → δ < 1 →
    EpsOptimalOnPathGame matchingPenniesGame P δ ε π →
    (ε < (1 - δ) / 2 → ∀ᵐ ω ∂(pathMeasure π σ),
        {n : ℕ | (π (histOf ω n) 1).toReal ≠ 1 / 2}.Finite) ∧
    (∀ᵐ ω ∂(pathMeasure π σ), Tendsto
        (fun n => max 0 ((1 - δ) * |(σ (histOf ω n) 1).toReal - 1 / 2| - ε)) atTop (𝓝 0)) ∧
    (ε = 0 → ∀ᵐ ω ∂(pathMeasure π σ),
        Tendsto (fun n => (σ (histOf ω n) 1).toReal) atTop (𝓝 (1 / 2))) ∧
    (ε = (1 - δ) / 2 → ∀ᵐ ω ∂(pathMeasure π σ),
        Tendsto (fun n => (π (histOf ω n) 1).toReal) atTop (𝓝 (1 / 2)))

end PathAS

open PathAS

namespace Proof

open GrainOfTruth.Games.ActualPlayCount (pathSum)
open Preorder

local notation "Hist" => History (Fin 2) (Fin 2)
local notation "Pol" => Policy (Fin 2) (Fin 2)
local notation "MP" => matchingPenniesGame

private theorem measurable_history_cost (f : Hist → ℝ≥0∞) (n : ℕ) :
    Measurable (fun ω : ℕ → Rd => f (histOf ω n)) := by
  change Measurable ((fun x => f (histFin n x)) ∘ frestrictLe (π := fun _ => Rd) n)
  exact Measurable.of_discrete.comp (measurable_frestrictLe (X := fun _ => Rd) n)

private theorem step_mass (π σ : Pol) (h : Hist) (a b : Fin 2) :
    stepLaw π σ h (a, b) = π h a * σ h b := by
  classical
  simp only [stepLaw, PMF.bind_apply, PMF.map_apply, tsum_fintype, Prod.mk.injEq]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'
    simp [Ne.symm ha']
  · simp

private theorem histFin_extend (n : ℕ) (x : Π _ : Iic n, Rd) (r : Rd) :
    histFin (n + 1) (IicProdIoc (X := fun _ => Rd) n (n + 1)
      (x, MeasurableEquiv.piSingleton (X := fun _ => Rd) n r)) =
      finiteChild MP (histFin n x) r.1 r.2 := by
  rw [histFin, List.ofFn_succ', finiteChild, List.concat_eq_append]
  congr 1
  · unfold histFin
    congr 1
    funext j
    have hj : j.val + 1 ≤ n := by omega
    simp [IicProdIoc, hj]
  · simp [IicProdIoc, MeasurableEquiv.piSingleton]

private theorem pathSum_nonneg (π σ : Pol) (f : Hist → ℝ) (hf : ∀ h, 0 ≤ f h)
    (k : ℕ) (h : Hist) : 0 ≤ pathSum MP (kernelOfPMF σ) π f k h := by
  induction k generalizing h with
  | zero => simp [pathSum]
  | succ k ih =>
    rw [pathSum]
    exact add_nonneg (hf _) (sum_nonneg fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (ih _))

private theorem lintegral_partial (π σ : Pol) (n : ℕ) (x : Π _ : Iic n, Rd)
    (f : (Π _ : Iic (n + 1), Rd) → ℝ≥0∞) :
    (∫⁻ y, f y ∂Kernel.partialTraj (X := fun _ => Rd) (stepKernel π σ) n (n + 1) x) =
      ∫⁻ r, f (IicProdIoc (X := fun _ => Rd) n (n + 1)
        (x, MeasurableEquiv.piSingleton (X := fun _ => Rd) n r)) ∂(stepKernel π σ n x) := by
  rw [Kernel.partialTraj_succ_self, Kernel.lintegral_map,
    Kernel.lintegral_id_prod, Kernel.lintegral_map] <;> exact Measurable.of_discrete

private theorem lintegral_head (π σ : Pol) (n : ℕ) (x : Π _ : Iic n, Rd)
    (f : Hist → ℝ≥0∞) :
    (∫⁻ ω, f (histOf ω n) ∂Kernel.traj (stepKernel π σ) n x) = f (histFin n x) := by
  let F (y : Π _ : Iic n, Rd) := f (histFin n y)
  let restrict := frestrictLe (π := fun _ => Rd) n
  calc
    _ = ∫⁻ y, F y ∂(Kernel.traj (stepKernel π σ) n x).map restrict :=
      (MeasureTheory.lintegral_map (f := F) Measurable.of_discrete
        (measurable_frestrictLe (X := fun _ => Rd) n)).symm
    _ = _ := by
      rw [show restrict = frestrictLe (π := fun _ => Rd) n from rfl,
        Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
      exact lintegral_dirac' _ Measurable.of_discrete

-- Conditional on a fixed prefix, the expected cost follows the finite-game recursion.
private theorem lintegral_cost_sum (π σ : Pol) (f : Hist → ℝ) (hf : ∀ h, 0 ≤ f h)
    (k n : ℕ) (x : Π _ : Iic n, Rd) :
    (∫⁻ ω, ∑ j ∈ range k, ENNReal.ofReal (f (histOf ω (n + j)))
      ∂Kernel.traj (stepKernel π σ) n x) =
      ENNReal.ofReal (pathSum MP (kernelOfPMF σ) π f k (histFin n x)) := by
  classical
  induction k generalizing n with
  | zero => simp [pathSum]
  | succ k ih =>
    let tailCost (ω : ℕ → Rd) :=
      ∑ j ∈ range k, ENNReal.ofReal (f (histOf ω (n + 1 + j)))
    have hm : Measurable tailCost :=
      Finset.measurable_sum _ fun j _ => measurable_history_cost (fun h => ENNReal.ofReal (f h)) _
    have hs (ω : ℕ → Rd) :
        (∑ j ∈ range (k + 1), ENNReal.ofReal (f (histOf ω (n + j)))) =
          ENNReal.ofReal (f (histOf ω n)) + tailCost ω := by
      rw [sum_range_succ']
      simp only [tailCost, Nat.add_zero]
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      congr 3
      omega
    simp_rw [hs]
    rw [lintegral_add_left (measurable_history_cost (fun h => ENNReal.ofReal (f h)) n),
      lintegral_head π σ n x (fun h => ENNReal.ofReal (f h))]
    rw [pathSum, ENNReal.ofReal_add (hf _) (sum_nonneg fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (pathSum_nonneg π σ f hf k _))]
    congr 1
    rw [← Kernel.traj_comp_partialTraj (X := fun _ => Rd) (κ := stepKernel π σ) (Nat.le_succ n),
      Kernel.lintegral_comp _ _ _ hm]
    change (∫⁻ y, (∫⁻ ω, ∑ j ∈ range k, ENNReal.ofReal (f (histOf ω (n + 1 + j)))
      ∂Kernel.traj (stepKernel π σ) (n + 1) y)
      ∂Kernel.partialTraj (stepKernel π σ) n (n + 1) x) = _
    simp_rw [ih]
    rw [lintegral_partial, lintegral_fintype, Fintype.sum_prod_type]
    simp only [histFin_extend]
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (pathSum_nonneg π σ f hf k _)]
    refine sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ =>
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (pathSum_nonneg π σ f hf k _)]
    refine sum_congr rfl fun b _ => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    change _ = ENNReal.ofReal (π (histFin n x) a).toReal *
      ENNReal.ofReal (σ (histFin n x) b).toReal * _
    rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    rw [show stepKernel π σ n x = (stepLaw π σ (histFin n x)).toMeasure from rfl,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), step_mass, mul_comm]

private theorem lintegral_path_sum (π σ : Pol) (f : Hist → ℝ) (hf : ∀ h, 0 ≤ f h) (k : ℕ) :
    (∫⁻ ω, ∑ j ∈ range k, ENNReal.ofReal (f (histOf ω j)) ∂pathMeasure π σ) =
      ENNReal.ofReal (pathSum MP (kernelOfPMF σ) π f k []) := by
  rw [pathMeasure, Kernel.trajMeasure, Measure.map_dirac]
  change (∫⁻ ω, ∑ j ∈ range k, ENNReal.ofReal (f (histOf ω j))
    ∂(Measure.dirac _).bind (Kernel.traj (stepKernel π σ) 0)) = _
  rw [Measure.dirac_bind (Kernel.measurable _)]
  simpa only [Nat.zero_add, histFin, List.ofFn_zero] using
    lintegral_cost_sum π σ f hf k 0
      ((MeasurableEquiv.piUnique (fun _ : Iic 0 => Rd)).symm ((0 : Fin 2), (0 : Fin 2)))

private theorem ae_cost_tendsto_zero (π σ : Pol) (f : Hist → ℝ) (hf : ∀ h, 0 ≤ f h)
    {C : ℝ} (hC : ∀ k, pathSum MP (kernelOfPMF σ) π f k [] ≤ C) :
    ∀ᵐ ω ∂pathMeasure π σ, Tendsto (fun n => f (histOf ω n)) atTop (𝓝 0) := by
  let g (n : ℕ) (ω : ℕ → Rd) := ENNReal.ofReal (f (histOf ω n))
  have mg (n : ℕ) : Measurable (g n) :=
    measurable_history_cost (fun h => ENNReal.ofReal (f h)) n
  -- The uniform bound on partial sums bounds the expectation of the full series.
  have hInt : (∫⁻ ω, ∑' n, g n ω ∂pathMeasure π σ) ≤ ENNReal.ofReal C := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    rw [lintegral_iSup (fun k => Finset.measurable_sum _ fun n _ => mg n)]
    · exact iSup_le fun k =>
        (lintegral_path_sum π σ f hf k).trans_le (ENNReal.ofReal_le_ofReal (hC k))
    · intro k l hkl ω
      exact sum_le_sum_of_subset_of_nonneg (range_mono hkl) (fun _ _ _ => zero_le)
  filter_upwards [ae_lt_top (Measurable.tsum mg)
    (hInt.trans_lt ENNReal.ofReal_lt_top).ne] with ω hω
  let u (n : ℕ) := Real.toNNReal (f (histOf ω n))
  have hu : (∑' n, (u n : ℝ≥0∞)) ≠ ⊤ := by
    simpa only [u, g, ENNReal.ofNNReal_toNNReal] using hω.ne
  simpa only [u, Real.coe_toNNReal _ (hf _)] using
    (ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hu).tendsto_atTop_zero

private theorem abs_tendsto_zero_of_sq {u : ℕ → ℝ}
    (hu : Tendsto (fun n => u n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => |u n|) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs] using
    (Real.continuous_sqrt.tendsto 0).comp hu

end Proof

theorem path_measure_corollaries : PathASStatement := by
  classical
  intro Index P π σ w δ ε hP hdom hthreshold hδ0 hδ1 hopt
  have hσ : IsMeasureKernel (kernelOfPMF σ) := by
    intro h
    simpa only [kernelOfPMF, tsum_fintype] using PMF.tsum_coe (σ h)
  have fair := Paper3.FairResponse.fair_response Index P (kernelOfPMF σ) π w δ ε
    hσ hP hdom hthreshold hδ0 hδ1 hopt
  have boundary := Paper3.EqualityBoundary.equality_w_one Index P (kernelOfPMF σ) π w δ ε
    hσ hP hdom hthreshold hδ0 hδ1 hopt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hε
    let s : Set (History (Fin 2) (Fin 2)) := {h | (π h 1).toReal ≠ 1 / 2}
    let cost := s.indicator (fun _ => (1 : ℝ))
    have hcost (h) : 0 ≤ cost h := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have bound := GrainOfTruth.Games.ActualPlayTie.actual_play_tie Index P (kernelOfPMF σ)
      π w δ ε hσ hP hdom hthreshold hδ0 hδ1 hε hopt
    filter_upwards [Proof.ae_cost_tendsto_zero π σ cost hcost bound] with ω hω
    have hev : ∀ᶠ n in atTop, cost (histOf ω n) < 1 / 2 :=
      (tendsto_order.mp hω).2 _ (by norm_num)
    rw [← Filter.eventually_cofinite]
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hev] with n hn
    by_contra hn'
    have hm : histOf ω n ∈ s := hn'
    have : (1 : ℝ) < 1 / 2 := by simpa [cost, Set.indicator_of_mem hm] using hn
    norm_num at this
  · let u (h : History (Fin 2) (Fin 2)) :=
      max 0 ((1 - δ) * |(σ h 1).toReal - 1 / 2| - ε)
    filter_upwards [Proof.ae_cost_tendsto_zero π σ (fun h => u h ^ 2)
      (fun _ => sq_nonneg _) fair.1] with ω hω
    have hu (h : History (Fin 2) (Fin 2)) : 0 ≤ u h := le_max_left _ _
    simpa only [abs_of_nonneg (hu _), u] using Proof.abs_tendsto_zero_of_sq hω
  · intro hε
    filter_upwards [Proof.ae_cost_tendsto_zero π σ
      (fun h => ((σ h 1).toReal - 1 / 2) ^ 2) (fun _ => sq_nonneg _) (fair.2 hε)] with ω hω
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (by simpa only [Real.norm_eq_abs] using Proof.abs_tendsto_zero_of_sq hω)
  · intro hε
    filter_upwards [Proof.ae_cost_tendsto_zero π σ
      (fun h => ((π h 1).toReal - 1 / 2) ^ 2) (fun _ => sq_nonneg _) (boundary.2.1 hε)] with ω hω
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (by simpa only [Real.norm_eq_abs] using Proof.abs_tendsto_zero_of_sq hω)

end Paper3.PathMeasure
