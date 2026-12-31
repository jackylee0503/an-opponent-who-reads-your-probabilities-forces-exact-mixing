import Library.GrainOfTruth.Paper3.OracleLayer
import Library.GrainOfTruth.Paper3.ForcedMixing
import Library.GrainOfTruth.Paper3.ActualPlayTie

/-! Packaged from `Library/got-batch24/OLCOND/root.lean` (proof verbatim; only namespaced, the headline
`target` renamed to `oracle_conditional`, and the corollary `conditional_headlines` appended). Paper 3 oracle layer:
CONDITIONAL formalization — the optimality premise is the cited `ReflectiveBridge`. -/

namespace GrainOfTruth.Games.OracleConditional

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open GrainOfTruth.Games.OracleLayer

/-- `π` is globally (exactly) Bayes-optimal under the universal completed prior `S.ζ`: at every
positive-evidence history, on or off `π`'s path (WHLT Thm 18 / D14). -/
def GloballyOptimal {π : Policy (Fin 2) (Fin 2)} (S : ThresholdSemantics π) (δ : ℝ) : Prop :=
  ∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
    0 < matchingPenniesGame.evidence S.ζ h →
    matchingPenniesGame.normalizedValue S.ζ ρ δ h ≤ matchingPenniesGame.normalizedValue S.ζ π δ h

/-- The CITED bridge, not proven in Lean (Mathlib lacks Kakutani/Ky Fan): there is a reflective
oracle (WHLT Thm 11/43, App C), its same-oracle Bayes strategy is globally exact-optimal (Thm 18),
its universal prior dominates every threshold program (Thm 20) with completion C3 and the `C_t^s`
compilation of LEDGER_0 §5. Recorded here so the conditional status is explicit. -/
def ReflectiveBridge (δ : ℝ) : Prop :=
  ∃ (π : Policy (Fin 2) (Fin 2)) (S : ThresholdSemantics π), GloballyOptimal S δ

/-- `OLCOND` (Paper 3, oracle-layer conditional headlines). For every same-oracle row strategy `π`,
oracle semantic layer `S` and `0 < δ < 1`, IF `π` is globally exact-optimal under `S.ζ`, THEN
(A1) for every valid prefix `s` (consistent with its own hard-coded replay) and every rational
`t ∈ (0,1)`, some extension `h ⊒ s` has `π(1|h) = t` exactly; and
(A3) against the true opponent `C_{1/2} = S.thr [] (1/2)`, the expected number of non-tie rounds
along actual play is at most `log(1/w)·((1−δ)² + (1−δ)⁻²)/((1−δ)/2)²` at every horizon,
`w = S.wt [] (1/2)`. Conditional on `ReflectiveBridge`. -/
def OLCondStatement : Prop :=
  ∀ (π : Policy (Fin 2) (Fin 2)) (S : ThresholdSemantics π) (δ : ℝ),
    0 < δ → δ < 1 → GloballyOptimal S δ →
    (∀ (s : History (Fin 2) (Fin 2)) (t : ℚ),
      matchingPenniesGame.historyMass (S.thr s t) s = 1 → 0 < t → t < 1 →
      ∃ h : History (Fin 2) (Fin 2), s <+: h ∧ (π h 1).toReal = t) ∧
    (∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame (S.thr [] (1 / 2)) π
        ({h | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) k [] ≤
      Real.log (1 / (S.wt [] (1 / 2)).toReal) * ((1 - δ) ^ 2 + 1 / (1 - δ) ^ 2) /
        ((1 - δ) / 2) ^ 2)

namespace Proof

open GrainOfTruth.Games.DetCapCollapse (hardcodeOpp)
open GrainOfTruth.Games.ForcedMixing (thresholdOpp)

local notation "MP" => matchingPenniesGame
local notation "Hist" => History (Fin 2) (Fin 2)

private theorem historyMass_snoc (K : FiniteOpponentSemimeasure 2 2) (v : Hist)
    (x : Fin 2 × Percept (Fin 2)) :
    (MP).historyMass K (v ++ [x]) =
      (MP).historyMass K v *
        (if x.2.reward = ((MP).percept x.1 x.2.observation).reward
          then K.moveMass v x.2.observation else 0) := by
  rw [RewardableZeroCounterGame.historyMass, List.reverseRecOn_concat]
  rfl

theorem transfer_historyMass_one (Q K : FiniteOpponentSemimeasure 2 2) (u : Hist)
    (hu : (MP).historyMass Q u = 1)
    (hmove : ∀ (v : Hist) (x : Fin 2 × Percept (Fin 2)), v ++ [x] <+: u →
      Q.moveMass v x.2.observation = 1 → K.moveMass v x.2.observation = 1) :
    (MP).historyMass K u = 1 := by
  induction u using List.reverseRecOn with
  | nil => simp [RewardableZeroCounterGame.historyMass]
  | append_singleton v x ih =>
    rw [historyMass_snoc] at hu ⊢
    by_cases hreward : x.2.reward = ((MP).percept x.1 x.2.observation).reward
    · simp only [ite_eq_left hreward] at hu ⊢
      have hmass_le := finite_historyMass_le_one MP Q v
      have hmove_le : Q.moveMass v x.2.observation ≤ 1 :=
        (Finset.single_le_sum (fun _ _ => zero_le)
          (Finset.mem_univ x.2.observation)).trans (Q.mass_le_one v)
      have hmass : (MP).historyMass Q v = 1 :=
        le_antisymm hmass_le
          (hu ▸ mul_le_of_le_one_right' hmove_le)
      have hx : Q.moveMass v x.2.observation = 1 :=
        le_antisymm hmove_le
          (hu ▸ mul_le_of_le_one_left' hmass_le)
      rw [ih hmass (fun w y hwy => hmove w y
        (hwy.trans (List.prefix_append v [x]))),
        hmove v x List.prefix_rfl hx, mul_one]
    · simp [hreward] at hu

theorem replay_historyMass_one {π : Policy (Fin 2) (Fin 2)}
    (S : ThresholdSemantics π) (s : Hist) (t : ℚ)
    (hs : (MP).historyMass (S.thr s t) s = 1) :
    (MP).historyMass (ofPureOpponent (hardcodeOpp s (thresholdOpp π t))) s = 1 := by
  apply transfer_historyMass_one (S.thr s t) _ s hs
  intro v x hv hx
  have hlen : v.length < s.length := by
    have := hv.length_le
    simp at this
    omega
  simpa only [S.thr_replay s t v hlen, ofPureOpponent, hardcodeOpp, dite_eq_left hlen] using hx

theorem threshold_historyMass_one {π : Policy (Fin 2) (Fin 2)}
    (S : ThresholdSemantics π) (s : Hist) (t : ℚ) (u : Hist)
    (hsu : s <+: u)
    (hu : (MP).historyMass (ofPureOpponent (hardcodeOpp s (thresholdOpp π t))) u = 1)
    (hne : ∀ v : Hist, s <+: v → v <+: u → v.length < u.length →
      (π v 1).toReal ≠ t) :
    (MP).historyMass (S.thr s t) u = 1 := by
  apply transfer_historyMass_one _ (S.thr s t) u hu
  intro v x hv hx
  by_cases hlen : v.length < s.length
  · simpa only [S.thr_replay s t v hlen, ofPureOpponent, hardcodeOpp, dite_eq_left hlen] using hx
  · have hvu := (List.prefix_append v [x]).trans hv
    have hsv := List.prefix_of_prefix_length_le hsu hvu (Nat.le_of_not_gt hlen)
    have hlt : v.length < u.length := by
      have := hv.length_le
      simp at this
      omega
    rcases lt_or_gt_of_ne (hne v hsv hvu hlt) with hbelow | habove
    · have hb : x.2.observation = 1 := by
        simpa [ofPureOpponent, hardcodeOpp, hlen, thresholdOpp, hbelow] using hx
      rw [hb]
      exact S.thr_below s t v (Nat.le_of_not_gt hlen) hbelow
    · have hb : x.2.observation = 0 := by
        simpa [ofPureOpponent, hardcodeOpp, hlen, thresholdOpp, habove.not_gt] using hx
      rw [hb]
      exact S.thr_above s t v (Nat.le_of_not_gt hlen) habove

end Proof

theorem oracle_conditional : OLCondStatement := by
  intro π S δ hδ0 hδ1 hopt
  have hopt_zero (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2))
      (he : 0 < matchingPenniesGame.evidence S.ζ h) :
      matchingPenniesGame.normalizedValue S.ζ ρ δ h ≤
        matchingPenniesGame.normalizedValue S.ζ π δ h + 0 := by
    simpa only [add_zero] using hopt h ρ he
  constructor
  · intro s t hs ht0 ht1
    have ht0' : 0 < (t : ℝ) := by exact_mod_cast ht0
    have ht1' : (t : ℝ) < 1 := by exact_mod_cast ht1
    have hgap : 0 < (1 - max (t : ℝ) (1 - t)) / 4 :=
      div_pos (sub_pos.mpr (max_lt_iff.mpr ⟨ht1', by linarith⟩)) (by norm_num)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hgap hδ1
    have htail : δ ^ (n + 1) ≤ ((1 - max (t : ℝ) (1 - t)) - 0) / 4 := by
      rw [pow_succ, sub_zero]
      exact (mul_le_of_le_one_right (pow_nonneg hδ0.le _) hδ1.le).trans hn.le
    obtain ⟨h, hsh, _, htie⟩ :=
      GrainOfTruth.Games.ForcedMixing.forced_mixing S.Index S.ζ π s (t : ℝ) δ 0
        (S.wt s t) (n + 1) S.ζ_measure le_rfl ht0' (by simpa only [sub_zero] using ht1')
        hδ0.le hδ1 (Nat.succ_pos n) htail hopt_zero
        (Proof.replay_historyMass_one S s t hs) (S.wt_pos s t)
        (fun u hsu _ hu hne => by
          have hmass := Proof.threshold_historyMass_one S s t u hsu hu hne
          simpa only [hmass, mul_one] using S.dom s t u)
    exact ⟨h, hsh, htie⟩
  · have hhalf : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    have hthreshold :
        GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf π (S.thr [] (1 / 2)) := by
      intro h
      constructor
      · intro hh
        exact S.thr_above [] (1 / 2) h (Nat.zero_le _) (by rwa [hhalf])
      · intro hh
        exact S.thr_below [] (1 / 2) h (Nat.zero_le _) (by rwa [hhalf])
    have hgap : 0 < (1 - δ) / 2 := div_pos (sub_pos.mpr hδ1) (by norm_num)
    simpa only [sub_zero] using
      GrainOfTruth.Games.ActualPlayTie.actual_play_tie S.Index S.ζ (S.thr [] (1 / 2))
        π (S.wt [] (1 / 2)) δ 0 (S.thr_measure [] (1 / 2)) S.ζ_measure
        ⟨S.wt_pos [] (1 / 2), S.dom [] (1 / 2)⟩ hthreshold hδ0.le hδ1 hgap
        (fun h ρ _ he => hopt_zero h ρ he)

/-- Conditional headlines (Paper 3, directive A1 + A3 under the oracle layer). CONDITIONAL on the
cited `ReflectiveBridge δ` (WHLT Thm 11/43 + 18 + 20 + C3 + LEDGER_0 §5), which is not proven in
Lean: if the bridge holds, there is a same-oracle strategy `π` with semantic layer `S` such that
A1 (exact mixing at every rational level below every valid prefix) and A3 (bounded expected
non-tie count against `C_{1/2}`) both hold. -/
theorem conditional_headlines (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb : ReflectiveBridge δ) :
    ∃ (π : Policy (Fin 2) (Fin 2)) (S : ThresholdSemantics π),
    (∀ (s : History (Fin 2) (Fin 2)) (t : ℚ),
      matchingPenniesGame.historyMass (S.thr s t) s = 1 → 0 < t → t < 1 →
      ∃ h : History (Fin 2) (Fin 2), s <+: h ∧ (π h 1).toReal = t) ∧
    (∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame (S.thr [] (1 / 2)) π
        ({h | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) k [] ≤
      Real.log (1 / (S.wt [] (1 / 2)).toReal) * ((1 - δ) ^ 2 + 1 / (1 - δ) ^ 2) /
        ((1 - δ) / 2) ^ 2) := by
  obtain ⟨π, S, hS⟩ := hb
  exact ⟨π, S, oracle_conditional π S δ hδ0 hδ1 hS⟩

end GrainOfTruth.Games.OracleConditional
