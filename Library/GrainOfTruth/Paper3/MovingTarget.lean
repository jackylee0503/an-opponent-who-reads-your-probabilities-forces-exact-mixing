import Library.GrainOfTruth.Paper3.DetCapCollapse
import Library.GrainOfTruth.Paper3.MatchingPenniesDiscountCountability

/-! Packaged from `Library/got-batch22/A2TARGET/root.lean` (proof verbatim; only namespaced and the
headline `target` renamed to `moving_target`). Paper 3 directive A2 (abstract measure form). -/

namespace GrainOfTruth.Games.MovingTarget

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open GrainOfTruth.Games.DetCapCollapse

/-- Deterministic part of the moving-target threshold opponent `C_{t(·)}` against the row policy
`π` in matching pennies (row reward `1[a = b]`): column `1` if `π(1|u) < t(u)`, column `0`
otherwise. At a tie `π(1|u) = t(u)` the oracle may randomize; this pure version breaks ties to `0`
and A2 only uses it on tie-free histories. -/
noncomputable def targetOpp (π : Policy (Fin 2) (Fin 2)) (t : History (Fin 2) (Fin 2) → ℝ) :
    History (Fin 2) (Fin 2) → Fin 2 :=
  fun u => if (π u 1).toReal < t u then 1 else 0

/-- `A2TARGET` (Paper 3, directive A2, abstract measure form). Matching pennies, measure prior `P`,
row policy `π` GLOBALLY `ε`-Bayes-optimal under `P`, a valid prefix `s`, a margin `κ > 0` and a
history-dependent target `t(h) ∈ [ε + κ, 1 − ε − κ]`. Suppose `P` gives evidence `≥ w > 0` to every
history `u ⊒ s` (depth `≤ |s| + N`) consistent with the target opponent hard-coded on `s` and along
which `π` has not hit the target (`π(1|v) ≠ t(v)` for every strict prefix `v ⊒ s` of `u`). Then some
`h ⊒ s` of depth `< |s| + N` has `π(1|h) = t(h)` EXACTLY, with `N = detcapDepth 2 w 1 (1 − ε − κ) ε L`
(gap `κ`). (No claim of simultaneous hits on one path.) -/
def A2TargetStatement : Prop :=
  ∀ (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (π : Policy (Fin 2) (Fin 2))
    (s : History (Fin 2) (Fin 2)) (t : History (Fin 2) (Fin 2) → ℝ) (δ ε κ : ℝ) (w : ℝ≥0∞)
    (L : ℕ),
    (∀ i, IsMeasureKernel (P.kernel i)) →
    0 ≤ ε → 0 < κ → (∀ u, ε + κ ≤ t u ∧ t u ≤ 1 - ε - κ) →
    0 ≤ δ → δ < 1 → 0 < L → δ ^ L ≤ κ / 4 →
    -- global ε-optimality of π under P
    (∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.evidence P h →
      matchingPenniesGame.normalizedValue P ρ δ h ≤
        matchingPenniesGame.normalizedValue P π δ h + ε) →
    -- (H0) s is a valid (reward-consistent) prefix
    matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp s (targetOpp π t))) s = 1 →
    -- dominance of the hard-coded target opponent along target-free region histories
    0 < w →
    (∀ u : History (Fin 2) (Fin 2), s <+: u →
        u.length ≤ s.length + detcapDepth 2 w 1 (1 - ε - κ) ε L →
        matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp s (targetOpp π t))) u = 1 →
        (∀ v : History (Fin 2) (Fin 2), s <+: v → v <+: u → v.length < u.length →
          (π v 1).toReal ≠ t v) →
        w ≤ matchingPenniesGame.evidence P u) →
    ∃ h : History (Fin 2) (Fin 2), s <+: h ∧
      h.length < s.length + detcapDepth 2 w 1 (1 - ε - κ) ε L ∧ (π h 1).toReal = t h

theorem moving_target : A2TargetStatement := by
  intro Index P π s t δ ε κ w L hmeas hε hκ htarget hδ hδ' hL htail hopt hvalid hw hdom
  by_contra hno
  have hgap : ε < 1 - (1 - ε - κ) := by linarith
  have hgap_eq : 1 - (1 - ε - κ) - ε = κ := by ring
  have hfloor (b : Fin 2) : ∃ a : Fin 2, 1 ≤ (matchingPenniesGame.payoff a b : ℝ) :=
    ⟨b, by simp [matchingPenniesGame]⟩
  have hcap (u : History (Fin 2) (Fin 2)) :
      ∑ a : Fin 2, (π u a).toReal * (matchingPenniesGame.payoff a (targetOpp π t u) : ℝ)
        ≤ 1 - ε - κ := by
    obtain ⟨hlower, hupper⟩ := htarget u
    by_cases hlt : (π u 1).toReal < t u
    · simpa [targetOpp, hlt, Fin.sum_univ_two, matchingPenniesGame] using hlt.le.trans hupper
    · have hsum : (π u 0).toReal + (π u 1).toReal = 1 := by
        simpa only [Fin.sum_univ_two] using finite_policy_toReal_sum π u
      have hbound : (π u 0).toReal ≤ 1 - ε - κ := by
        have hge := le_of_not_gt hlt
        linarith
      simpa [targetOpp, hlt, Fin.sum_univ_two, matchingPenniesGame] using hbound
  obtain ⟨h, ρ, _, _, he, hbetter⟩ :=
    det_cap_collapse 2 2 matchingPenniesGame 1 hfloor Index P π (targetOpp π t)
      s (1 - ε - κ) δ ε w L hmeas (hε.trans_lt hgap) hε hgap hδ hδ' hL
      (by rw [hgap_eq]; exact htail) hvalid (fun u _ _ _ => hcap u) hw
      (fun u hsu hu hmass => hdom u hsu hu hmass
        (fun v hsv _ hv hhit => hno ⟨v, hsv, hv.trans_le hu, hhit⟩))
  exact (not_lt_of_ge (hopt h ρ he)) hbetter

end GrainOfTruth.Games.MovingTarget
