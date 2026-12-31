import Library.GrainOfTruth.Paper3.DetCapCollapse
import Library.GrainOfTruth.Paper3.MatchingPenniesDiscountCountability

/-! Packaged from `Library/got-batch21/A1FORCE/root.lean` (proof verbatim; only namespaced and the
headline `target` renamed to `forced_mixing`). Paper 3 directive A1 main theorem (abstract measure form). -/

namespace GrainOfTruth.Games.ForcedMixing

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open GrainOfTruth.Games.DetCapCollapse

/-- Deterministic part of the threshold-`t` opponent `C_t` against the row policy `π` in matching
pennies (row reward `1[a = b]`): column `1` if `π(1|u) < t`, column `0` otherwise. At a tie
`π(1|u) = t` the reflective oracle may randomize; this pure version breaks ties to `0`, and A1 only
ever uses it on tie-free histories. -/
noncomputable def thresholdOpp (π : Policy (Fin 2) (Fin 2)) (t : ℝ) :
    History (Fin 2) (Fin 2) → Fin 2 :=
  fun u => if (π u 1).toReal < t then 1 else 0

/-- `A1FORCE` (Paper 3, directive A1, abstract measure form). Matching pennies, measure prior `P`,
row policy `π` that is GLOBALLY `ε`-Bayes-optimal under `P` (at every positive-evidence history,
on or off `π`'s path), a valid (reward-consistent) prefix `s`, and a level `t` with `ε < t < 1 − ε`.
Suppose `P` gives evidence `≥ w > 0` to every history `u ⊒ s` (depth `≤ |s| + N`) that is consistent
with the threshold-`t` opponent hard-coded on `s` and along which `π` has not tied (`π(1|v) ≠ t` for
every strict prefix `v ⊒ s` of `u`) — the measure-level content of "the program `C_t^s` is in the
prior with weight `w`" (LEDGER_0 §5). Then some extension `h ⊒ s` of depth `< |s| + N` has
`π(1|h) = t` EXACTLY, with the explicit search depth `N = detcapDepth 2 w 1 (max t (1−t)) ε L`.
(`1 − max t (1−t) = min t (1−t)`, so the gap is `min(t, 1−t) − ε`.) -/
def A1ForceStatement : Prop :=
  ∀ (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (π : Policy (Fin 2) (Fin 2))
    (s : History (Fin 2) (Fin 2)) (t δ ε : ℝ) (w : ℝ≥0∞) (L : ℕ),
    (∀ i, IsMeasureKernel (P.kernel i)) →
    0 ≤ ε → ε < t → t < 1 - ε →
    0 ≤ δ → δ < 1 → 0 < L → δ ^ L ≤ ((1 - max t (1 - t)) - ε) / 4 →
    -- global ε-optimality of π under P
    (∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.evidence P h →
      matchingPenniesGame.normalizedValue P ρ δ h ≤
        matchingPenniesGame.normalizedValue P π δ h + ε) →
    -- (H0) s is a valid (reward-consistent) prefix
    matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp s (thresholdOpp π t))) s = 1 →
    -- dominance of the hard-coded threshold opponent along tie-free region histories
    0 < w →
    (∀ u : History (Fin 2) (Fin 2), s <+: u →
        u.length ≤ s.length + detcapDepth 2 w 1 (max t (1 - t)) ε L →
        matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp s (thresholdOpp π t))) u = 1 →
        (∀ v : History (Fin 2) (Fin 2), s <+: v → v <+: u → v.length < u.length →
          (π v 1).toReal ≠ t) →
        w ≤ matchingPenniesGame.evidence P u) →
    ∃ h : History (Fin 2) (Fin 2), s <+: h ∧
      h.length < s.length + detcapDepth 2 w 1 (max t (1 - t)) ε L ∧ (π h 1).toReal = t

theorem forced_mixing : A1ForceStatement := by
  intro Index P π s t δ ε w L hmeas hε hlow hhigh hδ hδ' hL htail hopt hvalid hw hdom
  by_contra hno
  have hne (u : History (Fin 2) (Fin 2)) (hsu : s <+: u)
      (hu : u.length < s.length + detcapDepth 2 w 1 (max t (1 - t)) ε L) :
      (π u 1).toReal ≠ t :=
    fun ht => hno ⟨u, hsu, hu, ht⟩
  have hgap : ε < 1 - max t (1 - t) := by
    have hmax : max t (1 - t) < 1 - ε := max_lt_iff.mpr ⟨hhigh, by linarith⟩
    linarith
  have hfloor (b : Fin 2) : ∃ a : Fin 2, 1 ≤ (matchingPenniesGame.payoff a b : ℝ) :=
    ⟨b, by simp [matchingPenniesGame]⟩
  have hcap (u : History (Fin 2) (Fin 2)) (hsu : s <+: u)
      (hu : u.length < s.length + detcapDepth 2 w 1 (max t (1 - t)) ε L) :
      ∑ a : Fin 2, (π u a).toReal * (matchingPenniesGame.payoff a (thresholdOpp π t u) : ℝ)
        ≤ max t (1 - t) := by
    by_cases hlt : (π u 1).toReal < t
    · simpa [thresholdOpp, hlt, Fin.sum_univ_two, matchingPenniesGame] using
        hlt.le.trans (le_max_left t (1 - t))
    · have hgt : t < (π u 1).toReal := lt_of_le_of_ne (le_of_not_gt hlt) (hne u hsu hu).symm
      have hsum : (π u 0).toReal + (π u 1).toReal = 1 := by
        have hmass : π u 0 + π u 1 = 1 := by
          simpa [tsum_fintype, Fin.sum_univ_two] using (π u).tsum_coe
        rw [← ENNReal.toReal_add (PMF.apply_ne_top (π u) 0) (PMF.apply_ne_top (π u) 1),
          hmass, ENNReal.toReal_one]
      have hbound : (π u 0).toReal ≤ 1 - t := by linarith
      simpa [thresholdOpp, hlt, Fin.sum_univ_two, matchingPenniesGame] using
        hbound.trans (le_max_right t (1 - t))
  obtain ⟨h, ρ, _, _, he, hbetter⟩ :=
    det_cap_collapse 2 2 matchingPenniesGame 1 hfloor Index P π (thresholdOpp π t)
      s (max t (1 - t)) δ ε w L hmeas (hε.trans_lt hgap) hε hgap hδ hδ' hL htail hvalid
      (fun u hsu hu _ => hcap u hsu hu) hw
      (fun u hsu hu hmass => hdom u hsu hu hmass
        (fun v hsv _ hv => hne v hsv (hv.trans_le hu)))
  exact (not_lt_of_ge (hopt h ρ he)) hbetter

end GrainOfTruth.Games.ForcedMixing
