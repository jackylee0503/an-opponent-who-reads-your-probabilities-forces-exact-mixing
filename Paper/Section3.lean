import Paper.Section2

/-! # Section 3. Surprise, and why programs fail -/

namespace Paper

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games GrainOfTruth.Games.Finite
open GrainOfTruth.Games.MatchingPenniesDiscountCountability (matchingPenniesGame)
open ExactMixing (Fits depth)
open DetCapCollapse (hardcodeOpp)

/-- The history `h` follows the deterministic opponent `o`. -/
abbrev Follows (o : Hist → Fin 2) (h : Hist) : Prop := prob (ofPureOpponent o) h = 1

theorem fits_of_follows (o : Hist → Fin 2) (s : Hist) (hs : Follows o s) : Fits s := by
  induction s using List.reverseRecOn with
  | nil => intro r hr; simp at hr
  | append_singleton v r ih =>
    have hv := ExactMixing.mass_prefix matchingPenniesGame o _ hs v (List.prefix_append v [r])
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ih hv x h
    · rw [List.mem_singleton.mp h]
      by_contra hne
      simp [Follows, prob, RewardableZeroCounterGame.historyMass, hne] at hs

/-- After a past `s` that follows `o`, it makes no difference if the opponent's actions in `s` are fixed in advance. -/
theorem follows_iff (o : Hist → Fin 2) (s : Hist) (hs : Follows o s) (u : Hist) (hu : s <+: u) :
    prob (ofPureOpponent (hardcodeOpp s o)) u = prob (ofPureOpponent o) u := by
  induction u using List.reverseRecOn with
  | nil => simp [prob, RewardableZeroCounterGame.historyMass]
  | append_singleton v r ih =>
    rcases List.prefix_concat_iff.mp hu with rfl | hv
    · exact (ExactMixing.replay_mass o _ (fits_of_follows o _ hs)).trans hs.symm
    · have he : hardcodeOpp s o v = o v := by simp [hardcodeOpp, Nat.not_lt.mpr hv.length_le]
      have := ih hv
      simp only [prob, RewardableZeroCounterGame.historyMass, List.reverseRecOn_concat, ofPureOpponent] at this ⊢
      rw [this, he]

/-- **Lemma 3.1.** `depth w g L` is `(⌊4 log(1/w) / g⌋ + 1) L`. For all finite games in which the learner has a good answer to
every action of the opponent, see `ExactMixing.cap`. -/
theorem lemma_3_1 {Index : Type} (P : Prior Index) (hP : Proper P) (π : Strategy) (o : Hist → Fin 2) (s : Hist)
    (hs : Follows o s) (δ ε γ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1) (hg : 0 < 1 - γ - ε) (L : ℕ) (hL : 0 < L)
    (hpow : δ ^ L ≤ (1 - γ - ε) / 4) (w : ℝ≥0∞) (hw : 0 < w)
    (i : ∀ h, s <+: h → Follows o h → h.length < s.length + depth w (1 - γ - ε) L → (π h (o h)).toReal ≤ γ)
    (ii : ∀ h, s <+: h → Follows o h → h.length ≤ s.length + depth w (1 - γ - ε) L → w ≤ belief P h) :
    ∃ h, s <+: h ∧ Follows o h ∧ h.length < s.length + depth w (1 - γ - ε) L ∧
      ∃ ρ : Strategy, value P π δ h + ε < value P ρ δ h := by
  obtain ⟨h, ρ, hsh, hl, hm, hb⟩ := ExactMixing.cap 2 2 matchingPenniesGame 1
    (fun b => ⟨b, by simp [matchingPenniesGame]⟩) Index P π o s γ δ ε w L hP (by linarith) hδ hδ' hL hpow
    ((follows_iff o s hs s List.prefix_rfl).trans hs)
    (fun u hu hl hm => by
      have := i u hu ((follows_iff o s hs u hu).symm.trans hm) hl
      generalize o u = c at this ⊢
      fin_cases c <;> simpa [Fin.sum_univ_two, matchingPenniesGame] using this)
    hw (fun u hu hl hm => ii u hu ((follows_iff o s hs u hu).symm.trans hm) hl)
  exact ⟨h, hsh, (follows_iff o s hs h hsh).symm.trans hm, hl, ρ, hb⟩

end Paper
