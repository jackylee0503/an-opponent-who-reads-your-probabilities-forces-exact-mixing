import Paper.Section3

/-! # Section 4. Exact mixing -/

namespace Paper

open scoped ENNReal
open ExactMixing (Fits Reads depth)

/-- **Theorem 4.1.** The threshold may change from history to history. The reader is the opponent `i` of the prior. -/
theorem theorem_4_1 {Index : Type} (P : Prior Index) (hP : Proper P) (π : Strategy) (δ ε g : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hg : 0 < g) (hopt : EpsOptimal P δ ε π) (t : Hist → ℝ) (ht : ∀ h, ε + g ≤ t h ∧ t h ≤ 1 - ε - g)
    (s : Hist) (hs : Fits s) (i : Index) (hi : 0 < P.weight i) (hν : Reads π t s (P.kernel i))
    (L : ℕ) (hL : 0 < L) (hpow : δ ^ L ≤ g / 4) :
    ∃ h, s <+: h ∧ (π h 1).toReal = t h ∧ h.length < s.length + depth (P.weight i) g L ∧
      prob (P.kernel i) h = 1 ∧ P.weight i ≤ belief P h := by
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := ExactMixing.moving_threshold Index P π s t δ ε g L i hP hg ht hδ hδ' hL hpow hopt
    (ExactMixing.replay_mass _ s hs) hi hν
  exact ⟨h, h1, h5, h2, h3, h4⟩

end Paper
