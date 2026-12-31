import Library.GrainOfTruth.Paper3.MovingTarget

/-! Paper 3, Sections 3 and 4: the cap lemma with a better depth, and forced exact mixing at a history that can really arise.
It improves `det_cap_collapse` and `moving_target`: the depth is `(⌊4 log(1/w)/gap⌋ + 1) L` without the factor `2 m^L`,
and the history found is one that the opponent plays for sure and to which the prior gives evidence at least `w`. -/

namespace ExactMixing

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open GrainOfTruth.Games.DetCapCollapse GrainOfTruth.Games.DetCapCollapse.Proof
open GrainOfTruth.Games.ZeroSumGen GrainOfTruth.Games.ZeroSumGen.Proof
open GrainOfTruth.Games.MovingTarget
open RewardableZeroCounterGame

/-- `(⌊4 log(1/w)/gap⌋ + 1) L`. -/
noncomputable def depth (w : ℝ≥0∞) (gap : ℝ) (L : ℕ) : ℕ :=
  (Nat.floor (4 * Real.log (1 / w.toReal) / gap) + 1) * L

theorem cap (m n : ℕ) [NeZero m] [NeZero n] (G : RewardableZeroCounterGame m n)
    (floor : ℝ) (hf : ∀ b : Fin n, ∃ a : Fin m, floor ≤ (G.payoff a b : ℝ))
    (Index : Type) (P : FiniteSemimeasurePrior m n Index)
    (π : Policy (Fin m) (Fin n)) (opp : History (Fin m) (Fin n) → Fin n)
    (s : History (Fin m) (Fin n)) (c δ ε : ℝ) (w : ℝ≥0∞) (L : ℕ)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (hgap : ε < floor - c)
    (hd : 0 ≤ δ) (hd' : δ < 1) (hL : 0 < L) (hpow : δ ^ L ≤ ((floor - c) - ε) / 4)
    (hs : G.historyMass (ofPureOpponent (hardcodeOpp s opp)) s = 1)
    (hcap : ∀ u : History (Fin m) (Fin n), s <+: u →
        u.length < s.length + depth w (floor - c - ε) L →
        G.historyMass (ofPureOpponent (hardcodeOpp s opp)) u = 1 →
        ∑ a : Fin m, (π u a).toReal * (G.payoff a (opp u) : ℝ) ≤ c)
    (hw : 0 < w)
    (hdom : ∀ u : History (Fin m) (Fin n), s <+: u →
        u.length ≤ s.length + depth w (floor - c - ε) L →
        G.historyMass (ofPureOpponent (hardcodeOpp s opp)) u = 1 → w ≤ G.evidence P u) :
    ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
      s <+: h ∧ h.length < s.length + depth w (floor - c - ε) L ∧
      G.historyMass (ofPureOpponent (hardcodeOpp s opp)) h = 1 ∧
      G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h := by
  classical
  let move := hardcodeOpp s opp
  let ρ : Policy (Fin m) (Fin n) := fun u => PMF.pure (bestRow G hf (move u))
  let gap := floor - c - ε
  let C := Nat.floor (4 * Real.log (1 / w.toReal) / gap) + 1
  let B := s.length + C * L
  have hg : 0 < gap := by dsimp [gap]; linarith
  have hroot : InRegion G s move s := ⟨⟨[], by simp⟩, hs⟩
  have hdom' (h : History (Fin m) (Fin n)) (hh : InRegion G s move h) (hl : h.length ≤ B) :
      w ≤ G.evidence P h := hdom h hh.1 hl hh.2
  have he (h : History (Fin m) (Fin n)) (hh : InRegion G s move h) (hl : h.length ≤ B) :
      0 < G.evidence P h := hw.trans_le (hdom' h hh hl)
  have hstage (h : History (Fin m) (Fin n)) (hh : InRegion G s move h) (hl : h.length < B) :
      stage G move π h ≤ c := by
    have hmove : move h = opp h := dite_eq_right (not_lt_of_ge hh.1.length_le)
    simpa only [stage, avg, row, hmove] using hcap h hh.1 hl hh.2
  have hdepth : s.length < B := Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos _) hL)
  have hc : 0 ≤ c := by
    refine le_trans ?_ (hstage s hroot hdepth)
    unfold stage avg row
    apply Finset.sum_nonneg
    intro a _
    have ha : (0 : ℝ) ≤ (G.payoff a (move s) : ℝ) := by exact_mod_cast G.payoff_nonneg a (move s)
    exact mul_nonneg ENNReal.toReal_nonneg ha
  have hfl : floor ≤ 1 := floor_le_one hf
  have block (h : History (Fin m) (Fin n)) (hh : InRegion G s move h) (hl : h.length + L ≤ B)
      (hn : G.normalizedValue P ρ δ h ≤ G.normalizedValue P π δ h + ε) :
      gap / 4 ≤ loss G P move π L h ∨ gap / 4 ≤ loss G P move ρ L h := by
    by_contra! hb
    have hu := (window (c := c) (floor := floor) π hd hd' hm he L h hh hl).1 hstage
    have hlo := (window (c := c) (floor := floor) ρ hd hd' hm he L h hh hl).2
      (fun u _ _ => stage_best hf move u)
    have ht : (floor - c) * δ ^ L ≤ δ ^ L :=
      mul_le_of_le_one_left (pow_nonneg hd L) (by linarith)
    have hp : δ ^ L ≤ gap / 4 := hpow
    have h1 := hb.1
    have h2 := hb.2
    have : gap = floor - c - ε := rfl
    nlinarith only [hu, hlo, hn, h1, h2, ht, hp, this]
  by_contra! no
  have blocks (j : ℕ) (hj : j ≤ C) :
      ∃ h, InRegion G s move h ∧ h.length = s.length + j * L ∧
        Real.log (evidenceReal G P h) ≤ Real.log (evidenceReal G P s) - (j : ℝ) * (gap / 4) := by
    induction j with
    | zero => exact ⟨s, hroot, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨h, hh, hlen, hlog⟩ := ih (by omega)
      have hl : h.length + L ≤ B := by
        rw [hlen, Nat.add_assoc, ← Nat.succ_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right L hj) _
      have hn := no h ρ hh.1 (by change h.length < B; omega) hh.2
      have descend_block (σ : Policy (Fin m) (Fin n)) (hσ : gap / 4 ≤ loss G P move σ L h) :
          ∃ u, InRegion G s move u ∧ u.length = s.length + (j + 1) * L ∧
            Real.log (evidenceReal G P u) ≤
              Real.log (evidenceReal G P s) - ((j + 1 : ℕ) : ℝ) * (gap / 4) := by
        obtain ⟨u, hu, hul, hdrop⟩ := regional_descend σ he L h hh hl
        refine ⟨u, hu, by rw [hul, hlen, Nat.succ_mul, Nat.add_assoc], ?_⟩
        push_cast
        linarith
      rcases block h hh hl hn with hπ | hρ
      · exact descend_block π hπ
      · exact descend_block ρ hρ
  obtain ⟨h, hh, hlen, hlog⟩ := blocks C le_rfl
  have hwfinite := ne_top_of_le_ne_top (evidence_finite s) (hdom' s hroot hdepth.le)
  have hwreal := ENNReal.toReal_pos hw.ne' hwfinite
  have hlower : Real.log w.toReal ≤ Real.log (evidenceReal G P h) := Real.log_le_log hwreal
    (ENNReal.toReal_mono (evidence_finite h) (hdom' h hh hlen.le))
  have hrootlog : Real.log (evidenceReal G P s) ≤ 0 := by
    rw [← Real.log_one]
    exact Real.log_le_log (evidence_real_pos (he s hroot hdepth.le)) (evidence_real_le s)
  have hfloor : 4 * Real.log (1 / w.toReal) / gap < (C : ℝ) := by
    dsimp [C]
    push_cast
    exact Nat.lt_floor_add_one _
  have hstrict := (div_lt_iff₀ hg).mp hfloor
  rw [Real.log_div (by norm_num) hwreal.ne', Real.log_one] at hstrict
  nlinarith

/-- A prefix of a history that a deterministic opponent plays for sure is one too. -/
theorem mass_prefix {m n : ℕ} (G : RewardableZeroCounterGame m n) (move : History (Fin m) (Fin n) → Fin n)
    (u : History (Fin m) (Fin n)) (hu : G.historyMass (ofPureOpponent move) u = 1) :
    ∀ v, v <+: u → G.historyMass (ofPureOpponent move) v = 1 := by
  induction u using List.reverseRecOn with
  | nil => intro v hv; rw [List.prefix_nil.mp hv]; exact hu
  | append_singleton u r ih =>
    intro v hv
    rcases List.prefix_concat_iff.mp hv with rfl | hv
    · exact hu
    · refine ih ?_ v hv
      simp only [historyMass, List.reverseRecOn_concat, ofPureOpponent] at hu ⊢
      split_ifs at hu <;> simp_all

/-- The opponent `ν` replays the columns of `s`, and from then on it reads `π` with threshold `t`:
it plays `1` if `π` plays `1` with probability less than `t`, and `0` if with probability more than `t`. -/
def Reads (π : Policy (Fin 2) (Fin 2)) (t : History (Fin 2) (Fin 2) → ℝ) (s : History (Fin 2) (Fin 2))
    (ν : FiniteOpponentSemimeasure 2 2) : Prop :=
  (∀ (u : History (Fin 2) (Fin 2)) (h : u.length < s.length),
    ν.moveMass u (s.get ⟨u.length, h⟩).2.observation = 1) ∧
  ∀ u : History (Fin 2) (Fin 2), s.length ≤ u.length →
    ((π u 1).toReal < t u → ν.moveMass u 1 = 1) ∧ (t u < (π u 1).toReal → ν.moveMass u 0 = 1)

/-- As long as `π` has not hit the threshold, the reader does surely what the deterministic one does. -/
theorem reader_mass {π : Policy (Fin 2) (Fin 2)} {t : History (Fin 2) (Fin 2) → ℝ}
    {s : History (Fin 2) (Fin 2)} {ν : FiniteOpponentSemimeasure 2 2} (hν : Reads π t s ν)
    (u : History (Fin 2) (Fin 2))
    (hu : matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp s (targetOpp π t))) u = 1)
    (hne : ∀ v, v <+: u → s.length ≤ v.length → v.length < u.length → (π v 1).toReal ≠ t v) :
    matchingPenniesGame.historyMass ν u = 1 := by
  induction u using List.reverseRecOn with
  | nil => simp [historyMass]
  | append_singleton u r ih =>
    have hp := mass_prefix _ _ _ hu u (List.prefix_append u [r])
    have h1 := ih hp (fun v hv hs hl => hne v (hv.trans (List.prefix_append u [r])) hs
      (by rw [List.length_append]; omega))
    have hmove : ν.moveMass u (hardcodeOpp s (targetOpp π t) u) = 1 := by
      by_cases hl : u.length < s.length
      · simpa [hardcodeOpp, hl] using hν.1 u hl
      · have hn := hne u (List.prefix_append u [r]) (not_lt.mp hl) (by simp)
        rcases lt_or_gt_of_ne hn with h | h
        · simpa [hardcodeOpp, hl, targetOpp, h] using (hν.2 u (not_lt.mp hl)).1 h
        · simpa [hardcodeOpp, hl, targetOpp, not_lt.mpr h.le] using (hν.2 u (not_lt.mp hl)).2 h
    simp only [historyMass, List.reverseRecOn_concat] at hu h1 ⊢
    split_ifs at hu ⊢ with hr
    · rw [h1, one_mul]
      have : r.2.observation = hardcodeOpp s (targetOpp π t) u := by
        by_contra hb
        simp [ofPureOpponent, hb] at hu
      rw [this, hmove]
    · simp at hu

/-- Forced exact mixing with a moving threshold. The history is one that the opponent plays for sure, so it can arise. -/
theorem moving_threshold (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (π : Policy (Fin 2) (Fin 2))
    (s : History (Fin 2) (Fin 2)) (t : History (Fin 2) (Fin 2) → ℝ) (δ ε κ : ℝ) (L : ℕ) (i : Index)
    (hP : ∀ i, IsMeasureKernel (P.kernel i)) (hκ : 0 < κ)
    (ht : ∀ u, ε + κ ≤ t u ∧ t u ≤ 1 - ε - κ) (hδ : 0 ≤ δ) (hδ' : δ < 1) (hL : 0 < L) (hpow : δ ^ L ≤ κ / 4)
    (hopt : ∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.evidence P h →
      matchingPenniesGame.normalizedValue P ρ δ h ≤ matchingPenniesGame.normalizedValue P π δ h + ε)
    (hs : matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp s (targetOpp π t))) s = 1)
    (hi : 0 < P.weight i) (hν : Reads π t s (P.kernel i)) :
    ∃ h : History (Fin 2) (Fin 2), s <+: h ∧ h.length < s.length + depth (P.weight i) κ L ∧
      matchingPenniesGame.historyMass (P.kernel i) h = 1 ∧
      P.weight i ≤ matchingPenniesGame.evidence P h ∧ (π h 1).toReal = t h := by
  by_contra! no
  let move := hardcodeOpp s (targetOpp π t)
  let B := s.length + depth (P.weight i) κ L
  have hgap : 1 - (1 - ε - κ) - ε = κ := by ring
  have hev (u : History (Fin 2) (Fin 2)) (h : matchingPenniesGame.historyMass (P.kernel i) u = 1) :
      P.weight i ≤ matchingPenniesGame.evidence P u := by
    calc P.weight i = P.weight i * matchingPenniesGame.historyMass (P.kernel i) u := by rw [h, mul_one]
      _ ≤ _ := _root_.le_tsum (f := fun j => P.weight j * matchingPenniesGame.historyMass (P.kernel j) u) i
  have key (n : ℕ) : ∀ u : History (Fin 2) (Fin 2), u.length = n → s <+: u → u.length ≤ B →
      matchingPenniesGame.historyMass (ofPureOpponent move) u = 1 →
      matchingPenniesGame.historyMass (P.kernel i) u = 1 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u hn hsu hl hu
      refine reader_mass hν u hu fun v hv hsv hvu => ?_
      have hsv' : s <+: v := List.prefix_of_prefix_length_le hsu hv hsv
      have h1 := ih v.length (hn ▸ hvu) v rfl hsv' (hvu.le.trans hl) (mass_prefix _ _ _ hu v hv)
      exact no v hsv' (hvu.trans_le hl) h1 (hev v h1)
  have hcap (u : History (Fin 2) (Fin 2)) :
      ∑ a : Fin 2, (π u a).toReal * (matchingPenniesGame.payoff a (targetOpp π t u) : ℝ) ≤ 1 - ε - κ := by
    obtain ⟨hlower, hupper⟩ := ht u
    by_cases hlt : (π u 1).toReal < t u
    · simpa [targetOpp, hlt, Fin.sum_univ_two, matchingPenniesGame] using hlt.le.trans hupper
    · have hsum : (π u 0).toReal + (π u 1).toReal = 1 := by
        simpa only [Fin.sum_univ_two] using finite_policy_toReal_sum π u
      have hbound : (π u 0).toReal ≤ 1 - ε - κ := by linarith [le_of_not_gt hlt]
      simpa [targetOpp, hlt, Fin.sum_univ_two, matchingPenniesGame] using hbound
  obtain ⟨h, ρ, hsh, hl, hmass, hbetter⟩ :=
    cap 2 2 matchingPenniesGame 1 (fun b => ⟨b, by simp [matchingPenniesGame]⟩) Index P π (targetOpp π t)
      s (1 - ε - κ) δ ε (P.weight i) L hP (by linarith) hδ hδ' hL (by rw [hgap]; exact hpow) hs
      (fun u _ _ _ => hcap u) hi
      (by rw [hgap]; exact fun u hsu hu hmass => hev u (key _ u rfl hsu hu hmass))
  rw [hgap] at hl
  exact (not_lt_of_ge (hopt h ρ (hi.trans_le (hev h (key _ h rfl hsh hl.le hmass))))) hbetter

/-- Forced exact mixing at a fixed level. -/
theorem fixed_threshold (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (π : Policy (Fin 2) (Fin 2))
    (s : History (Fin 2) (Fin 2)) (t δ ε : ℝ) (L : ℕ) (i : Index)
    (hP : ∀ i, IsMeasureKernel (P.kernel i)) (ht : ε < t) (ht' : t < 1 - ε)
    (hδ : 0 ≤ δ) (hδ' : δ < 1) (hL : 0 < L) (hpow : δ ^ L ≤ (min t (1 - t) - ε) / 4)
    (hopt : ∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.evidence P h →
      matchingPenniesGame.normalizedValue P ρ δ h ≤ matchingPenniesGame.normalizedValue P π δ h + ε)
    (hs : matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp s (targetOpp π fun _ => t))) s = 1)
    (hi : 0 < P.weight i) (hν : Reads π (fun _ => t) s (P.kernel i)) :
    ∃ h : History (Fin 2) (Fin 2), s <+: h ∧
      h.length < s.length + depth (P.weight i) (min t (1 - t) - ε) L ∧
      matchingPenniesGame.historyMass (P.kernel i) h = 1 ∧
      P.weight i ≤ matchingPenniesGame.evidence P h ∧ (π h 1).toReal = t :=
  moving_threshold Index P π s (fun _ => t) δ ε (min t (1 - t) - ε) L i hP
    (by have : ε < min t (1 - t) := lt_min ht (by linarith); linarith)
    (fun _ => ⟨by linarith [min_le_left t (1 - t)], by linarith [min_le_right t (1 - t)]⟩)
    hδ hδ' hL hpow hopt hs hi hν

/-- The rewards written down in `s` are those of the game. -/
def Fits (s : History (Fin 2) (Fin 2)) : Prop :=
  ∀ r ∈ s, r.2.reward = (matchingPenniesGame.percept r.1 r.2.observation).reward

theorem replay_mass (o : History (Fin 2) (Fin 2) → Fin 2) (s : History (Fin 2) (Fin 2)) (hs : Fits s) :
    matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp s o)) s = 1 := by
  suffices ∀ u, u <+: s → matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp s o)) u = 1 from
    this s List.prefix_rfl
  intro u
  induction u using List.reverseRecOn with
  | nil => intro _; simp [historyMass]
  | append_singleton v r ih =>
    intro hu
    have hv := ih ((List.prefix_append v [r]).trans hu)
    have hr : r ∈ s := hu.subset (by simp)
    have hl : v.length < s.length := by simpa using hu.length_le
    have hget : s[v.length] = r := by
      obtain ⟨x, rfl⟩ := hu
      simp
    simp only [historyMass, List.reverseRecOn_concat] at hv ⊢
    rw [hv, ite_eq_left (hs r hr), one_mul]
    simp [ofPureOpponent, hardcodeOpp, hl, hget]

/-- If the prior contains a reader for every rational threshold and every past, then every rational level between
`ε` and `1 - ε` is hit after every past, at arbitrarily long histories. -/
theorem every_level (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (π : Policy (Fin 2) (Fin 2))
    (δ ε : ℝ) (hP : ∀ i, IsMeasureKernel (P.kernel i)) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hopt : ∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.evidence P h →
      matchingPenniesGame.normalizedValue P ρ δ h ≤ matchingPenniesGame.normalizedValue P π δ h + ε)
    (hread : ∀ (s : History (Fin 2) (Fin 2)) (t : ℚ), Fits s → ε < t → (t : ℝ) < 1 - ε →
      ∃ i, 0 < P.weight i ∧ Reads π (fun _ => (t : ℝ)) s (P.kernel i))
    (s : History (Fin 2) (Fin 2)) (hs : Fits s) (t : ℚ) (ht : ε < t) (ht' : (t : ℝ) < 1 - ε) (n : ℕ) :
    ∃ h : History (Fin 2) (Fin 2), s <+: h ∧ n ≤ h.length ∧ 0 < matchingPenniesGame.evidence P h ∧
      (π h 1).toReal = t := by
  let s' := s ++ List.replicate n ((0 : Fin 2), matchingPenniesGame.percept 0 0)
  have hs' : Fits s' := by
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact hs r h
    · rw [(List.mem_replicate.mp h).2]
      rfl
  obtain ⟨i, hi, hν⟩ := hread s' t hs' ht ht'
  have hg : 0 < (min (t : ℝ) (1 - t) - ε) / 4 := by
    have : ε < min (t : ℝ) (1 - t) := lt_min ht (by linarith)
    linarith
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hg hδ'
  have hpow : δ ^ (L + 1) ≤ (min (t : ℝ) (1 - t) - ε) / 4 :=
    (pow_le_pow_of_le_one hδ hδ'.le (Nat.le_succ L)).trans hL.le
  obtain ⟨h, hh, -, -, he, hp⟩ := fixed_threshold Index P π s' t δ ε (L + 1) i hP ht ht' hδ hδ' (Nat.succ_pos L) hpow hopt
    (replay_mass _ s' hs') hi hν
  exact ⟨h, (List.prefix_append s _).trans hh, by
    have := hh.length_le
    simp only [s', List.length_append, List.length_replicate] at this
    omega, hi.trans_le he, hp⟩

/-- So no finite set contains the probabilities with which `π` plays `1` after `s`. -/
theorem no_finite_set (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (π : Policy (Fin 2) (Fin 2))
    (δ ε : ℝ) (hP : ∀ i, IsMeasureKernel (P.kernel i)) (hδ : 0 ≤ δ) (hδ' : δ < 1) (hε : ε < 1 / 2)
    (hopt : ∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.evidence P h →
      matchingPenniesGame.normalizedValue P ρ δ h ≤ matchingPenniesGame.normalizedValue P π δ h + ε)
    (hread : ∀ (s : History (Fin 2) (Fin 2)) (t : ℚ), Fits s → ε < t → (t : ℝ) < 1 - ε →
      ∃ i, 0 < P.weight i ∧ Reads π (fun _ => (t : ℝ)) s (P.kernel i))
    (s : History (Fin 2) (Fin 2)) (hs : Fits s) :
    {x : ℝ | ∃ h : History (Fin 2) (Fin 2), s <+: h ∧ (π h 1).toReal = x}.Infinite := by
  obtain ⟨c, hc, hc'⟩ := exists_rat_btwn (show ε < 1 - ε by linarith)
  obtain ⟨d, hd, hd'⟩ := exists_rat_btwn hc'
  refine ((Set.Ioo_infinite (Rat.cast_lt.mp hd)).image (Rat.cast_injective (α := ℝ)).injOn).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  have h1 : (c : ℝ) < t := Rat.cast_lt.mpr ht.1
  have h2 : (t : ℝ) < d := Rat.cast_lt.mpr ht.2
  obtain ⟨h, hh, -, -, hp⟩ := every_level Index P π δ ε hP hδ hδ' hopt hread s hs t
    (hc.trans h1) (h2.trans hd') 0
  exact ⟨h, hh, hp⟩

end ExactMixing

#print axioms ExactMixing.moving_threshold
#print axioms ExactMixing.fixed_threshold
#print axioms ExactMixing.every_level
#print axioms ExactMixing.no_finite_set
