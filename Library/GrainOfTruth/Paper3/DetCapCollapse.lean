import Library.GrainOfTruth.Paper1.Games.FiniteGames
import Library.GrainOfTruth.Paper2.H4MeasurePrior
import Library.GrainOfTruth.Paper3.ApproxBoundary
import Library.GrainOfTruth.Paper3.ZeroSumGen

/-! Packaged from `Library/got-batch16/DETCAP/root.lean` (proof verbatim; only namespaced and the
headline `target` renamed to `det_cap_collapse`). Paper 3 directive. -/

namespace GrainOfTruth.Games.DetCapCollapse

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ApproxBoundary
open GrainOfTruth.Games.ZeroSumGen

/-- `opp` with the column moves of `s` hard-coded on every history shorter than `s`. -/
noncomputable def hardcodeOpp {m n : ℕ} (s : History (Fin m) (Fin n))
    (opp : History (Fin m) (Fin n) → Fin n) : History (Fin m) (Fin n) → Fin n :=
  fun u => if h : u.length < s.length then (s.get ⟨u.length, h⟩).2.observation else opp u

/-- Search depth `N = (⌊log(1/w) / ((floor - c - ε) / (8 m^L))⌋ + 1) * L` of Paper 3 Thm 5.1(b),
with the stage cap replaced by an arbitrary deterministic cap `c`. -/
noncomputable def detcapDepth (m : ℕ) (w : ℝ≥0∞) (floor c ε : ℝ) (L : ℕ) : ℕ :=
  (Nat.floor (Real.log (1 / w.toReal) / (((floor - c) - ε) / (8 * (m : ℝ) ^ L))) + 1) * L

/-- `DETCAP` (Paper 3, directive A1 core lemma): regional deterministic-cap collapse.
Let `s` be a reward-consistent history (H0). Suppose that on the region of histories `u ⊒ s` of
depth `< |s| + N` that are consistent with the hard-coded pure opponent `hardcodeOpp s opp`,
`π`'s expected stage payoff against `opp u` is at most `c` (H2), and that the measure prior `P`
gives evidence `≥ w` to every such consistent `u` of depth `≤ |s| + N` (H3). If
`0 ≤ ε < floor - c` and `δ ^ L ≤ (floor - c - ε) / 4`, then within the region there is a
positive-evidence history `h ⊒ s` at which some deviation beats `π` by strictly more than `ε`.
At `s = []`, `opp = stageExploiter G π`, `c = G.stageCap` this recovers `ZeroSumGen` Part 1b. -/
def DetCapStatement : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (G : RewardableZeroCounterGame m n)
    (floor : ℝ) (_hf : ∀ b : Fin n, ∃ a : Fin m, floor ≤ (G.payoff a b : ℝ))
    (Index : Type) (P : FiniteSemimeasurePrior m n Index)
    (π : Policy (Fin m) (Fin n)) (opp : History (Fin m) (Fin n) → Fin n)
    (s : History (Fin m) (Fin n)) (c δ ε : ℝ) (w : ℝ≥0∞) (L : ℕ),
    (∀ i, IsMeasureKernel (P.kernel i)) →
    0 < floor - c → 0 ≤ ε → ε < floor - c →
    0 ≤ δ → δ < 1 → 0 < L → δ ^ L ≤ ((floor - c) - ε) / 4 →
    -- (H0) `s` is consistent with its own hard-coded columns, i.e. reward-consistent
    G.historyMass (ofPureOpponent (hardcodeOpp s opp)) s = 1 →
    -- (H2) regional cap on consistent histories
    (∀ u : History (Fin m) (Fin n), s <+: u →
        u.length < s.length + detcapDepth m w floor c ε L →
        G.historyMass (ofPureOpponent (hardcodeOpp s opp)) u = 1 →
        ∑ a : Fin m, (π u a).toReal * (G.payoff a (opp u) : ℝ) ≤ c) →
    -- (H3) regional dominance of the hard-coded opponent
    0 < w →
    (∀ u : History (Fin m) (Fin n), s <+: u →
        u.length ≤ s.length + detcapDepth m w floor c ε L →
        G.historyMass (ofPureOpponent (hardcodeOpp s opp)) u = 1 → w ≤ G.evidence P u) →
    ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
      s <+: h ∧ h.length < s.length + detcapDepth m w floor c ε L ∧
      0 < G.evidence P h ∧
      G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h

namespace Proof

open GrainOfTruth.Games.ZeroSumGen.Proof
open RewardableZeroCounterGame

variable {m n : ℕ} {I : Type}
local notation "Hist" => History (Fin m) (Fin n)
local notation "Pol" => Policy (Fin m) (Fin n)

variable {G : RewardableZeroCounterGame m n} {P : FiniteSemimeasurePrior m n I}

/-- Histories extending the root on which the pure opponent has mass one. -/
def InRegion (G : RewardableZeroCounterGame m n) (s : Hist) (opp : Hist → Fin n)
    (h : Hist) : Prop := s <+: h ∧ Good G opp h

theorem child_region {s h : Hist} {opp : Hist → Fin n}
    (hh : InRegion G s opp h) (a : Fin m) :
    InRegion G s opp (finiteChild G h a (opp h)) := by
  obtain ⟨hp, hg⟩ := hh
  refine ⟨hp.trans ?_, good_step hg a⟩
  exact ⟨[(a, G.percept a (opp h))], rfl⟩

theorem child_length (h : Hist) (a : Fin m) (b : Fin n) :
    (finiteChild G h a b).length = h.length + 1 := by simp [finiteChild]

theorem window [NeZero m] [NeZero n] {s : Hist} {opp : Hist → Fin n} {B : ℕ} (ρ : Pol) {δ c floor : ℝ}
    (hd : 0 ≤ δ) (hd' : δ < 1) (hm : ∀ i, IsMeasureKernel (P.kernel i))
    (he : ∀ h, InRegion G s opp h → h.length ≤ B → 0 < G.evidence P h)
    (k : ℕ) (h : Hist) (hh : InRegion G s opp h) (hk : h.length + k ≤ B) :
    ((∀ u, InRegion G s opp u → u.length < B → stage G opp ρ u ≤ c) →
      G.normalizedValue P ρ δ h ≤ c * (1 - δ ^ k) + δ ^ k + loss G P opp ρ k h) ∧
    ((∀ u, InRegion G s opp u → u.length < B → floor ≤ stage G opp ρ u) →
      floor * (1 - δ ^ k) - loss G P opp ρ k h ≤ G.normalizedValue P ρ δ h) := by
  induction k generalizing h with
  | zero =>
    simpa [loss] using ⟨fun _ => (normalized_bounds ρ hd hd' h).2,
      fun _ => (normalized_bounds ρ hd hd' h).1⟩
  | succ k ih =>
    let next (a : Fin m) := finiteChild G h a (opp h)
    have hnext (a : Fin m) : (next a).length + k ≤ B := by
      dsimp [next]
      rw [child_length]
      omega
    have H := pure_bellman ρ hd hd' hm h (he h hh (by omega)) (opp h)
    change ((1 - δ) * stage G opp ρ h +
        δ * avg (row ρ h) (fun a => G.normalizedValue P ρ δ (next a))) -
        (1 - G.predictReal P h (opp h)) ≤ G.normalizedValue P ρ δ h ∧
      G.normalizedValue P ρ δ h ≤ (1 - δ) * stage G opp ρ h +
        δ * avg (row ρ h) (fun a => G.normalizedValue P ρ δ (next a)) +
        (1 - G.predictReal P h (opp h)) at H
    have Hloss : 0 ≤ avg (row ρ h) (fun a => loss G P opp ρ k (next a)) :=
      Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (loss_nonneg ρ k _)
    constructor
    · intro hs
      have Hc := avg_mono (p := row ρ h) (fun _ => ENNReal.toReal_nonneg)
        (fun a _ => (ih (next a) (child_region hh a) (hnext a)).1 hs)
      rw [avg_add, avg_const (row_sum ρ h)] at Hc
      rw [loss, pow_succ]
      change _ ≤ c * (1 - δ ^ k * δ) + δ ^ k * δ +
        (1 - G.predictReal P h (opp h) + avg (row ρ h) (fun a => loss G P opp ρ k (next a)))
      nlinarith only [H.2, mul_le_mul_of_nonneg_left Hc hd,
        mul_le_mul_of_nonneg_left (hs h hh (by omega)) (sub_nonneg.mpr hd'.le),
        mul_le_mul_of_nonneg_right hd'.le Hloss]
    · intro hs
      have Hc := avg_mono (p := row ρ h) (fun _ => ENNReal.toReal_nonneg)
        (fun a _ => (ih (next a) (child_region hh a) (hnext a)).2 hs)
      rw [avg_sub, avg_const (row_sum ρ h)] at Hc
      rw [loss, pow_succ]
      change floor * (1 - δ ^ k * δ) -
        (1 - G.predictReal P h (opp h) + avg (row ρ h) (fun a => loss G P opp ρ k (next a))) ≤ _
      nlinarith only [H.1, mul_le_mul_of_nonneg_left Hc hd,
        mul_le_mul_of_nonneg_left (hs h hh (by omega)) (sub_nonneg.mpr hd'.le),
        mul_le_mul_of_nonneg_right hd'.le Hloss]

theorem regional_log_step {h : Hist} (a : Fin m) (b : Fin n)
    (he : 0 < G.evidence P h) (he' : 0 < G.evidence P (finiteChild G h a b)) :
    Real.log (evidenceReal G P (finiteChild G h a b)) + (1 - G.predictReal P h b) ≤
      Real.log (evidenceReal G P h) := by
  have H := (finite_evidence_step G P h a).1 b
  have hparent := evidence_real_pos he
  have hchild := evidence_real_pos he'
  have hq : 0 < G.predictReal P h b := by
    by_contra! hle
    rw [← H] at hchild
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hparent.le hle)) hchild
  rw [← H, Real.log_mul hparent.ne' hq.ne']
  linarith [Real.log_le_sub_one_of_pos hq]

theorem regional_descend {s : Hist} {opp : Hist → Fin n} {B : ℕ} (ρ : Pol)
    (he : ∀ h, InRegion G s opp h → h.length ≤ B → 0 < G.evidence P h)
    (k : ℕ) (h : Hist) (hh : InRegion G s opp h) (hk : h.length + k ≤ B) :
    ∃ u : Hist, InRegion G s opp u ∧ u.length = h.length + k ∧
      Real.log (evidenceReal G P u) + loss G P opp ρ k h ≤
        Real.log (evidenceReal G P h) := by
  induction k generalizing h with
  | zero => exact ⟨h, hh, by simp, by simp [loss]⟩
  | succ k ih =>
    obtain ⟨a, _, hmax⟩ := avg_witness (row ρ h)
      (fun a => loss G P opp ρ k (finiteChild G h a (opp h)))
      (fun _ => ENNReal.toReal_nonneg) (row_sum ρ h)
    let next := finiteChild G h a (opp h)
    have hn : InRegion G s opp next := child_region hh a
    have hlen : next.length = h.length + 1 := child_length h a (opp h)
    obtain ⟨u, hu, hul, H⟩ := ih next hn (by omega)
    refine ⟨u, hu, by omega, ?_⟩
    rw [loss]
    linarith only [H, hmax, regional_log_step a (opp h) (he h hh (by omega))
      (he next hn (by omega))]

end Proof

open GrainOfTruth.Games.ZeroSumGen.Proof Proof RewardableZeroCounterGame in
theorem det_cap_collapse : DetCapStatement := by
  classical
  intro m n hm0 hn0 G floor hf I P π opp s c δ ε w L hm _hg _hε0 hε hd hd' hL hpow
    hs hcap hw hdom
  let move := hardcodeOpp s opp
  let ρ : Policy (Fin m) (Fin n) := fun u => PMF.pure (bestRow G hf (move u))
  let η := ((floor - c) - ε) / (8 * (m : ℝ) ^ L)
  let C := Nat.floor (Real.log (1 / w.toReal) / η) + 1
  let B := s.length + C * L
  change ∃ h ρ', s <+: h ∧ h.length < B ∧ 0 < G.evidence P h ∧
    G.normalizedValue P π δ h + ε < G.normalizedValue P ρ' δ h
  have hroot : InRegion G s move s := ⟨⟨[], by simp⟩, hs⟩
  have hdom' (h : History (Fin m) (Fin n)) (hh : InRegion G s move h) (hl : h.length ≤ B) :
      w ≤ G.evidence P h := hdom h hh.1 hl hh.2
  have he (h : History (Fin m) (Fin n)) (hh : InRegion G s move h) (hl : h.length ≤ B) :
      0 < G.evidence P h := hw.trans_le (hdom' h hh hl)
  have hstage (h : History (Fin m) (Fin n)) (hh : InRegion G s move h) (hl : h.length < B) :
      stage G move π h ≤ c := by
    have hmove : move h = opp h := dite_eq_right (not_lt_of_ge hh.1.length_le)
    simpa only [stage, avg, row, hmove] using hcap h hh.1 hl hh.2
  have hC : 0 < C := Nat.succ_pos _
  have hdepth : s.length < B := by
    dsimp [B]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hC hL)
  have hc : 0 ≤ c := by
    refine le_trans ?_ (hstage s hroot hdepth)
    unfold stage avg row
    apply Finset.sum_nonneg
    intro a _
    have ha : (0 : ℝ) ≤ (G.payoff a (move s) : ℝ) := by
      exact_mod_cast G.payoff_nonneg a (move s)
    exact mul_nonneg ENNReal.toReal_nonneg ha
  have hΔ : floor - c ≤ 1 := by linarith [floor_le_one (G := G) hf]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (NeZero.pos m)
  have hη : 0 < η := div_pos (sub_pos.mpr hε) (by positivity)
  have hη' : η ≤ ((floor - c) - ε) / 8 := by
    dsimp [η]
    have hmL : (1 : ℝ) ≤ (m : ℝ) ^ L := one_le_pow₀ hm1
    have hden : (8 : ℝ) ≤ 8 * (m : ℝ) ^ L := by linarith
    exact div_le_div_of_nonneg_left (sub_pos.mpr hε).le (by norm_num) hden
  have block_loss (h : History (Fin m) (Fin n)) (hh : InRegion G s move h)
      (hl : h.length + L ≤ B)
      (hn : G.normalizedValue P ρ δ h ≤ G.normalizedValue P π δ h + ε) :
      η ≤ loss G P move π L h ∨ η ≤ loss G P move ρ L h := by
    by_contra! hb
    have hu := (window (c := c) (floor := floor) π hd hd' hm he L h hh hl).1 hstage
    have hlower := (window (c := c) (floor := floor) ρ hd hd' hm he L h hh hl).2
      (fun u _ _ => stage_best hf move u)
    have ht := mul_le_of_le_one_left (pow_nonneg hd L) hΔ
    linarith only [hu, hlower, hn, hb.1, hb.2, ht, hpow, hη', hε]
  by_contra! no
  have blocks (j : ℕ) (hj : j ≤ C) :
      ∃ h, InRegion G s move h ∧ h.length = s.length + j * L ∧
        Real.log (evidenceReal G P h) ≤ Real.log (evidenceReal G P s) - (j : ℝ) * η := by
    induction j with
    | zero => exact ⟨s, hroot, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨h, hh, hlen, hlog⟩ := ih (by omega)
      have hl : h.length + L ≤ B := by
        rw [hlen, Nat.add_assoc, ← Nat.succ_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right L hj) _
      have hn := no h ρ hh.1 (by omega) (he h hh (by omega))
      have descend_block (σ : Policy (Fin m) (Fin n)) (hσ : η ≤ loss G P move σ L h) :
          ∃ u, InRegion G s move u ∧ u.length = s.length + (j + 1) * L ∧
            Real.log (evidenceReal G P u) ≤
              Real.log (evidenceReal G P s) - ((j + 1 : ℕ) : ℝ) * η := by
        obtain ⟨u, hu, hul, hdrop⟩ := regional_descend σ he L h hh hl
        refine ⟨u, hu, by rw [hul, hlen, Nat.succ_mul, Nat.add_assoc], ?_⟩
        push_cast
        linarith
      rcases block_loss h hh hl hn with hπ | hρ
      · exact descend_block π hπ
      · exact descend_block ρ hρ
  obtain ⟨h, hh, hlen, hlog⟩ := blocks C le_rfl
  have hwfinite := ne_top_of_le_ne_top (evidence_finite s) (hdom' s hroot hdepth.le)
  have hwreal := ENNReal.toReal_pos hw.ne' hwfinite
  have hlower : Real.log w.toReal ≤ Real.log (evidenceReal G P h) := Real.log_le_log hwreal
    (ENNReal.toReal_mono (evidence_finite h) (hdom' h hh (by exact hlen.le)))
  have hrootlog : Real.log (evidenceReal G P s) ≤ 0 := by
    rw [← Real.log_one]
    exact Real.log_le_log (evidence_real_pos (he s hroot hdepth.le)) (evidence_real_le s)
  have hfloor : Real.log (1 / w.toReal) / η < (C : ℝ) := by
    dsimp [C]
    push_cast
    exact Nat.lt_floor_add_one _
  have hstrict := (div_lt_iff₀ hη).mp hfloor
  rw [Real.log_div (by norm_num) hwreal.ne', Real.log_one] at hstrict
  linarith

end GrainOfTruth.Games.DetCapCollapse
