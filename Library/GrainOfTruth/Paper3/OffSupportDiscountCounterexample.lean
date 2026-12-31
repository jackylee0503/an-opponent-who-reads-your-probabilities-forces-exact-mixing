import Library.GrainOfTruth.Paper1.Games.FiniteGames

namespace GrainOfTruth.Games.OffSupportDiscountCounterexample

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite

/-- Stage-cap column chosen by `G.stageCap_bound` for `π h`. -/
noncomputable def capColumn {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (π : Policy (Fin m) (Fin n)) (h : History (Fin m) (Fin n)) : Fin n :=
  Classical.choose (G.stageCap_bound (π h))

/-- Rewarding column chosen by `G.row_rewardable` for row `a`. -/
noncomputable def rewardColumn {m n : ℕ} (G : RewardableZeroCounterGame m n) (a : Fin m) : Fin n :=
  Classical.choose (G.row_rewardable a)

/-- Counter-block stochastic opponent kernel `ν_{G,π,N,L}` operating in cycles of length
`K = N + N * m * L`:
* At cycle offset `r < N`, plays `G.counterMove ã` for an independent draw `ã ~ π h`.
* At cycle offset `r = N + (i * m + a) * L + s` (`i < N`, `a < m`, `s < L`), checks Player 1's
  realized action at round `cycleStart + i`: if it equals `a`, plays `rewardColumn G a`;
  otherwise plays `capColumn G π h`. -/
noncomputable def counterBlockKernel {m n : ℕ} [NeZero m] [NeZero n]
    (G : RewardableZeroCounterGame m n) (π : Policy (Fin m) (Fin n))
    (N L : ℕ) (hN : 0 < N) (hL : 0 < L) : FiniteOpponentSemimeasure m n where
  moveMass h b :=
    let K := N + N * m * L
    let r := h.length % K
    if r < N then
      ∑ a ∈ Finset.univ.filter (fun a : Fin m => G.counterMove a = b), π h a
    else
      let blockIdx := (r - N) / L
      let i := blockIdx / m
      let aIdx := blockIdx % m
      let cycleStart := h.length - r
      if hAct : cycleStart + i < h.length then
        if (h[cycleStart + i]'hAct).1.val = aIdx then
          if b = rewardColumn G ⟨aIdx, Nat.mod_lt _ (NeZero.pos m)⟩ then 1 else 0
        else
          if b = capColumn G π h then 1 else 0
      else
        if b = capColumn G π h then 1 else 0
  mass_le_one h := by
    dsimp only
    split_ifs with hr
    · have hsum :
        (∑ b : Fin n, ∑ a ∈ Finset.univ.filter (fun a : Fin m => G.counterMove a = b), π h a) =
          ∑ a : Fin m, π h a := by
        simpa using (Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin m)))
          (t := (Finset.univ : Finset (Fin n)))
          (g := G.counterMove) (fun _ _ => Finset.mem_univ _) (fun a => π h a))
      rw [hsum]
      have h1 : (∑ a : Fin m, π h a) = 1 := by
        simpa [tsum_fintype] using (π h).tsum_coe
      exact h1.le
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_rfl]
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_rfl]
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_rfl]

/-- Prior `P` covers every counter-block opponent kernel `ν_{G,π,N,L}` (`N, L ≥ 1`) with strictly
positive prior weight and exact law. -/
def CoversCounterBlock {m n : ℕ} [NeZero m] [NeZero n] {Index : Type}
    (G : RewardableZeroCounterGame m n) (P : FiniteSemimeasurePrior m n Index)
    (π : Policy (Fin m) (Fin n)) : Prop :=
  ∀ (N L : ℕ) (hN : 0 < N) (hL : 0 < L),
    ∃ i : Index, 0 < P.weight i ∧ P.kernel i = counterBlockKernel G π N L hN hL

/-- `π` is exactly Bayes-optimal for `(G, P, δ)` at every `π`-reachable positive-evidence history,
against ALL policies `ρ`. -/
def ExactlyOptimal {m n : ℕ} {Index : Type} (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (δ : ℝ) (π : Policy (Fin m) (Fin n)) : Prop :=
  ∀ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
    0 < π.historyMass h → 0 < G.evidence P h →
      G.normalizedValue P ρ δ h ≤ G.normalizedValue P π δ h

/-- The set `D_π` of discount factors `δ ∈ [0, 1)` at which `π` is exactly Bayes-optimal. -/
def OptimalDiscounts {m n : ℕ} {Index : Type} (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (π : Policy (Fin m) (Fin n)) : Set ℝ :=
  {δ : ℝ | 0 ≤ δ ∧ δ < 1 ∧ ExactlyOptimal G P δ π}

/-- Lemma T + Theorem R1:
1. (Lemma T) For every `G ∈ 𝒢_{m,n}`, mixture prior `P`, and policy `π` whose counter-block
   opponents are covered by `P`, the set `OptimalDiscounts G P π` is countable.
2. (Theorem R1) For any countable policy class `Π` (such as almost-surely halting `O`-samplers
   for a fixed reflective oracle `O`) whose policies all have their counter-block opponents
   covered by `P`, the set of discount factors `δ ∈ [0, 1)` admitting an exactly Bayes-optimal
   policy in `Π` is countable, and in particular does not cover all `δ ∈ [0, 1)`. -/
def LemmaTStatement : Prop :=
  (∀ (m n : ℕ) [NeZero m] [NeZero n] (G : RewardableZeroCounterGame m n)
    (Index : Type) (P : FiniteSemimeasurePrior m n Index)
    (π : Policy (Fin m) (Fin n)),
    CoversCounterBlock G P π → (OptimalDiscounts G P π).Countable) ∧
  (∀ (m n : ℕ) [NeZero m] [NeZero n] (G : RewardableZeroCounterGame m n)
    (Index : Type) (P : FiniteSemimeasurePrior m n Index)
    (PiClass : Set (Policy (Fin m) (Fin n))),
    PiClass.Countable → (∀ π ∈ PiClass, CoversCounterBlock G P π) →
      ({δ : ℝ | 0 ≤ δ ∧ δ < 1 ∧ ∃ π ∈ PiClass, ExactlyOptimal G P δ π}.Countable ∧
       ¬ ∀ δ : ℝ, 0 ≤ δ → δ < 1 → ∃ π ∈ PiClass, ExactlyOptimal G P δ π))

namespace Proof

open RewardableZeroCounterGame

abbrev Row := Fin 6
abbrev Col := Fin 10
abbrev Hist := History Row Col

-- Rows are paired. Columns 0–5 are counters, columns 6–8 reward the respective
-- pairs, and column 9 certifies the stage cap for every distribution.
def group (a : Row) : ℕ := a.val / 2

def payoff (a : Row) (b : Col) : ℚ :=
  if b.val < 6 then (if a.val = b.val then 0 else 1 / 2)
  else if b.val = 6 + group a then 1 else 1 / 8

noncomputable def game : RewardableZeroCounterGame 6 10 where
  payoff := payoff
  payoff_nonneg := by intros; unfold payoff; split_ifs <;> norm_num
  payoff_le_one := by intros; unfold payoff; split_ifs <;> norm_num
  counterMove a := ⟨a.val, by omega⟩
  counter_zero := by intro a; simp [payoff, a.isLt]
  counter_best_pos := by
    intro a
    refine ⟨⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩, ?_⟩
    have hn : (a.val + 1) % 6 ≠ a.val := by omega
    simp [payoff, a.isLt, hn]
  stageCap := 1 / 8
  stageCap_bound p := by
    refine ⟨9, ?_⟩
    have hp := finite_policy_toReal_sum (fun _ => p) ([] : Hist)
    change (∑ a : Row, (p a).toReal) = 1 at hp
    have hb (a : Row) : (payoff a 9 : ℝ) = 1 / 8 := by fin_cases a <;> norm_num [payoff, group]
    simp_rw [hb, ← Finset.sum_mul, hp, one_mul, le_rfl]
  rewardGap := 7 / 8
  rewardGap_pos := by norm_num
  row_rewardable := by
    intro a
    refine ⟨⟨6 + group a, by have := a.isLt; unfold group; omega⟩, ?_⟩
    norm_num [payoff]

lemma reward_val (a : Row) : (rewardColumn game a).val = 6 + group a := by
  have hh := Classical.choose_spec (game.row_rewardable a)
  change (1 / 8 : ℝ) + 7 / 8 ≤ (payoff a (rewardColumn game a) : ℝ) at hh
  unfold payoff at hh
  split_ifs at hh <;> norm_num at hh
  assumption

def row (g : Fin 3) (j : Fin 2) : Row := ⟨2 * g.val + j.val, by omega⟩

lemma row_group (g : Fin 3) (j : Fin 2) : group (row g j) = g.val := by
  unfold group row
  simp only
  omega

lemma group_rows (a : Row) (g : Fin 3) :
    group a = g.val ↔ a = row g 0 ∨ a = row g 1 := by
  constructor
  · intro h
    change a.val / 2 = g.val at h
    rcases (show a.val = 2 * g.val ∨ a.val = 2 * g.val + 1 by omega) with hh | hh
    · exact Or.inl (Fin.ext hh)
    · exact Or.inr (Fin.ext hh)
  · rintro (rfl | rfl) <;> apply row_group

lemma row_ne (g : Fin 3) : row g 0 ≠ row g 1 :=
  fun h => by have := congrArg Fin.val h; change 2 * g.val = 2 * g.val + 1 at this; omega

noncomputable def uniform (g : Fin 3) : PMF Row :=
  PMF.ofFinset (fun a => if group a = g.val then (2 : ℝ≥0∞)⁻¹ else 0)
    Finset.univ
    (by
      simp only [group_rows, ← Finset.sum_filter]
      have he : (Finset.univ.filter fun a : Row => a = row g 0 ∨ a = row g 1) =
          {row g 0, row g 1} := by ext; simp
      rw [he, Finset.sum_insert (by simpa using row_ne g), Finset.sum_singleton]
      norm_num [← two_mul, ENNReal.mul_inv_cancel])
    (by simp)

lemma uniform_apply (g : Fin 3) (a : Row) :
    uniform g a = if group a = g.val then (2 : ℝ≥0∞)⁻¹ else 0 := by
  classical
  simp [uniform, PMF.ofFinset_apply]

-- The first bit records whether the previous column was a counter. The second
-- picks the pair for the next block. It toggles at each return to counter play.
abbrev Phase := Bool × Bool

def transition (s : Phase) (counter : Bool) : Phase :=
  if counter then (true, if s.1 then s.2 else !s.2) else (false, s.2)

def state (h : Hist) : Phase :=
  List.reverseRecOn h (true, false)
    (fun _ x s => transition s (decide (x.2.observation.val < 6)))

def selectGroup (s : Phase) : Fin 3 :=
  if s.1 then 0 else if s.2 then 2 else 1

noncomputable def policy : Policy Row Col := fun h => uniform (selectGroup (state h))

lemma policy_pos (h : Hist) (a : Row) :
    0 < policy h a ↔ group a = (selectGroup (state h)).val := by
  rw [policy, uniform_apply]
  split <;> simp_all

lemma state_append (h : Hist) (x : Row × Percept Col) :
    state (h ++ [x]) = transition (state h) (decide (x.2.observation.val < 6)) := by
  simp [state]

lemma cap_spec (h : Hist) :
    6 ≤ (capColumn game policy h).val ∧
      (capColumn game policy h).val ≠ 6 + (selectGroup (state h)).val := by
  classical
  let g := selectGroup (state h)
  let b := capColumn game policy h
  have hh := Classical.choose_spec (game.stageCap_bound (policy h))
  change (∑ a : Row, ((uniform g) a).toReal * (payoff a b : ℝ)) ≤ 1 / 8 at hh
  have hsum : (∑ a : Row, ((uniform g) a).toReal * (payoff a b : ℝ)) =
      (1 / 2 : ℝ) * (payoff (row g 0) b : ℝ) + (1 / 2 : ℝ) * (payoff (row g 1) b : ℝ) := by
    have hr (a : Row) : ((uniform g) a).toReal =
        if a = row g 0 ∨ a = row g 1 then (1 / 2 : ℝ) else 0 := by
      by_cases hg : group a = g.val
      · norm_num [uniform_apply, hg, (group_rows a g).mp hg, ENNReal.toReal_inv]
      · have hn := mt (group_rows a g).mpr hg
        simp [uniform_apply, hg, hn]
    simp only [hr, ite_mul, zero_mul, ← Finset.sum_filter]
    have he : (Finset.univ.filter fun a : Row => a = row g 0 ∨ a = row g 1) =
        {row g 0, row g 1} := by ext; simp
    rw [he, Finset.sum_insert (by simpa using row_ne g), Finset.sum_singleton]
  rw [hsum] at hh
  change 6 ≤ b.val ∧ b.val ≠ 6 + g.val
  have hne : (row g 0).val ≠ (row g 1).val := fun e => row_ne g (Fin.ext e)
  simp only [payoff, row_group] at hh
  constructor
  · by_contra! hc
    split_ifs at hh <;> norm_num at hh <;> omega
  · intro he
    have hc : ¬ b.val < 6 := by omega
    norm_num [hc, he] at hh

abbrev Params := ℕ × ℕ
def rounds (x : Params) : ℕ := x.1 + 1
def span (x : Params) : ℕ := x.2 + 1
abbrev period (x : Params) : ℕ := rounds x + rounds x * 6 * span x

lemma rounds_pos (x : Params) : 0 < rounds x := Nat.succ_pos _
lemma span_pos (x : Params) : 0 < span x := Nat.succ_pos _
lemma rounds_lt_period (x : Params) : rounds x < period x := by
  unfold period
  exact Nat.lt_add_of_pos_right (by have := rounds_pos x; have := span_pos x; positivity)

abbrev counterAt (x : Params) (t : ℕ) : Prop := t % period x < rounds x

noncomputable def base (x : Params) : FiniteOpponentSemimeasure 6 10 :=
  counterBlockKernel game policy (rounds x) (span x) (rounds_pos x) (span_pos x)

def parity (c : ℕ) : Bool := decide (c % 2 = 1)

lemma parity_succ (c : ℕ) : parity (c + 1) = !parity c := by
  unfold parity
  by_cases hc : c % 2 = 1
  · have hh : (c + 1) % 2 ≠ 1 := by omega
    simp [hc, hh]
  · have hh : (c + 1) % 2 = 1 := by omega
    simp [hc, hh]

-- The schedule describes the observation-driven state along a kernel's play.
-- At the first counter round of a later cycle, the old block pair is still active.
def phaseAt (x : Params) (t : ℕ) : Phase :=
  if t = 0 then (true, false)
  else if t % period x = 0 then (false, parity (t / period x - 1))
  else (decide (t % period x ≤ rounds x), parity (t / period x))

lemma div_succ_of_mod (t K : ℕ) (h : 0 < K) :
    (t + 1) / K = if t % K + 1 = K then t / K + 1 else t / K := by
  have he : t + 1 = (t % K + 1) + K * (t / K) := by
    have := Nat.mod_add_div t K
    omega
  rw [he, Nat.add_mul_div_left _ _ h]
  have hlt := Nat.mod_lt t h
  split_ifs with hh
  · simp [hh, Nat.div_self h, Nat.add_comm]
  · rw [Nat.div_eq_of_lt (by omega), zero_add]

lemma mod_succ_of_mod (t K : ℕ) (h : 0 < K) :
    (t + 1) % K = if t % K + 1 = K then 0 else t % K + 1 := by
  have he : t + 1 = (t % K + 1) + K * (t / K) := by
    have := Nat.mod_add_div t K
    omega
  rw [he, Nat.add_mul_mod_self_left]
  have hlt := Nat.mod_lt t h
  split_ifs with hh
  · simp [hh]
  · exact Nat.mod_eq_of_lt (by omega)

lemma phaseAt_succ (x : Params) (t : ℕ) :
    phaseAt x (t + 1) = transition (phaseAt x t) (decide (counterAt x t)) := by
  have hn := rounds_pos x
  have hk := rounds_lt_period x
  have hk0 : 0 < period x := by omega
  have hmod := Nat.mod_lt t hk0
  have hd := div_succ_of_mod t _ hk0
  have hm := mod_succ_of_mod t _ hk0
  by_cases ht : t = 0
  · subst t
    have h1 : 1 < period x := by omega
    have hN : 1 ≤ rounds x := hn
    simp [phaseAt, transition, counterAt, hn, Nat.mod_eq_of_lt h1, Nat.div_eq_of_lt h1, hN, parity]
  simp only [phaseAt, ht, Nat.succ_ne_zero, ↓reduceIte, counterAt]
  rw [hd, hm]
  by_cases hw : t % period x + 1 = period x
  · have he : t % period x ≠ 0 := by omega
    have hnc : ¬ t % period x < rounds x := by omega
    simp [hw, he, hnc, transition]
  · have htest : (t % period x + 1 ≤ rounds x) ↔ (t % period x < rounds x) := Nat.succ_le_iff
    simp only [hw, Nat.succ_ne_zero, ↓reduceIte] 
    by_cases hz : t % period x = 0
    · have hp : 0 < t / period x := by
        by_contra! h
        have := Nat.mod_add_div t (period x)
        simp [hz, Nat.eq_zero_of_le_zero h] at this
        exact ht this.symm
      have he : t / period x - 1 + 1 = t / period x := by omega
      have hpar : parity (t / period x) = !parity (t / period x - 1) := by
        rw [← parity_succ, he]
      simp [hz, transition, hn, hpar, Nat.succ_le_of_lt hn]
    · by_cases hc : t % period x < rounds x
      · have hc' : t % period x ≤ rounds x := hc.le
        simp [hz, transition, htest, hc, hc']
      · simp [hz, transition, htest, hc]

def scheduledGroup (x : Params) (t : ℕ) : ℕ := (selectGroup (phaseAt x t)).val

lemma scheduled_positive_block (x : Params) (t : ℕ) (ht : rounds x < t % period x) :
    scheduledGroup x t = if parity (t / period x) then 2 else 1 := by
  have hn := rounds_pos x
  have h0 : t ≠ 0 := by intro h; simp [h] at ht
  have hr : t % period x ≠ 0 := by omega
  have hc : ¬ t % period x ≤ rounds x := by omega
  by_cases hp : parity (t / period x) = true <;>
    simp [scheduledGroup, phaseAt, h0, hr, hc, selectGroup, hp]

lemma scheduled_first_block (x : Params) (t : ℕ) (ht : t % period x = rounds x) :
    scheduledGroup x t = 0 := by
  have hn := rounds_pos x
  have h0 : t ≠ 0 := by intro h; simp [h] at ht; omega
  simp [scheduledGroup, phaseAt, h0, ht, hn.ne', selectGroup]

lemma scheduled_counter (x : Params) (t : ℕ) (ht : t % period x < rounds x) :
    scheduledGroup x t =
      if t = 0 ∨ t % period x ≠ 0 then 0
      else if parity (t / period x - 1) then 2 else 1 := by
  by_cases h0 : t = 0
  · simp [h0, scheduledGroup, phaseAt, selectGroup]
  by_cases hr : t % period x = 0
  · by_cases hp : parity (t / period x - 1) = true <;>
      simp [h0, hr, scheduledGroup, phaseAt, selectGroup, hp]
  · simp [h0, hr, scheduledGroup, phaseAt, selectGroup, ht.le]

def Legal (x : Params) (h : Hist) : Prop :=
  ∀ j (hj : j < h.length),
    group (h[j]'hj).1 = scheduledGroup x j ∧
      ((h[j]'hj).2.observation.val < 6 ↔ counterAt x j)

lemma legal_nil (x : Params) : Legal x [] := by simp [Legal]

lemma legal_append (x : Params) (h : Hist) (a : Row) (b : Col) (hh : Legal x h)
    (ha : group a = scheduledGroup x h.length) (hb : b.val < 6 ↔ counterAt x h.length) :
    Legal x (finiteChild game h a b) := by
  intro j hj
  change j < (h ++ [(a, game.percept a b)]).length at hj
  by_cases hlt : j < h.length
  · simpa only [finiteChild, List.getElem_append_left hlt] using hh j hlt
  · have he : j = h.length := by simp at hj; omega
    subst j
    simpa [finiteChild, percept] using And.intro ha hb

lemma legal_state (x : Params) (h : Hist) (hh : Legal x h) :
    state h = phaseAt x h.length := by
  induction h using List.reverseRecOn with
  | nil => simp [state, phaseAt]
  | append_singleton h r ih =>
    have hprefix : Legal x h := by
      intro j hj
      have q := hh j (by simp; omega : j < (h ++ [r]).length)
      rw [List.getElem_append_left hj] at q
      exact q
    have hobs := (hh h.length (by simp)).2
    rw [List.getElem_append_right (by omega)] at hobs
    simp at hobs
    rw [state_append, ih hprefix, List.length_append, List.length_singleton, phaseAt_succ]
    by_cases hc : counterAt x h.length
    · simp [hc, hobs.mpr hc]
    · simp [hc, mt hobs.mp hc]

def firstZero (h : Hist) : Bool :=
  decide (h.head?.map (fun r => r.1.val) = some 0)

lemma firstZero_get (h : Hist) (hp : 0 < h.length) :
    firstZero h = decide ((h[0]'hp).1.val = 0) := by
  simp [firstZero, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]

lemma firstZero_append (h : Hist) (hp : 0 < h.length) (a : Row) (b : Col) :
    firstZero (finiteChild game h a b) = firstZero h := by
  rw [firstZero_get _ (by simp [finiteChild]), firstZero_get _ hp]
  simp only [finiteChild, List.getElem_append_left hp]

lemma firstZero_nil_child (a : Row) (b : Col) :
    firstZero (finiteChild game [] a b) = decide (a.val = 0) := by
  simp [firstZero, finiteChild]

noncomputable def point (h : Hist) (win : Bool) : Col :=
  if win then 6 else capColumn game policy h

-- The mirror reverses the reward test on the first round of the first block.
-- Only this round can expose a payoff difference between the two initial rows.
noncomputable def raw (x : Params) (flip : Bool) : FiniteOpponentSemimeasure 6 10 where
  moveMass h b :=
    if flip ∧ h.length = rounds x then
      if b = point h (!firstZero h) then 1 else 0
    else (base x).moveMass h b
  mass_le_one h := by
    split_ifs
    · simp
    · exact (base x).mass_le_one h

lemma base_full (x : Params) (h : Hist) : ∑ b, (base x).moveMass h b = 1 := by
  classical
  by_cases hc : counterAt x h.length
  · have hsum : (∑ b : Col, ∑ a ∈ Finset.univ.filter
        (fun a : Row => game.counterMove a = b), policy h a) = ∑ a : Row, policy h a := by
      simpa using (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset Row)) (t := (Finset.univ : Finset Col))
        (g := game.counterMove) (fun _ _ => Finset.mem_univ _) (fun a => policy h a))
    simp only [base, counterBlockKernel]
    simp only [ite_eq_left (show h.length % period x < rounds x from hc)]
    exact hsum.trans (by simpa [tsum_fintype] using (policy h).tsum_coe)
  · simp only [base, counterBlockKernel]
    simp only [ite_eq_right (show ¬ h.length % period x < rounds x from hc)]
    split_ifs <;> simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma raw_full (x : Params) (flip : Bool) (h : Hist) :
    ∑ b, (raw x flip).moveMass h b = 1 := by
  simp only [raw]
  split_ifs
  · simp
  · exact base_full x h

lemma move_le_one (K : FiniteOpponentSemimeasure 6 10) (h : Hist) (b : Col) :
    K.moveMass h b ≤ 1 :=
  (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans (K.mass_le_one h)

lemma move_finite (K : FiniteOpponentSemimeasure 6 10) (h : Hist) (b : Col) :
    K.moveMass h b ≠ ⊤ := ((move_le_one K h b).trans_lt ENNReal.one_lt_top).ne

lemma raw_full_real (x : Params) (flip : Bool) (h : Hist) :
    ∑ b, ((raw x flip).moveMass h b).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun b _ => move_finite _ _ b), raw_full, ENNReal.toReal_one]

lemma raw_counter (x : Params) (flip : Bool) (h : Hist) (hc : counterAt x h.length) (b : Col) :
    (raw x flip).moveMass h b =
      ∑ a ∈ Finset.univ.filter (fun a : Row => game.counterMove a = b), policy h a := by
  have hw : h.length ≠ rounds x := by
    intro he
    change h.length % period x < rounds x at hc
    rw [he, Nat.mod_eq_of_lt (rounds_lt_period x)] at hc
    exact (lt_irrefl _ hc)
  simp only [raw, hw, and_false, ite_false, base, counterBlockKernel]
  rw [ite_eq_left (show h.length % period x < rounds x from hc)]

lemma counter_pos (x : Params) (flip : Bool) (h : Hist) (hc : counterAt x h.length)
    (b : Col) (hb : 0 < (raw x flip).moveMass h b) : b.val < 6 := by
  rw [raw_counter x flip h hc b] at hb
  by_contra! hle
  have he : (Finset.univ.filter fun a : Row => game.counterMove a = b) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hex := (Finset.mem_filter.mp ha).2
    have hv : a.val = b.val := congrArg Fin.val hex
    have := a.isLt
    omega
  simp [he] at hb

lemma counter_pay (x : Params) (flip : Bool) (h : Hist) (a : Row)
    (hc : counterAt x h.length) (ha : 0 < policy h a) :
    ∑ b, ((raw x flip).moveMass h b).toReal * (game.payoff a b : ℝ) = 1 / 4 := by
  classical
  have hs : (raw x flip).moveMass h (game.counterMove a) = policy h a := by
    rw [raw_counter x flip h hc]
    have he : (Finset.univ.filter fun j : Row => game.counterMove j = game.counterMove a) =
        {a} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Fin.ext (congrArg (fun c : Col => c.val) h), congrArg game.counterMove⟩
    rw [he, Finset.sum_singleton]
  have hpa : (policy h a).toReal = 1 / 2 := by
    rw [policy, uniform_apply, ite_eq_left ((policy_pos h a).mp ha)]
    norm_num [ENNReal.toReal_inv]
  let M := raw x flip
  have hparts : (∑ b : Col, (M.moveMass h b).toReal * (game.payoff a b : ℝ)) =
      (∑ b : Col, ((M.moveMass h b).toReal * (1 / 2 : ℝ) -
        if b = game.counterMove a then (M.moveMass h b).toReal * (1 / 2 : ℝ) else 0)) := by
    apply Finset.sum_congr rfl
    intro b _
    by_cases hz : M.moveMass h b = 0
    · simp [hz]
    have hlt : b.val < 6 := counter_pos x flip h hc b (pos_iff_ne_zero.mpr hz)
    by_cases he : b = game.counterMove a
    · subst b
      simp [game.counter_zero]
    · have hval : a.val ≠ b.val := fun h => he (Fin.ext h.symm)
      rw [ite_eq_right he]
      norm_num [game, payoff, hlt, hval]
  change ∑ b : Col, (M.moveMass h b).toReal * (game.payoff a b : ℝ) = _
  rw [hparts, Finset.sum_sub_distrib, ← Finset.sum_mul, raw_full_real]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change (1 : ℝ) * (1 / 2) - ((raw x flip).moveMass h (game.counterMove a)).toReal * (1 / 2) = _
  rw [hs, hpa]
  norm_num

abbrev offset (x : Params) (t : ℕ) := t % period x
abbrev block (x : Params) (t : ℕ) := (offset x t - rounds x) / span x
abbrev query (x : Params) (t : ℕ) := t - offset x t + block x t / 6

lemma block_index (x : Params) (t : ℕ) : block x t / 6 < rounds x := by
  have hr := Nat.mod_lt t (lt_trans (rounds_pos x) (rounds_lt_period x))
  have hd : offset x t - rounds x < rounds x * 6 * span x := by
    by_cases h : rounds x ≤ offset x t
    · exact (Nat.sub_lt_iff_lt_add' h).2 hr
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)]
      exact Nat.mul_pos (Nat.mul_pos (rounds_pos x) (by decide)) (span_pos x)
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).2
    ((Nat.div_lt_iff_lt_mul (span_pos x)).2 hd)

lemma query_lt (x : Params) (t : ℕ) (hc : ¬ counterAt x t) : query x t < t := by
  have hb := block_index x t
  have hr := Nat.mod_le t (period x)
  change ¬ t % period x < rounds x at hc
  change t - t % period x + block x t / 6 < t
  omega

lemma query_mod_div (x : Params) (t : ℕ) :
    query x t % period x = block x t / 6 ∧ query x t / period x = t / period x := by
  have hi := (block_index x t).trans (rounds_lt_period x)
  have he : query x t = block x t / 6 + period x * (t / period x) := by
    have := Nat.mod_add_div t (period x)
    change t % period x + period x * (t / period x) = t at this
    change t - t % period x + block x t / 6 = _
    omega
  rw [he, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _
    (lt_trans (rounds_pos x) (rounds_lt_period x)), Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi,
    zero_add]
  exact ⟨rfl, rfl⟩

lemma query_head (x : Params) (t : ℕ) (ht : t = rounds x) :
    offset x t = rounds x ∧ block x t = 0 ∧ query x t = 0 := by
  subst t
  simp only [offset, Nat.mod_eq_of_lt (rounds_lt_period x), block, query, Nat.sub_self,
    Nat.zero_div, Nat.zero_add, true_and]

lemma query_other_group (x : Params) (t : ℕ) (hc : rounds x < offset x t) :
    scheduledGroup x (query x t) ≠ scheduledGroup x t := by
  have hqr := (query_mod_div x t).1
  have hqd := (query_mod_div x t).2
  rw [scheduled_positive_block x t hc, scheduled_counter x _ (hqr ▸ block_index x t), hqd]
  by_cases hh : query x t = 0 ∨ offset x (query x t) ≠ 0
  · rw [ite_eq_left hh]
    split <;> decide
  · rw [ite_eq_right hh]
    have hn : query x t ≠ 0 := fun h => hh (Or.inl h)
    have hz : offset x (query x t) = 0 := by
      by_contra he
      exact hh (Or.inr he)
    have hdiv : 0 < t / period x := by
      by_contra! h
      have hh := Nat.mod_add_div (query x t) (period x)
      change query x t % period x = 0 at hz
      rw [hz, hqd, Nat.eq_zero_of_le_zero h, mul_zero, zero_add] at hh
      exact hn hh.symm
    have he : t / period x - 1 + 1 = t / period x := by omega
    have hp : parity (t / period x) = !parity (t / period x - 1) := by
      rw [← parity_succ, he]
    rw [hp]
    cases parity (t / period x - 1) <;> decide

lemma query_first_later (x : Params) (t : ℕ) (hr : offset x t = rounds x)
    (ht : t ≠ rounds x) : block x t = 0 ∧ scheduledGroup x (query x t) ≠ 0 := by
  have hb : block x t = 0 := by
    change (offset x t - rounds x) / span x = 0
    rw [hr, Nat.sub_self, Nat.zero_div]
  have hq : query x t = t - rounds x := by simp [query, hr, hb]
  have hmod := (query_mod_div x t).1
  rw [hb, Nat.zero_div] at hmod
  have ht' := (Nat.mod_le t (period x))
  change offset x t ≤ t at ht'
  have hn : query x t ≠ 0 := by omega
  refine ⟨hb, ?_⟩
  rw [scheduled_counter x _ (by rw [hmod]; exact rounds_pos x)]
  have he : ¬ (query x t = 0 ∨ query x t % period x ≠ 0) :=
    fun hh => hh.elim hn (fun h => h hmod)
  rw [ite_eq_right he]
  split <;> decide

noncomputable def stage (x : Params) (flip z : Bool) (t : ℕ) : ℝ :=
  if counterAt x t then 1 / 4
  else if t = rounds x ∧ z = !flip then 1 else 1 / 8

lemma stage_lb (x : Params) (flip z : Bool) (t : ℕ) : 1 / 8 ≤ stage x flip z t := by
  unfold stage
  split_ifs <;> norm_num

lemma block_col (x : Params) (flip : Bool) (h : Hist) (hh : Legal x h)
    (hc : ¬ counterAt x h.length) :
    ∃ c : Col, 6 ≤ c.val ∧
      (∀ b, (raw x flip).moveMass h b = if b = c then 1 else 0) ∧
      ∀ a, 0 < policy h a → (game.payoff a c : ℝ) = stage x flip (firstZero h) h.length := by
  have hst := legal_state x h hh
  have hap (a : Row) (ha : 0 < policy h a) : group a = scheduledGroup x h.length := by
    simpa [hst, scheduledGroup] using (policy_pos h a).mp ha
  have hcPay (a : Row) (ha : 0 < policy h a) :
      (game.payoff a (capColumn game policy h) : ℝ) = 1 / 8 := by
    have hcap := cap_spec h
    have hno : ¬ (capColumn game policy h).val < 6 := by omega
    have hne : (capColumn game policy h).val ≠ 6 + group a := by
      simpa [(policy_pos h a).mp ha] using hcap.2
    change (payoff a (capColumn game policy h) : ℝ) = _
    norm_num [payoff, hno, hne]
  have hq := query_lt x h.length hc
  let ar : Row := (h[query x h.length]'hq).1
  have baseMass (b : Col) : (base x).moveMass h b =
      if b = (if ar.val = block x h.length % 6 then
          rewardColumn game ⟨block x h.length % 6, Nat.mod_lt _ (by decide)⟩
        else capColumn game policy h) then 1 else 0 := by
    simp only [base, counterBlockKernel]
    simp only [ite_eq_right (show ¬ h.length % period x < rounds x from hc)]
    simp only [show h.length - offset x h.length + block x h.length / 6 < h.length from hq,
      ↓reduceDIte]
    change (if ar.val = block x h.length % 6 then _ else _) = _
    split_ifs <;> rfl
  by_cases ht : h.length = rounds x
  · have ⟨hr, hb, hj⟩ := query_head x h.length ht
    have hz : firstZero h = decide (ar.val = 0) := by
      rw [firstZero_get _ (by rw [ht]; exact rounds_pos x)]
      simp [ar, hj]
    have hrew : rewardColumn game (0 : Row) = (6 : Col) := by
      apply Fin.ext
      simpa [group] using reward_val (0 : Row)
    have hmass (b : Col) : (raw x flip).moveMass h b =
        if b = point h (firstZero h != flip) then 1 else 0 := by
      cases flip
      · simp only [raw, Bool.false_eq_true, false_and, ite_false, baseMass, hb, Nat.zero_mod]
        have he : (⟨0, Nat.mod_lt (0 : ℕ) (by decide : 0 < 6)⟩ : Row) = 0 := rfl
        rw [he, hrew]
        simp only [point, hz]
        by_cases hv : ar.val = 0 <;> simp [hv]
      · simp [raw, ht]
    refine ⟨point h (firstZero h != flip), ?_, hmass, ?_⟩
    · unfold point
      split
      · decide
      · exact (cap_spec h).1
    · intro a ha
      have hag := (hap a ha).trans (scheduled_first_block x h.length hr)
      have hreward : (game.payoff a 6 : ℝ) = 1 := by
        change (payoff a 6 : ℝ) = 1
        norm_num [payoff, hag]
      unfold stage
      rw [ite_eq_right hc]
      cases firstZero h <;> cases flip <;> simp [point, ht, hcPay a ha, hreward]
  · have hstage : stage x flip (firstZero h) h.length = 1 / 8 := by simp [stage, hc, ht]
    rw [hstage]
    have hraw (b : Col) : (raw x flip).moveMass h b = (base x).moveMass h b := by simp [raw, ht]
    by_cases hmatch : ar.val = block x h.length % 6
    · let j : Row := ⟨block x h.length % 6, Nat.mod_lt _ (by decide)⟩
      have hj : j = ar := Fin.ext hmatch.symm
      have hgrp : group j ≠ scheduledGroup x h.length := by
        rw [hj, show group ar = scheduledGroup x (query x h.length) from (hh _ hq).1]
        by_cases he : offset x h.length = rounds x
        · have ⟨hb, hg⟩ := query_first_later x h.length he ht
          have ha0 : ar.val = 0 := by simpa [hb] using hmatch
          have hgr0 : group ar = 0 := by simp [group, ha0]
          exact False.elim (hg (((hh _ hq).1).symm.trans hgr0))
        · exact query_other_group x h.length (by change ¬ offset x h.length < rounds x at hc; omega)
      have hr := reward_val j
      refine ⟨rewardColumn game j, by omega, fun b => ?_, fun a ha => ?_⟩
      · rw [hraw, baseMass, ite_eq_left hmatch]
      · have hn : ¬ (rewardColumn game j).val < 6 := by omega
        have hne : (rewardColumn game j).val ≠ 6 + group a := by rw [hr, hap a ha]; omega
        change (payoff a (rewardColumn game j) : ℝ) = _
        norm_num [payoff, hn, hne]
    · refine ⟨capColumn game policy h, (cap_spec h).1, fun b => ?_, hcPay⟩
      rw [hraw, baseMass, ite_eq_right hmatch]

lemma raw_legal (x : Params) (flip : Bool) (h : Hist) (hh : Legal x h)
    (a : Row) (b : Col) (ha : 0 < policy h a) (hb : 0 < (raw x flip).moveMass h b) :
    Legal x (finiteChild game h a b) := by
  apply legal_append x h a b hh
  · simpa [legal_state x h hh, scheduledGroup] using (policy_pos h a).mp ha
  · by_cases hc : counterAt x h.length
    · simp [hc, counter_pos x flip h hc b hb]
    · obtain ⟨c, hcol, hm, _⟩ := block_col x flip h hh hc
      rw [hm] at hb
      have he : b = c := by by_contra h; simp [h] at hb
      subst b
      simp [hc, Nat.not_lt_of_ge hcol]

lemma raw_stage (x : Params) (flip : Bool) (h : Hist) (hh : Legal x h)
    (a : Row) (ha : 0 < policy h a) :
    ∑ b, ((raw x flip).moveMass h b).toReal * (game.payoff a b : ℝ) =
      stage x flip (firstZero h) h.length := by
  classical
  by_cases hc : counterAt x h.length
  · simpa [stage, hc] using counter_pay x flip h a hc ha
  · obtain ⟨c, _, hm, hp⟩ := block_col x flip h hh hc
    simp only [hm, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero, ite_mul,
      zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hp a ha

abbrev Idx := Params × Fin 3

def flipped (i : Idx) : Bool := i.2 == 2

noncomputable def restrict (K : FiniteOpponentSemimeasure 6 10) :
    FiniteOpponentSemimeasure 6 10 where
  moveMass h b := by
    classical
    exact if 0 < policy.historyMass h then K.moveMass h b else 0
  mass_le_one h := by
    classical
    by_cases he : 0 < policy.historyMass h
    · simpa [he] using K.mass_le_one h
    · simp [he]

-- Each covered kernel has a halting copy and a halting mirror.
noncomputable def kernel (i : Idx) : FiniteOpponentSemimeasure 6 10 :=
  if i.2 = 0 then base i.1 else restrict (raw i.1 (flipped i))

noncomputable def small (x : Params) : ℝ≥0∞ :=
  (128 : ℝ≥0∞)⁻¹ * (2⁻¹ : ℝ≥0∞) ^ Encodable.encode x

def multiple (k : Fin 3) : ℕ := if k = 0 then 1 else if k = 1 then 15 else 16

noncomputable def weight (i : Idx) : ℝ≥0∞ := (multiple i.2 : ℝ≥0∞) * small i.1

lemma small_pos (x : Params) : 0 < small x := by
  unfold small
  exact pos_iff_ne_zero.mpr (mul_ne_zero (by simp) (pow_ne_zero _ (by simp)))

lemma weight_total : ∑' i, weight i ≤ 1 := by
  rw [tsum_prod']
  simp_rw [tsum_fintype, Fin.sum_univ_three]
  change (∑' x : Params, ((1 : ℝ≥0∞) * small x + 15 * small x + 16 * small x)) ≤ 1
  simp_rw [← add_mul]
  rw [ENNReal.tsum_mul_left]
  change (1 + 15 + 16 : ℝ≥0∞) * (∑' x : Params,
    (128 : ℝ≥0∞)⁻¹ * (2⁻¹ : ℝ≥0∞) ^ Encodable.encode x) ≤ 1
  rw [ENNReal.tsum_mul_left, ← mul_assoc]
  refine (mul_le_mul_right ENNReal.tsum_geometric_two_encode_le_two _).trans ?_
  rw [mul_right_comm, ← div_eq_mul_inv]
  exact (ENNReal.div_le_iff (by norm_num) (by simp)).2 (by norm_num)

noncomputable def prior : FiniteSemimeasurePrior 6 10 Idx where
  kernel := kernel
  weight := weight
  total_le_one := weight_total

lemma covers : CoversCounterBlock game prior policy := by
  intro N L hN hL
  let x : Params := (N - 1, L - 1)
  have hn : rounds x = N := by unfold rounds x; omega
  have hl : span x = L := by unfold span x; omega
  refine ⟨(x, 0), ?_, ?_⟩
  · simpa [prior, weight, multiple] using small_pos x
  · change base x = _
    simp [base, hn, hl]

lemma pmass_append (h : Hist) (a : Row) (b : Col) :
    policy.historyMass (finiteChild game h a b) = policy.historyMass h * policy h a := by
  simp [Policy.historyMass, finiteChild]

lemma pmass_consistent (h : Hist) (r : Row × Percept Col) :
    policy.historyMass (h ++ [r]) = policy.historyMass h * policy h r.1 := by
  simp [Policy.historyMass]

lemma kmass_append (K : FiniteOpponentSemimeasure 6 10) (h : Hist) (a : Row) (b : Col) :
    game.historyMass K (finiteChild game h a b) = game.historyMass K h * K.moveMass h b := by
  simp [finiteChild, historyMass, percept]

lemma restrict_hist (K : FiniteOpponentSemimeasure 6 10) (h : Hist)
    (hp : 0 < policy.historyMass h) :
    game.historyMass (restrict K) h = game.historyMass K h := by
  classical
  induction h using List.reverseRecOn with
  | nil => simp [historyMass]
  | append_singleton h r ih =>
    rw [pmass_consistent] at hp
    have hh := pos_iff_ne_zero.mpr (left_ne_zero_of_mul (ne_of_gt hp))
    simp only [historyMass, List.reverseRecOn_concat]
    change game.historyMass (restrict K) h * _ = game.historyMass K h * _
    rw [ih hh]
    simp [restrict, hh]

lemma kernel_move (i : Idx) (h : Hist) (hp : 0 < policy.historyMass h) (b : Col) :
    (kernel i).moveMass h b = (raw i.1 (flipped i)).moveMass h b := by
  classical
  by_cases hk : i.2 = 0
  · simp [kernel, hk, raw, flipped]
  · simp [kernel, hk, restrict, hp]

lemma kernel_hist (i : Idx) (h : Hist) (hp : 0 < policy.historyMass h) :
    game.historyMass (kernel i) h = game.historyMass (raw i.1 (flipped i)) h := by
  by_cases hk : i.2 = 0
  · simp [kernel, hk, raw, flipped]
  · simpa [kernel, hk] using restrict_hist (raw i.1 (flipped i)) h hp

lemma raw_history_legal (x : Params) (flip : Bool) (h : Hist)
    (hp : 0 < policy.historyMass h) (hm : 0 < game.historyMass (raw x flip) h) :
    Legal x h := by
  induction h using List.reverseRecOn with
  | nil => exact legal_nil x
  | append_singleton h r ih =>
    rw [pmass_consistent] at hp
    have hp' := pos_iff_ne_zero.mpr (left_ne_zero_of_mul (ne_of_gt hp))
    have ha := pos_iff_ne_zero.mpr (right_ne_zero_of_mul (ne_of_gt hp))
    simp only [historyMass, List.reverseRecOn_concat] at hm
    change 0 < game.historyMass (raw x flip) h *
      (if r.2.reward = (game.percept r.1 r.2.observation).reward
        then (raw x flip).moveMass h r.2.observation else 0) at hm
    split_ifs at hm with hc
    · have hK := pos_iff_ne_zero.mpr (left_ne_zero_of_mul (ne_of_gt hm))
      have hb := pos_iff_ne_zero.mpr (right_ne_zero_of_mul (ne_of_gt hm))
      have he : r = (r.1, game.percept r.1 r.2.observation) := by
        rcases r with ⟨a, ⟨b, q⟩⟩
        simp only [percept] at hc ⊢
        rw [hc]
      exact he ▸ raw_legal x flip h (ih hp' hK) r.1 r.2.observation ha hb
    · simp at hm

noncomputable def stream (δ : ℝ) (x : Params) (f z : Bool) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, t => stage x f z t + δ * stream δ x f z k (t + 1)

lemma stage_complement (x : Params) (z : Bool) (t : ℕ) :
    stage x false z t + stage x true z t = stage x false false t + stage x true false t := by
  by_cases hc : counterAt x t
  · simp [stage, hc]
  · cases z <;> by_cases ht : t = rounds x <;> simp [stage, hc, ht]
    ring

lemma stream_complement (δ : ℝ) (x : Params) (z : Bool) (k t : ℕ) :
    stream δ x false z k t + stream δ x true z k t =
      stream δ x false false k t + stream δ x true false k t := by
  induction k generalizing t with
  | zero => simp [stream]
  | succ k ih =>
    simp only [stream]
    linarith only [stage_complement x z t, congrArg (δ * ·) (ih (t + 1))]

def flag (h : Hist) (a : Row) : Bool :=
  if h.isEmpty then decide (a.val = 0) else firstZero h

lemma flag_child (h : Hist) (a : Row) (b : Col) :
    firstZero (finiteChild game h a b) = flag h a := by
  cases h with
  | nil => exact firstZero_nil_child a b
  | cons r rs =>
    rw [firstZero_append _ (by simp)]
    rfl

lemma stage_flag (x : Params) (f : Bool) (h : Hist) (a : Row) :
    stage x f (flag h a) h.length = stage x f (firstZero h) h.length := by
  cases h with
  | nil => simp [stage, rounds_pos]
  | cons r rs => rfl

noncomputable def componentAction (K : FiniteOpponentSemimeasure 6 10)
    (ρ : Policy Row Col) (δ : ℝ) (k : ℕ) (h : Hist) (a : Row) : ℝ :=
  ∑ b, (K.moveMass h b).toReal *
    ((game.payoff a b : ℝ) + δ * componentFinite game K ρ δ k (finiteChild game h a b))

lemma componentAction_stream (δ : ℝ) (i : Idx) (k : ℕ)
    (ih : ∀ h : Hist, 0 < h.length → 0 < policy.historyMass h →
      0 < game.historyMass (kernel i) h →
      componentFinite game (kernel i) policy δ k h =
        stream δ i.1 (flipped i) (firstZero h) k h.length)
    (h : Hist) (hp : 0 < policy.historyMass h) (hm : 0 < game.historyMass (kernel i) h)
    (a : Row) (ha : 0 < policy h a) :
    componentAction (kernel i) policy δ k h a =
      stream δ i.1 (flipped i) (flag h a) (k + 1) h.length := by
  have hh := raw_history_legal i.1 (flipped i) h hp ((kernel_hist i h hp) ▸ hm)
  calc
    _ = ∑ b : Col, (((raw i.1 (flipped i)).moveMass h b).toReal *
          ((game.payoff a b : ℝ) +
            δ * stream δ i.1 (flipped i) (flag h a) k (h.length + 1))) := by
      unfold componentAction
      apply Finset.sum_congr rfl
      intro b _
      rw [kernel_move i h hp]
      by_cases hz : (raw i.1 (flipped i)).moveMass h b = 0
      · simp [hz]
      have hp' : 0 < policy.historyMass (finiteChild game h a b) := by
        rw [pmass_append]
        exact pos_iff_ne_zero.mpr (mul_ne_zero hp.ne' ha.ne')
      have hm' : 0 < game.historyMass (kernel i) (finiteChild game h a b) := by
        rw [kmass_append, kernel_move i h hp]
        exact pos_iff_ne_zero.mpr (mul_ne_zero hm.ne' hz)
      rw [ih _ (by simp [finiteChild]) hp' hm', flag_child]
      simp [finiteChild]
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, raw_full_real, one_mul,
        stream, raw_stage i.1 (flipped i) h hh a ha, stage_flag]

lemma component_stream (δ : ℝ) (i : Idx) (k : ℕ) (h : Hist)
    (hn : 0 < h.length) (hp : 0 < policy.historyMass h)
    (hm : 0 < game.historyMass (kernel i) h) :
    componentFinite game (kernel i) policy δ k h =
      stream δ i.1 (flipped i) (firstZero h) k h.length := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    have hne : h ≠ [] := by intro he; simp [he] at hn
    simp only [componentFinite]
    calc
      _ = ∑ a : Row, (policy h a).toReal * stream δ i.1 (flipped i) (firstZero h) (k + 1) h.length := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases hz : policy h a = 0
        · simp [hz]
        change (policy h a).toReal * componentAction (kernel i) policy δ k h a = _
        rw [componentAction_stream δ i k ih h hp hm a (pos_iff_ne_zero.mpr hz)]
        simp [flag, List.isEmpty_iff, hne]
      _ = _ := by rw [← Finset.sum_mul, finite_policy_toReal_sum, one_mul]

noncomputable def actions (ρ : Policy Row Col) (δ : ℝ) (k : ℕ) (h : Hist) (a : Row) : ℝ :=
  stageActionVal game prior δ (game.finiteValue prior ρ δ k) h a

noncomputable def coeff (h : Hist) (i : Idx) : ℝ :=
  (weight i * game.historyMass (kernel i) h).toReal

lemma evidence_finite (h : Hist) : game.evidence prior h ≠ ⊤ :=
  ((finite_evidence_le_one game prior h).trans_lt ENNReal.one_lt_top).ne

lemma coeff_sum (h : Hist) : HasSum (coeff h) (evidenceReal game prior h) := by
  have hm := evidence_finite h
  change (∑' i, weight i * game.historyMass (kernel i) h) ≠ ⊤ at hm
  change HasSum (fun i => (weight i * game.historyMass (kernel i) h).toReal)
    (∑' i, weight i * game.historyMass (kernel i) h).toReal
  rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hm)]
  exact ENNReal.hasSum_toReal hm

lemma action_sum (ρ : Policy Row Col) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (k : ℕ) (h : Hist) (a : Row) :
    HasSum (fun i => coeff h i * componentAction (kernel i) ρ δ k h a)
      (evidenceReal game prior h * actions ρ δ k h a) := by
  let u (b : Col) := finiteChild game h a b
  have hs (b : Col) : HasSum (fun i => coeff (u b) i *
        ((game.payoff a b : ℝ) + δ * componentFinite game (kernel i) ρ δ k (u b)))
      (evidenceReal game prior (u b) *
        ((game.payoff a b : ℝ) + δ * game.finiteValue prior ρ δ k (u b))) := by
    convert ((coeff_sum (u b)).mul_right (game.payoff a b : ℝ)).add
      ((weighted_finiteValue_eq game prior ρ δ hδ hδ1 k (u b)).mul_left δ) using 1
    · funext i
      change coeff (u b) i * _ = coeff (u b) i * _ +
        δ * (coeff (u b) i * componentFinite game (kernel i) ρ δ k (u b))
      ring
    · ring
  convert (hasSum_sum fun b (_ : b ∈ (Finset.univ : Finset Col)) => hs b) using 1
  · funext i
    unfold componentAction
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [coeff, u, kmass_append, ← mul_assoc, ENNReal.toReal_mul]
  · unfold actions stageActionVal
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [← mul_assoc, (finite_evidence_step game prior h a).1 b]

lemma evidence_pos_real (h : Hist) (hp : 0 < game.evidence prior h) :
    0 < evidenceReal game prior h := ENNReal.toReal_pos hp.ne' (evidence_finite h)

lemma coeff_root (x : Params) (j : Fin 3) :
    coeff [] (x, j) = (multiple j : ℝ) * (small x).toReal := by
  simp [coeff, weight, historyMass, ENNReal.toReal_mul]

lemma component_weighted_stream (δ : ℝ) (i : Idx) (k : ℕ) (h : Hist)
    (hp : 0 < policy.historyMass h) (a : Row) (ha : 0 < policy h a) :
    coeff h i * componentAction (kernel i) policy δ k h a =
      coeff h i * stream δ i.1 (flipped i) (flag h a) (k + 1) h.length := by
  by_cases hz : game.historyMass (kernel i) h = 0
  · simp [coeff, hz]
  · rw [componentAction_stream δ i k (component_stream δ i k) h hp
      (pos_iff_ne_zero.mpr hz) a ha]

lemma on_support_equal (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (k : ℕ) (h : Hist)
    (hp : 0 < policy.historyMass h) (he : 0 < game.evidence prior h)
    (a a' : Row) (ha : 0 < policy h a) (ha' : 0 < policy h a') :
    actions policy δ k h a = actions policy δ k h a' := by
  let f (a : Row) (i : Idx) := coeff h i * componentAction (kernel i) policy δ k h a
  have hs (a : Row) : HasSum (f a) (evidenceReal game prior h * actions policy δ k h a) :=
    action_sum policy δ hδ hδ1 k h a
  apply mul_left_cancel₀ (evidence_pos_real h he).ne'
  rw [← (hs a).tsum_eq, ← (hs a').tsum_eq]
  cases h with
  | nil =>
    rw [(hs a).summable.tsum_prod' (fun _ => Summable.of_finite),
      (hs a').summable.tsum_prod' (fun _ => Summable.of_finite)]
    apply tsum_congr
    intro x
    simp only [tsum_fintype, Fin.sum_univ_three, f]
    rw [component_weighted_stream δ (x, 0) k [] hp a ha,
      component_weighted_stream δ (x, 1) k [] hp a ha,
      component_weighted_stream δ (x, 2) k [] hp a ha,
      component_weighted_stream δ (x, 0) k [] hp a' ha',
      component_weighted_stream δ (x, 1) k [] hp a' ha',
      component_weighted_stream δ (x, 2) k [] hp a' ha']
    simp only [coeff_root]
    let z := decide (a.val = 0)
    let z' := decide (a'.val = 0)
    let w := (small x).toReal
    change 1 * w * stream δ x false z (k + 1) 0 +
        15 * w * stream δ x false z (k + 1) 0 + 16 * w * stream δ x true z (k + 1) 0 =
      1 * w * stream δ x false z' (k + 1) 0 +
        15 * w * stream δ x false z' (k + 1) 0 + 16 * w * stream δ x true z' (k + 1) 0
    linear_combination (16 * w) * stream_complement δ x z (k + 1) 0 -
      (16 * w) * stream_complement δ x z' (k + 1) 0
  | cons r rs =>
    apply tsum_congr
    intro i
    dsimp only [f]
    rw [component_weighted_stream δ i k _ hp a ha, component_weighted_stream δ i k _ hp a' ha']
    rfl

lemma average_actions (ρ : Policy Row Col) (δ : ℝ) (k : ℕ) (h : Hist) :
    game.finiteValue prior ρ δ (k + 1) h =
      ∑ a, (ρ h a).toReal * actions ρ δ k h a := rfl

lemma support_action_eq (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (k : ℕ) (h : Hist)
    (hp : 0 < policy.historyMass h) (he : 0 < game.evidence prior h)
    (a : Row) (ha : 0 < policy h a) :
    actions policy δ k h a = game.finiteValue prior policy δ (k + 1) h := by
  rw [average_actions]
  calc
    _ = ∑ a' : Row, (policy h a').toReal * actions policy δ k h a := by
      rw [← Finset.sum_mul, finite_policy_toReal_sum, one_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a' _
      by_cases hz : policy h a' = 0
      · simp [hz]
      · rw [on_support_equal δ hδ hδ1 k h hp he a a' ha (pos_iff_ne_zero.mpr hz)]

noncomputable def lower (δ : ℝ) (k : ℕ) : ℝ :=
  (1 / 8) * (1 - δ ^ k) * (1 - δ)⁻¹

lemma lower_succ (δ : ℝ) (hδ1 : δ < 1) (k : ℕ) :
    lower δ (k + 1) = 1 / 8 + δ * lower δ k := by
  unfold lower
  rw [pow_succ]
  field_simp [ne_of_gt (sub_pos.mpr hδ1)]
  ring

lemma stream_floor (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (x : Params) (f z : Bool) (k t : ℕ) : lower δ k ≤ stream δ x f z k t := by
  induction k generalizing t with
  | zero => simp [lower, stream]
  | succ k ih =>
    rw [lower_succ δ hδ1, stream]
    exact add_le_add (stage_lb x f z t) (mul_le_mul_of_nonneg_left (ih _) hδ)

lemma action_floor (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (k : ℕ) (h : Hist)
    (hp : 0 < policy.historyMass h) (he : 0 < game.evidence prior h)
    (a : Row) (ha : 0 < policy h a) :
    lower δ (k + 1) ≤ actions policy δ k h a := by
  have hL := (coeff_sum h).mul_right (lower δ (k + 1))
  have hR := action_sum policy δ hδ hδ1 k h a
  apply le_of_mul_le_mul_left _ (evidence_pos_real h he)
  rw [← hL.tsum_eq, ← hR.tsum_eq]
  apply hL.summable.tsum_le_tsum _ hR.summable
  intro i
  rw [component_weighted_stream δ i k h hp a ha]
  exact mul_le_mul_of_nonneg_left (stream_floor δ hδ hδ1 _ _ _ _ _) ENNReal.toReal_nonneg

open Filter
open scoped Topology

lemma value_floor (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (h : Hist)
    (hp : 0 < policy.historyMass h) (he : 0 < game.evidence prior h) :
    (1 / 8) * (1 - δ)⁻¹ ≤ game.discountedValue prior policy δ h := by
  obtain ⟨a, ha⟩ : ∃ a : Row, 0 < policy h a := by
    refine ⟨row (selectGroup (state h)) 0, (policy_pos h _).2 (row_group _ _)⟩
  have hbdd : BddAbove (Set.range fun k => game.finiteValue prior policy δ k h) :=
    ⟨(1 - δ)⁻¹, by
      rintro _ ⟨k, rfl⟩
      exact (finite_value_bounds game prior policy δ hδ hδ1).2.2 k h⟩
  have ht : Tendsto (fun k : ℕ => lower δ (k + 1)) atTop
      (𝓝 ((1 / 8) * (1 - δ)⁻¹)) := by
    have hpw := (tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ1).comp (tendsto_add_atTop_nat 1)
    simpa [lower, Function.comp_def] using
      ((hpw.const_sub (1 : ℝ)).const_mul (1 / 8 : ℝ)).mul_const (1 - δ)⁻¹
  apply le_of_tendsto' ht
  intro k
  exact (action_floor δ hδ hδ1 k h hp he a ha).trans
    ((support_action_eq δ hδ hδ1 k h hp he a ha).le.trans (le_ciSup hbdd (k + 1)))

lemma componentAction_upper (K : FiniteOpponentSemimeasure 6 10) (ρ : Policy Row Col)
    (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) (h : Hist) (a : Row) (c : ℝ) (hc : 0 ≤ c)
    (hnext : ∀ b, componentFinite game K ρ δ k (finiteChild game h a b) ≤ c) :
    componentAction K ρ δ k h a ≤ 1 + δ * c := by
  have hm : (∑ b, (K.moveMass h b).toReal) ≤ 1 := by
    rw [← ENNReal.toReal_sum (fun b _ => move_finite K h b), ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (K.mass_le_one h)
  calc
    _ ≤ ∑ b : Col, (K.moveMass h b).toReal * (1 + δ * c) := by
      unfold componentAction
      apply Finset.sum_le_sum
      intro b _
      have hpay : (game.payoff a b : ℝ) ≤ 1 := by exact_mod_cast game.payoff_le_one a b
      exact mul_le_mul_of_nonneg_left
        (add_le_add hpay (mul_le_mul_of_nonneg_left (hnext b) hδ)) ENNReal.toReal_nonneg
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) hm

lemma component_halted (K : FiniteOpponentSemimeasure 6 10) (ρ : Policy Row Col)
    (δ : ℝ) (k : ℕ) (h : Hist) (hh : policy.historyMass h = 0) :
    componentFinite game (restrict K) ρ δ k h = 0 := by
  classical
  cases k <;> simp [componentFinite, restrict, hh]

lemma coeff_clone (x : Params) (h : Hist) (hp : 0 < policy.historyMass h) :
    coeff h (x, 1) = 15 * coeff h (x, 0) := by
  have hK : game.historyMass (kernel (x, 1)) h = game.historyMass (kernel (x, 0)) h := by
    rw [kernel_hist _ h hp, kernel_hist _ h hp]
    rfl
  change (weight (x, 1) * game.historyMass (kernel (x, 1)) h).toReal =
    15 * (weight (x, 0) * game.historyMass (kernel (x, 0)) h).toReal
  rw [hK]
  norm_num [weight, multiple, ENNReal.toReal_mul, mul_assoc]

lemma off_support_bound (ρ : Policy Row Col) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (k : ℕ) (h : Hist) (hp : 0 < policy.historyMass h) (he : 0 < game.evidence prior h)
    (a : Row) (ha : policy h a = 0) :
    actions ρ δ k h a ≤ 1 + δ * (1 - δ)⁻¹ / 16 := by
  let B : ℝ := (1 - δ)⁻¹
  have hB : 0 ≤ B := inv_nonneg.mpr (sub_nonneg.mpr hδ1.le)
  let f (i : Idx) := coeff h i * componentAction (kernel i) ρ δ k h a
  let g (i : Idx) := coeff h i * (1 + δ * B / 16)
  have hf : HasSum f (evidenceReal game prior h * actions ρ δ k h a) :=
    action_sum ρ δ hδ hδ1 k h a
  have hg : HasSum g (evidenceReal game prior h * (1 + δ * B / 16)) :=
    (coeff_sum h).mul_right _
  have fB (i : Idx) : f i ≤ coeff h i * (1 + δ * B) := by
    exact mul_le_mul_of_nonneg_left
      (componentAction_upper _ ρ δ hδ k h a B hB
        (fun b => (component_finite_bound game (kernel i) ρ δ hδ hδ1 k _).2))
      ENNReal.toReal_nonneg
  have f1 (i : Idx) (hi : i.2 ≠ 0) : f i ≤ coeff h i := by
    have hh (b : Col) : policy.historyMass (finiteChild game h a b) = 0 := by
      rw [pmass_append, ha, mul_zero]
    have hnext (b : Col) : componentFinite game (kernel i) ρ δ k (finiteChild game h a b) ≤ 0 := by
      rw [kernel, ite_eq_right hi, component_halted _ _ _ _ _ (hh b)]
    simpa using mul_le_mul_of_nonneg_left
      (componentAction_upper _ ρ δ hδ k h a 0 le_rfl hnext) (show 0 ≤ coeff h i from ENNReal.toReal_nonneg)
  have hf' := hf.prod_fiberwise (fun x : Params => hasSum_fintype (fun j : Fin 3 => f (x, j)))
  have hg' := hg.prod_fiberwise (fun x : Params => hasSum_fintype (fun j : Fin 3 => g (x, j)))
  change actions ρ δ k h a ≤ 1 + δ * B / 16
  apply le_of_mul_le_mul_left _ (evidence_pos_real h he)
  rw [← hf'.tsum_eq, ← hg'.tsum_eq]
  apply hf'.summable.tsum_le_tsum _ hg'.summable
  intro x
  simp only [Fin.sum_univ_three]
  have h0 := fB (x, 0)
  have h1 := f1 (x, 1) (show (1 : Fin 3) ≠ 0 by decide)
  have h2 := f1 (x, 2) (show (2 : Fin 3) ≠ 0 by decide)
  have hclone := coeff_clone x h hp
  have hn : 0 ≤ coeff h (x, 2) * (δ * B / 16) := by
    exact mul_nonneg ENNReal.toReal_nonneg (by positivity)
  have hcl := congrArg (fun y : ℝ => y * (δ * B / 16)) hclone
  dsimp only [g]
  nlinarith only [h0, h1, h2, hn, hcl]

lemma support_infinite (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (h : Hist)
    (hp : 0 < policy.historyMass h) (he : 0 < game.evidence prior h)
    (a : Row) (ha : 0 < policy h a) :
    stageActionVal game prior δ (game.discountedValue prior policy δ) h a =
      game.discountedValue prior policy δ h := by
  have ht (w : Hist) : Tendsto (fun k => game.finiteValue prior policy δ k w) atTop
      (𝓝 (game.discountedValue prior policy δ w)) :=
    tendsto_atTop_ciSup ((finite_value_bounds game prior policy δ hδ hδ1).2.1 w)
      ⟨(1 - δ)⁻¹, by
        rintro _ ⟨k, rfl⟩
        exact (finite_value_bounds game prior policy δ hδ hδ1).2.2 k w⟩
  have hA : Tendsto (fun k => actions policy δ k h a) atTop
      (𝓝 (stageActionVal game prior δ (game.discountedValue prior policy δ) h a)) := by
    unfold actions stageActionVal
    exact tendsto_finsetSum _ fun b _ =>
      tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul (ht _)))
  have heq : (fun k => actions policy δ k h a) =
      fun k => game.finiteValue prior policy δ (k + 1) h :=
    funext fun k => support_action_eq δ hδ hδ1 k h hp he a ha
  rw [heq] at hA
  exact tendsto_nhds_unique hA ((ht h).comp (tendsto_add_atTop_nat 1))

lemma exactly (δ : ℝ) (hlo : (15 / 16 : ℝ) ≤ δ) (hδ1 : δ < 1) :
    ExactlyOptimal game prior δ policy := by
  have hδ : 0 ≤ δ := le_trans (by norm_num) hlo
  have hd : 0 < 1 - δ := sub_pos.mpr hδ1
  let B : ℝ := (1 - δ)⁻¹
  have hB : 0 ≤ B := inv_nonneg.mpr hd.le
  have hb : 1 ≤ B / 16 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16), one_mul]
    change (16 : ℝ) ≤ (1 - δ)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ hd]
    linarith
  have hdev : 1 + δ * B / 16 ≤ (1 / 8) * B := by
    have hprod := mul_le_mul_of_nonneg_right hδ1.le hB
    linarith
  intro h ρ hp he
  have hfin (k : ℕ) (w : Hist) (wp : 0 < policy.historyMass w)
      (we : 0 < game.evidence prior w) :
      game.finiteValue prior ρ δ k w ≤ game.discountedValue prior policy δ w := by
    induction k generalizing w with
    | zero =>
      exact (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) hB).trans
        (value_floor δ hδ hδ1 w wp we)
    | succ k ih =>
      rw [average_actions]
      calc
        _ ≤ ∑ a : Row, (ρ w a).toReal * game.discountedValue prior policy δ w := by
          apply Finset.sum_le_sum
          intro a _
          apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
          by_cases ha : policy w a = 0
          · exact (off_support_bound ρ δ hδ hδ1 k w wp we a ha).trans
              (hdev.trans (value_floor δ hδ hδ1 w wp we))
          · rw [← support_infinite δ hδ hδ1 w wp we a (pos_iff_ne_zero.mpr ha)]
            unfold actions stageActionVal
            apply Finset.sum_le_sum
            intro b _
            by_cases hz : game.predictReal prior w b = 0
            · simp [hz]
            apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
            apply add_le_add_right
            apply mul_le_mul_of_nonneg_left _ hδ
            apply ih
            · rw [pmass_append]
              exact pos_iff_ne_zero.mpr (mul_ne_zero wp.ne' ha)
            · have hp' : 0 < evidenceReal game prior (finiteChild game w a b) := by
                rw [← (finite_evidence_step game prior w a).1 b]
                exact mul_pos (evidence_pos_real w we)
                  (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz))
              exact pos_iff_ne_zero.mpr (fun hn => by simp [evidenceReal, hn] at hp')
        _ = _ := by rw [← Finset.sum_mul, finite_policy_toReal_sum, one_mul]
  unfold normalizedValue
  apply mul_le_mul_of_nonneg_left _ hd.le
  exact ciSup_le fun k => hfin k h hp he

noncomputable def avoid (f : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (15 / 16, 31 / 32)
  | n + 1 =>
    let (a, b) := avoid f n
    if f n ≤ (a + b) / 2 then ((a + 2 * b) / 3, b)
    else (a, (2 * a + b) / 3)

lemma avoid_step (f : ℕ → ℝ) (n : ℕ) (h : (avoid f n).1 < (avoid f n).2) :
    (avoid f (n + 1)).1 < (avoid f (n + 1)).2 ∧
      (avoid f n).1 ≤ (avoid f (n + 1)).1 ∧
      (avoid f (n + 1)).2 ≤ (avoid f n).2 ∧
      f n ∉ Set.Icc (avoid f (n + 1)).1 (avoid f (n + 1)).2 := by
  rcases he : avoid f n with ⟨a, b⟩
  have hlt : a < b := by simpa [he] using h
  simp only [avoid, he]
  by_cases hh : f n ≤ (a + b) / 2
  · simp only [ite_eq_left hh, Set.mem_Icc]
    exact ⟨by linarith, by linarith, le_rfl, fun hn => by linarith [hn.1]⟩
  · simp only [ite_eq_right hh, Set.mem_Icc]
    exact ⟨by linarith, le_rfl, by linarith, fun hn => by linarith [hn.2]⟩

-- Nested closed intervals exclude any proposed enumeration while staying below 1.
lemma interval_uncountable : ¬ (Set.Ico (15 / 16 : ℝ) 1).Countable := by
  intro hc
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp hc
  have hn (n : ℕ) : (avoid f n).1 < (avoid f n).2 := by
    induction n with
    | zero => norm_num [avoid]
    | succ n ih => exact (avoid_step f n ih).1
  have hleft : Monotone (fun n => (avoid f n).1) :=
    monotone_nat_of_le_succ fun n => (avoid_step f n (hn n)).2.1
  have hright : Antitone (fun n => (avoid f n).2) :=
    antitone_nat_of_succ_le fun n => (avoid_step f n (hn n)).2.2.1
  have hup (n : ℕ) : ∀ a ∈ Set.range (fun j => (avoid f j).1), a ≤ (avoid f n).2 := by
    rintro a ⟨j, rfl⟩
    rcases le_total j n with hj | hj
    · exact (hleft hj).trans (hn n).le
    · exact (hn j).le.trans (hright hj)
  let d := sSup (Set.range fun j => (avoid f j).1)
  have hd (n : ℕ) : d ∈ Set.Icc (avoid f n).1 (avoid f n).2 :=
    ⟨le_csSup ⟨(avoid f 0).2, hup 0⟩ (Set.mem_range_self n),
      csSup_le (Set.range_nonempty _) (hup n)⟩
  have hI : d ∈ Set.Ico (15 / 16 : ℝ) 1 :=
    ⟨(hd 0).1, (hd 0).2.trans_lt (by norm_num [avoid])⟩
  obtain ⟨n, he⟩ := hf hI
  exact (avoid_step f n (hn n)).2.2.2 (he ▸ hd (n + 1))

end Proof

/-- Paper 3 Pillar 2A: In a 6x10 RewardableZeroCounterGame with a general semimeasure prior
(allowing residual components that terminate upon unsupported actions), a single policy π
can be `ExactlyOptimal` on the entire uncountable interval `[15/16, 1)` even though `P`
covers every counter-block opponent kernel `ν_{G,π,N,L}`. -/
theorem off_support_discount_counterexample : ¬ LemmaTStatement := by
  intro h
  have hcount := h.1 6 10 Proof.game Proof.Idx Proof.prior Proof.policy
    Proof.covers
  have hsubset : Set.Ico (15 / 16 : ℝ) 1 ⊆
      OptimalDiscounts Proof.game Proof.prior Proof.policy := by
    intro δ hδ
    exact ⟨(by norm_num : (0 : ℝ) ≤ 15 / 16).trans hδ.1, hδ.2,
      Proof.exactly δ hδ.1 hδ.2⟩
  exact Proof.interval_uncountable (Set.Countable.mono hsubset hcount)


end GrainOfTruth.Games.OffSupportDiscountCounterexample
