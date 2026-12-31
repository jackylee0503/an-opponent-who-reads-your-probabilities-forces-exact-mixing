import Library.GrainOfTruth.Paper1.Games.FiniteGames

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite

namespace H4MeasurePrior

/-- Decode an `EncodedHistory` back to a `History` (left-inverse of `History.encode`). -/
def decodeHistory {Action Observation : Type*}
    (u : EncodedHistory Action Observation) : History Action Observation :=
  u.map fun (a, obs, rc) => (a, ⟨obs, rc.value⟩)

/-- Wrap an arbitrary (possibly stochastic / subprobability) opponent semimeasure `ν`
by a history preprocessor `f : EncodedHistory → EncodedHistory`. -/
noncomputable def wrapKernel {m n : ℕ}
    (f : EncodedHistory (Fin m) (Fin n) → EncodedHistory (Fin m) (Fin n))
    (ν : FiniteOpponentSemimeasure m n) : FiniteOpponentSemimeasure m n where
  moveMass h b := ν.moveMass (decodeHistory (f h.encode)) b
  mass_le_one h := ν.mass_le_one (decodeHistory (f h.encode))

/-- Every computable deterministic opponent strategy is included in `P` with strictly positive
prior weight. -/
def CoversComputablePureOpponents {m n : ℕ} {Index : Type}
    (P : FiniteSemimeasurePrior m n Index) : Prop :=
  ∀ move : EncodedHistory (Fin m) (Fin n) → Fin n,
    _root_.Computable move →
    ∃ i : Index, 0 < P.weight i ∧ P.kernel i = ofPureOpponent (fun h => move h.encode)

/-- Preprocessor self-dominance of a stochastic opponent semimeasure mixture `P`:
for every computable history preprocessor `f`, there exist a uniform constant `c > 0`
and an injective re-indexing `emb : Index → Index` such that every component `i` has its
wrapped stochastic kernel `wrapKernel f (P.kernel i)` present at `emb i` with weight at least
`c * P.weight i`. -/
def PreprocessorSelfDominating {m n : ℕ} {Index : Type}
    (P : FiniteSemimeasurePrior m n Index) : Prop :=
  ∀ f : EncodedHistory (Fin m) (Fin n) → EncodedHistory (Fin m) (Fin n),
    _root_.Computable f →
    ∃ (c : ℝ) (emb : Index → Index),
      0 < c ∧ Function.Injective emb ∧
        ∀ i : Index,
          ENNReal.ofReal c * P.weight i ≤ P.weight (emb i) ∧
          P.kernel (emb i) = wrapKernel f (P.kernel i)

/-- `ν` is a probability measure on opponent moves after every history: no mass is lost
(the semimeasure defect is zero). -/
def IsMeasureKernel {m n : ℕ} (ν : FiniteOpponentSemimeasure m n) : Prop :=
  ∀ h : History (Fin m) (Fin n), ∑ b : Fin n, ν.moveMass h b = 1

/-- H4-a (Measure-valued rich prior exists): for every finite game dimensions `m, n ≥ 1` there is a
countable mixture prior `P`, indexed by `List Bool`, ALL of whose components are probability
measures (`IsMeasureKernel`), which covers every computable pure opponent, is self-dominating under
every computable history preprocessor, and, whenever the opponent has at least two moves, gives
positive weight to a genuinely stochastic component (`0 < moveMass < 1`; with one move every
measure kernel is deterministic). Composed with `Task1b2Statement` (Batch 2, proved for every
semimeasure prior), this yields uniform impossibility under MEASURE beliefs in every
`RewardableZeroCounterGame`, zero-security games included: the semimeasure defect is not what
makes computable agents fail. -/
def MeasurePriorExistsStatement : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n],
    ∃ P : FiniteSemimeasurePrior m n (List Bool),
      (∀ i, IsMeasureKernel (P.kernel i)) ∧
      CoversComputablePureOpponents P ∧
      PreprocessorSelfDominating P ∧
      (1 < n → ∃ (i : List Bool) (h : History (Fin m) (Fin n)) (b : Fin n),
        0 < P.weight i ∧ 0 < (P.kernel i).moveMass h b ∧ (P.kernel i).moveMass h b < 1)

namespace Proof

open Nat.Partrec (Code)

variable {m n : ℕ}

theorem uniform_sum [NeZero n] : (∑ _ : Fin n, (n : ℝ≥0∞)⁻¹) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne n) (ENNReal.natCast_ne_top n)

noncomputable def uniformKernel (m n : ℕ) [NeZero n] : FiniteOpponentSemimeasure m n where
  moveMass _ _ := (n : ℝ≥0∞)⁻¹
  mass_le_one _ := (uniform_sum (n := n)).le

theorem uniform_measure [NeZero n] : IsMeasureKernel (uniformKernel m n) :=
  fun _ => uniform_sum

theorem wrap_uniform [NeZero n] (f : Enc m n → Enc m n) :
    wrapKernel f (uniformKernel m n) = uniformKernel m n := rfl

theorem pure_measure (move : History (Fin m) (Fin n) → Fin n) :
    IsMeasureKernel (ofPureOpponent move) := by
  intro h
  simp [ofPureOpponent]

theorem wrap_measure (f : Enc m n → Enc m n) {K : FiniteOpponentSemimeasure m n}
    (hK : IsMeasureKernel K) : IsMeasureKernel (wrapKernel f K) :=
  fun h => hK (decodeHistory (f h.encode))

noncomputable def runCode {α β : Type} [Encodable α] [Encodable β]
    (c : Code) (x : α) (fallback : β) : β := by
  classical
  exact ((c.eval (Encodable.encode x)).bind
    (fun k => (Encodable.decode (α := β) k : Part β))).getOrElse fallback

theorem exists_runCode {α β : Type} [Primcodable α] [Primcodable β]
    (f : α → β) (hf : _root_.Computable f) :
    ∃ c : Code, ∀ x fallback, runCode c x fallback = f x := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
  refine ⟨c, fun x fallback => ?_⟩
  simp [runCode, hc, Encodable.encodek, Part.getOrElse]

def natToBits (k : ℕ) : List Bool := List.replicate k true ++ [false]

def splitUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: p => some (0, p)
  | true :: p => (splitUnary p).map fun (k, rest) => (k + 1, rest)

theorem splitUnary_bits (k : ℕ) (p : List Bool) :
    splitUnary (natToBits k ++ p) = some (k, p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change splitUnary (true :: (natToBits k ++ p)) = some (k + 1, p)
    rw [splitUnary, ih]
    rfl

theorem splitUnary_sound {p : List Bool} {k : ℕ} {rest : List Bool}
    (h : splitUnary p = some (k, rest)) : p = natToBits k ++ rest := by
  induction p generalizing k rest with
  | nil => simp [splitUnary] at h
  | cons b p ih =>
    cases b with
    | false =>
      simp only [splitUnary, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | true =>
      cases hs : splitUnary p with
      | none => simp [splitUnary, hs] at h
      | some x =>
        obtain ⟨j, tail⟩ := x
        simp only [splitUnary, hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [ih hs]
        simp [natToBits, List.replicate_succ]

theorem unary_append_eq {k j : ℕ} {p q : List Bool}
    (h : natToBits k ++ p = natToBits j ++ q) : k = j ∧ p = q := by
  simpa only [splitUnary_bits, Option.some.injEq, Prod.mk.injEq] using congrArg splitUnary h

def baseBits (k : ℕ) : List Bool := false :: natToBits k

def wrapBits (k : ℕ) : List Bool := true :: natToBits k

/-- Valid program strings: `wrapBits k₁ ++ … ++ wrapBits kⱼ ++ baseBits k`. -/
def isValid : List Bool → Bool
  | [] => false
  | false :: p =>
    match splitUnary p with
    | some (_, rest) => rest.isEmpty
    | none => false
  | true :: p =>
    match _hs : splitUnary p with
    | some (_, rest) => isValid rest
    | none => false
termination_by p => p.length
decreasing_by
  have he := congrArg List.length (splitUnary_sound _hs)
  simp only [List.length_append, List.length_cons] at he ⊢
  omega

theorem isValid_base (k : ℕ) : isValid (baseBits k) = true := by
  rw [baseBits, isValid, ← List.append_nil (natToBits k), splitUnary_bits]
  rfl

theorem isValid_wrap (k : ℕ) (p : List Bool) : isValid (wrapBits k ++ p) = isValid p := by
  rw [wrapBits, List.cons_append, isValid]
  split
  · rename_i rest heq
    rw [splitUnary_bits] at heq
    cases heq
    rfl
  · rename_i heq
    rw [splitUnary_bits] at heq
    cases heq

theorem isValid_cases {p : List Bool} (hp : isValid p = true) :
    (∃ k, p = baseBits k) ∨ ∃ k q, p = wrapBits k ++ q ∧ isValid q = true := by
  match p, hp with
  | [], hp =>
    rw [isValid] at hp
    cases hp
  | false :: p', hp =>
    rw [isValid] at hp
    split at hp
    · rename_i k rest heq
      have hr : rest = [] := List.isEmpty_iff.mp hp
      subst hr
      exact Or.inl ⟨k, by rw [baseBits, splitUnary_sound heq, List.append_nil]⟩
    · cases hp
  | true :: p', hp =>
    rw [isValid] at hp
    split at hp
    · rename_i k rest heq
      exact Or.inr ⟨k, rest, by rw [wrapBits, splitUnary_sound heq, List.cons_append], hp⟩
    · cases hp

theorem valid_prefix_free (N : ℕ) : ∀ {p q : List Bool}, p.length ≤ N →
    isValid p = true → isValid q = true → p <+: q → p = q := by
  induction N with
  | zero =>
    intro p q hl hp
    rcases isValid_cases hp with ⟨k, rfl⟩ | ⟨k, r, rfl, _⟩ <;>
      simp [baseBits, wrapBits] at hl
  | succ N ih =>
    intro p q hl hp hq h
    obtain ⟨s, hs⟩ := h
    rcases isValid_cases hp with ⟨k, rfl⟩ | ⟨k, p', rfl, hp'⟩ <;>
      rcases isValid_cases hq with ⟨j, rfl⟩ | ⟨j, q', rfl, hq'⟩
    · have he := unary_append_eq (q := []) (by simpa [baseBits] using (List.cons.inj hs).2)
      simp [baseBits, he.1]
    · simp [baseBits, wrapBits] at hs
    · simp [baseBits, wrapBits] at hs
    · have he := unary_append_eq (p := p' ++ s) (q := q')
        (by simpa [wrapBits, List.append_assoc] using (List.cons.inj hs).2)
      have hl' : p'.length ≤ N := by
        simp [wrapBits, natToBits] at hl
        omega
      rw [he.1, ih hl' hp' hq' ⟨s, he.2⟩]

def dom : Set (List Bool) := {p | isValid p = true}

theorem dom_total : ∑' p, prefixWeight dom p ≤ 1 := by
  change ∑' p, Games.UTM.solomonoffWeight dom p ≤ 1
  rw [tsum_eq_iSup_sum]
  exact iSup_le (Games.UTM.prefixFree_finset_sum_le_one dom
    (fun p hp _ hq h => valid_prefix_free p.length le_rfl hp hq h))

noncomputable def baseKernel (m n : ℕ) [NeZero n] :
    Option Code → FiniteOpponentSemimeasure m n
  | none => uniformKernel m n
  | some c => ofPureOpponent (fun h => runCode c h.encode (0 : Fin n))

theorem base_measure [NeZero n] (o : Option Code) : IsMeasureKernel (baseKernel m n o) := by
  cases o
  · exact uniform_measure
  · exact pure_measure _

noncomputable def evalKernel (m n : ℕ) [NeZero n] :
    List Bool → Option (FiniteOpponentSemimeasure m n)
  | [] => none
  | false :: p => do
    let (k, rest) ← splitUnary p
    if rest.isEmpty then
      (Encodable.decode (α := Option Code) k).map (baseKernel m n)
    else none
  | true :: p =>
    match hs : splitUnary p with
    | none => none
    | some (k, rest) => do
      let c ← Encodable.decode (α := Code) k
      let K ← evalKernel m n rest
      pure (wrapKernel (fun u => runCode c u u) K)
termination_by p => p.length
decreasing_by
  have he := congrArg List.length (splitUnary_sound hs)
  simp only [List.length_append, List.length_cons] at he ⊢
  omega

theorem eval_measure [NeZero n] (p : List Bool) :
    IsMeasureKernel ((evalKernel m n p).getD (uniformKernel m n)) := by
  cases p with
  | nil =>
    rw [evalKernel]
    exact uniform_measure
  | cons tag p =>
    cases tag with
    | false =>
      rw [evalKernel]
      cases hs : splitUnary p with
      | none => exact uniform_measure
      | some codeAndRest =>
        obtain ⟨k, rest⟩ := codeAndRest
        change IsMeasureKernel ((if rest.isEmpty = true then
            (Encodable.decode (α := Option Code) k).map (baseKernel m n) else none).getD
          (uniformKernel m n))
        split
        · cases Encodable.decode (α := Option Code) k with
          | none => exact uniform_measure
          | some o => exact base_measure o
        · exact uniform_measure
    | true =>
      rw [evalKernel]
      split
      · exact uniform_measure
      · rename_i k rest hs
        cases Encodable.decode (α := Code) k with
        | none => exact uniform_measure
        | some c =>
          have hlt : rest.length < (true :: p).length := by
            have he := congrArg List.length (splitUnary_sound hs)
            simp only [List.length_append, List.length_cons] at he ⊢
            omega
          have ih : IsMeasureKernel ((evalKernel m n rest).getD (uniformKernel m n)) :=
            eval_measure rest
          cases he : evalKernel m n rest with
          | none => exact uniform_measure
          | some K =>
            simp only [he, Option.getD_some] at ih
            show IsMeasureKernel (wrapKernel (fun u => runCode c u u) K)
            exact wrap_measure _ ih
termination_by p.length
decreasing_by exact hlt

noncomputable def prior (m n : ℕ) [NeZero n] :
    FiniteSemimeasurePrior m n (List Bool) where
  kernel p := (evalKernel m n p).getD (uniformKernel m n)
  weight := prefixWeight dom
  total_le_one := dom_total

theorem prior_base [NeZero n] (o : Option Code) :
    (prior m n).kernel (baseBits (Encodable.encode o)) = baseKernel m n o := by
  change (evalKernel m n (baseBits (Encodable.encode o))).getD (uniformKernel m n) = _
  rw [baseBits, evalKernel, ← List.append_nil (natToBits (Encodable.encode o)), splitUnary_bits]
  simp

theorem prior_base_weight_pos [NeZero n] (k : ℕ) :
    0 < (prior m n).weight (baseBits k) := by
  have hd : baseBits k ∈ dom := isValid_base k
  simp [prior, prefixWeight, hd, ENNReal.inv_pos]

theorem prior_covers [NeZero n] : CoversComputablePureOpponents (prior m n) := by
  intro move hmove
  obtain ⟨c, hc⟩ := exists_runCode move hmove
  refine ⟨baseBits (Encodable.encode (some c)), prior_base_weight_pos _, ?_⟩
  rw [prior_base]
  simp only [baseKernel, hc]

theorem prior_selfDominating [NeZero n] : PreprocessorSelfDominating (prior m n) := by
  intro f hf
  obtain ⟨c, hc⟩ := exists_runCode f hf
  let k := Encodable.encode c
  let q := wrapBits k
  refine ⟨((2 : ℝ)⁻¹) ^ q.length, fun p => q ++ p, by positivity,
    List.append_right_injective q, fun p => ⟨?_, ?_⟩⟩
  · have hd : q ++ p ∈ dom ↔ p ∈ dom := by
      simp only [dom, Set.mem_ofPred_eq, q, isValid_wrap]
    by_cases hp : p ∈ dom
    · simp only [prior, prefixWeight, hp, hd.mpr hp, ite_true, List.length_append]
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat, ← ENNReal.inv_pow, pow_add, ENNReal.mul_inv] <;> simp
    · simp [prior, prefixWeight, hp]
  · have hfun : (fun u => runCode c u u) = f := funext fun u => hc u u
    change (evalKernel m n (true :: (natToBits k ++ p))).getD (uniformKernel m n) =
      wrapKernel f ((evalKernel m n p).getD (uniformKernel m n))
    rw [evalKernel, splitUnary_bits]
    simp only [k, Encodable.encodek]
    cases evalKernel m n p <;> simp [hfun, wrap_uniform]

theorem prior_stochastic [NeZero n] (hn : 1 < n) :
    ∃ (i : List Bool) (h : History (Fin m) (Fin n)) (b : Fin n),
      0 < (prior m n).weight i ∧
      0 < ((prior m n).kernel i).moveMass h b ∧
      ((prior m n).kernel i).moveMass h b < 1 := by
  refine ⟨baseBits (Encodable.encode (none : Option Code)), [], 0,
    prior_base_weight_pos _, ?_, ?_⟩ <;> rw [prior_base]
  · exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)
  · exact ENNReal.inv_lt_one.mpr (by exact_mod_cast hn)

end Proof

theorem target : MeasurePriorExistsStatement := by
  intro m n _ _
  exact ⟨Proof.prior m n, Proof.eval_measure,
    Proof.prior_covers, Proof.prior_selfDominating, Proof.prior_stochastic⟩

end H4MeasurePrior
