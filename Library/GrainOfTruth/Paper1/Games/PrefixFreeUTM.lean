/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Library.GrainOfTruth.Paper1.Games.FullLengthPrior
public import Library.GrainOfTruth.Paper1.Games.RandomizedLengthPrior
public import Library.GrainOfTruth.Paper1.Games.LengthPrior
public import Library.GrainOfTruth.Paper1.Games.NormalizedStageMinimax
import Library.GrainOfTruth.Paper1.Semimeasure.InitialBayes

/-! # T3+ Axis 1: Full T3 for Every Prefix-Free Universal Prior (`PrefixFreeUTM`)

Promoted from verified TARGET-018 (gate PASS SUBSTANTIVE, 1573 declarations, standard axioms only;
Opus red-team PASS COROLLARY; sprint 20261205-0557).

Generalizes `FullLengthPrior.t3_full_proof` from the single constructor-tree prior `P_len` to
every axiomatic prefix-free universal machine `U : PrefixFreeUTM` (covering all standard
self-delimiting prefix-free UTMs satisfying s-m-n `prefixCompile`), strengthens the deviating
policy to `ρ.Computable`, proves Kraft's inequality `prefixFree_kraft`, instantiates
`PrefixFreeUTM` via `codeUTM` with computable weights, and proves exact Bellman optimality
when `π.Computable` is dropped (`exists_exact_bayes_optimal`).
-/

@[expose] public section

namespace GrainOfTruth.Games.UTM

open Filter
open scoped ENNReal Topology
open GrainOfTruth.MatchingPennies
open GrainOfTruth.Games

/-- A prefix-free universal machine defining a Solomonoff-style opponent semimeasure prior.
Programs are binary strings in a prefix-free domain `dom` with weights `2^(-|p|)`. -/
structure PrefixFreeUTM where
  /-- Prefix-free set of valid binary program strings. -/
  dom : Set (List Bool)
  /-- Prefix-freeness: no valid program is a proper prefix of another. -/
  prefixFree : ∀ p ∈ dom, ∀ q ∈ dom, p <+: q → p = q
  /-- Partial move computed by program `p` on an encoded history (`Part.none` = divergence). -/
  eval : List Bool → EncodedHistory Bool Bool →. Bool
  /-- Universality: every computable pure opponent is computed by some valid program. -/
  universal : ∀ move : EncodedHistory Bool Bool → Bool,
    _root_.Computable move →
    ∃ p ∈ dom, ∀ u : EncodedHistory Bool Bool, eval p u = Part.some (move u)
  /-- Prefix-compiler invariance (s-m-n): for every computable history preprocessor `f`, there is
      a fixed prefix `q` such that `q ++ p` stays in `dom` and runs `p` on `f u`. -/
  prefixCompile : ∀ f : EncodedHistory Bool Bool → EncodedHistory Bool Bool,
    _root_.Computable f →
    ∃ q : List Bool, ∀ p ∈ dom,
      q ++ p ∈ dom ∧ ∀ u : EncodedHistory Bool Bool, eval (q ++ p) u = eval p (f u)

/-- Opponent semimeasure kernel induced by a binary program `p` of `U` (divergence = zero mass). -/
noncomputable def solomonoffKernel (U : PrefixFreeUTM) (p : List Bool) : OpponentSemimeasure where
  moveMass history move := by
    classical
    exact if move ∈ U.eval p history.encode then 1 else 0
  mass_le_one history := by
    classical
    rcases Part.eq_none_or_eq_some (U.eval p history.encode) with hnone | ⟨b, hsome⟩
    · simp [hnone]
    · cases b <;> simp [hsome]

/-- Solomonoff weight `2^(-|p|)` on `dom`, and `0` outside `dom`. -/
noncomputable def solomonoffWeight (dom : Set (List Bool)) (p : List Bool) : ℝ≥0∞ := by
  classical
  exact if p ∈ dom then ((2 : ℝ≥0∞) ^ p.length)⁻¹ else 0

/-- Kraft's inequality certificate for `dom`. -/
def PrefixFreeKraft (dom : Set (List Bool)) : Prop :=
  ∑' p : List Bool, solomonoffWeight dom p ≤ 1

/-- Canonical Solomonoff opponent semimeasure prior induced by `U`. -/
noncomputable def solomonoffPrior (U : PrefixFreeUTM)
    (kraft : PrefixFreeKraft U.dom) : SemimeasurePrior (List Bool) where
  kernel := solomonoffKernel U
  weight := solomonoffWeight U.dom
  total_le_one := kraft

/-- Computability of the prior weights over binary strings. -/
def HasComputableWeights (prior : SemimeasurePrior (List Bool)) : Prop :=
  ∃ weights : List Bool → RationalCode, _root_.Computable weights ∧
    ∀ p, ((weights p).value : ℝ) = (prior.weight p).toReal

/-- Normalized discounted value `(1 - δ) * V`. -/
noncomputable def normalizedValue (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (π : Policy Bool Bool) (δ : ℝ)
    (h : PlayerHistory) : ℝ :=
  (1 - δ) * G.discountedValue prior π δ h

/-- Non-vacuity and sharpness:
1. A concrete `PrefixFreeUTM` with computable weights exists (populated by `P_len`).
2. Removing `π.Computable` falsifies `TargetStatement`: for every `δ ∈ [0, 1)`, there exists a
   (non-computable) exact Bayes-optimal policy `π*` with zero regret at every history. -/
def T3UTMNonVacuityStatement : Prop :=
  ∃ (U : PrefixFreeUTM) (kraft : PrefixFreeKraft U.dom) (G : Antagonistic2x2Game),
    let P := solomonoffPrior U kraft
    HasComputableWeights P ∧
    0 < G.gap ∧
    ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      ∃ πStar : Policy Bool Bool,
        ∀ (h : PlayerHistory) (ρ : Policy Bool Bool),
          normalizedValue G P ρ δ h ≤ normalizedValue G P πStar δ h

/-- Uniform loss for every computable randomized policy under EVERY prefix-free universal prior,
witnessed by a computable deviating policy `ρ`. -/
def T3UTMStatement : Prop :=
  ∀ U : PrefixFreeUTM,
    ∃ kraft : PrefixFreeKraft U.dom,
      let P := solomonoffPrior U kraft
      ∀ G : Antagonistic2x2Game,
        ∃ ε : ℝ, 0 < ε ∧
          ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
            ∀ π : Policy Bool Bool, π.Computable →
              ∃ (h : PlayerHistory) (ρ : Policy Bool Bool),
                ρ.Computable ∧
                0 < π.historyMass h ∧ 0 < G.evidence P h ∧
                normalizedValue G P π δ h + ε < normalizedValue G P ρ δ h


/-! ## Section 1: Kraft's inequality for prefix-free binary domains -/

/-- All binary strings of length `n`. -/
def allBitStrings : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => by
    classical
    exact (allBitStrings n).image (false :: ·) ∪ (allBitStrings n).image (true :: ·)

/-- All binary strings of length `L` extending `p`. -/
def extStrings (p : List Bool) (L : ℕ) : Finset (List Bool) :=
  (allBitStrings (L - p.length)).image (p ++ ·)

theorem allBitStrings_mem_iff (n : ℕ) (l : List Bool) :
    l ∈ allBitStrings n ↔ l.length = n := by
  induction n generalizing l with
  | zero =>
    simp [allBitStrings]
  | succ n ih =>
    classical
    simp only [allBitStrings, Finset.mem_union, Finset.mem_image, ih]
    cases l with
    | nil => simp
    | cons b bs =>
      cases b <;> simp

theorem allBitStrings_card (n : ℕ) : (allBitStrings n).card = 2 ^ n := by
  induction n with
  | zero => simp [allBitStrings]
  | succ n ih =>
    classical
    have hdisj : Disjoint ((allBitStrings n).image (false :: ·))
        ((allBitStrings n).image (true :: ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, _, hEq⟩
      cases hEq
    have hinjF : Function.Injective (fun s : List Bool => false :: s) := fun _ _ h => by
      injection h
    have hinjT : Function.Injective (fun s : List Bool => true :: s) := fun _ _ h => by
      injection h
    simp only [allBitStrings]
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinjF,
      Finset.card_image_of_injective _ hinjT, ih, pow_succ, mul_two]

theorem extStrings_subset (p : List Bool) (L : ℕ) (hp : p.length ≤ L) :
    extStrings p L ⊆ allBitStrings L := by
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨t, ht, rfl⟩
  rw [allBitStrings_mem_iff] at ht ⊢
  simp [ht]
  omega

theorem extStrings_card (p : List Bool) (L : ℕ) :
    (extStrings p L).card = 2 ^ (L - p.length) := by
  unfold extStrings
  rw [Finset.card_image_of_injective _ (List.append_right_injective p), allBitStrings_card]

theorem prefixFree_extStrings_disjoint (dom : Set (List Bool))
    (hpf : ∀ p ∈ dom, ∀ q ∈ dom, p <+: q → p = q)
    {p q : List Bool} (hp : p ∈ dom) (hq : q ∈ dom) (hpq : p ≠ q) (L : ℕ) :
    Disjoint (extStrings p L) (extStrings q L) := by
  rw [Finset.disjoint_left]
  intro w hwp hwq
  rcases Finset.mem_image.mp hwp with ⟨t₁, _, rfl⟩
  rcases Finset.mem_image.mp hwq with ⟨t₂, _, hEq⟩
  rcases List.append_eq_append_iff.mp hEq.symm with ⟨r, rfl, _⟩ | ⟨r, rfl, _⟩
  · exact hpq (hpf p hp (p ++ r) hq ⟨r, rfl⟩)
  · exact hpq (hpf q hq (q ++ r) hp ⟨r, rfl⟩).symm

theorem prefixFree_finset_sum_le_one (dom : Set (List Bool))
    (hpf : ∀ p ∈ dom, ∀ q ∈ dom, p <+: q → p = q) (s : Finset (List Bool)) :
    (∑ p ∈ s, solomonoffWeight dom p) ≤ 1 := by
  classical
  let t : Finset (List Bool) := s.filter (· ∈ dom)
  have hsum_eq : (∑ p ∈ s, solomonoffWeight dom p) = ∑ p ∈ t, ((2 : ℝ≥0∞) ^ p.length)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold solomonoffWeight
    split_ifs <;> rfl
  rw [hsum_eq]
  let L : ℕ := t.sup List.length
  have hleL : ∀ p ∈ t, p.length ≤ L := fun p hp => Finset.le_sup (f := List.length) hp
  have hdisj : Set.PairwiseDisjoint (t : Set (List Bool)) (fun p => extStrings p L) := by
    intro p hp q hq hpq
    exact prefixFree_extStrings_disjoint dom hpf
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq L
  have hsub : t.biUnion (fun p => extStrings p L) ⊆ allBitStrings L :=
    Finset.biUnion_subset.mpr fun p hp => extStrings_subset p L (hleL p hp)
  have hcard_nat : (∑ p ∈ t, 2 ^ (L - p.length)) ≤ 2 ^ L := by
    calc
      (∑ p ∈ t, 2 ^ (L - p.length)) = ∑ p ∈ t, (extStrings p L).card := by
        refine Finset.sum_congr rfl fun p _ => (extStrings_card p L).symm
      _ = (t.biUnion (fun p => extStrings p L)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (allBitStrings L).card := Finset.card_le_card hsub
      _ = 2 ^ L := allBitStrings_card L
  have hcard_enn : (∑ p ∈ t, (2 : ℝ≥0∞) ^ (L - p.length)) ≤ (2 : ℝ≥0∞) ^ L := by
    have h := Nat.cast_le (α := ℝ≥0∞).mpr hcard_nat
    simpa [Nat.cast_sum, Nat.cast_pow] using h
  have hmul : (∑ p ∈ t, ((2 : ℝ≥0∞) ^ p.length)⁻¹) * (2 : ℝ≥0∞) ^ L ≤ 1 * (2 : ℝ≥0∞) ^ L := by
    rw [Finset.sum_mul, one_mul]
    calc
      (∑ p ∈ t, ((2 : ℝ≥0∞) ^ p.length)⁻¹ * (2 : ℝ≥0∞) ^ L)
          = ∑ p ∈ t, (2 : ℝ≥0∞) ^ (L - p.length) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hlen : p.length + (L - p.length) = L := Nat.add_sub_of_le (hleL p hp)
        have hne0 : (2 : ℝ≥0∞) ^ p.length ≠ 0 := by positivity
        have hnetop : (2 : ℝ≥0∞) ^ p.length ≠ ⊤ := ENNReal.pow_ne_top (by simp)
        conv_lhs => rw [← hlen]
        rw [pow_add, ← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
      _ ≤ (2 : ℝ≥0∞) ^ L := hcard_enn
  have hL0 : (2 : ℝ≥0∞) ^ L ≠ 0 := by positivity
  have hLtop : (2 : ℝ≥0∞) ^ L ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  calc
    (∑ p ∈ t, ((2 : ℝ≥0∞) ^ p.length)⁻¹)
        = (∑ p ∈ t, ((2 : ℝ≥0∞) ^ p.length)⁻¹) * ((2 : ℝ≥0∞) ^ L * ((2 : ℝ≥0∞) ^ L)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hL0 hLtop, mul_one]
    _ = ((∑ p ∈ t, ((2 : ℝ≥0∞) ^ p.length)⁻¹) * (2 : ℝ≥0∞) ^ L) * ((2 : ℝ≥0∞) ^ L)⁻¹ := by
          rw [mul_assoc]
    _ ≤ (1 * (2 : ℝ≥0∞) ^ L) * ((2 : ℝ≥0∞) ^ L)⁻¹ := by gcongr
    _ = 1 := by rw [one_mul, ENNReal.mul_inv_cancel hL0 hLtop]

theorem prefixFree_kraft (U : PrefixFreeUTM) : PrefixFreeKraft U.dom := by
  unfold PrefixFreeKraft
  rw [tsum_eq_iSup_sum]
  exact iSup_le (prefixFree_finset_sum_le_one U.dom U.prefixFree)

/-! ## Section 2: Reindexing bridge `List Bool ≃ ℕ` and computability helpers -/

/-- Bijective base-2 encoding of binary lists into `ℕ`. -/
def bitListToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * bitListToNat bs + cond b 2 1

/-- Inverse of `bitListToNat`. -/
def natToBitList : ℕ → List Bool
  | 0 => []
  | n + 1 => decide (n % 2 = 1) :: natToBitList (n / 2)

theorem natToBitList_bitListToNat (bs : List Bool) :
    natToBitList (bitListToNat bs) = bs := by
  induction bs with
  | nil => simp [bitListToNat, natToBitList]
  | cons b bs ih =>
    cases b
    · change natToBitList (2 * bitListToNat bs + 1) = _
      rw [natToBitList]
      congr 1
      · simp
      · rwa [show 2 * bitListToNat bs / 2 = bitListToNat bs by omega]
    · change natToBitList (2 * bitListToNat bs + 1 + 1) = _
      rw [natToBitList]
      congr 1
      · have : (2 * bitListToNat bs + 1) % 2 = 1 := by omega
        simp [this]
      · rwa [show (2 * bitListToNat bs + 1) / 2 = bitListToNat bs by omega]

theorem bitListToNat_natToBitList (n : ℕ) :
    bitListToNat (natToBitList n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [natToBitList, bitListToNat]
    | succ n =>
      rw [natToBitList, bitListToNat, ih (n / 2) (by omega)]
      by_cases h : n % 2 = 1 <;> simp [h] <;> omega

/-- Explicit bijection between `List Bool` and `ℕ`. -/
def boolListEquivNat : List Bool ≃ ℕ where
  toFun := bitListToNat
  invFun := natToBitList
  left_inv := natToBitList_bitListToNat
  right_inv := bitListToNat_natToBitList

theorem natPriorOfList_total (P : SemimeasurePrior (List Bool)) :
    ∑' n : ℕ, P.weight (boolListEquivNat.symm n) ≤ 1 := by
  rw [boolListEquivNat.symm.tsum_eq P.weight]
  exact P.total_le_one

/-- Reindex a `List Bool`-indexed semimeasure prior to `ℕ`. -/
noncomputable def natPriorOfList (P : SemimeasurePrior (List Bool)) : SemimeasurePrior ℕ where
  kernel n := P.kernel (boolListEquivNat.symm n)
  weight n := P.weight (boolListEquivNat.symm n)
  total_le_one := natPriorOfList_total P

theorem natPriorOfList_evidence (G : Antagonistic2x2Game) (P : SemimeasurePrior (List Bool))
    (h : PlayerHistory) :
    G.evidence (natPriorOfList P) h = G.evidence P h := by
  exact boolListEquivNat.symm.tsum_eq (fun i => P.weight i * G.historyMass (P.kernel i) h)

theorem natPriorOfList_nextMass (G : Antagonistic2x2Game) (P : SemimeasurePrior (List Bool))
    (h : PlayerHistory) (b : Bool) :
    G.nextMass (natPriorOfList P) h b = G.nextMass P h b := by
  exact boolListEquivNat.symm.tsum_eq (fun i =>
    P.weight i * G.historyMass (P.kernel i) h * (P.kernel i).moveMass h b)

theorem natPriorOfList_normalizedValue (G : Antagonistic2x2Game) (P : SemimeasurePrior (List Bool))
    (π : Policy Bool Bool) (δ : ℝ) (h : PlayerHistory) :
    normalizedValue G (natPriorOfList P) π δ h = normalizedValue G P π δ h := by
  have hfinite (n : ℕ) (w : PlayerHistory) :
      G.finiteValue (natPriorOfList P) π δ n w = G.finiteValue P π δ n w := by
    induction n generalizing w with
    | zero => rfl
    | succ n ih =>
      simp only [Antagonistic2x2Game.finiteValue, Antagonistic2x2Game.predictReal,
        natPriorOfList_nextMass, natPriorOfList_evidence, ih]
  simp only [normalizedValue, Antagonistic2x2Game.discountedValue, hfinite]

theorem markerCut_computable : _root_.Computable FullLengthPrior.markerCut := by
  obtain ⟨Q, hQ⟩ := FullLengthPrior.exists_square_truncation
  have hTrunc : _root_.Computable FullLengthPrior.squareTruncation :=
    Partrec.nat_iff.mpr (Nat.Partrec.Code.exists_code.mpr ⟨Q, funext hQ⟩)
  apply Computable.encode_iff.mp
  refine (hTrunc.comp Computable.encode).of_eq fun u => ?_
  rw [FullLengthPrior.squareTruncation, Encodable.encodek, Option.getD_some]

theorem designated_policy_computable (detect : FullLengthPrior.Enc → Option Bool)
    (select : FullLengthPrior.Enc → Bool)
    (hd : _root_.Computable detect) (hs : _root_.Computable select) (start : ℕ) :
    Policy.Computable
      (fun w => PMF.pure (FullLengthPrior.designated detect select start w.encode)) := by
  apply Policy.computable_pure
  have htest : _root_.Computable (fun u : FullLengthPrior.Enc => decide (u.length = start)) :=
    (Primrec.eq.comp Primrec.list_length (Primrec.const start)).decide.to_comp
  exact (Computable.cond htest (Computable.option_getD hd hs) hs).of_eq fun u => by
    by_cases h : u.length = start <;> simp [FullLengthPrior.designated, h]

theorem forceAt_computable (π : Policy Bool Bool) (hπ : π.Computable)
    (h : PlayerHistory) (a : Bool) :
    (SemimeasurePrior.forceAt π h a).Computable := by
  have heq : SemimeasurePrior.forceAt π h a = ChronologicalPrior.forceAction π h a := by
    funext w
    simp [SemimeasurePrior.forceAt, ChronologicalPrior.forceAction]
  rw [heq]
  exact ChronologicalPrior.forceAction_computable π hπ h a

/-! ## Section 3: Solomonoff coverage, marker tree floor, and generalized dichotomy -/

theorem solomonoffKernel_historyMass_zero_or_one (U : PrefixFreeUTM) (G : Antagonistic2x2Game)
    (p : List Bool) (h : PlayerHistory) :
    G.historyMass (solomonoffKernel U p) h = 0 ∨
      G.historyMass (solomonoffKernel U p) h = 1 := by
  classical
  induction h using List.reverseRecOn with
  | nil => simp [Antagonistic2x2Game.historyMass]
  | append_singleton past round ih =>
    simp only [Antagonistic2x2Game.historyMass, List.reverseRecOn_concat]
    change G.historyMass (solomonoffKernel U p) past * _ = 0 ∨
      G.historyMass (solomonoffKernel U p) past * _ = 1
    rcases ih with hz | ho
    · simp [hz]
    · rw [ho, one_mul]
      split
      · simp only [solomonoffKernel]
        split <;> simp
      · simp

theorem solomonoff_evidence_le_one (U : PrefixFreeUTM) (kraft : PrefixFreeKraft U.dom)
    (G : Antagonistic2x2Game) (h : PlayerHistory) :
    G.evidence (solomonoffPrior U kraft) h ≤ 1 := by
  unfold Antagonistic2x2Game.evidence
  refine (tsum_le_tsum fun p => ?_).trans (solomonoffPrior U kraft).total_le_one
  apply mul_le_of_le_one_right'
  rcases solomonoffKernel_historyMass_zero_or_one U G p h with hz | ho
  · simp [solomonoffPrior, hz]
  · simp [solomonoffPrior, ho]

theorem solomonoff_covers (U : PrefixFreeUTM) (kraft : PrefixFreeKraft U.dom)
    (move : PlayerHistory → Bool)
    (hm : Policy.Computable (fun h => PMF.pure (move h))) :
    ∃ p ∈ U.dom,
      (solomonoffPrior U kraft).kernel p = OpponentSemimeasure.ofPureOpponent move ∧
      0 < (solomonoffPrior U kraft).weight p := by
  classical
  obtain ⟨select, hselect, hmove⟩ := hm.exists_selector_eq
  obtain ⟨p, hp, heval⟩ := U.universal select hselect
  refine ⟨p, hp, ?_, ?_⟩
  · simp only [solomonoffPrior, solomonoffKernel,
      OpponentSemimeasure.ofPureOpponent, OpponentSemimeasure.mk.injEq]
    funext h b
    simp [heval, hmove]
  · change 0 < solomonoffWeight U.dom p
    simp [solomonoffWeight, hp, ENNReal.inv_pos]

open FullLengthPrior RandomizedLengthPrior in
theorem marker_tree_prefix_evidence_gen (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (π : Policy Bool Bool) (move : PlayerHistory → Bool)
    {u w : PlayerHistory} (hw : FullLengthPrior.MarkerTree G π move w) (huw : u <+: w) :
    FullLengthPrior.MarkerTree G π move u ∧
      RandomizedLengthPrior.evidenceReal G P w ≤
        RandomizedLengthPrior.evidenceReal G P u := by
  induction hw with
  | root =>
      have heq : u = [] := huw.eq_of_length_le (Nat.zero_le _)
      subst u
      exact ⟨MarkerTree.root, le_rfl⟩
  | @next w d hw hp hm ih =>
      by_cases hlen : u.length ≤ w.length
      · have hpre : w <+: child G w d (move w) := ⟨_, rfl⟩
        obtain ⟨hu, he⟩ := ih (List.prefix_of_prefix_length_le huw hpre hlen)
        have hsum := (RandomizedLengthPrior.evidence_step G P w d).2
        have hstep : evidenceReal G P (child G w d (move w)) ≤ evidenceReal G P w :=
          (Finset.single_le_sum (f := fun b => evidenceReal G P (child G w d b))
            (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (move w))).trans hsum
        exact ⟨hu, hstep.trans he⟩
      · have heq : u = child G w d (move w) := huw.eq_of_length_le (by
          simpa [child] using Nat.succ_le_of_lt (Nat.lt_of_not_ge hlen))
        subst u
        exact ⟨MarkerTree.next hw hp hm, le_rfl⟩

open FullLengthPrior RandomizedLengthPrior in
theorem marker_tree_evidence_floor_gen (U : PrefixFreeUTM) (kraft : PrefixFreeKraft U.dom)
    (G : Antagonistic2x2Game) (π : Policy Bool Bool) (move : PlayerHistory → Bool)
    (hm : Policy.Computable (fun h => PMF.pure (move h))) :
    let PN := natPriorOfList (solomonoffPrior U kraft)
    let e := RandomizedLengthPrior.evidenceReal G PN
    ∃ c : ℝ, 0 < c ∧ (∀ h, FullLengthPrior.MarkerTree G π move h → c ≤ e h) ∧
      ∀ a : ℝ, 0 < a → ∃ h, FullLengthPrior.MarkerTree G π move h ∧ 1 - a < c / e h := by
  let P := natPriorOfList (solomonoffPrior U kraft)
  let e := evidenceReal G P
  let E := e '' {h | MarkerTree G π move h}
  change ∃ c : ℝ, 0 < c ∧ (∀ h, MarkerTree G π move h → c ≤ e h) ∧
    ∀ a : ℝ, 0 < a → ∃ h, MarkerTree G π move h ∧ 1 - a < c / e h
  obtain ⟨p, _, hp, hwp⟩ := solomonoff_covers U kraft move hm
  let i := boolListEquivNat p
  have hKi : P.kernel i = OpponentSemimeasure.ofPureOpponent move := by
    simpa [P, natPriorOfList, i] using hp
  have hw : 0 < P.weight i := by
    simpa [P, natPriorOfList, i] using hwp
  have hwfinite : P.weight i ≠ ⊤ :=
    ((le_tsum P.weight i).trans_lt (P.total_le_one.trans_lt ENNReal.one_lt_top)).ne
  have hfloor (h : PlayerHistory) (hh : MarkerTree G π move h) :
      (P.weight i).toReal ≤ e h := by
    have hmass := (marker_tree_invariants G π move h hh).2.2
    have hterm : P.weight i ≤ G.evidence P h := by
      simpa only [Antagonistic2x2Game.evidence, hKi, hmass, mul_one] using
        le_tsum (fun j => P.weight j * G.historyMass (P.kernel j) h) i
    have he : G.evidence P h ≤ 1 :=
      (natPriorOfList_evidence G (solomonoffPrior U kraft) h).trans_le
        (solomonoff_evidence_le_one U kraft G h)
    exact ENNReal.toReal_mono (he.trans_lt ENNReal.one_lt_top).ne hterm
  have hne : E.Nonempty := ⟨e [], [], MarkerTree.root, rfl⟩
  have hlower : ∀ x ∈ E, (P.weight i).toReal ≤ x := by
    rintro _ ⟨h, hh, rfl⟩
    exact hfloor h hh
  have hbdd : BddBelow E := ⟨(P.weight i).toReal, hlower⟩
  let c := sInf E
  have hc : 0 < c := (ENNReal.toReal_pos hw.ne' hwfinite).trans_le (le_csInf hne hlower)
  have hlo (h : PlayerHistory) (hh : MarkerTree G π move h) : c ≤ e h :=
    csInf_le hbdd ⟨h, hh, rfl⟩
  refine ⟨c, hc, hlo, ?_⟩
  intro a ha
  obtain ⟨_, ⟨h, hh, rfl⟩, hclose⟩ := Real.lt_sInf_add_pos hne (mul_pos hc ha)
  have hmul := mul_le_mul_of_nonneg_left (hlo h hh) ha.le
  refine ⟨h, hh, (lt_div_iff₀ (hc.trans_le (hlo h hh))).2 ?_⟩
  linarith

open FullLengthPrior RandomizedLengthPrior in
theorem tree_late_marker_gen (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (π : Policy Bool Bool) (move : PlayerHistory → Bool) (c a δ : ℝ)
    (hc : 0 < c) (ha : 0 < a) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hs : ∀ h, FullLengthPrior.marker h.length → 0 < π h (FullLengthPrior.safeAction G (move h)))
    (hf : ∀ h, FullLengthPrior.MarkerTree G π move h → c ≤ RandomizedLengthPrior.evidenceReal G P h)
    (hn : ∃ h, FullLengthPrior.MarkerTree G π move h ∧
      1 - a < c / RandomizedLengthPrior.evidenceReal G P h) :
    ∃ (h : PlayerHistory) (j : ℕ),
      FullLengthPrior.MarkerTree G π move h ∧ 1 ≤ j ∧ h.length = j ^ 2 ∧
      1 - a < c / RandomizedLengthPrior.evidenceReal G P h ∧ δ ^ (j + 1) < a := by
  obtain ⟨h, hh, hnear⟩ := hn
  let e := evidenceReal G P
  have extend (n : ℕ) : ∃ u, MarkerTree G π move u ∧
      u.length = h.length + n ∧ e u ≤ e h := by
    induction n with
    | zero => exact ⟨h, hh, by simp, le_rfl⟩
    | succ n ih =>
      obtain ⟨u, hu, hlen, he⟩ := ih
      have haction : ∃ d, 0 < π u d ∧ (marker u.length → d = safeAction G (move u)) := by
        by_cases hm : marker u.length
        · exact ⟨safeAction G (move u), hs u hm, fun _ => rfl⟩
        · obtain ⟨d, hd⟩ := (π u).support_nonempty
          exact ⟨d, ((π u).apply_pos_iff d).2 hd, fun hm' => (hm hm').elim⟩
      obtain ⟨d, hd, hm⟩ := haction
      have hsum : (∑ b : Bool, e (child G u d b)) ≤ e u :=
        (RandomizedLengthPrior.evidence_step G P u d).2
      have hstep : e (child G u d (move u)) ≤ e u :=
        (Finset.single_le_sum (f := fun b => e (child G u d b))
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (move u))).trans hsum
      exact ⟨child G u d (move u), MarkerTree.next hu hd hm,
        by simp [child, hlen, Nat.add_assoc], hstep.trans he⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one ha hδ1
  let j := h.length + N + 1
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hsq : h.length ≤ j ^ 2 := calc
    h.length ≤ j := by dsimp [j]; omega
    _ = j * 1 := (Nat.mul_one j).symm
    _ ≤ j ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left j hj
  obtain ⟨u, hu, hlen, he⟩ := extend (j ^ 2 - h.length)
  refine ⟨u, j, hu, hj, by omega, ?_, ?_⟩
  · exact hnear.trans_le (div_le_div_of_nonneg_left hc.le (hc.trans_le (hf u hu)) he)
  · exact (pow_le_pow_of_le_one hδ hδ1.le (show N ≤ j + 1 by dsimp [j]; omega)).trans_lt hN

open FullLengthPrior RandomizedLengthPrior in
theorem detected_mixture_loss_gen (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (π : Policy Bool Bool) (base : FullLengthPrior.Enc → Bool)
    (detect : FullLengthPrior.Enc → Option Bool) (select : FullLengthPrior.Enc → Bool)
    (h : PlayerHistory) (j : ℕ) (c m v a δ : ℝ)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (ha : 0 < a)
    (ha1 : a ≤ 1 / 16) (haγ : a ≤ (m - v) / 32)
    (hv : ∀ w, RandomizedLengthPrior.stageReward G π w (base w.encode) ≤ v + a)
    (hv0 : 0 ≤ v) (hm : ∀ d : Bool, m ≤ (G.payoff d (G.counterMove (!d)) : ℝ))
    (hd : ∀ w d, detect w.encode = some d → 0 < π w d ∧ (π w d).toReal ≤ 3 / 4)
    (hs : ∀ w, 0 < π w (select w.encode)) :
    let move := fun w : PlayerHistory => FullLengthPrior.blockReplay G base detect select w.encode
    let hSafe := FullLengthPrior.child G h (FullLengthPrior.safeAction G (move h)) (move h)
    0 < c →
    (∀ w, FullLengthPrior.MarkerTree G π move w → c ≤ RandomizedLengthPrior.evidenceReal G P w) →
    h.length = j ^ 2 → 1 - a < c / RandomizedLengthPrior.evidenceReal G P h → δ ^ (j + 1) < a →
    (∃ u, FullLengthPrior.MarkerTree G π move u ∧ hSafe <+: u ∧ u.length ≤ j ^ 2 + j ∧
      (detect u.encode).isSome = true) →
    ∃ u : PlayerHistory, FullLengthPrior.MarkerTree G π move u ∧
      let ρ : Policy Bool Bool :=
        fun w => PMF.pure (FullLengthPrior.designated detect select u.length w.encode)
      normalizedValue G P π δ u + a * G.gap < normalizedValue G P ρ δ u := by
  classical
  intro move hSafe hc hf hlen hnear htail hex
  let detected (w : PlayerHistory) : Prop :=
    MarkerTree G π move w ∧ hSafe <+: w ∧ w.length ≤ j ^ 2 + j ∧
      (detect w.encode).isSome = true
  have hexLen : ∃ n : ℕ, ∃ w, detected w ∧ w.length = n := by
    obtain ⟨w, hw⟩ := hex
    exact ⟨w.length, w, hw, rfl⟩
  obtain ⟨u, ⟨hu, hsu, hub, hdet⟩, hmin⟩ := Nat.find_spec hexLen
  have hSafeLen : hSafe.length = j ^ 2 + 1 := by simp [hSafe, child, hlen]
  have huLo : j ^ 2 < u.length := by
    have := hsu.length_le
    omega
  have hfirst (i : ℕ) (hi : j ^ 2 < i) (hiu : i < u.length) :
      detect (History.encode (u.take i)) = none := by
    cases hdTake : detect (History.encode (u.take i)) with
    | none => rfl
    | some d =>
        have hpre := List.take_prefix i u
        have htLen : (u.take i).length = i := by simp [List.length_take, min_eq_left hiu.le]
        have ht : detected (u.take i) :=
          ⟨(marker_tree_prefix_evidence_gen G P π move hu hpre).1,
            List.prefix_take_iff.mpr ⟨hsu, by omega⟩, by omega, by simp [hdTake]⟩
        have hle := Nat.find_min' hexLen ⟨u.take i, ht, htLen⟩
        omega
  let D := (j + 1) ^ 2 - u.length
  have hnext : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
  have huHi : u.length < (j + 1) ^ 2 := by omega
  have hD : j + 1 ≤ D := by dsimp [D]; omega
  have hpow : δ ^ D < a :=
    (pow_le_pow_of_le_one hδ hδ1.le hD).trans_lt htail
  let pick := designated detect select u.length
  let ρ : Policy Bool Bool := fun w => PMF.pure (pick w.encode)
  have huEnc : u.encode.length = u.length := by simp [History.encode]
  have hpick (w : PlayerHistory) (huw : u <+: w) : 0 < π w (pick w.encode) := by
    by_cases hw : w.length = u.length
    · have heq := huw.eq_of_length hw.symm
      subst w
      cases hdU : detect u.encode with
      | none => simp [hdU] at hdet
      | some d => simpa [pick, designated, huEnc, hdU] using (hd u d hdU).1
    · have hwEnc : w.encode.length ≠ u.length := by simpa [History.encode] using hw
      simpa [pick, designated, hwEnc] using hs w
  have hminor : (π u (pick u.encode)).toReal ≤ 3 / 4 := by
    cases hdU : detect u.encode with
    | none => simp [hdU] at hdet
    | some d => simpa [pick, designated, huEnc, hdU] using (hd u d hdU).2
  let S : Set PlayerHistory := {w | MarkerTree G π move w}
  have hwindow (σ : Policy Bool Bool)
      (hsupp : ∀ w : PlayerHistory, u <+: w → ∀ d, 0 < σ w d → 0 < π w d) :
      prefixWindow G move σ S u D := by
    intro w hw huw hwLen d hdPos
    have hwLo : j ^ 2 < w.length := huLo.trans_le huw.length_le
    have hwHi : w.length < (j + 1) ^ 2 := by dsimp [D] at hwLen; omega
    have hsqrt := Nat.eq_sqrt'.2 ⟨hwLo.le, hwHi⟩
    exact MarkerTree.next hw (hsupp w huw d hdPos) (fun hmark => by
      unfold marker at hmark
      rw [← hsqrt] at hmark
      omega)
  have hwρ : prefixWindow G move ρ S u D := hwindow ρ (by
    intro w huw d hdPos
    by_cases heq : d = pick w.encode
    · subst d
      exact hpick w huw
    · simp [ρ, PMF.pure_apply_of_ne _ _ heq] at hdPos)
  have hwπ : prefixWindow G move π S u D := hwindow π (fun _ _ _ hp => hp)
  have hbasePrefix : h <+: hSafe := ⟨_, rfl⟩
  have heMono := (marker_tree_prefix_evidence_gen G P π move hu (hbasePrefix.trans hsu)).2
  have heu : 0 < evidenceReal G P u := hc.trans_le (hf u hu)
  let β := c / evidenceReal G P u
  have hβ : 1 - a < β :=
    hnear.trans_le (div_le_div_of_nonneg_left hc.le heu heMono)
  have hβ1 : β ≤ 1 := (div_le_one heu).2 (hf u hu)
  have hgain := detected_replay_gain G π base detect select u j m v a δ hδ hδ1 ha.le
    (by linarith only [ha, haγ]) hv hv0 hm huHi
    (detected_block_rules G base detect select u j ⟨huLo, hub⟩ hdet hfirst) hminor
  change (1 - δ ^ D) * (m - v - a) / 4 ≤
    replayValue G move ρ δ D u - replayValue G move π δ D u at hgain
  have hcost : (1 - β) * (1 - δ ^ D) ≤ 1 - β :=
    mul_le_of_le_one_right (sub_nonneg.mpr hβ1) (by linarith only [pow_nonneg hδ D])
  have hscaled : 3 * a ≤
      β * (replayValue G move ρ δ D u - replayValue G move π δ D u) := by
    have hβlow : (3 : ℝ) / 4 ≤ β := by linarith only [hβ, ha1]
    have hwindowLow : (3 : ℝ) / 4 ≤ 1 - δ ^ D := by linarith only [hpow, ha1]
    have hgapLow : 0 ≤ m - v - a := by linarith only [ha, haγ]
    have hprod := mul_le_mul_of_nonneg_right hwindowLow hgapLow
    have hfour : 4 * a ≤ replayValue G move ρ δ D u - replayValue G move π δ D u := by
      linarith only [ha, haγ, hgain, hprod]
    calc
      3 * a = (3 / 4) * (4 * a) := by ring
      _ ≤ β * (replayValue G move ρ δ D u - replayValue G move π δ D u) :=
        mul_le_mul hβlow hfour (by linarith only [ha]) (by positivity)
  have hgap1 : G.gap ≤ 1 := by
    have hpay : (G.payoff (!true) (G.counterMove true) : ℝ) ≤ 1 := by
      exact_mod_cast G.payoff_le_one (!true) (G.counterMove true)
    exact (G.deviation_gain true).trans hpay
  have hthreshold : a * G.gap ≤ a := mul_le_of_le_one_right ha.le hgap1
  have hπmix := (finite_replay_transfer G P move π S c δ hc hδ hδ1 hf u hu D hwπ).2
  have hρmix := (finite_replay_transfer G P move ρ S c δ hc hδ hδ1 hf u hu D hwρ).1
  have hπtail := (finite_to_infinite_window G P π δ hδ hδ1 D u).2
  have hρtail := (finite_to_infinite_window G P ρ δ hδ hδ1 D u).1
  change (1 - δ) * G.finiteValue P π δ D u ≤
    β * replayValue G move π δ D u + (1 - β) * (1 - δ ^ D) at hπmix
  change β * replayValue G move ρ δ D u ≤ (1 - δ) * G.finiteValue P ρ δ D u at hρmix
  refine ⟨u, hu, ?_⟩
  change LengthPrior.normalizedValue G P π δ u + a * G.gap <
    LengthPrior.normalizedValue G P ρ δ u
  linarith only [hπmix, hρmix, hπtail, hρtail, hcost, hscaled, hthreshold, hβ, hpow]

open FullLengthPrior RandomizedLengthPrior in
theorem undetected_safe_value_gen (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (π : Policy Bool Bool) (base : FullLengthPrior.Enc → Bool)
    (detect : FullLengthPrior.Enc → Option Bool) (select : FullLengthPrior.Enc → Bool)
    (h : PlayerHistory) (j : ℕ) (c a δ : ℝ)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (ha : 0 < a)
    (hb : ∀ w, RandomizedLengthPrior.stageReward G π w (base w.encode) ≤
      FullLengthPrior.minorMass π w + a)
    (hd : ∀ w, detect w.encode = none → FullLengthPrior.minorMass π w < a) :
    let move := fun w : PlayerHistory => FullLengthPrior.blockReplay G base detect select w.encode
    let s := FullLengthPrior.safeAction G (move h)
    let hSafe := FullLengthPrior.child G h s (move h)
    0 < c →
    (∀ w, FullLengthPrior.MarkerTree G π move w → c ≤ RandomizedLengthPrior.evidenceReal G P w) →
    FullLengthPrior.MarkerTree G π move h → FullLengthPrior.MarkerTree G π move hSafe →
    1 ≤ j → h.length = j ^ 2 →
    1 - a < c / RandomizedLengthPrior.evidenceReal G P h → δ ^ (j + 1) < a →
    (∀ u, FullLengthPrior.MarkerTree G π move u → hSafe <+: u → u.length ≤ j ^ 2 + j →
      detect u.encode = none) →
    normalizedValue G P (SemimeasurePrior.forceAt π h s) δ h < 4 * a := by
  classical
  intro move s hSafe hc hf hh hsafe hj hlen hnear htail hnone
  let σ := SemimeasurePrior.forceAt π h s
  let S : Set PlayerHistory := {w | MarkerTree G π move w}
  let R := replayValue G move σ δ
  have hSafeLen : hSafe.length = j ^ 2 + 1 := by simp [hSafe, child, hlen]
  have hfirst (w : PlayerHistory) (hw : w ∈ S) (hsw : hSafe <+: w)
      (hlenW : w.length ≤ j ^ 2 + j) : firstDetection detect w.encode = none := by
    have hlo := hsw.length_le
    have hnext : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
    have hsqrt : Nat.sqrt w.length = j :=
      (Nat.eq_sqrt'.2 ⟨by omega, by omega⟩).symm
    have henc : w.encode.length = w.length := by simp [History.encode]
    rw [firstDetection, henc, hsqrt, List.find?_eq_none]
    intro i hi
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
    have hrange := List.mem_range.mp hr
    let n := j ^ 2 + r + 1
    have hn : n ≤ w.length := by dsimp [n]; omega
    have htake : w.encode.take n = History.encode (w.take n) := by simp [History.encode]
    rw [show j ^ 2 + r + 1 = n from rfl, htake,
      hnone (w.take n) (marker_tree_prefix_evidence_gen G P π move hw (List.take_prefix n w)).1
        (List.prefix_take_iff.mpr ⟨hsw, by dsimp [n]; omega⟩)
        (by simp [List.length_take, min_eq_left hn]; omega)]
    decide
  have hforce : σ h = PMF.pure s := by simp [σ, SemimeasurePrior.forceAt]
  have hagree (w : PlayerHistory) (hw : hSafe <+: w) : σ w = π w := by
    have hlength := hw.length_le
    have hne : w ≠ h := fun heq => by
      rw [heq, hlen, hSafeLen] at hlength
      omega
    simp [σ, SemimeasurePrior.forceAt, hne]
  have hwindow : prefixWindow G move σ S h (j + 1) := by
    intro w hw hpre hwlen d hdpos
    obtain ⟨t, rfl⟩ := hpre
    cases t with
    | nil =>
      simp only [List.append_nil, hforce] at hdpos ⊢
      by_cases heq : d = s
      · subst d
        exact hsafe
      · simp [PMF.pure_apply_of_ne _ _ heq] at hdpos
    | cons r t =>
      have hlo : j ^ 2 < (h ++ r :: t).length := by simp [hlen]
      have hnext : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
      have hsqrt : Nat.sqrt (h ++ r :: t).length = j :=
        (Nat.eq_sqrt'.2 ⟨hlo.le, by rw [hlen] at hwlen; omega⟩).symm
      have hnot : ¬ marker (h ++ r :: t).length := by
        unfold marker
        rw [hsqrt]
        omega
      have hne : h ++ r :: t ≠ h := fun heq => by
        have := congrArg List.length heq
        omega
      have hpos : 0 < π (h ++ r :: t) d := by
        simpa [σ, SemimeasurePrior.forceAt, hne] using hdpos
      exact MarkerTree.next hw hpos (fun hm => (hnot hm).elim)
  have hrootPrefix : h <+: hSafe := ⟨_, rfl⟩
  have hstage (w : PlayerHistory) (hw : w ∈ S) (hwlen : w.length ≤ j ^ 2 + j)
      (hsw : w = h ∨ hSafe <+: w) : stageReward G σ w (move w) ≤ 2 * a := by
    rcases hsw with rfl | hsw
    · have hzero : G.payoff s (move w) = 0 := (counter_column G (move w)) ▸ G.counter_zero s
      rw [stageReward, hforce, Finset.sum_eq_single s]
      · simpa [hzero] using (show 0 ≤ 2 * a by positivity)
      · intro d _ hd
        simp [PMF.pure_apply_of_ne _ _ hd]
      · simp
    · have hm : move w = base w.encode := by simp [move, blockReplay, hfirst w hw hsw hwlen]
      have hs := hb w
      have hm' := hd w (hnone w hw hsw hwlen)
      unfold stageReward
      rw [hagree w hsw, hm]
      change stageReward G π w (base w.encode) ≤ 2 * a
      linarith only [hs, hm']
  have hstep (n : ℕ) (w : PlayerHistory) :
      R (n + 1) w = ∑ d : Bool, (σ w d).toReal *
        ((1 - δ) * (G.payoff d (move w) : ℝ) + δ * R n (child G w d (move w))) := by
    simp only [R, replayValue, LengthPrior.componentFinite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    cases hm : move w <;>
      simp [OpponentSemimeasure.ofPureOpponent, hm, child] <;> ring
  have hsum (w : PlayerHistory) : ∑ d : Bool, (σ w d).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun d _ => (σ w).apply_ne_top d)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (σ w).tsum_coe
  have hdisc : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hbound (n : ℕ) (w : PlayerHistory) (hw : w ∈ S)
      (hpath : w = h ∨ hSafe <+: w) (horizon : w.length + n ≤ j ^ 2 + j + 1) :
      R n w ≤ 2 * a := by
    induction n generalizing w with
    | zero =>
      simpa [R, replayValue, LengthPrior.componentFinite] using (show 0 ≤ 2 * a by positivity)
    | succ n ih =>
      have hpre : h <+: w := hpath.elim (fun heq => heq ▸ List.prefix_refl h)
        (hrootPrefix.trans ·)
      calc
        R (n + 1) w ≤ ∑ d : Bool, (σ w d).toReal *
            ((1 - δ) * (G.payoff d (move w) : ℝ) + δ * (2 * a)) := by
          rw [hstep]
          refine Finset.sum_le_sum fun d _ => ?_
          by_cases hpos : 0 < σ w d
          · have hmem := hwindow w hw hpre (by omega) d hpos
            have hchildPath : hSafe <+: child G w d (move w) := by
              rcases hpath with rfl | hsw
              · rw [hforce] at hpos
                have hds : d = s := by
                  by_contra hne
                  simp [PMF.pure_apply_of_ne _ _ hne] at hpos
                subst d
                exact List.prefix_refl hSafe
              · exact hsw.trans ⟨_, rfl⟩
            have hrec := ih _ hmem (Or.inr hchildPath) (by simp [child]; omega)
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrec hδ)) ENNReal.toReal_nonneg
          · rw [le_antisymm (le_of_not_gt hpos) bot_le, ENNReal.toReal_zero, zero_mul, zero_mul]
        _ = (1 - δ) * stageReward G σ w (move w) + δ * (2 * a) := by
          simp only [stageReward, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          rw [← Finset.sum_mul, hsum, one_mul]
          congr 1
          exact Finset.sum_congr rfl fun d _ => by ring
        _ ≤ (1 - δ) * (2 * a) + δ * (2 * a) :=
          add_le_add (mul_le_mul_of_nonneg_left (hstage w hw (by omega) hpath) hdisc) le_rfl
        _ = 2 * a := by ring
  let β := c / evidenceReal G P h
  have hepos : 0 < evidenceReal G P h := hc.trans_le (hf h hh)
  have hβ0 : 0 ≤ β := div_nonneg hc.le hepos.le
  have hβ1 : β ≤ 1 := (div_le_one hepos).2 (hf h hh)
  have hreplay : β * R (j + 1) h ≤ 2 * a :=
    (mul_le_mul_of_nonneg_left (hbound (j + 1) h hh (Or.inl rfl) (by omega)) hβ0).trans
      (mul_le_of_le_one_left (by positivity) hβ1)
  have hresidual : (1 - β) * (1 - δ ^ (j + 1)) ≤ 1 - β :=
    mul_le_of_le_one_right (sub_nonneg.mpr hβ1) (by linarith only [pow_nonneg hδ (j + 1)])
  have hmix := (finite_replay_transfer G P move σ S c δ hc hδ hδ1 hf h hh (j + 1) hwindow).2
  change (1 - δ) * G.finiteValue P σ δ (j + 1) h ≤
    β * R (j + 1) h + (1 - β) * (1 - δ ^ (j + 1)) at hmix
  have htrunc := (finite_to_infinite_window G P σ δ hδ hδ1 (j + 1) h).2
  change LengthPrior.normalizedValue G P σ δ h < 4 * a
  change 1 - a < β at hnear
  linarith only [hreplay, hresidual, hmix, htrunc, hnear, htail]

/-! ## Section 4: UTM prefix-compiler wrapper gain and main dichotomy -/

open FullLengthPrior RandomizedLengthPrior in
theorem utm_wrapped_safe_child (U : PrefixFreeUTM) (q : List Bool)
    (hq : ∀ p ∈ U.dom, q ++ p ∈ U.dom ∧
      ∀ u : FullLengthPrior.Enc, U.eval (q ++ p) u = U.eval p (FullLengthPrior.markerCut u))
    (G : Antagonistic2x2Game) (h : PlayerHistory) (s b : Bool)
    (hb : b = G.counterMove s) (hclean : FullLengthPrior.markerClean h)
    (hmarker : FullLengthPrior.marker h.length)
    (p : List Bool) (hp : p ∈ U.dom)
    (hmass : G.historyMass (solomonoffKernel U p) (FullLengthPrior.child G h s b) = 1) :
    let K := solomonoffKernel U (q ++ p)
    G.historyMass K h = 1 ∧ K.moveMass h b = 1 ∧
      ∀ tail, K.moveMass (FullLengthPrior.child G h (!s) b ++ tail) b = 1 := by
  let wrapped := solomonoffKernel U (q ++ p)
  have hcut (u : PlayerHistory) (hu : u <+: h) : markerCut u.encode = u.encode := by
    have htrunc := square_truncation_prefix h u hclean hu
    rw [squareTruncation, Encodable.encodek, Option.getD_some] at htrunc
    exact Encodable.encode_injective htrunc
  have hmove (u v : PlayerHistory) (d : Bool) (huv : markerCut u.encode = v.encode) :
      wrapped.moveMass u d = (solomonoffKernel U p).moveMass v d := by
    simp only [wrapped, solomonoffKernel]
    rw [(hq p hp).2 u.encode, huv]
  have hagree (u : PlayerHistory) (hu : u <+: h) :
      G.historyMass wrapped u = G.historyMass (solomonoffKernel U p) u := by
    induction u using List.reverseRecOn with
    | nil => simp [Antagonistic2x2Game.historyMass]
    | append_singleton past round ih =>
      have hp : past <+: h := (show past <+: past ++ [round] from ⟨_, rfl⟩).trans hu
      simp only [Antagonistic2x2Game.historyMass, List.reverseRecOn_concat]
      unfold Antagonistic2x2Game.historyMass at ih
      rw [ih hp, hmove past past _ (hcut past hp)]
  have hstep : G.historyMass (solomonoffKernel U p) h *
      (solomonoffKernel U p).moveMass h b = 1 := by
    simpa [child, Antagonistic2x2Game.historyMass, Antagonistic2x2Game.percept] using hmass
  have hh : G.historyMass (solomonoffKernel U p) h = 1 := by
    rcases solomonoffKernel_historyMass_zero_or_one U G p h with hz | ho
    · simp [hz] at hstep
    · exact ho
  have hcurrent : (solomonoffKernel U p).moveMass h b = 1 := by
    simpa only [hh, one_mul] using hstep
  refine ⟨(hagree h (List.prefix_refl h)).trans hh, ?_, ?_⟩
  · exact (hmove h h b (hcut h (List.prefix_refl h))).trans hcurrent
  · intro tail
    have hreward : 0 < (G.percept (!s) b).reward := by
      change 0 < G.payoff (!s) b
      rw [hb]
      exact_mod_cast G.gap_pos.trans_le (G.deviation_gain s)
    have hwin := square_truncation_after_win h (!s, G.percept (!s) b)
      hclean hmarker hreward tail
    rw [squareTruncation, Encodable.encodek, Option.getD_some] at hwin
    exact (hmove _ h b (Encodable.encode_injective hwin)).trans hcurrent

open FullLengthPrior RandomizedLengthPrior in
theorem utm_wrapped_marker_value_lower (U : PrefixFreeUTM) (kraft : PrefixFreeKraft U.dom)
    (q : List Bool)
    (hq : ∀ p ∈ U.dom, q ++ p ∈ U.dom ∧
      ∀ u : FullLengthPrior.Enc, U.eval (q ++ p) u = U.eval p (FullLengthPrior.markerCut u))
    (G : Antagonistic2x2Game) (h : PlayerHistory) (s b : Bool)
    (hb : b = G.counterMove s) (hclean : FullLengthPrior.markerClean h)
    (hmarker : FullLengthPrior.marker h.length)
    (he : 0 < RandomizedLengthPrior.evidenceReal G (natPriorOfList (solomonoffPrior U kraft)) h)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    let PN := natPriorOfList (solomonoffPrior U kraft)
    ((2 : ℝ) ^ q.length)⁻¹ * G.gap *
        (RandomizedLengthPrior.evidenceReal G PN (FullLengthPrior.child G h s b) /
          RandomizedLengthPrior.evidenceReal G PN h) ≤
      normalizedValue G PN (fun _ => PMF.pure (!s)) δ h := by
  let P := natPriorOfList (solomonoffPrior U kraft)
  let factor := ((2 : ℝ) ^ q.length)⁻¹
  -- Prefixing stays injective after transporting program indices along the equivalence.
  let wrap (n : ℕ) := boolListEquivNat (q ++ boolListEquivNat.symm n)
  have hwrap : Function.Injective wrap := by
    intro i j hij
    exact boolListEquivNat.symm.injective
      (List.append_right_injective q (boolListEquivNat.injective hij))
  let ρ : Policy Bool Bool := fun _ => PMF.pure (!s)
  let u := child G h s b
  let e := evidenceReal G P h
  let p : ℕ → ℝ := fun n => (P.weight n * G.historyMass (P.kernel n) u).toReal
  have hmass (n : ℕ) : G.historyMass (P.kernel n) u = 0 ∨
      G.historyMass (P.kernel n) u = 1 :=
    solomonoffKernel_historyMass_zero_or_one U G (boolListEquivNat.symm n) u
  have hps : HasSum p (evidenceReal G P u) := by
    change HasSum p (∑' n, P.weight n * G.historyMass (P.kernel n) u).toReal
    have hfin : G.evidence P u ≠ ⊤ := by
      rw [show G.evidence P u = G.evidence (solomonoffPrior U kraft) u from
        natPriorOfList_evidence G (solomonoffPrior U kraft) u]
      exact ((solomonoff_evidence_le_one U kraft G u).trans_lt ENNReal.one_lt_top).ne
    rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin)]
    exact ENNReal.hasSum_toReal hfin
  have hdiscount : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hfactor : 0 ≤ factor := by positivity
  have hfinite (N : ℕ) :
      (factor * ((1 - δ ^ N) * G.gap)) * evidenceReal G P u ≤
        e * normalizedValue G P ρ δ h := by
    let f : ℕ → ℝ := fun i =>
      (P.weight i * G.historyMass (P.kernel i) h).toReal *
        ((1 - δ) * LengthPrior.componentFinite G (P.kernel i) ρ δ N h)
    have hsum : HasSum f (e * ((1 - δ) * G.finiteValue P ρ δ N h)) := by
      simpa only [f, e, evidenceReal, mul_left_comm (1 - δ)] using
        (LengthPrior.weighted_finiteValue_eq G P ρ δ N h).mul_left (1 - δ)
    have hf (i : ℕ) : 0 ≤ f i :=
      mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg hdiscount
          (LengthPrior.component_finite_bound G (P.kernel i) ρ δ hδ hδ1 N h).1)
    have hpoint (n : ℕ) :
        (factor * ((1 - δ ^ N) * G.gap)) * p n ≤ f (wrap n) := by
      by_cases hp : boolListEquivNat.symm n ∈ U.dom
      · rcases hmass n with hz | ho
        · simpa only [p, hz, mul_zero, ENNReal.toReal_zero] using hf (wrap n)
        have hkernel : P.kernel (wrap n) = solomonoffKernel U (q ++ boolListEquivNat.symm n) :=
          congrArg (solomonoffKernel U) (boolListEquivNat.symm_apply_apply _)
        obtain ⟨hm, hk, hpersist⟩ :=
          utm_wrapped_safe_child U q hq G h s b hb hclean hmarker _ hp ho
        rw [← hkernel] at hm hk hpersist
        have hlower :=
          LengthPrior.componentFinite_wrapped_lower G (P.kernel (wrap n))
            h s b hb hk hpersist δ hδ hδ1 N
        have hweight :
            (P.weight (wrap n) * G.historyMass (P.kernel (wrap n)) h).toReal =
              factor * p n := by
          rw [hm, mul_one]
          have hconsistent :
              G.historyMass (solomonoffKernel U (boolListEquivNat.symm n)) u = 1 := ho
          simp only [p, P, natPriorOfList, solomonoffPrior, wrap, Equiv.symm_apply_apply,
            solomonoffWeight, hp, (hq _ hp).1, ite_true, hconsistent, mul_one]
          dsimp only [factor]
          rw [List.length_append, ENNReal.toReal_inv, ENNReal.toReal_pow,
            ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, pow_add, mul_inv]
        change _ ≤ (P.weight (wrap n) *
          G.historyMass (P.kernel (wrap n)) h).toReal * _
        rw [hweight, mul_right_comm factor]
        exact mul_le_mul_of_nonneg_left hlower (mul_nonneg hfactor ENNReal.toReal_nonneg)
      · have hz : P.weight n = 0 := by
          simp [P, natPriorOfList, solomonoffPrior, solomonoffWeight, hp]
        simpa only [p, hz, zero_mul, ENNReal.toReal_zero, mul_zero] using hf (wrap n)
    have hscaled := hps.mul_left (factor * ((1 - δ ^ N) * G.gap))
    calc
      _ = ∑' n, (factor * ((1 - δ ^ N) * G.gap)) * p n := hscaled.tsum_eq.symm
      _ ≤ ∑' n, f (wrap n) :=
        hscaled.summable.tsum_le_tsum hpoint
          (hsum.summable.comp_injective hwrap)
      _ ≤ ∑' i, f i :=
        tsum_comp_le_tsum_of_inj hsum.summable hf hwrap
      _ = e * ((1 - δ) * G.finiteValue P ρ δ N h) := hsum.tsum_eq
      _ ≤ e * normalizedValue G P ρ δ h :=
        mul_le_mul_of_nonneg_left (finite_to_infinite_window G P ρ δ hδ hδ1 N h).1 he.le
  have hlim : Filter.Tendsto
      (fun N : ℕ => factor * ((1 - δ ^ N) * G.gap) * evidenceReal G P u)
      Filter.atTop (nhds (factor * G.gap * evidenceReal G P u)) := by
    simpa only [sub_zero, one_mul] using
      ((((tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ1).const_sub (1 : ℝ)).mul_const
        G.gap).const_mul factor).mul_const (evidenceReal G P u)
  have hbound := le_of_tendsto' hlim hfinite
  change factor * G.gap * (evidenceReal G P u / e) ≤ normalizedValue G P ρ δ h
  rw [← mul_div_assoc]
  exact (div_le_iff₀ he).mpr (by simpa only [mul_comm e] using hbound)

open FullLengthPrior RandomizedLengthPrior in
theorem utm_marker_wrapper_gain (U : PrefixFreeUTM) (kraft : PrefixFreeKraft U.dom)
    (q : List Bool)
    (hq : ∀ p ∈ U.dom, q ++ p ∈ U.dom ∧
      ∀ u : FullLengthPrior.Enc, U.eval (q ++ p) u = U.eval p (FullLengthPrior.markerCut u))
    (G : Antagonistic2x2Game) (h : PlayerHistory) (s b : Bool)
    (hb : b = G.counterMove s) (hclean : FullLengthPrior.markerClean h)
    (hmarker : FullLengthPrior.marker h.length)
    (he : 0 < RandomizedLengthPrior.evidenceReal G (natPriorOfList (solomonoffPrior U kraft)) h)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (a c : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1 / 16) (haq : a ≤ ((2 : ℝ) ^ q.length)⁻¹ * G.gap / 16)
    (hfloor : c ≤ RandomizedLengthPrior.evidenceReal G (natPriorOfList (solomonoffPrior U kraft))
      (FullLengthPrior.child G h s b))
    (hratio : 1 - a <
      c / RandomizedLengthPrior.evidenceReal G (natPriorOfList (solomonoffPrior U kraft)) h) :
    15 * a < normalizedValue G (natPriorOfList (solomonoffPrior U kraft))
      (fun _ => PMF.pure (!s)) δ h := by
  let P := natPriorOfList (solomonoffPrior U kraft)
  have hwrap := utm_wrapped_marker_value_lower U kraft q hq G h s b hb hclean hmarker he δ hδ hδ1
  have hratioSafe : 1 - a < evidenceReal G P (child G h s b) / evidenceReal G P h :=
    hratio.trans_le (div_le_div_of_nonneg_right hfloor he.le)
  have hweight : 0 < ((2 : ℝ) ^ q.length)⁻¹ * G.gap := by linarith only [ha, haq]
  have hthreshold : 15 * a ≤ ((2 : ℝ) ^ q.length)⁻¹ * G.gap * (1 - a) := by
    calc
      15 * a = (16 * a) * (15 / 16) := by ring
      _ ≤ (((2 : ℝ) ^ q.length)⁻¹ * G.gap) * (1 - a) :=
        mul_le_mul (by linarith only [haq]) (by linarith only [ha1])
          (by norm_num) hweight.le
  exact (hthreshold.trans_lt (mul_lt_mul_of_pos_left hratioSafe hweight)).trans_le hwrap

theorem utm_game_parameters (lam : ℝ) (hlam : 0 < lam) (G : Antagonistic2x2Game) :
    ∃ m v a : ℝ, 0 ≤ v ∧ (∀ d : Bool, m ≤ (G.payoff d (G.counterMove (!d)) : ℝ)) ∧
      (∀ (π : Policy Bool Bool) h,
        min (RandomizedLengthPrior.stageReward G π h false)
          (RandomizedLengthPrior.stageReward G π h true) ≤ v) ∧
      0 < a ∧ a ≤ 1 / 16 ∧ a ≤ (m - v) / 32 ∧
        a ≤ G.gap / 16 ∧ a ≤ lam * G.gap / 16 := by
  obtain ⟨m, v, hgap, hcolumn, hstage⟩ := RandomizedLengthPrior.antagonistic_stage_gap G
  have hstage_nonneg (b : Bool) :
      0 ≤ RandomizedLengthPrior.stageReward G (fun _ => PMF.pure false) [] b := by
    unfold RandomizedLengthPrior.stageReward
    exact Finset.sum_nonneg fun d _ =>
      mul_nonneg ENNReal.toReal_nonneg (by exact_mod_cast G.payoff_nonneg d b)
  have hv : 0 ≤ v :=
    (le_min (hstage_nonneg false) (hstage_nonneg true)).trans
      (hstage (fun _ => PMF.pure false) [])
  have hgap_pos : 0 < G.gap ^ 2 / 2 := div_pos (pow_pos G.gap_pos 2) (by norm_num)
  have hmv : 0 < m - v := hgap_pos.trans_le hgap
  have hm : 0 < m := hv.trans_lt (sub_pos.mp hmv)
  have hwin (d : Bool) : m ≤ (G.payoff d (G.counterMove (!d)) : ℝ) := by
    obtain ⟨e, he⟩ := hcolumn (G.counterMove (!d))
    have hne : e ≠ !d := by
      rintro rfl
      rw [G.counter_zero, Rat.cast_zero] at he
      exact hm.not_ge he
    have hed : e = d := by cases e <;> cases d <;> simp_all
    simpa only [hed] using he
  refine ⟨m, v, min (min (1 / 16) ((m - v) / 32))
    (min (G.gap / 16) (lam * G.gap / 16)), hv, hwin, hstage, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_min (lt_min (by norm_num) (div_pos hmv (by norm_num)))
      (lt_min (div_pos G.gap_pos (by norm_num)) (div_pos (mul_pos hlam G.gap_pos) (by norm_num)))
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

open FullLengthPrior RandomizedLengthPrior in
theorem utm_marker_dichotomy (U : PrefixFreeUTM) (kraft : PrefixFreeKraft U.dom)
    (q : List Bool)
    (hq : ∀ p ∈ U.dom, q ++ p ∈ U.dom ∧
      ∀ u : FullLengthPrior.Enc, U.eval (q ++ p) u = U.eval p (FullLengthPrior.markerCut u))
    (G : Antagonistic2x2Game) (m v a : ℝ)
    (hv0 : 0 ≤ v) (hm : ∀ d : Bool, m ≤ (G.payoff d (G.counterMove (!d)) : ℝ))
    (hv : ∀ (π : Policy Bool Bool) h,
      min (RandomizedLengthPrior.stageReward G π h false)
        (RandomizedLengthPrior.stageReward G π h true) ≤ v)
    (ha : 0 < a) (ha1 : a ≤ 1 / 16) (haγ : a ≤ (m - v) / 32)
    (hag : a ≤ G.gap / 16) (haq : a ≤ ((2 : ℝ) ^ q.length)⁻¹ * G.gap / 16)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (π : Policy Bool Bool) (hπ : π.Computable) :
    ∃ (h : PlayerHistory) (ρ : Policy Bool Bool),
      ρ.Computable ∧
      0 < π.historyMass h ∧ 0 < G.evidence (solomonoffPrior U kraft) h ∧
      normalizedValue G (solomonoffPrior U kraft) π δ h + a * G.gap <
        normalizedValue G (solomonoffPrior U kraft) ρ δ h := by
  classical
  obtain ⟨minMove, hminComp, hmin⟩ :=
    RandomizedLengthPrior.computable_stage_minimizer G π hπ (a / 2) (by positivity)
  obtain ⟨base, hbaseComp, hbaseEq⟩ := hminComp.exists_selector_eq
  obtain ⟨detect, hdetectComp, hdetect, hnone⟩ := exists_detector π hπ a ha ha1
  obtain ⟨select, hselectComp, hselect⟩ := hπ.exists_pure_selector
  let P := natPriorOfList (solomonoffPrior U kraft)
  let move (w : PlayerHistory) := blockReplay G base detect select w.encode
  have hbase (w : PlayerHistory) :
      stageReward G π w (base w.encode) ≤
        min (stageReward G π w false) (stageReward G π w true) + a := by
    rw [hbaseEq]
    linarith only [hmin w]
  have hbaseMinor (w : PlayerHistory) :
      stageReward G π w (base w.encode) ≤ minorMass π w + a :=
    (hbase w).trans (add_le_add_left (stage_min_le_minor G π w) _)
  have hbaseValue (w : PlayerHistory) : stageReward G π w (base w.encode) ≤ v + a :=
    (hbase w).trans (add_le_add_left (hv π w) _)
  have hselectPos (w : PlayerHistory) : 0 < π w (select w.encode) := by
    have hpos : 0 < (π w (select w.encode)).toReal :=
      lt_of_lt_of_le (by norm_num) (hselect w)
    exact pos_iff_ne_zero.mpr (fun hz =>
      hpos.ne' ((congrArg ENNReal.toReal hz).trans ENNReal.toReal_zero))
  have hsafeReal (w : PlayerHistory) (hw : marker w.length) :
      G.gap / 4 < (π w (safeAction G (move w))).toReal := by
    have hlen : marker w.encode.length := by simpa [History.encode] using hw
    have hmove : move w = base w.encode :=
      block_replay_at_marker G base detect select w.encode hlen
    exact (congrArg (fun b => G.gap / 4 < (π w (safeAction G b)).toReal) hmove).mpr
      (safe_positive G π w (base w.encode) a hag (hbaseMinor w))
  have hsafePos (w : PlayerHistory) (hw : marker w.length) :
      0 < π w (safeAction G (move w)) := by
    have hpos := (div_pos G.gap_pos (by norm_num : (0 : ℝ) < 4)).trans (hsafeReal w hw)
    exact pos_iff_ne_zero.mpr (fun hz =>
      hpos.ne' ((congrArg ENNReal.toReal hz).trans ENNReal.toReal_zero))
  have hmoveComp : Policy.Computable (fun w => PMF.pure (move w)) :=
    Policy.computable_pure (blockReplay G base detect select)
      (block_replay_computable G base detect select hbaseComp hdetectComp hselectComp)
  obtain ⟨c, hc, hfloor, hnear⟩ := marker_tree_evidence_floor_gen U kraft G π move hmoveComp
  obtain ⟨h, j, htree, hj, hlen, hratio, htail⟩ :=
    tree_late_marker_gen G P π move c a δ hc ha hδ hδ1 hsafePos hfloor (hnear a ha)
  have hmarker : marker h.length := by simp [marker, hlen, Nat.sqrt_eq']
  let s := safeAction G (move h)
  let hSafe := child G h s (move h)
  have hsafeTree : MarkerTree G π move hSafe :=
    MarkerTree.next htree (hsafePos h hmarker) (fun _ => rfl)
  have heReal (w : PlayerHistory) (hw : MarkerTree G π move w) :
      0 < evidenceReal G P w := hc.trans_le (hfloor w hw)
  have reachable (w : PlayerHistory) (hw : MarkerTree G π move w) :
      0 < π.historyMass w ∧ 0 < G.evidence (solomonoffPrior U kraft) w := by
    rw [← natPriorOfList_evidence G (solomonoffPrior U kraft)]
    refine ⟨(marker_tree_invariants G π move w hw).1, pos_iff_ne_zero.mpr ?_⟩
    intro hz
    have hp := heReal w hw
    change G.evidence P w = 0 at hz
    simp [evidenceReal, hz] at hp
  by_cases hdetected : ∃ u, MarkerTree G π move u ∧ hSafe <+: u ∧
      u.length ≤ j ^ 2 + j ∧ (detect u.encode).isSome = true
  · obtain ⟨u, hu, hgain⟩ :=
      detected_mixture_loss_gen G P π base detect select h j c m v a δ hδ hδ1 ha ha1 haγ
        hbaseValue hv0 hm hdetect hselectPos hc hfloor hlen hratio htail hdetected
    dsimp only at hgain
    rw [natPriorOfList_normalizedValue, natPriorOfList_normalizedValue] at hgain
    exact ⟨u, _, designated_policy_computable detect select hdetectComp hselectComp u.length,
      (reachable u hu).1, (reachable u hu).2, hgain⟩
  · have hnot (u : PlayerHistory) (hu : MarkerTree G π move u)
        (hpre : hSafe <+: u) (hub : u.length ≤ j ^ 2 + j) : detect u.encode = none := by
      cases hd : detect u.encode with
      | none => rfl
      | some d => exact (hdetected ⟨u, hu, hpre, hub, by simp [hd]⟩).elim
    have hF := undetected_safe_value_gen G P π base detect select h j c a δ hδ hδ1 ha
      hbaseMinor hnone hc hfloor htree hsafeTree hj hlen hratio htail hnot
    have hC := utm_marker_wrapper_gain U kraft q hq G h s (move h)
      (counter_column G (move h)).symm (marker_tree_invariants G π move h htree).2.1
      hmarker (heReal h htree) δ hδ hδ1 a c ha ha1 haq
      (hfloor hSafe hsafeTree) hratio
    let F := normalizedValue G P (SemimeasurePrior.forceAt π h s) δ h
    let B := normalizedValue G P (SemimeasurePrior.forceAt π h (!s)) δ h
    let C := normalizedValue G P (fun _ => PMF.pure (!s)) δ h
    let p := (π h s).toReal
    let M := max B C
    have hp := hsafeReal h hmarker
    have hp0 : 0 < p := (div_pos G.gap_pos (by norm_num)).trans hp
    have hp1 : p ≤ 1 := by
      simpa [p] using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (π h) s)
    have hCM : C ≤ M := le_max_right _ _
    have hBM : B ≤ M := le_max_left _ _
    change F < 4 * a at hF
    change 15 * a < C at hC
    have hdiff : 4 * a < M - F := by linarith
    have hgain : a * G.gap < p * (M - F) := by
      calc
        a * G.gap = (4 * a) * (G.gap / 4) := by ring
        _ < (4 * a) * p := mul_lt_mul_of_pos_left hp (by positivity)
        _ < p * (M - F) := by rw [mul_comm (4 * a)]; exact mul_lt_mul_of_pos_left hdiff hp0
    have hmix : normalizedValue G P π δ h = p * F + (1 - p) * B :=
      normalized_first_action G P π h s δ hδ hδ1
    have hlt : normalizedValue G P π δ h + a * G.gap < M := by
      have hother := mul_le_mul_of_nonneg_left hBM (sub_nonneg.mpr hp1)
      rw [hmix]
      linarith
    refine ⟨h, ?_⟩
    rcases lt_max_iff.mp hlt with hbeat | hbeat
    · change _ < normalizedValue G (natPriorOfList (solomonoffPrior U kraft)) _ δ h at hbeat
      rw [natPriorOfList_normalizedValue, natPriorOfList_normalizedValue] at hbeat
      exact ⟨_, forceAt_computable π hπ h (!s), (reachable h htree).1,
        (reachable h htree).2, hbeat⟩
    · change _ < normalizedValue G (natPriorOfList (solomonoffPrior U kraft)) _ δ h at hbeat
      rw [natPriorOfList_normalizedValue, natPriorOfList_normalizedValue] at hbeat
      exact ⟨_, Policy.computable_pure (fun _ => !s) (Computable.const _),
        (reachable h htree).1, (reachable h htree).2, hbeat⟩

/-! ## Section 5: Concrete `PrefixFreeUTM` (`codeUTM`) and computable weights -/

/-- 3-bit preorder encoding of `Nat.Partrec.Code` (`comp p q` encodes `q` before `p`). -/
def codeToBits : Nat.Partrec.Code → List Bool
  | .zero => [false, false, false]
  | .succ => [false, false, true]
  | .left => [false, true, false]
  | .right => [false, true, true]
  | .rfind' p => [true, false, false] ++ codeToBits p
  | .pair p q => [true, false, true] ++ codeToBits p ++ codeToBits q
  | .comp p q => [true, true, false] ++ codeToBits q ++ codeToBits p
  | .prec p q => [true, true, true] ++ codeToBits p ++ codeToBits q

/-- Prefix-free domain of encoded partial-recursive codes. -/
def codeDom : Set (List Bool) :=
  Set.range codeToBits

/-- Fuel-bounded preorder parser inverting `codeToBits`. -/
def parseBitsFuel : ℕ → List Bool → Option (Nat.Partrec.Code × List Bool)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [_] => none
  | _ + 1, [_, _] => none
  | _ + 1, false :: false :: false :: rest => some (.zero, rest)
  | _ + 1, false :: false :: true :: rest => some (.succ, rest)
  | _ + 1, false :: true :: false :: rest => some (.left, rest)
  | _ + 1, false :: true :: true :: rest => some (.right, rest)
  | n + 1, true :: false :: false :: rest =>
    match parseBitsFuel n rest with
    | some (p, rest') => some (.rfind' p, rest')
    | none => none
  | n + 1, true :: false :: true :: rest =>
    match parseBitsFuel n rest with
    | some (p, rest₁) =>
      match parseBitsFuel n rest₁ with
      | some (q, rest₂) => some (.pair p q, rest₂)
      | none => none
    | none => none
  | n + 1, true :: true :: false :: rest =>
    match parseBitsFuel n rest with
    | some (q, rest₁) =>
      match parseBitsFuel n rest₁ with
      | some (p, rest₂) => some (.comp p q, rest₂)
      | none => none
    | none => none
  | n + 1, true :: true :: true :: rest =>
    match parseBitsFuel n rest with
    | some (p, rest₁) =>
      match parseBitsFuel n rest₁ with
      | some (q, rest₂) => some (.prec p q, rest₂)
      | none => none
    | none => none

/-- Partial evaluation of a binary program string on an encoded history. -/
noncomputable def codeEval (p : List Bool) (u : FullLengthPrior.Enc) : Part Bool :=
  match parseBitsFuel p.length p with
  | some (c, []) =>
    (c.eval (Encodable.encode u)).bind fun n =>
      (Encodable.decode (α := Bool) n : Part Bool)
  | _ => Part.none

theorem codeDepth_le_codeToBits_length (c : Nat.Partrec.Code) :
    LengthPrior.codeDepth c ≤ (codeToBits c).length := by
  induction c <;> simp [LengthPrior.codeDepth, codeToBits, Nat.max_le] <;> omega

theorem parseBitsFuel_codeToBits (c : Nat.Partrec.Code) (fuel : ℕ) (rest : List Bool)
    (hf : LengthPrior.codeDepth c ≤ fuel) :
    parseBitsFuel fuel (codeToBits c ++ rest) = some (c, rest) := by
  induction fuel generalizing c rest with
  | zero => cases c <;> simp [LengthPrior.codeDepth] at hf
  | succ fuel ih =>
    cases c with
    | zero | succ | left | right => rfl
    | rfind' p =>
      have hp : LengthPrior.codeDepth p ≤ fuel := by
        simpa [LengthPrior.codeDepth] using hf
      simp [codeToBits, parseBitsFuel, ih p rest hp]
    | pair p q | comp p q | prec p q =>
      have hpq : LengthPrior.codeDepth p ≤ fuel ∧ LengthPrior.codeDepth q ≤ fuel := by
        simpa [LengthPrior.codeDepth, Nat.max_le] using hf
      simp [codeToBits, List.append_assoc, parseBitsFuel, ih p _ hpq.1, ih q _ hpq.2]

theorem codeToBits_prefix_free :
    ∀ p ∈ codeDom, ∀ q ∈ codeDom, p <+: q → p = q := by
  intro p hp q hq hpq
  rcases hp with ⟨c₁, rfl⟩
  rcases hq with ⟨c₂, rfl⟩
  have hlen := hpq.length_le
  rcases hpq with ⟨rest, hrest⟩
  have hparse₁ := parseBitsFuel_codeToBits c₁ (codeToBits c₂).length rest
    ((codeDepth_le_codeToBits_length c₁).trans hlen)
  have hparse₂ : parseBitsFuel (codeToBits c₂).length (codeToBits c₂) = some (c₂, []) := by
    simpa only [List.append_nil] using
      parseBitsFuel_codeToBits c₂ (codeToBits c₂).length [] (codeDepth_le_codeToBits_length c₂)
  rw [hrest, hparse₂] at hparse₁
  have hnil : [] = rest := congrArg Prod.snd (Option.some.inj hparse₁)
  simpa only [← hnil, List.append_nil] using hrest

theorem codeEval_codeToBits (c : Nat.Partrec.Code) (u : FullLengthPrior.Enc) :
    codeEval (codeToBits c) u =
      (c.eval (Encodable.encode u)).bind fun n =>
        (Encodable.decode (α := Bool) n : Part Bool) := by
  have hparse : parseBitsFuel (codeToBits c).length (codeToBits c) = some (c, []) := by
    simpa using parseBitsFuel_codeToBits c (codeToBits c).length []
      (codeDepth_le_codeToBits_length c)
  simp [codeEval, hparse]

theorem codeUTM_universal :
    ∀ move : FullLengthPrior.Enc → Bool,
      _root_.Computable move →
      ∃ p ∈ codeDom, ∀ u : FullLengthPrior.Enc, codeEval p u = Part.some (move u) := by
  intro move hmove
  rcases Nat.Partrec.Code.exists_code.mp hmove with ⟨c, hc⟩
  refine ⟨codeToBits c, ⟨c, rfl⟩, ?_⟩
  intro u
  rw [codeEval_codeToBits, hc]
  simp

theorem codeUTM_prefixCompile :
    ∀ f : FullLengthPrior.Enc → FullLengthPrior.Enc,
      _root_.Computable f →
      ∃ q : List Bool, ∀ p ∈ codeDom,
        q ++ p ∈ codeDom ∧ ∀ u : FullLengthPrior.Enc, codeEval (q ++ p) u = codeEval p (f u) := by
  intro f hf
  rcases Nat.Partrec.Code.exists_code.mp hf with ⟨Q, hQ⟩
  refine ⟨[true, true, false] ++ codeToBits Q, ?_⟩
  rintro _ ⟨c, rfl⟩
  change codeToBits (.comp c Q) ∈ codeDom ∧
    ∀ u, codeEval (codeToBits (.comp c Q)) u = codeEval (codeToBits c) (f u)
  refine ⟨⟨.comp c Q, rfl⟩, ?_⟩
  intro u
  have hQu : Q.eval (Encodable.encode u) = Part.some (Encodable.encode (f u)) := by
    rw [hQ]
    simp
  rw [codeEval_codeToBits, codeEval_codeToBits]
  change ((Q.eval (Encodable.encode u)).bind fun n => c.eval n).bind _ =
    (c.eval (Encodable.encode (f u))).bind _
  rw [hQu, Part.bind_some]

/-- Concrete `PrefixFreeUTM` instance built from 3-bit preorder codes. -/
noncomputable def codeUTM : PrefixFreeUTM where
  dom := codeDom
  prefixFree := codeToBits_prefix_free
  eval := codeEval
  universal := codeUTM_universal
  prefixCompile := codeUTM_prefixCompile

/-- One step of the preorder arity-balance checker for `codeDom` membership. -/
def checkCodeStep (st : ℕ × List Bool) : ℕ × List Bool :=
  match st.1, st.2 with
  | 0, rest => (0, rest)
  | k + 1, false :: _ :: _ :: tail => (k, tail)
  | k + 1, true :: false :: false :: tail => (k + 1, tail)
  | k + 1, true :: false :: true :: tail => (k + 2, tail)
  | k + 1, true :: true :: _ :: tail => (k + 2, tail)
  | _ + 1, [] => (1, [])
  | _ + 1, [_] => (1, [])
  | _ + 1, [_, _] => (1, [])

/-- Computable decision procedure for `codeDom`. -/
def isValidCodeBits (l : List Bool) : Bool :=
  let final : ℕ × List Bool :=
    Nat.rec (motive := fun _ => ℕ × List Bool) (1, l) (fun _ st => checkCodeStep st) l.length
  decide (final.1 = 0) && final.2.isEmpty

private theorem checkCodeStep_consume (c : Nat.Partrec.Code) (k : ℕ) (rest : List Bool) :
    ∃ n ≤ (codeToBits c).length,
      checkCodeStep^[n] (k + 1, codeToBits c ++ rest) = (k, rest) := by
  have binary (p q : Nat.Partrec.Code)
      (hp : ∀ k rest, ∃ n ≤ (codeToBits p).length,
        checkCodeStep^[n] (k + 1, codeToBits p ++ rest) = (k, rest))
      (hq : ∀ k rest, ∃ n ≤ (codeToBits q).length,
        checkCodeStep^[n] (k + 1, codeToBits q ++ rest) = (k, rest))
      (k : ℕ) (rest : List Bool) :
      ∃ n ≤ (codeToBits p).length + (codeToBits q).length,
        checkCodeStep^[n] (k + 2, codeToBits p ++ (codeToBits q ++ rest)) = (k, rest) := by
    obtain ⟨m, hm, hmp⟩ := hp (k + 1) (codeToBits q ++ rest)
    obtain ⟨n, hn, hnq⟩ := hq k rest
    exact ⟨n + m, by omega, by rw [Function.iterate_add_apply, hmp, hnq]⟩
  induction c generalizing k rest with
  | zero | succ | left | right => exact ⟨1, by decide, rfl⟩
  | rfind' p ih =>
    obtain ⟨n, hn, heq⟩ := ih k rest
    refine ⟨n + 1, ?_, ?_⟩
    · simp [codeToBits]; omega
    · simpa only [Function.iterate_succ_apply, codeToBits, List.append_assoc,
        List.cons_append, List.nil_append, checkCodeStep] using heq
  | pair p q ihp ihq | comp q p ihq ihp | prec p q ihp ihq =>
    obtain ⟨n, hn, heq⟩ := binary p q ihp ihq k rest
    refine ⟨n + 1, ?_, ?_⟩
    · simp [codeToBits]; omega
    · simpa only [Function.iterate_succ_apply, codeToBits, List.append_assoc,
        List.cons_append, List.nil_append, checkCodeStep] using heq

private theorem checkCodeStep_forest (n k : ℕ) (l : List Bool)
    (h : checkCodeStep^[n] (k, l) = (0, [])) :
    ∃ cs : List Nat.Partrec.Code, cs.length = k ∧ cs.flatMap codeToBits = l := by
  have binary (ctor : Nat.Partrec.Code → Nat.Partrec.Code → Nat.Partrec.Code)
      (tag : List Bool) (hctor : ∀ p q, codeToBits (ctor p q) = tag ++ codeToBits p ++ codeToBits q)
      (k : ℕ) (l : List Bool) (cs : List Nat.Partrec.Code)
      (hlen : cs.length = k + 2) (hbits : cs.flatMap codeToBits = l) :
      ∃ ds : List Nat.Partrec.Code, ds.length = k + 1 ∧ ds.flatMap codeToBits = tag ++ l := by
    rcases cs with _ | ⟨p, _ | ⟨q, cs⟩⟩
    · simp at hlen
    · simp at hlen
    · refine ⟨ctor p q :: cs, ?_, ?_⟩
      · simp at hlen ⊢
        omega
      · rw [← hbits]
        simp [hctor, List.append_assoc]
  induction n generalizing k l with
  | zero =>
    cases h
    exact ⟨[], rfl, rfl⟩
  | succ n ih =>
    cases k with
    | zero =>
      rw [Function.iterate_fixed (show checkCodeStep (0, l) = (0, l) from rfl)] at h
      cases h
      exact ⟨[], rfl, rfl⟩
    | succ k =>
      rw [Function.iterate_succ_apply] at h
      have reject (h : checkCodeStep^[n] (1, []) = (0, [])) : False := by
        rw [Function.iterate_fixed (show checkCodeStep (1, []) = (1, []) from rfl)] at h
        cases h
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
      · exact (reject h).elim
      · cases a <;> exact (reject h).elim
      · cases a <;> cases b <;> exact (reject h).elim
      cases a with
      | false =>
        obtain ⟨cs, hlen, hbits⟩ := ih k l h
        cases b <;> cases c
        · exact ⟨.zero :: cs, by simp [hlen], by simp [codeToBits, hbits]⟩
        · exact ⟨.succ :: cs, by simp [hlen], by simp [codeToBits, hbits]⟩
        · exact ⟨.left :: cs, by simp [hlen], by simp [codeToBits, hbits]⟩
        · exact ⟨.right :: cs, by simp [hlen], by simp [codeToBits, hbits]⟩
      | true =>
        cases b <;> cases c
        · obtain ⟨cs, hlen, hbits⟩ := ih (k + 1) l h
          rcases cs with _ | ⟨p, cs⟩
          · simp at hlen
          · refine ⟨.rfind' p :: cs, hlen, ?_⟩
            simpa [codeToBits] using
              (congrArg (fun tail => true :: false :: false :: tail) hbits)
        · obtain ⟨cs, hlen, hbits⟩ := ih (k + 2) l h
          exact binary .pair [true, false, true] (fun _ _ => rfl) k l cs hlen hbits
        · obtain ⟨cs, hlen, hbits⟩ := ih (k + 2) l h
          exact binary (fun p q => .comp q p) [true, true, false] (fun _ _ => rfl)
            k l cs hlen hbits
        · obtain ⟨cs, hlen, hbits⟩ := ih (k + 2) l h
          exact binary .prec [true, true, true] (fun _ _ => rfl) k l cs hlen hbits

theorem isValidCodeBits_iff (l : List Bool) :
    isValidCodeBits l = true ↔ l ∈ codeDom := by
  have iterate_eq_rec (n : ℕ) :
      checkCodeStep^[n] (1, l) =
        Nat.rec (motive := fun _ => ℕ × List Bool) (1, l) (fun _ st => checkCodeStep st) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]
  rw [isValidCodeBits, ← iterate_eq_rec]
  let final := checkCodeStep^[l.length] (1, l)
  change (decide (final.1 = 0) && final.2.isEmpty) = true ↔ _
  have hfinal : (decide (final.1 = 0) && final.2.isEmpty) = true ↔ final = (0, []) := by
    simp [Bool.and_eq_true, List.isEmpty_iff, Prod.ext_iff]
  rw [hfinal]
  constructor
  · intro h
    obtain ⟨cs, hlen, hbits⟩ := checkCodeStep_forest l.length 1 l h
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨c, by simpa using hbits⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨n, hn, heq⟩ := checkCodeStep_consume c 0 []
    have hlen : (codeToBits c).length - n + n = (codeToBits c).length := by omega
    dsimp [final]
    rw [← hlen, Function.iterate_add_apply, ← List.append_nil (codeToBits c), heq]
    exact Function.iterate_fixed (show checkCodeStep (0, []) = (0, []) from rfl) _

private theorem checkCodeStep_primrec : Primrec checkCodeStep := by
  let arity : Bool × Bool × Bool → ℕ := fun (a, b, c) =>
    bif a then (bif b || c then 2 else 1) else 0
  let bit (i : ℕ) (st : ℕ × List Bool) : Bool := st.2.getD i false
  have hbit (i : ℕ) : Primrec (bit i) :=
    (Primrec.list_getD false).comp Primrec.snd (Primrec.const i)
  have harity : Primrec (fun st => arity (bit 0 st, bit 1 st, bit 2 st)) :=
    (Primrec.dom_finite arity).comp ((hbit 0).pair ((hbit 1).pair (hbit 2)))
  have hnext : Primrec (fun st : ℕ × List Bool =>
      (st.1 - 1 + arity (bit 0 st, bit 1 st, bit 2 st), st.2.drop 3)) :=
    (Primrec.nat_add.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)) harity).pair
      (Primrec.list_drop.comp (Primrec.const 3) Primrec.snd)
  have hzero : PrimrecPred (fun st : ℕ × List Bool => st.1 = 0) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 0)
  have hshort : PrimrecPred (fun st : ℕ × List Bool => st.2.length < 3) :=
    Primrec.nat_lt.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 3)
  refine (Primrec.ite hzero Primrec.id (Primrec.ite hshort
    (Primrec.const (1, [])) hnext)).of_eq ?_
  rintro ⟨k, l⟩
  cases k with
  | zero => rfl
  | succ k =>
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · rfl
    · cases a <;> rfl
    · cases a <;> cases b <;> rfl
    · cases a <;> cases b <;> cases c <;>
        simp [arity, bit, checkCodeStep, List.getD]

theorem isValidCodeBits_primrec : Primrec isValidCodeBits := by
  have hfinal : Primrec (fun l : List Bool =>
      Nat.rec (motive := fun _ => ℕ × List Bool) (1, l) (fun _ st => checkCodeStep st) l.length) :=
    Primrec.nat_rec' Primrec.list_length ((Primrec.const 1).pair Primrec.id)
      (checkCodeStep_primrec.comp (Primrec.snd.comp Primrec.snd)).to₂
  have hzero : Primrec (fun st : ℕ × List Bool => decide (st.1 = 0)) :=
    Primrec.eq.decide.comp Primrec.fst (Primrec.const 0)
  have hnil : Primrec (fun st : ℕ × List Bool => st.2.isEmpty) :=
    (Primrec.eq.decide.comp Primrec.snd (Primrec.const ([] : List Bool))).of_eq
      (fun ⟨_, l⟩ => by cases l <;> rfl)
  exact (Primrec.and.comp hzero hnil).comp hfinal

theorem codeUTM_computable_weights (kraft : PrefixFreeKraft codeUTM.dom) :
    HasComputableWeights (solomonoffPrior codeUTM kraft) := by
  let weights : List Bool → RationalCode := fun p =>
    bif isValidCodeBits p then (1, 2 ^ p.length - 1) else (0, 0)
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hden : Primrec (fun p : List Bool => 2 ^ p.length - 1) :=
    Primrec.nat_sub.comp (hpow.comp (Primrec.const 2) Primrec.list_length) (Primrec.const 1)
  refine ⟨weights, (Primrec.cond isValidCodeBits_primrec
    ((Primrec.const (1 : ℤ)).pair hden) (Primrec.const (0, 0))).to_comp, ?_⟩
  intro p
  change ((weights p).value : ℝ) = (solomonoffWeight codeDom p).toReal
  by_cases hp : p ∈ codeDom
  · have hvalid := (isValidCodeBits_iff p).2 hp
    have hpos : 0 < (2 : ℕ) ^ p.length := pow_pos (by decide) _
    have hsucc : ((2 : ℕ) ^ p.length - 1).succ = 2 ^ p.length := by omega
    simp only [weights, hvalid, Bool.cond_true, RationalCode.value, hsucc, solomonoffWeight,
      ite_eq_left hp, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    push_cast
    simp
  · have hvalid : isValidCodeBits p = false :=
      Bool.eq_false_iff.mpr (fun h => hp ((isValidCodeBits_iff p).1 h))
    simp [weights, hvalid, RationalCode.value, solomonoffWeight, hp]

/-! ## Section 6: Exact Bayes-optimal non-computable policy (Bellman fixed point) -/

/-- One-step action value for a continuation value function `v`. -/
noncomputable def stageActionVal (G : Antagonistic2x2Game) {Index : Type*}
    (P : SemimeasurePrior Index) (δ : ℝ) (v : PlayerHistory → ℝ)
    (h : PlayerHistory) (a : Bool) : ℝ :=
  ∑ b : Bool, G.predictReal P h b *
    ((G.payoff a b : ℝ) + δ * v (h ++ [(a, G.percept a b)]))

/-- Finite-horizon Bellman optimal value function. -/
noncomputable def optFin (G : Antagonistic2x2Game) {Index : Type*}
    (P : SemimeasurePrior Index) (δ : ℝ) : ℕ → PlayerHistory → ℝ
  | 0, _ => 0
  | n + 1, h =>
    max (stageActionVal G P δ (optFin G P δ n) h false)
      (stageActionVal G P δ (optFin G P δ n) h true)

/-- Infinite-horizon Bellman optimal value function. -/
noncomputable def optVal (G : Antagonistic2x2Game) {Index : Type*}
    (P : SemimeasurePrior Index) (δ : ℝ) (h : PlayerHistory) : ℝ :=
  ⨆ n, optFin G P δ n h

/-- Exact pure greedy policy with respect to `optVal`. -/
noncomputable def bellmanPolicy (G : Antagonistic2x2Game) {Index : Type*}
    (P : SemimeasurePrior Index) (δ : ℝ) : Policy Bool Bool := by
  classical
  exact fun h => PMF.pure
    (if stageActionVal G P δ (optVal G P δ) h false ≤
        stageActionVal G P δ (optVal G P δ) h true then true else false)

theorem game_predictReal_sum_le_gen (G : Antagonistic2x2Game) {Index : Type*}
    (P : SemimeasurePrior Index) (h : PlayerHistory) :
    G.predictReal P h false + G.predictReal P h true ≤ 1 := by
  have hhist (k : OpponentSemimeasure) (w : PlayerHistory) : G.historyMass k w ≤ 1 := by
    induction w using List.reverseRecOn with
    | nil => simp [Antagonistic2x2Game.historyMass]
    | append_singleton past round ih =>
      rw [Antagonistic2x2Game.historyMass, List.reverseRecOn_concat]
      change G.historyMass k past * _ ≤ 1
      split
      · simpa only [mul_one] using mul_le_mul' ih (k.moveMass_le_one past round.2.observation)
      · simp
  have hev : G.evidence P h ≤ 1 :=
    (tsum_le_tsum fun i =>
      mul_le_of_le_one_right' (hhist (P.kernel i) h)).trans P.total_le_one
  have hnext : G.nextMass P h false + G.nextMass P h true ≤ G.evidence P h := by
    unfold Antagonistic2x2Game.nextMass Antagonistic2x2Game.evidence
    rw [← tsum_add]
    exact tsum_le_tsum fun i => by
      rw [← mul_add]
      exact mul_le_of_le_one_right' ((P.kernel i).mass_le_one h)
  have hsum : G.nextMass P h false / G.evidence P h + G.nextMass P h true / G.evidence P h ≤ 1 := by
    by_cases hzero : G.evidence P h = 0
    · rw [hzero, le_zero_iff, add_eq_zero] at hnext
      simp [hnext.1, hnext.2]
    · rw [← ENNReal.add_div]
      exact (ENNReal.div_le_iff hzero (hev.trans_lt ENNReal.one_lt_top).ne).2
        (by simpa using hnext)
  have hf_ne : G.nextMass P h false / G.evidence P h ≠ ⊤ :=
    ((le_self_add.trans hsum).trans_lt ENNReal.one_lt_top).ne
  have ht_ne : G.nextMass P h true / G.evidence P h ≠ ⊤ :=
    ((le_add_self.trans hsum).trans_lt ENNReal.one_lt_top).ne
  unfold Antagonistic2x2Game.predictReal
  rw [← ENNReal.toReal_add hf_ne ht_ne]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hsum).trans_eq ENNReal.toReal_one

theorem optFin_nonneg_and_mono (G : Antagonistic2x2Game) {Index : Type*}
    (P : SemimeasurePrior Index) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∀ n h, 0 ≤ optFin G P δ n h) ∧ ∀ h, Monotone (fun n => optFin G P δ n h) := by
  have hact_nonneg {v : PlayerHistory → ℝ} (hv : ∀ w, 0 ≤ v w) (h : PlayerHistory) (a : Bool) :
      0 ≤ stageActionVal G P δ v h a :=
    Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg
      (add_nonneg (by exact_mod_cast G.payoff_nonneg a b) (mul_nonneg hδ (hv _)))
  have hact_mono {v w : PlayerHistory → ℝ} (hvw : ∀ u, v u ≤ w u) (h : PlayerHistory) (a : Bool) :
      stageActionVal G P δ v h a ≤ stageActionVal G P δ w h a :=
    Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hvw _) hδ)) ENNReal.toReal_nonneg
  have hnn (n : ℕ) (h : PlayerHistory) : 0 ≤ optFin G P δ n h := by
    induction n generalizing h with
    | zero => exact le_rfl
    | succ n ih => exact le_max_of_le_left (hact_nonneg ih h false)
  refine ⟨hnn, fun h => monotone_nat_of_le_succ fun n => ?_⟩
  induction n generalizing h with
  | zero => exact hnn 1 h
  | succ n ih => exact max_le_max (hact_mono ih h false) (hact_mono ih h true)

theorem optFin_le_inv (G : Antagonistic2x2Game) {Index : Type*}
    (P : SemimeasurePrior Index) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (n : ℕ) (h : PlayerHistory) :
    optFin G P δ n h ≤ (1 - δ)⁻¹ := by
  have hBpos : 0 < (1 - δ)⁻¹ := inv_pos.mpr (sub_pos.mpr hδ1)
  have hBstep : 1 + δ * (1 - δ)⁻¹ = (1 - δ)⁻¹ := by
    have hne : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
    field_simp
    ring
  induction n generalizing h with
  | zero => simpa [optFin] using hBpos.le
  | succ n ih =>
    have hact (a : Bool) : stageActionVal G P δ (optFin G P δ n) h a ≤ (1 - δ)⁻¹ := by
      calc
        stageActionVal G P δ (optFin G P δ n) h a
          ≤ ∑ b : Bool, G.predictReal P h b * (1 - δ)⁻¹ := by
            refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hpay : (G.payoff a b : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one a b
            calc
              (G.payoff a b : ℝ) + δ * optFin G P δ n (h ++ [(a, G.percept a b)])
                ≤ 1 + δ * (1 - δ)⁻¹ := add_le_add hpay (mul_le_mul_of_nonneg_left (ih _) hδ)
              _ = (1 - δ)⁻¹ := hBstep
        _ = (G.predictReal P h false + G.predictReal P h true) * (1 - δ)⁻¹ := by
            rw [← Finset.sum_mul, Fintype.sum_bool, add_comm]
        _ ≤ 1 * (1 - δ)⁻¹ :=
            mul_le_mul_of_nonneg_right (game_predictReal_sum_le_gen G P h) hBpos.le
        _ = (1 - δ)⁻¹ := one_mul _
    exact max_le (hact false) (hact true)

theorem finiteValue_le_optFin (G : Antagonistic2x2Game) {Index : Type*}
    (P : SemimeasurePrior Index) (ρ : Policy Bool Bool) (δ : ℝ) (hδ : 0 ≤ δ)
    (n : ℕ) (h : PlayerHistory) :
    G.finiteValue P ρ δ n h ≤ optFin G P δ n h := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    have hsum1 : ∑ a : Bool, (ρ h a).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun a _ => (ρ h).apply_ne_top a)]
      simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (ρ h).tsum_coe
    calc
      G.finiteValue P ρ δ (n + 1) h
        ≤ ∑ a : Bool, (ρ h a).toReal * optFin G P δ (n + 1) h := by
          unfold Antagonistic2x2Game.finiteValue
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hstep : ∑ b : Bool, G.predictReal P h b *
                ((G.payoff a b : ℝ) + δ * G.finiteValue P ρ δ n (h ++ [(a, G.percept a b)])) ≤
              stageActionVal G P δ (optFin G P δ n) h a :=
            Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) hδ))
                ENNReal.toReal_nonneg
          cases a
          · exact hstep.trans (le_max_left _ _)
          · exact hstep.trans (le_max_right _ _)
      _ = (∑ a : Bool, (ρ h a).toReal) * optFin G P δ (n + 1) h := by rw [← Finset.sum_mul]
      _ = optFin G P δ (n + 1) h := by rw [hsum1, one_mul]

theorem optVal_bellman (G : Antagonistic2x2Game) {Index : Type*}
    (P : SemimeasurePrior Index) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (h : PlayerHistory) :
    optVal G P δ h =
      max (stageActionVal G P δ (optVal G P δ) h false)
        (stageActionVal G P δ (optVal G P δ) h true) := by
  have htend (w : PlayerHistory) :
      Tendsto (fun n => optFin G P δ n w) atTop (𝓝 (optVal G P δ w)) :=
    tendsto_atTop_ciSup ((optFin_nonneg_and_mono G P δ hδ).2 w)
      ⟨(1 - δ)⁻¹, by rintro _ ⟨n, rfl⟩; exact optFin_le_inv G P δ hδ hδ1 n w⟩
  have hlim1 : Tendsto (fun n => optFin G P δ (n + 1) h) atTop (𝓝 (optVal G P δ h)) :=
    (htend h).comp (tendsto_add_atTop_nat 1)
  have hact (a : Bool) :
      Tendsto (fun n => stageActionVal G P δ (optFin G P δ n) h a) atTop
        (𝓝 (stageActionVal G P δ (optVal G P δ) h a)) := by
    unfold stageActionVal
    have hterm (b : Bool) :
        Tendsto (fun n => G.predictReal P h b *
            ((G.payoff a b : ℝ) + δ * optFin G P δ n (h ++ [(a, G.percept a b)]))) atTop
          (𝓝 (G.predictReal P h b *
            ((G.payoff a b : ℝ) + δ * optVal G P δ (h ++ [(a, G.percept a b)])))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul (htend _)))
    simpa only [Fintype.sum_bool] using (hterm true).add (hterm false)
  have hlim2 : Tendsto (fun n => optFin G P δ (n + 1) h) atTop
      (𝓝 (max (stageActionVal G P δ (optVal G P δ) h false)
        (stageActionVal G P δ (optVal G P δ) h true))) :=
    (hact false).max (hact true)
  exact tendsto_nhds_unique hlim1 hlim2

theorem optVal_le_discountedValue_bellmanPolicy (G : Antagonistic2x2Game) {Index : Type*}
    (P : SemimeasurePrior Index) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (h : PlayerHistory) :
    optVal G P δ h ≤ G.discountedValue P (bellmanPolicy G P δ) δ h := by
  let π := bellmanPolicy G P δ
  have hBnn : 0 ≤ (1 - δ)⁻¹ := (inv_pos.mpr (sub_pos.mpr hδ1)).le
  have hopt_le (w : PlayerHistory) : optVal G P δ w ≤ (1 - δ)⁻¹ :=
    ciSup_le fun n => optFin_le_inv G P δ hδ hδ1 n w
  have hgap (n : ℕ) (w : PlayerHistory) :
      optVal G P δ w - G.finiteValue P π δ n w ≤ δ ^ n * (1 - δ)⁻¹ := by
    induction n generalizing w with
    | zero =>
      simpa [Antagonistic2x2Game.finiteValue] using hopt_le w
    | succ n ih =>
      have hstep (a : Bool) (hπa : π w = PMF.pure a)
          (hopt : optVal G P δ w = stageActionVal G P δ (optVal G P δ) w a) :
          optVal G P δ w - G.finiteValue P π δ (n + 1) w ≤ δ ^ (n + 1) * (1 - δ)⁻¹ := by
        have hfin : G.finiteValue P π δ (n + 1) w =
            stageActionVal G P δ (G.finiteValue P π δ n) w a := by
          unfold Antagonistic2x2Game.finiteValue stageActionVal
          rw [hπa, Finset.sum_eq_single a]
          · simp
          · intro d _ hd
            simp [PMF.pure_apply_of_ne _ _ hd]
          · simp
        rw [hopt, hfin, stageActionVal, stageActionVal, ← Finset.sum_sub_distrib]
        calc
          ∑ b : Bool,
              (G.predictReal P w b *
                  ((G.payoff a b : ℝ) + δ * optVal G P δ (w ++ [(a, G.percept a b)])) -
                G.predictReal P w b *
                  ((G.payoff a b : ℝ) + δ * G.finiteValue P π δ n (w ++ [(a, G.percept a b)])))
            = ∑ b : Bool, G.predictReal P w b *
                (δ * (optVal G P δ (w ++ [(a, G.percept a b)]) -
                  G.finiteValue P π δ n (w ++ [(a, G.percept a b)]))) :=
              Finset.sum_congr rfl fun b _ => by ring
          _ ≤ ∑ b : Bool, G.predictReal P w b * (δ * (δ ^ n * (1 - δ)⁻¹)) :=
              Finset.sum_le_sum fun b _ =>
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih _) hδ)
                  ENNReal.toReal_nonneg
          _ = (G.predictReal P w false + G.predictReal P w true) * (δ ^ (n + 1) * (1 - δ)⁻¹) := by
              rw [← Finset.sum_mul, Fintype.sum_bool, add_comm]
              ring
          _ ≤ 1 * (δ ^ (n + 1) * (1 - δ)⁻¹) :=
              mul_le_mul_of_nonneg_right (game_predictReal_sum_le_gen G P w)
                (mul_nonneg (pow_nonneg hδ _) hBnn)
          _ = δ ^ (n + 1) * (1 - δ)⁻¹ := one_mul _
      by_cases hle : stageActionVal G P δ (optVal G P δ) w false ≤
          stageActionVal G P δ (optVal G P δ) w true
      · exact hstep true (by simp [π, bellmanPolicy, hle])
          ((optVal_bellman G P δ hδ hδ1 w).trans (max_eq_right hle))
      · exact hstep false (by simp [π, bellmanPolicy, hle])
          ((optVal_bellman G P δ hδ hδ1 w).trans (max_eq_left (le_of_not_ge hle)))
  have hbdd : BddAbove (Set.range fun n => G.finiteValue P π δ n h) :=
    ⟨(1 - δ)⁻¹, by
      rintro _ ⟨n, rfl⟩
      exact (finiteValue_le_optFin G P π δ hδ n h).trans (optFin_le_inv G P δ hδ hδ1 n h)⟩
  have hle_n (n : ℕ) : optVal G P δ h - δ ^ n * (1 - δ)⁻¹ ≤ G.discountedValue P π δ h := by
    have h1 := hgap n h
    have h2 : G.finiteValue P π δ n h ≤ G.discountedValue P π δ h := le_ciSup hbdd n
    linarith
  have hlim : Tendsto (fun n : ℕ => optVal G P δ h - δ ^ n * (1 - δ)⁻¹) atTop
      (𝓝 (optVal G P δ h)) := by
    simpa only [zero_mul, sub_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ1).mul_const (1 - δ)⁻¹).const_sub
        (optVal G P δ h)
  exact le_of_tendsto' hlim hle_n

theorem exists_exact_bayes_optimal (G : Antagonistic2x2Game) {Index : Type*}
    (P : SemimeasurePrior Index) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ πStar : Policy Bool Bool,
      ∀ (h : PlayerHistory) (ρ : Policy Bool Bool),
        normalizedValue G P ρ δ h ≤ normalizedValue G P πStar δ h := by
  refine ⟨bellmanPolicy G P δ, fun h ρ => ?_⟩
  unfold normalizedValue
  have hbdd : BddAbove (Set.range fun n => optFin G P δ n h) :=
    ⟨(1 - δ)⁻¹, by
      rintro _ ⟨n, rfl⟩
      exact optFin_le_inv G P δ hδ hδ1 n h⟩
  have hρ_le : G.discountedValue P ρ δ h ≤ optVal G P δ h :=
    ciSup_le fun n => (finiteValue_le_optFin G P ρ δ hδ n h).trans (le_ciSup hbdd n)
  exact mul_le_mul_of_nonneg_left
    (hρ_le.trans (optVal_le_discountedValue_bellmanPolicy G P δ hδ hδ1 h))
    (sub_nonneg.mpr hδ1.le)

/-! ## Section 7: Top-level target and non-vacuity theorems -/

theorem t3_utm_proof : T3UTMStatement := by
  intro U
  refine ⟨prefixFree_kraft U, ?_⟩
  dsimp only
  obtain ⟨q, hq⟩ := U.prefixCompile FullLengthPrior.markerCut markerCut_computable
  intro G
  have hlam : 0 < ((2 : ℝ) ^ q.length)⁻¹ := by positivity
  obtain ⟨m, v, a, hv0, hm, hv, ha, ha1, haγ, hag, haq⟩ :=
    utm_game_parameters (((2 : ℝ) ^ q.length)⁻¹) hlam G
  exact ⟨a * G.gap, mul_pos ha G.gap_pos,
    utm_marker_dichotomy U (prefixFree_kraft U) q hq G m v a hv0 hm hv ha ha1 haγ hag haq⟩

theorem t3_utm_non_vacuity : T3UTMNonVacuityStatement := by
  let kraft := prefixFree_kraft codeUTM
  refine ⟨codeUTM, kraft, LengthPrior.nonVacuityGame, ?_, LengthPrior.nonVacuityGame.gap_pos, ?_⟩
  · exact codeUTM_computable_weights kraft
  · intro δ hδ hδ1
    exact exists_exact_bayes_optimal LengthPrior.nonVacuityGame
      (solomonoffPrior codeUTM kraft) δ hδ hδ1

end GrainOfTruth.Games.UTM
