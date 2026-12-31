/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Library.GrainOfTruth.Paper1.Games.Antagonistic2x2
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Constructor-tree length prior `P_len` and the T3a theorem

Promoted from verified TARGET-014 (gate PASS SUBSTANTIVE, Opus PASS; research commit 055372c).
Every `Nat.Partrec.Code` tree gets weight `2^(-3·#nodes)` (3-bit constructor tags in preorder,
a prefix-free code; total mass exactly 1, `lengthWeight_total`). Kernels are the honest
partial-recursive opponents `programOpponentKernel`; divergence = termination with zero reward.

Main results:
* `t3a_proof : T3aStatement` — for every antagonistic 2×2 game there is `ε̄ > 0` such that every
  computable deterministic policy has a reachable history (positive policy mass and evidence) with
  normalized loss `> ε̄`, uniformly in the policy and the discount `δ ∈ [0, 1)`.
* `t3a_non_vacuity : T3aNonVacuityStatement`.

Reusable steps (wrapper `W(p) = Code.comp p Q`, `Q` truncating to the zero-reward prefix):
`exists_truncation_code`, `wrapIdx_injective`, `wrapIdx_weight`, `counterPath_*`,
`deterministic_selector_and_anti`, `persistentMass_pos_and_tendsto`, `weighted_finiteValue_eq`,
`finiteValue_le_inv`, `counter_value_upper`, `componentFinite_wrapped_lower`,
`wrapped_value_lower`, `lengthWeight_computable`, and the non-vacuity estimates `nonVacuity_*`.

The definitions `codeLength`, `lengthWeight`, `LengthKraft`, `programLengthPrior`,
`HasComputablePositiveWeights`, `normalizedValue` are verbatim copies of those in the locked
TARGET-014 `Target.lean` (and of TARGET-015's). A locked target that defines its own copies relates
to these by `funext`/induction on `Code` (the bodies are identical).
Paper proof: `research/drafts/T3/20261204-1007/synthesis.md`.
-/

@[expose] public section

namespace GrainOfTruth.Games.LengthPrior

open Filter
open scoped ENNReal Topology
open GrainOfTruth.MatchingPennies GrainOfTruth.Games
open Nat.Partrec (Code)

/-- Three bits per constructor in preorder. -/
def codeLength : Code → ℕ
  | .zero | .succ | .left | .right => 3
  | .rfind' p => 3 + codeLength p
  | .pair p q | .comp p q | .prec p q => 3 + codeLength p + codeLength q

noncomputable def lengthWeight (n : ℕ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ codeLength (Code.ofNatCode n))⁻¹

def LengthKraft : Prop :=
  ∑' n : ℕ, lengthWeight n ≤ 1

/-- The certificate supplies the mass bound for the fixed weights. -/
noncomputable def programLengthPrior (kraft : LengthKraft) : SemimeasurePrior ℕ where
  kernel n := programOpponentKernel (Code.ofNatCode n)
  weight := lengthWeight
  total_le_one := kraft

def HasComputablePositiveWeights (prior : SemimeasurePrior ℕ) : Prop :=
  (∃ weights : ℕ → RationalCode, _root_.Computable weights ∧
      ∀ n, ((weights n).value : ℝ) = (prior.weight n).toReal) ∧
    ∀ n, 0 < prior.weight n

def IsDeterministic (π : Policy Bool Bool) : Prop :=
  ∀ h : PlayerHistory, ∃ a : Bool, π h = PMF.pure a

noncomputable def normalizedValue (G : Antagonistic2x2Game)
    (prior : SemimeasurePrior ℕ) (π : Policy Bool Bool) (δ : ℝ)
    (h : PlayerHistory) : ℝ :=
  (1 - δ) * G.discountedValue prior π δ h

/-- TARGET-014 non-vacuity: a fixed asymmetric game and a nonempty history give a concrete
value gap. -/
def T3aNonVacuityStatement : Prop :=
  ∃ (kraft : LengthKraft) (G : Antagonistic2x2Game),
    0 < G.gap ∧ G.gap = 1 / 32 ∧
    G.payoff false false = 1 ∧ G.payoff true true = 1 / 32 ∧
    G.counterMove false = true ∧ G.counterMove true = false ∧
    let P := programLengthPrior kraft
    let h : PlayerHistory := [(true, G.percept true false)]
    let π : Policy Bool Bool := fun _ => PMF.pure true
    let ρ : Policy Bool Bool := fun _ => PMF.pure false
    HasComputablePositiveWeights P ∧ π.Computable ∧ IsDeterministic π ∧
    0 < π.historyMass h ∧ 0 < G.evidence P h ∧
    ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      normalizedValue G P π δ h + 1 / 16 < normalizedValue G P ρ δ h

/-- TARGET-014 (T3a): uniform loss for computable deterministic policies under the fixed length
prior. -/
def T3aStatement : Prop :=
  ∃ kraft : LengthKraft,
    let P := programLengthPrior kraft
    ∀ G : Antagonistic2x2Game,
      ∃ ε : ℝ, 0 < ε ∧
        ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
          ∀ π : Policy Bool Bool, π.Computable → IsDeterministic π →
            ∃ (h : PlayerHistory) (ρ : Policy Bool Bool),
              0 < π.historyMass h ∧ 0 < G.evidence P h ∧
              normalizedValue G P π δ h + ε < normalizedValue G P ρ δ h


/-- Re-encode the longest initial segment of an encoded history whose reward numerators are zero. -/
def zeroRewardPrefix (n : ℕ) : ℕ :=
  Encodable.encode
    (((Encodable.decode (α := EncodedHistory Bool Bool) n).getD []).takeWhile
      fun r => decide (r.2.2.1 = 0))

/-- Index wrapper embedding a code via `Code.comp p Q` in `Code`'s enumeration. -/
def wrapIdx (Q : Code) (n : ℕ) : ℕ :=
  Encodable.encode (Code.comp (Code.ofNatCode n) Q)

/-- Counter-strategy path generated by a deterministic selector `choose` in game `G`. -/
def counterPath (G : Antagonistic2x2Game) (choose : PlayerHistory → Bool) : ℕ → PlayerHistory
  | 0 => []
  | t + 1 =>
    let h := counterPath G choose t
    let a := choose h
    h ++ [(a, G.percept a (G.counterMove a))]

/-- Index `n` is consistent with `counterPath G choose t` under `programOpponentKernel`. -/
def ConsistentAt (G : Antagonistic2x2Game) (choose : PlayerHistory → Bool)
    (t n : ℕ) : Prop :=
  G.historyMass (programOpponentKernel (Code.ofNatCode n)) (counterPath G choose t) = 1

/-- Index `n` stays consistent along the entire infinite counter-path. -/
def Persistent (G : Antagonistic2x2Game) (choose : PlayerHistory → Bool) (n : ℕ) : Prop :=
  ∀ t : ℕ, ConsistentAt G choose t n

/-- Total prior mass of programs that remain consistent along the whole counter-path. -/
noncomputable def persistentMass (G : Antagonistic2x2Game)
    (choose : PlayerHistory → Bool) : ℝ := by
  classical
  exact ∑' n : ℕ, if Persistent G choose n then (lengthWeight n).toReal else 0

/-- Finite-horizon expected discounted value of policy `π` against a single opponent kernel `K`. -/
noncomputable def componentFinite (G : Antagonistic2x2Game) (K : OpponentSemimeasure)
    (π : Policy Bool Bool) (δ : ℝ) : ℕ → PlayerHistory → ℝ
  | 0, _ => 0
  | N + 1, h =>
    ∑ a : Bool, (π h a).toReal * ∑ b : Bool, (K.moveMass h b).toReal *
      ((G.payoff a b : ℝ) + δ * componentFinite G K π δ N (h ++ [(a, G.percept a b)]))

/-- Concrete asymmetric 2×2 game witnessing `NonVacuityStatement`. -/
noncomputable def nonVacuityGame : Antagonistic2x2Game where
  payoff a₁ a₂ := match a₁, a₂ with
    | false, false => 1
    | true, true => 1 / 32
    | _, _ => 0
  counterMove a := !a
  gap := 1 / 32
  gap_pos := by norm_num
  payoff_nonneg a₁ a₂ := by cases a₁ <;> cases a₂ <;> norm_num
  payoff_le_one a₁ a₂ := by cases a₁ <;> cases a₂ <;> norm_num
  counter_zero a₁ := by cases a₁ <;> rfl
  deviation_gain a₁ := by cases a₁ <;> norm_num

/-! ## Step 1: Kraft inequality and computable positive weights for `programLengthPrior` -/

/-- Constructor-tree depth of a `Nat.Partrec.Code` (leaves have depth 1). -/
def codeDepth : Code → ℕ
  | .zero | .succ | .left | .right => 1
  | .rfind' p => codeDepth p + 1
  | .pair p q | .comp p q | .prec p q => max (codeDepth p) (codeDepth q) + 1

/-- Finite ball of `Nat.Partrec.Code` trees of depth at most `d`. -/
noncomputable def codeBall : ℕ → Finset Code
  | 0 => ∅
  | d + 1 => by
    classical
    let B := codeBall d
    exact ({Code.zero, Code.succ, Code.left, Code.right} : Finset Code) ∪
      B.image Code.rfind' ∪
      (B ×ˢ B).image (fun pq => Code.pair pq.1 pq.2) ∪
      (B ×ˢ B).image (fun pq => Code.comp pq.1 pq.2) ∪
      (B ×ˢ B).image (fun pq => Code.prec pq.1 pq.2)

theorem lengthWeight_total : LengthKraft := by
  classical
  let w : Code → ℝ≥0∞ := fun c => ((2 : ℝ≥0∞) ^ codeLength c)⁻¹
  let c8 : ℝ≥0∞ := (8 : ℝ≥0∞)⁻¹
  have hw_eq (c : Code) : w c = (2⁻¹ : ℝ≥0∞) ^ codeLength c := by
    simp [w, ENNReal.inv_pow]
  have hc8_eq : (2⁻¹ : ℝ≥0∞) ^ 3 = c8 := by
    rw [← ENNReal.inv_pow]
    norm_num [c8]
  have hw_leaf : w .zero = c8 ∧ w .succ = c8 ∧ w .left = c8 ∧ w .right = c8 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hw_eq, codeLength, hc8_eq]
  have hw_rfind (p : Code) : w (.rfind' p) = c8 * w p := by
    rw [hw_eq, codeLength, pow_add, hc8_eq, ← hw_eq]
  have hw_pair (p q : Code) : w (.pair p q) = c8 * (w p * w q) := by
    rw [hw_eq, codeLength, pow_add, pow_add, hc8_eq, ← hw_eq, ← hw_eq, mul_assoc]
  have hw_comp (p q : Code) : w (.comp p q) = c8 * (w p * w q) := by
    rw [hw_eq, codeLength, pow_add, pow_add, hc8_eq, ← hw_eq, ← hw_eq, mul_assoc]
  have hw_prec (p q : Code) : w (.prec p q) = c8 * (w p * w q) := by
    rw [hw_eq, codeLength, pow_add, pow_add, hc8_eq, ← hw_eq, ← hw_eq, mul_assoc]
  have hball_succ (d : ℕ) : codeBall d ⊆ codeBall (d + 1) := by
    induction d with
    | zero => exact Finset.empty_subset _
    | succ d ih =>
      simp only [codeBall]
      refine Finset.union_subset_union
        (Finset.union_subset_union
          (Finset.union_subset_union
            (Finset.union_subset_union Finset.Subset.rfl (Finset.image_subset_image ih))
            (Finset.image_subset_image (Finset.product_subset_product ih ih)))
          (Finset.image_subset_image (Finset.product_subset_product ih ih)))
        (Finset.image_subset_image (Finset.product_subset_product ih ih))
  have hball_mono : Monotone codeBall := monotone_nat_of_le_succ hball_succ
  have hmem_ball (c : Code) : c ∈ codeBall (codeDepth c) := by
    induction c with
    | zero => simp [codeDepth, codeBall]
    | succ => simp [codeDepth, codeBall]
    | left => simp [codeDepth, codeBall]
    | right => simp [codeDepth, codeBall]
    | rfind' p ih =>
      simp only [codeDepth, codeBall, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨p, ih, rfl⟩)))
    | pair p q ihp ihq =>
      simp only [codeDepth, codeBall, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inl (Or.inl (Or.inr ⟨(p, q),
        ⟨hball_mono (le_max_left _ _) ihp, hball_mono (le_max_right _ _) ihq⟩, rfl⟩))
    | comp p q ihp ihq =>
      simp only [codeDepth, codeBall, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inl (Or.inr ⟨(p, q),
        ⟨hball_mono (le_max_left _ _) ihp, hball_mono (le_max_right _ _) ihq⟩, rfl⟩)
    | prec p q ihp ihq =>
      simp only [codeDepth, codeBall, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inr ⟨(p, q),
        ⟨hball_mono (le_max_left _ _) ihp, hball_mono (le_max_right _ _) ihq⟩, rfl⟩
  have hsum_union (s t : Finset Code) :
      ∑ c ∈ s ∪ t, w c ≤ ∑ c ∈ s, w c + ∑ c ∈ t, w c :=
    le_self_add.trans_eq Finset.sum_union_inter
  have hsum_insert (a : Code) (s : Finset Code) :
      ∑ c ∈ insert a s, w c ≤ w a + ∑ c ∈ s, w c := by
    by_cases ha : a ∈ s
    · rw [Finset.insert_eq_of_mem ha]
      exact le_add_self
    · rw [Finset.sum_insert ha]
  have hball_le (d : ℕ) : ∑ c ∈ codeBall d, w c ≤ 1 := by
    induction d with
    | zero => simp [codeBall]
    | succ d ih =>
      let B := codeBall d
      let x := ∑ c ∈ B, w c
      have hx : x ≤ 1 := ih
      have hleaves :
          ∑ c ∈ ({Code.zero, Code.succ, Code.left, Code.right} : Finset Code), w c ≤ 4 * c8 := by
        calc
          ∑ c ∈ ({Code.zero, Code.succ, Code.left, Code.right} : Finset Code), w c
            ≤ w .zero + ∑ c ∈ ({Code.succ, Code.left, Code.right} : Finset Code), w c :=
              hsum_insert _ _
          _ ≤ w .zero + (w .succ + ∑ c ∈ ({Code.left, Code.right} : Finset Code), w c) :=
              add_le_add le_rfl (hsum_insert _ _)
          _ ≤ w .zero + (w .succ + (w .left + ∑ c ∈ ({Code.right} : Finset Code), w c)) :=
              add_le_add le_rfl (add_le_add le_rfl (hsum_insert _ _))
          _ = 4 * c8 := by
              rw [Finset.sum_singleton, hw_leaf.1, hw_leaf.2.1, hw_leaf.2.2.1, hw_leaf.2.2.2]
              ring
      have hrfind : ∑ c ∈ B.image Code.rfind', w c ≤ c8 := by
        calc
          ∑ c ∈ B.image Code.rfind', w c
            ≤ ∑ p ∈ B, w (Code.rfind' p) :=
              Finset.sum_image_le_of_nonneg (fun _ _ => zero_le)
          _ = ∑ p ∈ B, c8 * w p := Finset.sum_congr rfl fun p _ => hw_rfind p
          _ = c8 * x := (Finset.mul_sum B w c8).symm
          _ ≤ c8 * 1 := by gcongr
          _ = c8 := mul_one _
      have hbin (f : Code → Code → Code) (hf : ∀ p q, w (f p q) = c8 * (w p * w q)) :
          ∑ c ∈ (B ×ˢ B).image (fun pq => f pq.1 pq.2), w c ≤ c8 := by
        calc
          ∑ c ∈ (B ×ˢ B).image (fun pq => f pq.1 pq.2), w c
            ≤ ∑ pq ∈ B ×ˢ B, w (f pq.1 pq.2) :=
              Finset.sum_image_le_of_nonneg (fun _ _ => zero_le)
          _ = ∑ pq ∈ B ×ˢ B, c8 * (w pq.1 * w pq.2) :=
              Finset.sum_congr rfl fun pq _ => hf pq.1 pq.2
          _ = c8 * ∑ pq ∈ B ×ˢ B, w pq.1 * w pq.2 := (Finset.mul_sum _ _ _).symm
          _ = c8 * (x * x) := by
              rw [Finset.sum_product]
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
              rfl
          _ ≤ c8 * (1 * 1) := by gcongr
          _ = c8 := by simp
      have hpair := hbin Code.pair hw_pair
      have hcomp := hbin Code.comp hw_comp
      have hprec := hbin Code.prec hw_prec
      simp only [codeBall]
      calc
        ∑ c ∈ ({Code.zero, Code.succ, Code.left, Code.right} : Finset Code) ∪
            B.image Code.rfind' ∪
            (B ×ˢ B).image (fun pq => Code.pair pq.1 pq.2) ∪
            (B ×ˢ B).image (fun pq => Code.comp pq.1 pq.2) ∪
            (B ×ˢ B).image (fun pq => Code.prec pq.1 pq.2), w c
          ≤ ∑ c ∈ ({Code.zero, Code.succ, Code.left, Code.right} : Finset Code) ∪
              B.image Code.rfind' ∪
              (B ×ˢ B).image (fun pq => Code.pair pq.1 pq.2) ∪
              (B ×ˢ B).image (fun pq => Code.comp pq.1 pq.2), w c +
            ∑ c ∈ (B ×ˢ B).image (fun pq => Code.prec pq.1 pq.2), w c := hsum_union _ _
        _ ≤ ∑ c ∈ ({Code.zero, Code.succ, Code.left, Code.right} : Finset Code) ∪
              B.image Code.rfind' ∪
              (B ×ˢ B).image (fun pq => Code.pair pq.1 pq.2), w c +
            ∑ c ∈ (B ×ˢ B).image (fun pq => Code.comp pq.1 pq.2), w c + c8 :=
            add_le_add (hsum_union _ _) hprec
        _ ≤ ∑ c ∈ ({Code.zero, Code.succ, Code.left, Code.right} : Finset Code) ∪
              B.image Code.rfind', w c +
            ∑ c ∈ (B ×ˢ B).image (fun pq => Code.pair pq.1 pq.2), w c + c8 + c8 :=
            add_le_add (add_le_add (hsum_union _ _) hcomp) le_rfl
        _ ≤ ∑ c ∈ ({Code.zero, Code.succ, Code.left, Code.right} : Finset Code), w c +
            ∑ c ∈ B.image Code.rfind', w c + c8 + c8 + c8 :=
            add_le_add (add_le_add (add_le_add (hsum_union _ _) hpair) le_rfl) le_rfl
        _ ≤ 4 * c8 + c8 + c8 + c8 + c8 :=
            add_le_add (add_le_add (add_le_add (add_le_add hleaves hrfind) le_rfl) le_rfl) le_rfl
        _ = 8 * c8 := by ring
        _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hbij : ∑' n : ℕ, lengthWeight n = ∑' c : Code, w c := by
    have hfun : (fun n : ℕ => lengthWeight n) = (fun n : ℕ => w ((Denumerable.eqv Code).symm n)) :=
      funext fun n => by
        change ((2 : ℝ≥0∞) ^ codeLength (Code.ofNatCode n))⁻¹ =
          ((2 : ℝ≥0∞) ^ codeLength (Denumerable.ofNat Code n))⁻¹
        rw [Code.ofNatCode_eq]
    rw [hfun]
    exact (Denumerable.eqv Code).symm.tsum_eq w
  change ∑' n : ℕ, lengthWeight n ≤ 1
  rw [hbij, tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hsub : s ⊆ codeBall (s.sup codeDepth) := fun c hc =>
    hball_mono (Finset.le_sup hc) (hmem_ball c)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => zero_le).trans
    (hball_le (s.sup codeDepth))

theorem codeLength_primrec : Primrec codeLength := by
  have h := Code.primrec_recOn (α := Code) (σ := ℕ) (c := id) Primrec.id
    (z := fun _ => 3) (Primrec.const 3) (s := fun _ => 3) (Primrec.const 3)
    (l := fun _ => 3) (Primrec.const 3) (r := fun _ => 3) (Primrec.const 3)
    (pr := fun _ _ _ x y => 3 + x + y)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 3)
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (co := fun _ _ _ x y => 3 + x + y)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 3)
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (pc := fun _ _ _ x y => 3 + x + y)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 3)
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (rf := fun _ _ x => 3 + x)
    (Primrec.nat_add.comp (Primrec.const 3) (Primrec.snd.comp Primrec.snd))
  refine h.of_eq fun c => ?_
  induction c with
  | zero | succ | left | right => rfl
  | pair p q ihp ihq | comp p q ihp ihq | prec p q ihp ihq =>
    simp only [id] at *; simp [codeLength, ihp, ihq]
  | rfind' p ihp => simp only [id] at *; simp [codeLength, ihp]

theorem lengthWeight_computable (kraft : LengthKraft) :
    HasComputablePositiveWeights (programLengthPrior kraft) := by
  let pw : ℕ → ℕ := fun k => Nat.rec 1 (fun _ d => d * 2) k
  have hpw : Primrec pw :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂
  have hpow (k : ℕ) : pw k = 2 ^ k := by
    induction k with
    | zero => rfl
    | succ k ih => change pw k * 2 = _; rw [ih, pow_succ]
  have hL : Primrec fun n => codeLength (Code.ofNatCode n) := by
    refine codeLength_primrec.comp ?_
    rw [← Code.ofNatCode_eq]; exact Primrec.ofNat _
  refine ⟨⟨fun n => (1, pw (codeLength (Code.ofNatCode n)) - 1), ?_, ?_⟩, ?_⟩
  · exact ((Primrec.const 1).pair (Primrec.nat_sub.comp (hpw.comp hL) (Primrec.const 1))).to_comp
  · intro n
    have hpos : 0 < (2 : ℕ) ^ codeLength (Code.ofNatCode n) := pow_pos (by decide) _
    have hsucc : ((2 : ℕ) ^ codeLength (Code.ofNatCode n) - 1).succ =
        2 ^ codeLength (Code.ofNatCode n) := by omega
    change ((GrainOfTruth.RationalCode.value (1, pw (codeLength (Code.ofNatCode n)) - 1) : ℚ) : ℝ) =
      (lengthWeight n).toReal
    rw [GrainOfTruth.RationalCode.value, hpow, hsucc, lengthWeight, ENNReal.toReal_inv,
      ENNReal.toReal_pow]
    push_cast; simp
  · intro n
    change 0 < lengthWeight n
    exact ENNReal.inv_pos.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

/-! ## Step 2: Fixed prefix-truncation wrapper `Q` and `wrapIdx` -/

theorem zeroRewardPrefix_primrec : Primrec zeroRewardPrefix := by
  have hpred : Primrec (fun r : Bool × Bool × RationalCode => decide (r.2.2.1 = 0)) :=
    (Primrec.eq.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const (0 : ℤ))).decide
  exact Primrec.encode.comp
    ((Primrec.list_takeWhile hpred).comp
      (Primrec.option_getD.comp (Primrec.decode (α := EncodedHistory Bool Bool))
        (Primrec.const ([] : EncodedHistory Bool Bool))))

theorem exists_truncation_code :
    ∃ Q : Code, ∀ n : ℕ, Q.eval n = Part.some (zeroRewardPrefix n) := by
  obtain ⟨Q, hQ⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp zeroRewardPrefix_primrec.to_comp.partrec)
  exact ⟨Q, fun n => congrFun hQ n⟩

theorem zeroRewardPrefix_all_zero (u : PlayerHistory) (hz : ∀ r ∈ u, r.2.reward = 0) :
    zeroRewardPrefix (Encodable.encode u.encode) = Encodable.encode u.encode := by
  rw [zeroRewardPrefix, Encodable.encodek]
  have hall : ∀ r ∈ u.encode, r.2.2.1 = 0 := by
    intro r hr
    rw [History.encode, List.mem_map] at hr
    obtain ⟨round, hround, rfl⟩ := hr
    simp [RationalCode.encode, hz round hround]
  change Encodable.encode (u.encode.takeWhile _) = Encodable.encode u.encode
  apply congrArg Encodable.encode
  revert hall
  induction u.encode with
  | nil => intro; rfl
  | cons r rs ih =>
    intro hall
    have hr := hall r (List.mem_cons_self ..)
    have hrs := ih (fun s hs => hall s (List.mem_cons_of_mem _ hs))
    simp [List.takeWhile, hr, hrs]

theorem zeroRewardPrefix_after_pos (u : PlayerHistory) (hz : ∀ r ∈ u, r.2.reward = 0)
    (a b : Bool) {rew : ℚ} (hpos : rew ≠ 0) (tail : PlayerHistory) :
    zeroRewardPrefix (Encodable.encode (u ++ [(a, (⟨b, rew⟩ : Percept Bool))] ++ tail).encode) =
      Encodable.encode u.encode := by
  have hall : ∀ r ∈ u.encode, (decide (r.2.2.1 = 0) : Bool) := by
    intro r hr
    rw [History.encode, List.mem_map] at hr
    obtain ⟨round, hround, rfl⟩ := hr
    simp [RationalCode.encode, hz round hround]
  rw [zeroRewardPrefix, Encodable.encodek]
  change Encodable.encode ((u ++ [(a, (⟨b, rew⟩ : Percept Bool))] ++ tail).encode.takeWhile
    fun r => decide (r.2.2.1 = 0)) = Encodable.encode u.encode
  unfold History.encode at hall
  simp only [History.encode, List.map_append, List.append_assoc]
  rw [List.takeWhile_append_of_pos hall]
  simp [RationalCode.encode, Rat.num_eq_zero, hpos]

theorem wrapCode_eval_zero (Q : Code) (hQ : ∀ n, Q.eval n = Part.some (zeroRewardPrefix n))
    (p : Code) (u : PlayerHistory) (hz : ∀ r ∈ u, r.2.reward = 0) :
    (Code.comp p Q).eval (Encodable.encode u.encode) = p.eval (Encodable.encode u.encode) := by
  change (Q.eval (Encodable.encode u.encode)).bind (fun n => p.eval n) =
    p.eval (Encodable.encode u.encode)
  rw [hQ, zeroRewardPrefix_all_zero u hz, Part.bind_some]

theorem wrapCode_eval_pos (Q : Code) (hQ : ∀ n, Q.eval n = Part.some (zeroRewardPrefix n))
    (p : Code) (u : PlayerHistory) (hz : ∀ r ∈ u, r.2.reward = 0)
    (a b : Bool) {rew : ℚ} (hpos : rew ≠ 0) (tail : PlayerHistory) :
    (Code.comp p Q).eval
        (Encodable.encode (u ++ [(a, (⟨b, rew⟩ : Percept Bool))] ++ tail).encode) =
      p.eval (Encodable.encode u.encode) := by
  change (Q.eval _).bind (fun n => p.eval n) = _
  rw [hQ, zeroRewardPrefix_after_pos u hz a b hpos tail, Part.bind_some]

theorem wrapIdx_injective (Q : Code) : Function.Injective (wrapIdx Q) := by
  intro m n h
  have hcomp : Code.comp (Code.ofNatCode m) Q = Code.comp (Code.ofNatCode n) Q :=
    Encodable.encode_injective h
  have hcode : Denumerable.ofNat Code m = Denumerable.ofNat Code n := by
    rw [Code.ofNatCode_eq]
    exact (Code.comp.inj hcomp).1
  simpa only [Denumerable.encode_ofNat] using congrArg Encodable.encode hcode

theorem wrapIdx_weight (Q : Code) (n : ℕ) :
    (lengthWeight (wrapIdx Q n)).toReal =
      ((2 : ℝ) ^ (3 + codeLength Q))⁻¹ * (lengthWeight n).toReal := by
  have hlen : codeLength (Code.ofNatCode (wrapIdx Q n)) =
      (3 + codeLength Q) + codeLength (Code.ofNatCode n) := by
    rw [wrapIdx, ← Code.ofNatCode_eq, Denumerable.ofNat_encode, codeLength]
    omega
  rw [lengthWeight, hlen, lengthWeight, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, pow_add, mul_inv]

/-! ## Step 3: Counter-path, anti-policy program, and consistent-set evidence limit -/

theorem counterPath_zero_rewards (G : Antagonistic2x2Game)
    (choose : PlayerHistory → Bool) (t : ℕ) :
    ∀ r ∈ counterPath G choose t, r.2.reward = 0 := by
  induction t with
  | zero => simp [counterPath]
  | succ t ih =>
    intro r hr
    rw [counterPath, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact ih r hr
    · exact G.counter_zero _

theorem counterPath_policyMass_eq_one (G : Antagonistic2x2Game)
    {π : Policy Bool Bool} {choose : PlayerHistory → Bool}
    (hchoose : ∀ h, π h = PMF.pure (choose h)) (t : ℕ) :
    π.historyMass (counterPath G choose t) = 1 := by
  induction t with
  | zero => simp [counterPath, Policy.historyMass]
  | succ t ih =>
    rw [counterPath]
    simp only [Policy.historyMass, List.reverseRecOn_concat] at ih ⊢
    rw [ih, hchoose, PMF.pure_apply_self, one_mul]

theorem deterministic_selector_and_anti (G : Antagonistic2x2Game)
    {π : Policy Bool Bool} (hcomp : π.Computable) (hdet : IsDeterministic π) :
    ∃ (choose : PlayerHistory → Bool) (antiIdx : ℕ),
      (∀ h, π h = PMF.pure (choose h)) ∧ Persistent G choose antiIdx := by
  let choose : PlayerHistory → Bool := fun h => Classical.choose (hdet h)
  have hchoose (h : PlayerHistory) : π h = PMF.pure (choose h) :=
    Classical.choose_spec (hdet h)
  have hpure : Policy.Computable (fun h => PMF.pure (choose h)) :=
    (funext hchoose) ▸ hcomp
  obtain ⟨select, hselect, hagree⟩ := hpure.exists_selector_eq
  have hcounter : Policy.Computable (fun h => PMF.pure (G.counterMove (choose h))) := by
    simpa only [hagree] using
      (Policy.computable_pure (fun code => G.counterMove (select code))
        ((Primrec.dom_finite G.counterMove).to_comp.comp hselect))
  obtain ⟨antiIdx, hkernel, _⟩ := programOpponentPrior_covers
    (fun h => G.counterMove (choose h)) hcounter
  change programOpponentKernel ((Encodable.decode (α := Code) antiIdx).getD Code.zero) =
    _ at hkernel
  rw [Denumerable.decode_eq_ofNat, Code.ofNatCode_eq, Option.getD_some] at hkernel
  refine ⟨choose, antiIdx, hchoose, fun t => ?_⟩
  unfold ConsistentAt
  rw [hkernel]
  induction t with
  | zero => simp [counterPath, Antagonistic2x2Game.historyMass]
  | succ t ih =>
    rw [counterPath, Antagonistic2x2Game.historyMass, List.reverseRecOn_concat]
    unfold Antagonistic2x2Game.historyMass at ih
    rw [ih]
    simp [Antagonistic2x2Game.percept, OpponentSemimeasure.ofPureOpponent]

theorem programKernel_historyMass_zero_or_one (G : Antagonistic2x2Game)
    (p : Code) (h : PlayerHistory) :
    G.historyMass (programOpponentKernel p) h = 0 ∨
      G.historyMass (programOpponentKernel p) h = 1 := by
  induction h using List.reverseRecOn with
  | nil => simp [Antagonistic2x2Game.historyMass]
  | append_singleton past round ih =>
    have happ : G.historyMass (programOpponentKernel p) (past ++ [round]) =
        G.historyMass (programOpponentKernel p) past *
          (if round.2.reward = (G.percept round.1 round.2.observation).reward then
            (programOpponentKernel p).moveMass past round.2.observation else 0) := by
      simp only [Antagonistic2x2Game.historyMass, List.reverseRecOn_concat]
    rw [happ]
    rcases ih with hzero | hone
    · exact Or.inl (by rw [hzero, zero_mul])
    · rw [hone, one_mul]
      split
      · simp only [programOpponentKernel]
        split <;> simp
      · exact Or.inl rfl

theorem consistentAt_antitone (G : Antagonistic2x2Game)
    (choose : PlayerHistory → Bool) {s t n : ℕ} (hst : s ≤ t) :
    ConsistentAt G choose t n → ConsistentAt G choose s n := by
  induction hst with
  | refl => exact id
  | @step t _ ih =>
    intro ht
    apply ih
    rcases programKernel_historyMass_zero_or_one G (Code.ofNatCode n)
      (counterPath G choose t) with hz | ho
    · unfold ConsistentAt at ht
      unfold Antagonistic2x2Game.historyMass at hz
      rw [counterPath, Antagonistic2x2Game.historyMass, List.reverseRecOn_concat,
        hz, zero_mul] at ht
      exact (zero_ne_one ht).elim
    · exact ho

theorem programKernel_moveMass_of_consistent_succ (G : Antagonistic2x2Game)
    (choose : PlayerHistory → Bool) {t n : ℕ} (hcons : ConsistentAt G choose (t + 1) n) :
    (programOpponentKernel (Code.ofNatCode n)).moveMass (counterPath G choose t)
      (G.counterMove (choose (counterPath G choose t))) = 1 := by
  have hprev := consistentAt_antitone G choose (Nat.le_succ t) hcons
  unfold ConsistentAt at hprev hcons
  unfold Antagonistic2x2Game.historyMass at hprev
  rw [counterPath, Antagonistic2x2Game.historyMass, List.reverseRecOn_concat,
    hprev, one_mul] at hcons
  simpa only [Antagonistic2x2Game.percept, ite_true] using hcons

theorem evidence_counterPath_eq_tsum (kraft : LengthKraft) (G : Antagonistic2x2Game)
    (choose : PlayerHistory → Bool) (t : ℕ) :
    (G.evidence (programLengthPrior kraft) (counterPath G choose t)).toReal =
      ∑' n : ℕ, (lengthWeight n).toReal *
        (G.historyMass (programOpponentKernel (Code.ofNatCode n))
          (counterPath G choose t)).toReal := by
  have mass_le_one (K : OpponentSemimeasure) (s : ℕ) :
      G.historyMass K (counterPath G choose s) ≤ 1 := by
    induction s with
    | zero => simp [counterPath, Antagonistic2x2Game.historyMass]
    | succ s ih =>
      rw [counterPath, Antagonistic2x2Game.historyMass, List.reverseRecOn_concat]
      simp only [Antagonistic2x2Game.percept, ite_true]
      exact (mul_le_of_le_one_right' (K.moveMass_le_one _ _)).trans ih
  have evidence_le_one : G.evidence (programLengthPrior kraft) (counterPath G choose t) ≤ 1 :=
    (tsum_le_tsum fun n =>
      mul_le_of_le_one_right'
        (mass_le_one (programOpponentKernel (Code.ofNatCode n)) t)).trans kraft
  have evidence_ne_top : G.evidence (programLengthPrior kraft) (counterPath G choose t) ≠ ⊤ :=
    (evidence_le_one.trans_lt ENNReal.one_lt_top).ne
  simpa only [Antagonistic2x2Game.evidence, programLengthPrior, ENNReal.toReal_mul] using
    ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top evidence_ne_top)

theorem persistentMass_pos_and_tendsto (kraft : LengthKraft) (G : Antagonistic2x2Game)
    (choose : PlayerHistory → Bool) {antiIdx : ℕ} (hanti : Persistent G choose antiIdx) :
    0 < persistentMass G choose ∧
      (∀ t, persistentMass G choose ≤
          (G.evidence (programLengthPrior kraft) (counterPath G choose t)).toReal ∧
        (G.evidence (programLengthPrior kraft) (counterPath G choose t)).toReal ≤ 1) ∧
      Tendsto (fun t => (G.evidence (programLengthPrior kraft) (counterPath G choose t)).toReal)
        atTop (𝓝 (persistentMass G choose)) := by
  classical
  let w : ℕ → ℝ := fun n => (lengthWeight n).toReal
  let f : ℕ → ℕ → ℝ := fun t n => if ConsistentAt G choose t n then w n else 0
  let p : ℕ → ℝ := fun n => if Persistent G choose n then w n else 0
  have hw_nonneg (n : ℕ) : 0 ≤ w n := ENNReal.toReal_nonneg
  have htotal : (∑' n, lengthWeight n) ≤ 1 := kraft
  have hfinite := (htotal.trans_lt ENNReal.one_lt_top).ne
  have hw : Summable w := ENNReal.summable_toReal hfinite
  have hf_nonneg (t n : ℕ) : 0 ≤ f t n := by
    by_cases hn : ConsistentAt G choose t n <;> simp [f, hn, hw_nonneg]
  have hf_le (t n : ℕ) : f t n ≤ w n := by
    by_cases hn : ConsistentAt G choose t n <;> simp [f, hn, hw_nonneg]
  have hf (t : ℕ) : Summable (f t) :=
    hw.of_nonneg_of_le (hf_nonneg t) (hf_le t)
  have hp_nonneg (n : ℕ) : 0 ≤ p n := by
    by_cases hn : Persistent G choose n <;> simp [p, hn, hw_nonneg]
  have hp_le (t n : ℕ) : p n ≤ f t n := by
    by_cases hn : Persistent G choose n
    · simp [p, f, hn, hn t]
    · simpa [p, hn] using hf_nonneg t n
  have hp : Summable p := (hf 0).of_nonneg_of_le hp_nonneg (hp_le 0)
  have hw_pos : 0 < w antiIdx := by
    change 0 < (lengthWeight antiIdx).toReal
    rw [lengthWeight, ENNReal.toReal_inv, ENNReal.toReal_pow]
    norm_num
  have he (t : ℕ) :
      (G.evidence (programLengthPrior kraft) (counterPath G choose t)).toReal =
        ∑' n, f t n := by
    rw [evidence_counterPath_eq_tsum]
    congr 1
    funext n
    rcases programKernel_historyMass_zero_or_one G (Code.ofNatCode n)
      (counterPath G choose t) with hz | ho
    · simp [f, ConsistentAt, hz]
    · simp [f, w, ConsistentAt, ho]
  change 0 < (∑' n, p n) ∧
    (∀ t, (∑' n, p n) ≤ _ ∧ _) ∧ Tendsto _ atTop (𝓝 (∑' n, p n))
  refine ⟨hw_pos.trans_le ?_, ?_, ?_⟩
  · simpa [p, hanti] using hp.le_tsum antiIdx (fun n _ => hp_nonneg n)
  · intro t
    rw [he t]
    refine ⟨hp.tsum_le_tsum (hp_le t) (hf t), ((hf t).tsum_le_tsum (hf_le t) hw).trans ?_⟩
    change (∑' n, (lengthWeight n).toReal) ≤ 1
    rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfinite), ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top htotal
  · simp_rw [he]
    refine tendsto_tsum_of_dominated_convergence hw (fun n => ?_) (Eventually.of_forall ?_)
    · refine tendsto_const_nhds.congr' ?_
      by_cases hn : Persistent G choose n
      · exact Eventually.of_forall fun t => by simp [p, f, hn, hn t]
      · have hnot : ∃ t, ¬ConsistentAt G choose t n := by
          simpa only [Persistent, not_forall] using hn
        obtain ⟨s, hs⟩ := hnot
        filter_upwards [eventually_ge_atTop s] with t hst
        have ht : ¬ConsistentAt G choose t n :=
          fun hc => hs (consistentAt_antitone G choose hst hc)
        simp [p, f, hn, ht]
    · intro t n
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg t n)]
      exact hf_le t n

/-! ## Step 4: Mixture identity, counter-policy upper bound, and wrapped deviation lower bound -/

theorem component_finite_bound (G : Antagonistic2x2Game) (K : OpponentSemimeasure)
    (π : Policy Bool Bool) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (N : ℕ) (h : PlayerHistory) :
    0 ≤ componentFinite G K π δ N h ∧
      (1 - δ) * componentFinite G K π δ N h ≤ 1 - δ ^ N := by
  have hscale : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  induction N generalizing h with
  | zero => simp [componentFinite]
  | succ N ih =>
    rw [componentFinite]
    constructor
    · refine Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg ?_
      refine Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg ?_
      have hpay : (0 : ℝ) ≤ (G.payoff a b : ℝ) := by
        exact_mod_cast G.payoff_nonneg a b
      exact add_nonneg hpay (mul_nonneg hδ (ih _).1)
    · let bound : ℝ := 1 - δ ^ (N + 1)
      have hbound : 0 ≤ bound := sub_nonneg.mpr (pow_le_one₀ hδ hδ1.le)
      have hstep (a b : Bool) :
          (1 - δ) * ((G.payoff a b : ℝ) +
            δ * componentFinite G K π δ N (h ++ [(a, G.percept a b)])) ≤ bound := by
        have hpay : (G.payoff a b : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one a b
        rw [mul_add, mul_left_comm (1 - δ) δ]
        calc
          _ ≤ (1 - δ) * 1 + δ * (1 - δ ^ N) :=
            add_le_add (mul_le_mul_of_nonneg_left hpay hscale)
              (mul_le_mul_of_nonneg_left (ih _).2 hδ)
          _ = bound := by dsimp [bound]; rw [pow_succ]; ring
      have hkernel : (∑ b : Bool, (K.moveMass h b).toReal) ≤ 1 := by
        rw [← ENNReal.toReal_sum
          (fun b _ => ((K.moveMass_le_one h b).trans_lt ENNReal.one_lt_top).ne)]
        rw [Fintype.sum_bool, add_comm, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (K.mass_le_one h)
      have hpolicy : (∑ a : Bool, (π h a).toReal) = 1 := by
        have htotal : (∑ a : Bool, π h a) = 1 := by
          simpa only [tsum_fintype] using (π h).tsum_coe
        rw [← ENNReal.toReal_sum (fun a _ => (π h).apply_ne_top a), htotal,
          ENNReal.toReal_one]
      change _ ≤ bound
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ a : Bool, (π h a).toReal * bound := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [mul_left_comm, Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          calc
            _ ≤ ∑ b : Bool, (K.moveMass h b).toReal * bound := by
              refine Finset.sum_le_sum fun b _ => ?_
              rw [mul_left_comm]
              exact mul_le_mul_of_nonneg_left (hstep a b) ENNReal.toReal_nonneg
            _ = (∑ b : Bool, (K.moveMass h b).toReal) * bound := by rw [Finset.sum_mul]
            _ ≤ bound := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hkernel hbound
        _ = bound := by rw [← Finset.sum_mul, hpolicy, one_mul]

theorem weighted_finiteValue_eq (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (π : Policy Bool Bool) (δ : ℝ) (N : ℕ) (h : PlayerHistory) :
    HasSum
      (fun i => (P.weight i * G.historyMass (P.kernel i) h).toReal *
        componentFinite G (P.kernel i) π δ N h)
      ((G.evidence P h).toReal * G.finiteValue P π δ N h) := by
  have mass_le_one (K : OpponentSemimeasure) (u : PlayerHistory) :
      G.historyMass K u ≤ 1 := by
    induction u using List.reverseRecOn with
    | nil => simp [Antagonistic2x2Game.historyMass]
    | append_singleton past round ih =>
      rw [Antagonistic2x2Game.historyMass, List.reverseRecOn_concat]
      change G.historyMass K past * _ ≤ 1
      split
      · exact (mul_le_of_le_one_right' (K.moveMass_le_one past round.2.observation)).trans ih
      · simp
  have evidence_ne_top (u : PlayerHistory) : G.evidence P u ≠ ⊤ := by
    have hle : G.evidence P u ≤ ∑' i, P.weight i :=
      tsum_le_tsum fun i => mul_le_of_le_one_right' (mass_le_one (P.kernel i) u)
    exact (hle.trans_lt (P.total_le_one.trans_lt ENNReal.one_lt_top)).ne
  have evidence_sum (u : PlayerHistory) :
      HasSum (fun i => (P.weight i * G.historyMass (P.kernel i) u).toReal)
        (G.evidence P u).toReal := by
    have hfin : (∑' i, P.weight i * G.historyMass (P.kernel i) u) ≠ ⊤ :=
      evidence_ne_top u
    unfold Antagonistic2x2Game.evidence
    rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin)]
    exact ENNReal.hasSum_toReal hfin
  have mass_append (K : OpponentSemimeasure) (u : PlayerHistory) (a b : Bool) :
      G.historyMass K (u ++ [(a, G.percept a b)]) =
        G.historyMass K u * K.moveMass u b := by
    simp [Antagonistic2x2Game.historyMass, Antagonistic2x2Game.percept]
  have predict_mul (u : PlayerHistory) (a b : Bool) :
      (G.evidence P u).toReal * G.predictReal P u b =
        (G.evidence P (u ++ [(a, G.percept a b)])).toReal := by
    have happ : G.evidence P (u ++ [(a, G.percept a b)]) = G.nextMass P u b := by
      simp only [Antagonistic2x2Game.evidence, Antagonistic2x2Game.nextMass, mass_append, mul_assoc]
    rw [happ, Antagonistic2x2Game.predictReal, ← ENNReal.toReal_mul, mul_comm]
    by_cases hz : G.evidence P u = 0
    · have hle : G.nextMass P u b ≤ G.evidence P u :=
        tsum_le_tsum fun i => mul_le_of_le_one_right' ((P.kernel i).moveMass_le_one u b)
      have hn : G.nextMass P u b = 0 := le_antisymm (hz ▸ hle) bot_le
      simp [hz, hn]
    · rw [ENNReal.div_mul_cancel hz (evidence_ne_top u)]
  induction N generalizing h with
  | zero => simp [componentFinite, Antagonistic2x2Game.finiteValue]
  | succ N ih =>
    let u (a b : Bool) := h ++ [(a, G.percept a b)]
    let w (a b : Bool) (i : ℕ) := (P.weight i * G.historyMass (P.kernel i) (u a b)).toReal
    have step (a b : Bool) :
        HasSum (fun i => w a b i *
          ((G.payoff a b : ℝ) + δ * componentFinite G (P.kernel i) π δ N (u a b)))
          ((G.evidence P (u a b)).toReal *
            ((G.payoff a b : ℝ) + δ * G.finiteValue P π δ N (u a b))) := by
      convert ((evidence_sum (u a b)).mul_right (G.payoff a b : ℝ)).add
        ((ih (u a b)).mul_left δ) using 1
      · funext i
        dsimp [w]
        ring
      · ring
    have action (a : Bool) :
        HasSum (fun i => (π h a).toReal * ∑ b : Bool, w a b i *
          ((G.payoff a b : ℝ) + δ * componentFinite G (P.kernel i) π δ N (u a b)))
          ((π h a).toReal * ∑ b : Bool, (G.evidence P (u a b)).toReal *
            ((G.payoff a b : ℝ) + δ * G.finiteValue P π δ N (u a b))) :=
      (hasSum_sum fun b (_ : b ∈ (Finset.univ : Finset Bool)) => step a b).mul_left _
    convert (hasSum_sum fun a (_ : a ∈ (Finset.univ : Finset Bool)) => action a) using 1
    · funext i
      simp only [componentFinite]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      rw [← mul_assoc]
      simp only [w, u, mass_append, ENNReal.toReal_mul, mul_assoc]
    · simp only [Antagonistic2x2Game.finiteValue]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      rw [← mul_assoc, predict_mul h a b]

theorem finiteValue_le_inv (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (π : Policy Bool Bool) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (N : ℕ) (h : PlayerHistory) :
    G.finiteValue P π δ N h ≤ (1 - δ)⁻¹ := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hinv_nonneg : 0 ≤ (1 - δ)⁻¹ := inv_nonneg.mpr hpos.le
  by_cases hzero : G.evidence P h = 0
  · cases N with
    | zero => simpa [Antagonistic2x2Game.finiteValue] using hinv_nonneg
    | succ N =>
      have hpred (b : Bool) : G.predictReal P h b = 0 := by
        by_cases hnm : G.nextMass P h b = 0 <;>
          simp [Antagonistic2x2Game.predictReal, hzero, hnm]
      simpa [Antagonistic2x2Game.finiteValue, hpred] using hinv_nonneg
  · have hmass_le_one (K : OpponentSemimeasure) (u : PlayerHistory) :
        G.historyMass K u ≤ 1 := by
      induction u using List.reverseRecOn with
      | nil => simp [Antagonistic2x2Game.historyMass]
      | append_singleton past round ih =>
        rw [Antagonistic2x2Game.historyMass, List.reverseRecOn_concat]
        change G.historyMass K past * _ ≤ 1
        split
        · exact (mul_le_of_le_one_right' (K.moveMass_le_one past round.2.observation)).trans ih
        · simp
    have hev_ne_top : G.evidence P h ≠ ⊤ := by
      have hle : G.evidence P h ≤ ∑' i, P.weight i :=
        tsum_le_tsum fun i => mul_le_of_le_one_right' (hmass_le_one (P.kernel i) h)
      exact (hle.trans_lt (P.total_le_one.trans_lt ENNReal.one_lt_top)).ne
    have hev_pos : 0 < (G.evidence P h).toReal :=
      ENNReal.toReal_pos hzero hev_ne_top
    have hev_sum : HasSum (fun i => (P.weight i * G.historyMass (P.kernel i) h).toReal)
        (G.evidence P h).toReal := by
      have hfin : (∑' i, P.weight i * G.historyMass (P.kernel i) h) ≠ ⊤ := hev_ne_top
      unfold Antagonistic2x2Game.evidence
      rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin)]
      exact ENNReal.hasSum_toReal hfin
    have hcomp_le (i : ℕ) : componentFinite G (P.kernel i) π δ N h ≤ (1 - δ)⁻¹ := by
      have h1 : (1 - δ) * componentFinite G (P.kernel i) π δ N h ≤ 1 :=
        (component_finite_bound G (P.kernel i) π δ hδ hδ1 N h).2.trans
          (sub_le_self 1 (pow_nonneg hδ N))
      calc
        componentFinite G (P.kernel i) π δ N h
          = (1 - δ)⁻¹ * ((1 - δ) * componentFinite G (P.kernel i) π δ N h) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ ≤ (1 - δ)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 hinv_nonneg
        _ = (1 - δ)⁻¹ := mul_one _
    have hval := weighted_finiteValue_eq G P π δ N h
    have hbound := hev_sum.mul_right (1 - δ)⁻¹
    have hmul_le : (G.evidence P h).toReal * G.finiteValue P π δ N h ≤
        (G.evidence P h).toReal * (1 - δ)⁻¹ := by
      rw [← hval.tsum_eq, ← hbound.tsum_eq]
      exact hval.summable.tsum_le_tsum
        (fun i => mul_le_mul_of_nonneg_left (hcomp_le i) ENNReal.toReal_nonneg)
        hbound.summable
    exact le_of_mul_le_mul_left hmul_le hev_pos

theorem componentFinite_persistent_zero (G : Antagonistic2x2Game)
    {π : Policy Bool Bool} {choose : PlayerHistory → Bool}
    (hchoose : ∀ h, π h = PMF.pure (choose h)) (δ : ℝ)
    {n : ℕ} (hn : Persistent G choose n) (N t : ℕ) :
    componentFinite G (programOpponentKernel (Code.ofNatCode n)) π δ N
      (counterPath G choose t) = 0 := by
  induction N generalizing t with
  | zero => rfl
  | succ N ih =>
    let K := programOpponentKernel (Code.ofNatCode n)
    let h := counterPath G choose t
    let a := choose h
    let b := G.counterMove a
    have hprev : G.historyMass K h = 1 := hn t
    have hnext : G.historyMass K (h ++ [(a, G.percept a b)]) = 1 := hn (t + 1)
    have hb : K.moveMass h b = 1 := by
      rw [Antagonistic2x2Game.historyMass, List.reverseRecOn_concat] at hnext
      change G.historyMass K h * (if G.payoff a b = G.payoff a b then K.moveMass h b else 0) = 1
        at hnext
      simpa [hprev] using hnext
    have hsum (x y : Bool) (hne : x ≠ y) : K.moveMass h x + K.moveMass h y ≤ 1 := by
      cases x <;> cases y
      · exact (hne rfl).elim
      · exact K.mass_le_one h
      · rw [add_comm]
        exact K.mass_le_one h
      · exact (hne rfl).elim
    have hother (b' : Bool) (hne : b' ≠ b) : K.moveMass h b' = 0 := by
      have hmass : K.moveMass h b' + 1 ≤ 0 + 1 := by
        simpa only [hb, zero_add] using hsum b' b hne
      exact le_antisymm ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hmass) bot_le
    change componentFinite G K π δ (N + 1) h = 0
    rw [componentFinite, hchoose h, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
        Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
      · have htail : componentFinite G K π δ N (h ++ [(a, G.percept a b)]) = 0 :=
          ih (t + 1)
        simp [G.counter_zero, b, htail]
      · intro b' _ hne
        simp [hother b' hne]
    · intro a' _ hne
      rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero, zero_mul]

theorem counter_value_upper (kraft : LengthKraft) (G : Antagonistic2x2Game)
    {π : Policy Bool Bool} {choose : PlayerHistory → Bool}
    (hchoose : ∀ h, π h = PMF.pure (choose h))
    {antiIdx : ℕ} (hanti : Persistent G choose antiIdx)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (t : ℕ) :
    normalizedValue G (programLengthPrior kraft) π δ (counterPath G choose t) ≤
      1 - persistentMass G choose /
        (G.evidence (programLengthPrior kraft) (counterPath G choose t)).toReal := by
  classical
  let P := programLengthPrior kraft
  let h := counterPath G choose t
  let e := (G.evidence P h).toReal
  let w : ℕ → ℝ := fun n => (P.weight n * G.historyMass (P.kernel n) h).toReal
  let p : ℕ → ℝ := fun n => if Persistent G choose n then (lengthWeight n).toReal else 0
  have hmass := persistentMass_pos_and_tendsto kraft G choose hanti
  have he : 0 < e := hmass.1.trans_le (hmass.2.1 t).1
  have hweights : Summable (fun n => (lengthWeight n).toReal) :=
    ENNReal.summable_toReal ((show (∑' n, lengthWeight n) ≤ 1 from kraft).trans_lt
      ENNReal.one_lt_top).ne
  have hw : Summable w := hweights.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
    (fun n => by
      change (lengthWeight n *
        G.historyMass (programOpponentKernel (Code.ofNatCode n)) h).toReal ≤ _
      rcases programKernel_historyMass_zero_or_one G (Code.ofNatCode n) h with hn | hn
      · simp [hn, ENNReal.toReal_nonneg]
      · simp [hn])
  have hp : Summable p := hweights.of_nonneg_of_le
    (fun n => by
      by_cases hn : Persistent G choose n <;> simp [p, hn, ENNReal.toReal_nonneg])
    (fun n => by
      by_cases hn : Persistent G choose n <;> simp [p, hn, ENNReal.toReal_nonneg])
  have hsumw : ∑' n, w n = e := by
    simp only [w, ENNReal.toReal_mul]
    exact (evidence_counterPath_eq_tsum kraft G choose t).symm
  change (1 - δ) * G.discountedValue P π δ h ≤ 1 - persistentMass G choose / e
  rw [Antagonistic2x2Game.discountedValue, Real.mul_iSup_of_nonneg (sub_nonneg.mpr hδ1.le)]
  apply ciSup_le
  intro N
  have hvalue : HasSum
      (fun n => (1 - δ) * (w n * componentFinite G (P.kernel n) π δ N h))
      ((1 - δ) * (e * G.finiteValue P π δ N h)) :=
    (weighted_finiteValue_eq G P π δ N h).mul_left (1 - δ)
  have hpoint (n : ℕ) :
      (1 - δ) * (w n * componentFinite G (P.kernel n) π δ N h) + p n ≤ w n := by
    by_cases hn : Persistent G choose n
    · have hcons : G.historyMass (P.kernel n) h = 1 := hn t
      have hzero : componentFinite G (P.kernel n) π δ N h = 0 :=
        componentFinite_persistent_zero G hchoose δ hn N t
      simp only [p, hn, ite_true, hzero, mul_zero, zero_add, w, hcons, mul_one]
      exact le_rfl
    · have hbound := (component_finite_bound G (P.kernel n) π δ hδ hδ1 N h).2
      rw [show p n = 0 by simp [p, hn], add_zero, mul_left_comm (1 - δ)]
      calc
        w n * ((1 - δ) * componentFinite G (P.kernel n) π δ N h) ≤ w n * 1 :=
          mul_le_mul_of_nonneg_left (hbound.trans (sub_le_self 1 (pow_nonneg hδ N)))
            ENNReal.toReal_nonneg
        _ = w n := mul_one _
  have htotal := (hvalue.add hp.hasSum).summable.tsum_le_tsum hpoint hw
  rw [(hvalue.add hp.hasSum).tsum_eq, hsumw] at htotal
  change (1 - δ) * (e * G.finiteValue P π δ N h) + persistentMass G choose ≤ e at htotal
  rw [← mul_assoc, mul_right_comm (1 - δ) e] at htotal
  calc
    (1 - δ) * G.finiteValue P π δ N h ≤ (e - persistentMass G choose) / e :=
      (le_div_iff₀ he).mpr (le_sub_iff_add_le.mpr htotal)
    _ = 1 - persistentMass G choose / e := by rw [sub_div, div_self he.ne']

theorem wrapped_persistent_consistency (Q : Code)
    (hQ : ∀ n, Q.eval n = Part.some (zeroRewardPrefix n))
    (G : Antagonistic2x2Game) (choose : PlayerHistory → Bool) {t n : ℕ}
    (hsucc : ConsistentAt G choose (t + 1) n) :
    let h := counterPath G choose t
    let a := choose h
    let b := G.counterMove a
    let K := programOpponentKernel (Code.ofNatCode (wrapIdx Q n))
    G.historyMass K h = 1 ∧ K.moveMass h b = 1 ∧
      ∀ tail : PlayerHistory, K.moveMass (h ++ [(!a, G.percept (!a) b)] ++ tail) b = 1 := by
  dsimp only
  rw [wrapIdx, ← Code.ofNatCode_eq, Denumerable.ofNat_encode]
  let p := Code.ofNatCode n
  have hmove (s : ℕ) (b : Bool) :
      (programOpponentKernel (Code.comp p Q)).moveMass (counterPath G choose s) b =
        (programOpponentKernel p).moveMass (counterPath G choose s) b := by
    simp only [programOpponentKernel]
    rw [wrapCode_eval_zero Q hQ p _ (counterPath_zero_rewards G choose s)]
  have hmass (s : ℕ) :
      G.historyMass (programOpponentKernel (Code.comp p Q)) (counterPath G choose s) =
        G.historyMass (programOpponentKernel p) (counterPath G choose s) := by
    induction s with
    | zero => simp [counterPath, Antagonistic2x2Game.historyMass]
    | succ s ih =>
      simp only [counterPath, Antagonistic2x2Game.historyMass, List.reverseRecOn_concat]
      unfold Antagonistic2x2Game.historyMass at ih
      rw [ih, hmove]
  have hcurrent := programKernel_moveMass_of_consistent_succ G choose hsucc
  refine ⟨(hmass t).trans (consistentAt_antitone G choose (Nat.le_succ t) hsucc),
    (hmove t _).trans hcurrent, ?_⟩
  intro tail
  let h := counterPath G choose t
  let a := choose h
  let b := G.counterMove a
  have hreward : G.payoff (!a) b ≠ 0 := by
    intro hz
    change G.payoff (!a) (G.counterMove a) = 0 at hz
    simpa [hz] using G.gap_pos.trans_le (G.deviation_gain a)
  change (programOpponentKernel (Code.comp p Q)).moveMass
    (h ++ [(!a, G.percept (!a) b)] ++ tail) b = 1
  simp only [programOpponentKernel, Antagonistic2x2Game.percept]
  rw [wrapCode_eval_pos Q hQ p h (counterPath_zero_rewards G choose t) (!a) b hreward tail]
  exact hcurrent

theorem componentFinite_wrapped_lower (G : Antagonistic2x2Game) (K : OpponentSemimeasure)
    (h : PlayerHistory) (a b : Bool) (hb : b = G.counterMove a)
    (hk0 : K.moveMass h b = 1)
    (hpersist : ∀ tail : PlayerHistory,
      K.moveMass (h ++ [(!a, G.percept (!a) b)] ++ tail) b = 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (N : ℕ) :
    (1 - δ ^ N) * G.gap ≤
      (1 - δ) * componentFinite G K (fun _ => PMF.pure (!a)) δ N h := by
  have hgain : G.gap ≤ (G.payoff (!a) b : ℝ) := hb ▸ G.deviation_gain a
  induction N generalizing h with
  | zero => simp [componentFinite]
  | succ N ih =>
    have htail := ih (h ++ [(!a, G.percept (!a) b)])
      (by simpa only [List.append_nil] using hpersist [])
      (fun tail => by
        rw [List.append_assoc]
        exact hpersist ((!a, G.percept (!a) b) :: tail))
    have hother (b' : Bool) (hne : b' ≠ b) : K.moveMass h b' = 0 := by
      have hsum : K.moveMass h b' + K.moveMass h b ≤ 1 := by
        cases b' <;> cases b
        · exact (hne rfl).elim
        · exact K.mass_le_one h
        · simpa only [add_comm] using K.mass_le_one h
        · exact (hne rfl).elim
      have hmass : K.moveMass h b' + 1 ≤ 0 + 1 := by
        simpa only [hk0, zero_add] using hsum
      exact le_antisymm ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hmass) bot_le
    rw [componentFinite, Finset.sum_eq_single_of_mem (!a) (Finset.mem_univ _)]
    · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
        Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
      · rw [hk0, ENNReal.toReal_one, one_mul]
        calc
          (1 - δ ^ (N + 1)) * G.gap =
              (1 - δ) * G.gap + δ * ((1 - δ ^ N) * G.gap) := by
            rw [pow_succ]
            ring
          _ ≤ (1 - δ) * (G.payoff (!a) b : ℝ) +
              δ * ((1 - δ) * componentFinite G K (fun _ => PMF.pure (!a)) δ N
                (h ++ [(!a, G.percept (!a) b)])) :=
            add_le_add (mul_le_mul_of_nonneg_left hgain (sub_nonneg.mpr hδ1.le))
              (mul_le_mul_of_nonneg_left htail hδ)
          _ = _ := by ring
      · intro b' _ hne
        simp only [hother b' hne, ENNReal.toReal_zero, zero_mul]
    · intro a' _ hne
      rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero, zero_mul]

theorem wrapped_value_lower (Q : Code)
    (hQ : ∀ n, Q.eval n = Part.some (zeroRewardPrefix n))
    (kraft : LengthKraft) (G : Antagonistic2x2Game) {choose : PlayerHistory → Bool}
    {antiIdx : ℕ} (hanti : Persistent G choose antiIdx)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (t : ℕ) :
    let P := programLengthPrior kraft
    let h := counterPath G choose t
    let ρ : Policy Bool Bool := fun _ => PMF.pure (!(choose h))
    ((2 : ℝ) ^ (3 + codeLength Q))⁻¹ *
        (persistentMass G choose / (G.evidence P h).toReal) * G.gap ≤
      normalizedValue G P ρ δ h := by
  classical
  let P := programLengthPrior kraft
  let h := counterPath G choose t
  let ρ : Policy Bool Bool := fun _ => PMF.pure (!(choose h))
  let e := (G.evidence P h).toReal
  let c := ((2 : ℝ) ^ (3 + codeLength Q))⁻¹
  let p : ℕ → ℝ := fun n => if Persistent G choose n then (lengthWeight n).toReal else 0
  have hmass := persistentMass_pos_and_tendsto kraft G choose hanti
  have he : 0 < e := hmass.1.trans_le (hmass.2.1 t).1
  have hscale : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hc : 0 ≤ c := inv_nonneg.mpr (pow_nonneg (by norm_num) _)
  have hweights : Summable (fun n => (lengthWeight n).toReal) :=
    ENNReal.summable_toReal ((show (∑' n, lengthWeight n) ≤ 1 from kraft).trans_lt
      ENNReal.one_lt_top).ne
  have hp : Summable p := hweights.of_nonneg_of_le
    (fun n => by by_cases hn : Persistent G choose n <;> simp [p, hn, ENNReal.toReal_nonneg])
    (fun n => by by_cases hn : Persistent G choose n <;> simp [p, hn, ENNReal.toReal_nonneg])
  have hbounded : BddAbove (Set.range (fun N => G.finiteValue P ρ δ N h)) := by
    refine ⟨(1 - δ)⁻¹, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact finiteValue_le_inv G P ρ δ hδ hδ1 N h
  have hfinite (N : ℕ) :
      c * ((1 - δ ^ N) * G.gap) * persistentMass G choose ≤
        e * normalizedValue G P ρ δ h := by
    let f : ℕ → ℝ := fun i =>
      (P.weight i * G.historyMass (P.kernel i) h).toReal *
        ((1 - δ) * componentFinite G (P.kernel i) ρ δ N h)
    have hsum : HasSum f (e * ((1 - δ) * G.finiteValue P ρ δ N h)) := by
      simpa only [f, e, mul_left_comm (1 - δ)] using
        (weighted_finiteValue_eq G P ρ δ N h).mul_left (1 - δ)
    have hf (i : ℕ) : 0 ≤ f i :=
      mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg hscale (component_finite_bound G (P.kernel i) ρ δ hδ hδ1 N h).1)
    have hpoint (n : ℕ) : (c * ((1 - δ ^ N) * G.gap)) * p n ≤ f (wrapIdx Q n) := by
      by_cases hn : Persistent G choose n
      · obtain ⟨hm, hk, htail⟩ :=
          wrapped_persistent_consistency Q hQ G choose (hn (t + 1))
        have hlower :=
          componentFinite_wrapped_lower G (P.kernel (wrapIdx Q n)) h (choose h)
            (G.counterMove (choose h)) rfl hk htail δ hδ hδ1 N
        change _ ≤ (lengthWeight (wrapIdx Q n) *
          G.historyMass (P.kernel (wrapIdx Q n)) h).toReal *
            ((1 - δ) * componentFinite G (P.kernel (wrapIdx Q n)) ρ δ N h)
        rw [show G.historyMass (P.kernel (wrapIdx Q n)) h = 1 from hm, mul_one, wrapIdx_weight]
        change (c * ((1 - δ ^ N) * G.gap)) * p n ≤
          (c * (lengthWeight n).toReal) *
            ((1 - δ) * componentFinite G (P.kernel (wrapIdx Q n)) ρ δ N h)
        rw [show p n = (lengthWeight n).toReal by simp [p, hn]]
        rw [mul_assoc, mul_comm ((1 - δ ^ N) * G.gap), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hlower (mul_nonneg hc ENNReal.toReal_nonneg)
      · simpa only [p, hn, ite_false, mul_zero] using hf (wrapIdx Q n)
    have hscaled := hp.hasSum.mul_left (c * ((1 - δ ^ N) * G.gap))
    calc
      _ = ∑' n, (c * ((1 - δ ^ N) * G.gap)) * p n := hscaled.tsum_eq.symm
      _ ≤ ∑' n, f (wrapIdx Q n) :=
        hscaled.summable.tsum_le_tsum hpoint
          (hsum.summable.comp_injective (wrapIdx_injective Q))
      _ ≤ ∑' i, f i := tsum_comp_le_tsum_of_inj hsum.summable hf (wrapIdx_injective Q)
      _ = e * ((1 - δ) * G.finiteValue P ρ δ N h) := hsum.tsum_eq
      _ ≤ e * normalizedValue G P ρ δ h :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_ciSup hbounded N) hscale) he.le
  have hlim : Tendsto (fun N : ℕ => c * ((1 - δ ^ N) * G.gap) * persistentMass G choose)
      atTop (𝓝 (c * G.gap * persistentMass G choose)) := by
    simpa only [sub_zero, one_mul] using
      ((((tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ1).const_sub (1 : ℝ)).mul_const
        G.gap).const_mul c).mul_const (persistentMass G choose)
  have hbound := le_of_tendsto' hlim hfinite
  change c * (persistentMass G choose / e) * G.gap ≤ normalizedValue G P ρ δ h
  apply (mul_le_mul_iff_right₀ he).mp
  calc
    _ = c * G.gap * persistentMass G choose := by
      field_simp [he.ne']
    _ ≤ _ := hbound

/-! ## Step 5: Main target and independent non-vacuity witness -/

theorem t3a_proof : T3aStatement := by
  refine ⟨lengthWeight_total, ?_⟩
  dsimp only
  intro G
  obtain ⟨Q, hQ⟩ := exists_truncation_code
  let lam : ℝ := ((2 : ℝ) ^ (3 + codeLength Q))⁻¹
  have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ (3 + codeLength Q) := by
    exact_mod_cast Nat.one_le_pow (3 + codeLength Q) 2 (by decide)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (3 + codeLength Q) := by positivity
  have hlam_pos : 0 < lam := inv_pos.mpr hpow_pos
  have hlam_le_one : lam ≤ 1 := inv_le_one_of_one_le₀ hpow_ge_one
  have hgap_le_one : G.gap ≤ 1 := by
    have h1 := G.deviation_gain true
    have h2 : (G.payoff (!true) (G.counterMove true) : ℝ) ≤ 1 := by
      exact_mod_cast G.payoff_le_one (!true) (G.counterMove true)
    linarith
  let ε : ℝ := lam * G.gap / 4
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact div_pos (mul_pos hlam_pos G.gap_pos) (by norm_num)
  have hε_le : ε ≤ 1 / 4 := by
    have hmul : lam * G.gap ≤ 1 := by nlinarith [G.gap_pos]
    dsimp only [ε]
    linarith
  refine ⟨ε, hε_pos, ?_⟩
  intro δ hδ hδ1 π hcomp hdet
  obtain ⟨choose, antiIdx, hchoose, hanti⟩ := deterministic_selector_and_anti G hcomp hdet
  obtain ⟨hEinf_pos, hE_bounds, hE_tendsto⟩ :=
    persistentMass_pos_and_tendsto lengthWeight_total G choose hanti
  have hratio_tendsto : Tendsto
      (fun t => 1 - persistentMass G choose /
        (G.evidence (programLengthPrior lengthWeight_total) (counterPath G choose t)).toReal)
      atTop (𝓝 0) := by
    have hdiv : Tendsto
        (fun t => persistentMass G choose /
          (G.evidence (programLengthPrior lengthWeight_total) (counterPath G choose t)).toReal)
        atTop (𝓝 (persistentMass G choose / persistentMass G choose)) :=
      tendsto_const_nhds.div hE_tendsto hEinf_pos.ne'
    rw [div_self hEinf_pos.ne'] at hdiv
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  obtain ⟨t, ht_all⟩ := eventually_atTop.1 (hratio_tendsto.eventually_lt_const hε_pos)
  have ht := ht_all t le_rfl
  let P := programLengthPrior lengthWeight_total
  let h := counterPath G choose t
  let ρ : Policy Bool Bool := fun _ => PMF.pure (!(choose h))
  have hpmass : 0 < π.historyMass h := by
    rw [counterPath_policyMass_eq_one G hchoose t]
    exact zero_lt_one
  have hev_real_pos : 0 < (G.evidence P h).toReal :=
    hEinf_pos.trans_le (hE_bounds t).1
  have hev_pos : 0 < G.evidence P h :=
    (ENNReal.toReal_pos_iff.mp hev_real_pos).1
  have hupper : normalizedValue G P π δ h < ε :=
    (counter_value_upper lengthWeight_total G hchoose hanti δ hδ hδ1 t).trans_lt ht
  have hlower_raw := wrapped_value_lower Q hQ lengthWeight_total G hanti δ hδ hδ1 t
  have hratio_gt : (3 / 4 : ℝ) < persistentMass G choose / (G.evidence P h).toReal := by
    linarith
  have hlower : 3 * ε < normalizedValue G P ρ δ h := by
    have hmul : 3 * ε < lam * (persistentMass G choose / (G.evidence P h).toReal) * G.gap := by
      have h1 : (3 / 4 : ℝ) * (lam * G.gap) <
          (persistentMass G choose / (G.evidence P h).toReal) * (lam * G.gap) :=
        mul_lt_mul_of_pos_right hratio_gt (mul_pos hlam_pos G.gap_pos)
      have heq1 : (3 / 4 : ℝ) * (lam * G.gap) = 3 * ε := by
        dsimp only [ε]
        ring
      have heq2 : (persistentMass G choose / (G.evidence P h).toReal) * (lam * G.gap) =
          lam * (persistentMass G choose / (G.evidence P h).toReal) * G.gap := by
        ring
      linarith
    exact hmul.trans_le hlower_raw
  refine ⟨h, ρ, hpmass, hev_pos, ?_⟩
  linarith

theorem zeroKernel_false (u : PlayerHistory) :
    (programOpponentKernel (Code.ofNatCode 0)).moveMass u false = 1 := by
  have h0 : Code.ofNatCode 0 = Code.zero := by simp [Code.ofNatCode]
  have he : ∀ n, (Code.ofNatCode 0).eval n = Part.some 0 := fun n => by rw [h0]; rfl
  simp [programOpponentKernel, he]

theorem zeroKernel_true (u : PlayerHistory) :
    (programOpponentKernel (Code.ofNatCode 0)).moveMass u true = 0 := by
  have h0 : Code.ofNatCode 0 = Code.zero := by simp [Code.ofNatCode]
  have he : ∀ n, (Code.ofNatCode 0).eval n = Part.some 0 := fun n => by rw [h0]; rfl
  simp [programOpponentKernel, he]

theorem nonVacuity_historyMass_zero :
    nonVacuityGame.historyMass (programOpponentKernel (Code.ofNatCode 0))
      [(true, nonVacuityGame.percept true false)] = 1 := by
  have heq : ([(true, nonVacuityGame.percept true false)] : PlayerHistory) =
      [] ++ [(true, nonVacuityGame.percept true false)] := rfl
  rw [heq, Antagonistic2x2Game.historyMass, List.reverseRecOn_concat]
  simp [Antagonistic2x2Game.percept, zeroKernel_false]

theorem lengthWeight_zero : lengthWeight 0 = 1 / 8 := by
  have h0 : Code.ofNatCode 0 = Code.zero := by simp [Code.ofNatCode]
  rw [lengthWeight, h0, codeLength, one_div]
  norm_num

theorem nonVacuity_zero_history_evidence (kraft : LengthKraft) :
    let P := programLengthPrior kraft
    let h : PlayerHistory := [(true, nonVacuityGame.percept true false)]
    (1 / 8 : ℝ≥0∞) ≤ nonVacuityGame.evidence P h ∧ nonVacuityGame.evidence P h ≤ 1 := by
  intro P h
  constructor
  · calc (1 / 8 : ℝ≥0∞) = P.weight 0 * nonVacuityGame.historyMass (P.kernel 0) h := by
          change _ = lengthWeight 0 * nonVacuityGame.historyMass
            (programOpponentKernel (Code.ofNatCode 0)) h
          rw [nonVacuity_historyMass_zero, lengthWeight_zero, mul_one]
      _ ≤ nonVacuityGame.evidence P h :=
          le_tsum (fun i => P.weight i * nonVacuityGame.historyMass (P.kernel i) h) 0
  · calc nonVacuityGame.evidence P h ≤ ∑' n, P.weight n := by
          refine tsum_le_tsum fun n => mul_le_of_le_one_right' ?_
          change nonVacuityGame.historyMass (programOpponentKernel (Code.ofNatCode n)) h ≤ 1
          rcases programKernel_historyMass_zero_or_one nonVacuityGame (Code.ofNatCode n) h
            with hn | hn <;> simp [hn]
      _ ≤ 1 := P.total_le_one

theorem kernel_bool_sum_le (K : OpponentSemimeasure) (u : PlayerHistory) :
    (K.moveMass u true).toReal + (K.moveMass u false).toReal ≤ 1 := by
  have hne (b : Bool) : K.moveMass u b ≠ ⊤ :=
    ((K.moveMass_le_one u b).trans_lt ENNReal.one_lt_top).ne
  rw [← ENNReal.toReal_add (hne true) (hne false), add_comm, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (K.mass_le_one u)

theorem componentFinite_true_bound (K : OpponentSemimeasure) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (N : ℕ) (u : PlayerHistory) :
    0 ≤ componentFinite nonVacuityGame K (fun _ => PMF.pure true) δ N u ∧
      (1 - δ) * componentFinite nonVacuityGame K (fun _ => PMF.pure true) δ N u ≤
        1 / 32 * (1 - δ ^ N) := by
  induction N generalizing u with
  | zero => simp [componentFinite]
  | succ N ih =>
    obtain ⟨hX0, hX⟩ := ih (u ++ [(true, nonVacuityGame.percept true true)])
    obtain ⟨hY0, hY⟩ := ih (u ++ [(true, nonVacuityGame.percept true false)])
    have hsum := kernel_bool_sum_le K u
    have kt0 : 0 ≤ (K.moveMass u true).toReal := ENNReal.toReal_nonneg
    have kf0 : 0 ≤ (K.moveMass u false).toReal := ENNReal.toReal_nonneg
    simp only [componentFinite, Fintype.sum_bool, PMF.pure_apply, ite_true,
      ENNReal.toReal_one, one_mul, Bool.false_eq_true, ite_false, ENNReal.toReal_zero, zero_mul,
      add_zero]
    have ptt : (nonVacuityGame.payoff true true : ℝ) = 1 / 32 := by
      simp [nonVacuityGame]
    have ptf : (nonVacuityGame.payoff true false : ℝ) = 0 := by
      simp [nonVacuityGame]
    rw [ptt, ptf]
    set X := componentFinite nonVacuityGame K (fun _ => PMF.pure true) δ N
      (u ++ [(true, nonVacuityGame.percept true true)])
    set Y := componentFinite nonVacuityGame K (fun _ => PMF.pure true) δ N
      (u ++ [(true, nonVacuityGame.percept true false)])
    set kt := (K.moveMass u true).toReal
    set kf := (K.moveMass u false).toReal
    have hdN : δ ^ N ≤ 1 := pow_le_one₀ hδ hδ1.le
    have hB : 0 ≤ 1 / 32 * (1 - δ ^ (N + 1)) := by
      have := pow_le_one₀ hδ hδ1.le (n := N + 1); linarith
    have h1 : (1 - δ) * (1 / 32 + δ * X) ≤ 1 / 32 * (1 - δ ^ (N + 1)) := by
      have := mul_le_mul_of_nonneg_left hX hδ
      rw [pow_succ]; nlinarith
    have h2 : (1 - δ) * (0 + δ * Y) ≤ 1 / 32 * (1 - δ ^ (N + 1)) := by
      have := mul_le_mul_of_nonneg_left hY hδ
      rw [pow_succ]; nlinarith
    constructor
    · positivity
    · calc (1 - δ) * (kt * (1 / 32 + δ * X) + kf * (0 + δ * Y))
          = kt * ((1 - δ) * (1 / 32 + δ * X)) + kf * ((1 - δ) * (0 + δ * Y)) := by ring
        _ ≤ kt * (1 / 32 * (1 - δ ^ (N + 1))) + kf * (1 / 32 * (1 - δ ^ (N + 1))) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 kt0) (mul_le_mul_of_nonneg_left h2 kf0)
        _ ≤ 1 / 32 * (1 - δ ^ (N + 1)) := by nlinarith

theorem componentFinite_zero_false_lower (δ : ℝ) (hδ : 0 ≤ δ)
    (N : ℕ) (u : PlayerHistory) :
    1 - δ ^ N ≤ (1 - δ) * componentFinite nonVacuityGame
      (programOpponentKernel (Code.ofNatCode 0)) (fun _ => PMF.pure false) δ N u := by
  induction N generalizing u with
  | zero => simp [componentFinite]
  | succ N ih =>
    have hX := ih (u ++ [(false, nonVacuityGame.percept false false)])
    simp only [componentFinite, Fintype.sum_bool, PMF.pure_apply, ite_true,
      ENNReal.toReal_one, one_mul, Bool.true_eq_false, ite_false, ENNReal.toReal_zero, zero_mul,
      zero_add, zeroKernel_false, zeroKernel_true]
    have pff : (nonVacuityGame.payoff false false : ℝ) = 1 := by simp [nonVacuityGame]
    rw [pff]
    set X := componentFinite nonVacuityGame (programOpponentKernel (Code.ofNatCode 0))
      (fun _ => PMF.pure false) δ N (u ++ [(false, nonVacuityGame.percept false false)])
    have := mul_le_mul_of_nonneg_left hX hδ
    rw [pow_succ]; nlinarith

theorem nonVacuity_weights_summable (kraft : LengthKraft) (h : PlayerHistory) :
    Summable fun i => ((programLengthPrior kraft).weight i *
      nonVacuityGame.historyMass ((programLengthPrior kraft).kernel i) h).toReal := by
  have hweights : Summable (fun n => (lengthWeight n).toReal) :=
    ENNReal.summable_toReal ((show (∑' n, lengthWeight n) ≤ 1 from kraft).trans_lt
      ENNReal.one_lt_top).ne
  refine hweights.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) fun n => ?_
  change (lengthWeight n *
    nonVacuityGame.historyMass (programOpponentKernel (Code.ofNatCode n)) h).toReal ≤ _
  rcases programKernel_historyMass_zero_or_one nonVacuityGame (Code.ofNatCode n) h with hn | hn
  · simp [hn, ENNReal.toReal_nonneg]
  · simp [hn]

theorem nonVacuity_evidence_real (kraft : LengthKraft) :
    let P := programLengthPrior kraft
    let h : PlayerHistory := [(true, nonVacuityGame.percept true false)]
    1 / 8 ≤ (nonVacuityGame.evidence P h).toReal ∧ (nonVacuityGame.evidence P h).toReal ≤ 1 := by
  intro P h
  obtain ⟨hlo, hhi⟩ := nonVacuity_zero_history_evidence kraft
  have hne : nonVacuityGame.evidence P h ≠ ⊤ := (hhi.trans_lt ENNReal.one_lt_top).ne
  constructor
  · have := ENNReal.toReal_mono hne hlo
    simpa using this
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top hhi

theorem nonVacuity_pi_value_le (kraft : LengthKraft) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    let P := programLengthPrior kraft
    let h : PlayerHistory := [(true, nonVacuityGame.percept true false)]
    let π : Policy Bool Bool := fun _ => PMF.pure true
    normalizedValue nonVacuityGame P π δ h ≤ 1 / 32 := by
  intro P h π
  obtain ⟨he_lo, -⟩ := nonVacuity_evidence_real kraft
  set e := (nonVacuityGame.evidence P h).toReal
  have he : 0 < e := lt_of_lt_of_le (by norm_num) he_lo
  set w : ℕ → ℝ := fun i => (P.weight i * nonVacuityGame.historyMass (P.kernel i) h).toReal
  have hw : Summable w := nonVacuity_weights_summable kraft h
  have hsumw : HasSum w e := by
    have hfin : (∑' i, P.weight i * nonVacuityGame.historyMass (P.kernel i) h) ≠ ⊤ :=
      ((nonVacuity_zero_history_evidence kraft).2.trans_lt ENNReal.one_lt_top).ne
    change HasSum w (nonVacuityGame.evidence P h).toReal
    unfold Antagonistic2x2Game.evidence
    rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin)]
    exact ENNReal.hasSum_toReal hfin
  change (1 - δ) * nonVacuityGame.discountedValue P π δ h ≤ 1 / 32
  rw [Antagonistic2x2Game.discountedValue, Real.mul_iSup_of_nonneg (sub_nonneg.mpr hδ1.le)]
  apply ciSup_le
  intro N
  have hvalue : HasSum
      (fun i => (1 - δ) * (w i * componentFinite nonVacuityGame (P.kernel i) π δ N h))
      ((1 - δ) * (e * nonVacuityGame.finiteValue P π δ N h)) :=
    (weighted_finiteValue_eq nonVacuityGame P π δ N h).mul_left (1 - δ)
  have hpoint (i : ℕ) :
      (1 - δ) * (w i * componentFinite nonVacuityGame (P.kernel i) π δ N h) ≤ 1 / 32 * w i := by
    have hb := (componentFinite_true_bound (P.kernel i) δ hδ hδ1 N h).2
    have hw0 : 0 ≤ w i := ENNReal.toReal_nonneg
    have hdN : 0 ≤ δ ^ N := pow_nonneg hδ N
    rw [mul_left_comm]
    calc w i * ((1 - δ) * componentFinite nonVacuityGame (P.kernel i) π δ N h)
        ≤ w i * (1 / 32 * (1 - δ ^ N)) := mul_le_mul_of_nonneg_left hb hw0
      _ ≤ 1 / 32 * w i := by nlinarith
  have htotal := hasSum_le hpoint hvalue (hsumw.mul_left (1 / 32))
  have : e * ((1 - δ) * nonVacuityGame.finiteValue P π δ N h) ≤ e * (1 / 32) := by
    nlinarith
  exact le_of_mul_le_mul_left this he

theorem nonVacuity_rho_value_ge (kraft : LengthKraft) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    let P := programLengthPrior kraft
    let h : PlayerHistory := [(true, nonVacuityGame.percept true false)]
    let ρ : Policy Bool Bool := fun _ => PMF.pure false
    1 / 8 ≤ normalizedValue nonVacuityGame P ρ δ h := by
  intro P h ρ
  obtain ⟨he_lo, he_hi⟩ := nonVacuity_evidence_real kraft
  set e := (nonVacuityGame.evidence P h).toReal
  have he : 0 < e := lt_of_lt_of_le (by norm_num) he_lo
  set w : ℕ → ℝ := fun i => (P.weight i * nonVacuityGame.historyMass (P.kernel i) h).toReal
  have hw0 : w 0 = 1 / 8 := by
    change (lengthWeight 0 * nonVacuityGame.historyMass
      (programOpponentKernel (Code.ofNatCode 0)) h).toReal = 1 / 8
    rw [nonVacuity_historyMass_zero, lengthWeight_zero, mul_one]
    simp
  have hstep (N : ℕ) : 1 / 8 * (1 - δ ^ N) ≤ (1 - δ) * nonVacuityGame.finiteValue P ρ δ N h := by
    have hvalue : HasSum
        (fun i => w i * ((1 - δ) * componentFinite nonVacuityGame (P.kernel i) ρ δ N h))
        ((1 - δ) * (e * nonVacuityGame.finiteValue P ρ δ N h)) := by
      convert (weighted_finiteValue_eq nonVacuityGame P ρ δ N h).mul_left (1 - δ) using 1
      funext i; ring
    have hnonneg (i : ℕ) :
        0 ≤ w i * ((1 - δ) * componentFinite nonVacuityGame (P.kernel i) ρ δ N h) :=
      mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (sub_nonneg.mpr hδ1.le)
        (component_finite_bound nonVacuityGame (P.kernel i) ρ δ hδ hδ1 N h).1)
    have hle0 := le_hasSum hvalue 0 (fun j _ => hnonneg j)
    have hc0 : 1 - δ ^ N ≤ (1 - δ) * componentFinite nonVacuityGame (P.kernel 0) ρ δ N h :=
      componentFinite_zero_false_lower δ hδ N h
    rw [hw0] at hle0
    have hdN : δ ^ N ≤ 1 := pow_le_one₀ hδ hδ1.le
    have hV0 : 0 ≤ (1 - δ) * nonVacuityGame.finiteValue P ρ δ N h := by nlinarith
    nlinarith
  have hbdd : BddAbove (Set.range fun N => nonVacuityGame.finiteValue P ρ δ N h) :=
    ⟨(1 - δ)⁻¹, by
      rintro _ ⟨N, rfl⟩
      exact finiteValue_le_inv nonVacuityGame P ρ δ hδ hδ1 N h⟩
  have hlim : Tendsto (fun N : ℕ => 1 / 8 * (1 - δ ^ N)) atTop (𝓝 (1 / 8)) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ1).const_sub 1
    simpa using this.const_mul (1 / 8 : ℝ)
  refine le_of_tendsto' hlim fun N => (hstep N).trans ?_
  change _ ≤ (1 - δ) * nonVacuityGame.discountedValue P ρ δ h
  exact mul_le_mul_of_nonneg_left (le_ciSup hbdd N) (sub_nonneg.mpr hδ1.le)

theorem t3a_non_vacuity : T3aNonVacuityStatement := by
  let P := programLengthPrior lengthWeight_total
  let h : PlayerHistory := [(true, nonVacuityGame.percept true false)]
  let π : Policy Bool Bool := fun _ => PMF.pure true
  let ρ : Policy Bool Bool := fun _ => PMF.pure false
  have hcomp : π.Computable :=
    Policy.computable_pure (fun _ => true) (Computable.const true)
  have hdet : IsDeterministic π := fun _ => ⟨true, rfl⟩
  have hpmass : 0 < π.historyMass h := by
    have heq : h = [] ++ [(true, nonVacuityGame.percept true false)] := rfl
    rw [heq, Policy.historyMass, List.reverseRecOn_concat]
    simp [π]
  have hev : 0 < nonVacuityGame.evidence P h := by
    have hlow := (nonVacuity_zero_history_evidence lengthWeight_total).1
    exact lt_of_lt_of_le (by norm_num) hlow
  refine ⟨lengthWeight_total, nonVacuityGame, nonVacuityGame.gap_pos, rfl, rfl, rfl, rfl, rfl,
    lengthWeight_computable lengthWeight_total, hcomp, hdet, hpmass, hev, ?_⟩
  intro δ hδ hδ1
  have hpi := nonVacuity_pi_value_le lengthWeight_total δ hδ hδ1
  have hrho := nonVacuity_rho_value_ge lengthWeight_total δ hδ hδ1
  linarith

end GrainOfTruth.Games.LengthPrior
