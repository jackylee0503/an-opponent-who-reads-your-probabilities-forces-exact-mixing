import Mathlib.Computability.PartrecCode
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.Module.Basic



namespace Paper3.LiteralS2A

namespace LiteralOracle
open Nat.Partrec

/-- A query `(T, x, p)`: machine code `T`, binary input `x`, rational threshold `p`. -/
abbrev Query : Type := Code × List Bool × ℚ

/-- One step of a probabilistic oracle machine: flip a fair coin, halt with an output bit, or
query the oracle. -/
inductive Node : Type
  | coin : Node
  | out : Bool → Node
  | query : Query → Node

/-- Node codes: `0` coin, `1` output `false`, `2` output `true`, `n + 3` query number `n`. -/
def decodeNode : ℕ → Option Node
  | 0 => some .coin
  | 1 => some (.out false)
  | 2 => some (.out true)
  | n + 3 => (Encodable.decode n : Option Query).map Node.query

/-- Machine semantics (finite alphabet, probabilistic, with oracle calls): on input `x`, after the
answers `σ` (coin results and oracle answers so far, oldest first), the machine `T` computes its next
node as the partial recursive function `T.eval` applied to the code of `(x, σ)`. Divergence of that
computation, or an ill-formed code, means the machine never halts from this point. Every
probabilistic oracle Turing machine is of this form and conversely. -/
noncomputable def nodeAt (T : Code) (x σ : List Bool) : Option Node := by
  classical
  exact if h : (T.eval (Encodable.encode (x, σ))).Dom then
    decodeNode ((T.eval (Encodable.encode (x, σ))).get h) else none

/-- Probability, under oracle `O`, of halting with output `b` within `n` nodes from position `σ`.
An oracle query `q` is answered `true` with probability `O q`. -/
noncomputable def hp (O : Query → ℝ) (T : Code) (x : List Bool) (b : Bool) :
    ℕ → List Bool → ℝ
  | 0, _ => 0
  | n + 1, σ =>
    match nodeAt T x σ with
    | Option.none => 0
    | some .coin => (hp O T x b n (σ ++ [false]) + hp O T x b n (σ ++ [true])) / 2
    | some (.out b') => if b' = b then 1 else 0
    | some (.query q) =>
        O q * hp O T x b n (σ ++ [true]) + (1 - O q) * hp O T x b n (σ ++ [false])

/-- `λ^O_T(b | x)`: probability that `T^O(x)` halts with output `b`. -/
noncomputable def outProb (O : Query → ℝ) (T : Code) (x : List Bool) (b : Bool) : ℝ :=
  ⨆ n : ℕ, hp O T x b n []

/-- Reflective oracle (Fallenstein–Taylor–Christiano 2015, the probabilistic-oracle-machine form
used by WHLT): answers are probabilities in `[0,1]`; if `T^O(x)` outputs `1` with probability
`> p` the query `(T,x,p)` is answered `1` surely; if it outputs `0` with probability `> 1 − p`
it is answered `0` surely. -/
def IsReflective (O : Query → ℝ) : Prop :=
  ∀ q : Query, 0 ≤ O q ∧ O q ≤ 1 ∧
    ((q.2.2 : ℝ) < outProb O q.1 q.2.1 true → O q = 1) ∧
    (1 - (q.2.2 : ℝ) < outProb O q.1 q.2.1 false → O q = 0)

/-- The Kakutani–Fan–Glicksberg fixed-point theorem (premise only; absent from pinned Mathlib). -/
def KFG : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (K : Set E), IsCompact K → Convex ℝ K → K.Nonempty →
    ∀ F : E → Set E, (∀ x ∈ K, (F x).Nonempty ∧ Convex ℝ (F x) ∧ F x ⊆ K) →
      IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ F p.1} →
      ∃ x ∈ K, x ∈ F x

end LiteralOracle

open LiteralOracle
open Nat.Partrec

/-- `S2A` (Paper 3 continuation, target S2 step 1: machine semantics + reflectivity). Assuming only
the KFG fixed-point theorem, a reflective oracle exists for the concrete class of ALL probabilistic
oracle machines (`Nat.Partrec.Code` semantics above). Statement also records the two basic semantic
facts the bridge uses: output probabilities lie in `[0,1]` and are defective (`λ(0)+λ(1) ≤ 1`)
for every oracle with values in `[0,1]`. -/
def S2AStatement : Prop :=
  (∀ (O : Query → ℝ), (∀ q, 0 ≤ O q ∧ O q ≤ 1) → ∀ (T : Code) (x : List Bool),
    0 ≤ outProb O T x false ∧ 0 ≤ outProb O T x true ∧
    outProb O T x false + outProb O T x true ≤ 1) ∧
  (KFG → ∃ O : Query → ℝ, IsReflective O)

namespace Proof

open Set

private abbrev Oracle := Query → ℝ

private def cube : Set Oracle := pi univ (fun _ => Icc 0 1)

private lemma hp_bounds {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    (T : Code) (x : List Bool) (n : ℕ) (σ : List Bool) :
    (∀ b, 0 ≤ hp O T x b n σ) ∧
      hp O T x false n σ + hp O T x true n σ ≤ 1 := by
  induction n generalizing σ with
  | zero => simp [hp, zero_le_one]
  | succ n ih =>
    obtain ⟨hl, hls⟩ := ih (σ ++ [false])
    obtain ⟨hr, hrs⟩ := ih (σ ++ [true])
    cases h : nodeAt T x σ with
    | none => simp [hp, h, zero_le_one]
    | some node =>
      cases node with
      | coin =>
        simp only [hp, h]
        exact ⟨fun b => div_nonneg (add_nonneg (hl b) (hr b)) (by norm_num),
          by linarith⟩
      | out b => cases b <;> simp [hp, h, zero_le_one]
      | query q =>
        obtain ⟨hw, hw'⟩ := hO q
        have hc : 0 ≤ 1 - O q := sub_nonneg.mpr hw'
        simp only [hp, h]
        refine ⟨fun b => add_nonneg (mul_nonneg hw (hr b)) (mul_nonneg hc (hl b)), ?_⟩
        have ht := mul_le_mul_of_nonneg_left hrs hw
        have hf := mul_le_mul_of_nonneg_left hls hc
        linarith only [ht, hf]

private lemma hp_mono {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    (T : Code) (x : List Bool) (b : Bool) (σ : List Bool) :
    Monotone (fun n => hp O T x b n σ) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing σ with
  | zero => exact (hp_bounds hO T x 1 σ).1 b
  | succ n ih =>
    cases h : nodeAt T x σ with
    | none => simp [hp, h]
    | some node =>
      cases node with
      | coin =>
        simp only [hp, h]
        exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)
      | out b' => simp [hp, h]
      | query q =>
        simp only [hp, h]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (hO q).1)
          (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr (hO q).2))

private lemma hp_bdd {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    (T : Code) (x : List Bool) (b : Bool) :
    BddAbove (range (fun n => hp O T x b n [])) := by
  use 1
  rintro _ ⟨n, rfl⟩
  obtain ⟨hn, hs⟩ := hp_bounds hO T x n []
  cases b
  · exact (le_add_of_nonneg_right (hn true)).trans hs
  · exact (le_add_of_nonneg_left (hn false)).trans hs

private lemma out_bounds (O : Oracle) (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    (T : Code) (x : List Bool) :
    0 ≤ outProb O T x false ∧ 0 ≤ outProb O T x true ∧
      outProb O T x false + outProb O T x true ≤ 1 := by
  have hn (b : Bool) : 0 ≤ outProb O T x b := le_ciSup (hp_bdd hO T x b) 0
  refine ⟨hn false, hn true, ?_⟩
  change (⨆ n, hp O T x false n []) + (⨆ n, hp O T x true n []) ≤ 1
  apply le_sub_iff_add_le.mp
  apply ciSup_le
  intro m
  rw [le_sub_iff_add_le, add_comm]
  apply le_sub_iff_add_le.mp
  apply ciSup_le
  intro n
  rw [le_sub_iff_add_le, add_comm]
  exact (add_le_add (hp_mono hO T x false [] (le_max_left m n))
    (hp_mono hO T x true [] (le_max_right m n))).trans
      (hp_bounds hO T x (max m n) []).2

private lemma continuous_hp (T : Code) (x : List Bool) (b : Bool) (n : ℕ) (σ : List Bool) :
    Continuous (fun O : Oracle => hp O T x b n σ) := by
  induction n generalizing σ with
  | zero => exact continuous_const
  | succ n ih =>
    cases h : nodeAt T x σ with
    | none => simpa only [hp, h] using (continuous_const : Continuous (fun _ : Oracle => (0 : ℝ)))
    | some node =>
      cases node with
      | coin =>
        simp only [hp, h]
        exact ((ih _).add (ih _)).div_const 2
      | out b' =>
        simp only [hp, h]
        exact continuous_const
      | query q =>
        simp only [hp, h]
        exact ((continuous_apply q).mul (ih _)).add
          ((continuous_const.sub (continuous_apply q)).mul (ih _))

private def trigger (q : Query) (b : Bool) : Set Oracle :=
  ⋃ n : ℕ, {O | (if b then (q.2.2 : ℝ) else 1 - (q.2.2 : ℝ)) <
    hp O q.1 q.2.1 b n []}

private lemma isOpen_trigger (q : Query) (b : Bool) : IsOpen (trigger q b) :=
  isOpen_iUnion (fun n => isOpen_lt continuous_const (continuous_hp q.1 q.2.1 b n []))

private lemma mem_trigger {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    (q : Query) (b : Bool) :
    O ∈ trigger q b ↔
      (if b then (q.2.2 : ℝ) else 1 - (q.2.2 : ℝ)) < outProb O q.1 q.2.1 b := by
  rw [outProb, lt_ciSup_iff (hp_bdd hO q.1 q.2.1 b)]
  exact mem_iUnion

private def response (O : Oracle) : Set Oracle :=
  {P | ∀ q, P q ∈ Icc 0 1 ∧
    (O ∈ trigger q true → P q = 1) ∧ (O ∈ trigger q false → P q = 0)}

private lemma response_nonempty {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) :
    (response O).Nonempty := by
  classical
  refine ⟨fun q => if O ∈ trigger q true then 1 else if O ∈ trigger q false then 0 else 1 / 2, ?_⟩
  intro q
  by_cases ht : O ∈ trigger q true
  · have hf : O ∉ trigger q false := by
      intro hf
      obtain ⟨n, hn⟩ := mem_iUnion.mp ht
      obtain ⟨m, hm⟩ := mem_iUnion.mp hf
      change (q.2.2 : ℝ) < hp O q.1 q.2.1 true n [] at hn
      change 1 - (q.2.2 : ℝ) < hp O q.1 q.2.1 false m [] at hm
      have h₁ := hn.trans_le (hp_mono hO q.1 q.2.1 true [] (le_max_left n m))
      have h₀ := hm.trans_le (hp_mono hO q.1 q.2.1 false [] (le_max_right n m))
      have hs := (hp_bounds hO q.1 q.2.1 (max n m) []).2
      linarith only [h₁, h₀, hs]
    simp [ht, hf, zero_le_one]
  · by_cases hf : O ∈ trigger q false
    · simp [ht, hf, zero_le_one]
    · norm_num [ht, hf]

private lemma response_convex (O : Oracle) : Convex ℝ (response O) := by
  intro P hP Q hQ a b ha hb hab q
  obtain ⟨hPq, hP₁, hP₀⟩ := hP q
  obtain ⟨hQq, hQ₁, hQ₀⟩ := hQ q
  change a * P q + b * Q q ∈ Icc 0 1 ∧
    (O ∈ trigger q true → a * P q + b * Q q = 1) ∧
    (O ∈ trigger q false → a * P q + b * Q q = 0)
  exact ⟨convex_Icc 0 1 hPq hQq ha hb hab,
    fun h => by simpa [hP₁ h, hQ₁ h] using hab,
    fun h => by simp [hP₀ h, hQ₀ h]⟩

private lemma response_graph_closed :
    IsClosed {p : Oracle × Oracle | p.1 ∈ cube ∧ p.2 ∈ response p.1} := by
  have hcube : IsClosed cube := isClosed_set_pi (fun _ _ => isClosed_Icc)
  have heval (q : Query) : Continuous (fun p : Oracle × Oracle => p.2 q) :=
    (continuous_apply q).comp continuous_snd
  have hforce (q : Query) (b : Bool) (r : ℝ) :
      IsClosed {p : Oracle × Oracle | p.1 ∈ trigger q b → p.2 q = r} := by
    classical
    have hset : {p : Oracle × Oracle | p.1 ∈ trigger q b → p.2 q = r} =
        (Prod.fst ⁻¹' trigger q b)ᶜ ∪ {p : Oracle × Oracle | p.2 q = r} := by
      ext p
      exact imp_iff_not_or
    rw [hset]
    exact ((isOpen_trigger q b).preimage continuous_fst).isClosed_compl.union
      (isClosed_eq (heval q) continuous_const)
  have hclosed (q : Query) :
      IsClosed {p : Oracle × Oracle | p.2 q ∈ Icc 0 1 ∧
        (p.1 ∈ trigger q true → p.2 q = 1) ∧
        (p.1 ∈ trigger q false → p.2 q = 0)} :=
    (isClosed_Icc.preimage (heval q)).inter ((hforce q true 1).inter (hforce q false 0))
  convert (hcube.preimage continuous_fst).inter (isClosed_iInter hclosed) using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, response]

private lemma reflective_exists (fixedPoint : KFG) : ∃ O : Oracle, IsReflective O := by
  have hcompact : IsCompact cube := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hconvex : Convex ℝ cube := convex_pi (fun _ _ => convex_Icc 0 1)
  have hnonempty : cube.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  have hvalues {O : Oracle} (hO : O ∈ cube) (q : Query) : 0 ≤ O q ∧ O q ≤ 1 :=
    hO q (mem_univ q)
  obtain ⟨O, hO, hresp⟩ := fixedPoint Oracle cube hcompact hconvex hnonempty response
    (fun P hP => ⟨response_nonempty (hvalues hP), response_convex P,
      fun _ hQ q _ => (hQ q).1⟩) response_graph_closed
  refine ⟨O, fun q => ⟨(hvalues hO q).1, (hvalues hO q).2, ?_, ?_⟩⟩
  · intro ht
    exact (hresp q).2.1 ((mem_trigger (hvalues hO) q true).mpr ht)
  · intro hf
    exact (hresp q).2.2 ((mem_trigger (hvalues hO) q false).mpr hf)

end Proof

theorem reflective_oracle_exists : S2AStatement := by
  exact ⟨Proof.out_bounds, Proof.reflective_exists⟩

end Paper3.LiteralS2A
