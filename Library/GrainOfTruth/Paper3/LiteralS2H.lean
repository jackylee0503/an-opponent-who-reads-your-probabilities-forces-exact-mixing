import Library.GrainOfTruth.Paper3.LiteralS2A
import Library.GrainOfTruth.Paper3.OracleConditional

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open Paper3.LiteralS2A.LiteralOracle
open Nat.Partrec

namespace Paper3.LiteralS2H

namespace LiteralBridgeMP

/-- Step reflective oracle (D3 form, binary alphabet): see S2B. -/
def IsStepReflective (O : Query → ℝ) : Prop :=
  (∀ q : Query, 0 ≤ O q ∧ O q ≤ 1) ∧
  ∀ (T : Code) (x : List Bool), ∃ c : ℝ,
    outProb O T x true ≤ c ∧ c ≤ 1 - outProb O T x false ∧
    ∀ p : ℚ, ((p : ℝ) < c → O (T, x, p) = 1) ∧ (c < p → O (T, x, p) = 0)

/-- `c` is the (unique, S2C) crossing point of `(T, x)`: the completed probability `λ̄^O_T(1|x)`. -/
def Cross (O : Query → ℝ) (T : Code) (x : List Bool) (c : ℝ) : Prop :=
  ∀ p : ℚ, ((p : ℝ) < c → O (T, x, p) = 1) ∧ (c < p → O (T, x, p) = 0)

abbrev Hist := History (Fin 2) (Fin 2)

/-- Binary encoding of a matching-pennies history: per round, the row action bit then the observed
column bit. -/
def enc (h : Hist) : List Bool :=
  h.flatMap fun r => [decide (r.1 = 1), decide (r.2.observation = 1)]

noncomputable def clip (p : ℝ) : ℝ := min 1 (max 0 p)

/-- Bernoulli mass on `Fin 2` with `P(1) = clip p`. -/
noncomputable def bern (p : ℝ) (b : Fin 2) : ℝ≥0∞ :=
  ENNReal.ofReal (if b = 1 then clip p else 1 - clip p)

theorem bern_sum (p : ℝ) : ∑ b, bern p b = 1 := by
  have h1 : clip p ≤ 1 := min_le_left _ _
  have h0 : 0 ≤ clip p := le_min zero_le_one (le_max_left _ _)
  simp only [Fin.sum_univ_two, bern, show (0 : Fin 2) ≠ 1 by decide, ite_false, ite_true]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel, ENNReal.ofReal_one]

/-- Column kernel of environment machine `T` under the completion `cr`: at history `h` the column
plays `1` with probability `λ̄^O_T(1 | enc h)`. -/
noncomputable def machKernel (cr : Code → List Bool → ℝ) (T : Code) : FiniteOpponentSemimeasure 2 2 :=
  ⟨fun h => bern (cr T (enc h)), fun _ => (bern_sum _).le⟩

/-- Prior weight `2^{-(encode T + 1)}`. -/
noncomputable def wt (T : Code) : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ (Encodable.encode T + 1)

theorem geom_half : ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1) = 1 := by
  simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, one_div, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

theorem wt_sum : ∑' T : Code, wt T ≤ 1 :=
  (tsum_comp_le_tsum_of_injective Encodable.encode_injective
    (fun n : ℕ => (1 / 2 : ℝ≥0∞) ^ (n + 1))).trans_eq geom_half

/-- The completed universal prior `ζ^O` over ALL environment machines (literal, machine-built). -/
noncomputable def zeta (cr : Code → List Bool → ℝ) : FiniteSemimeasurePrior 2 2 Code :=
  ⟨machKernel cr, wt, wt_sum⟩

/-- The policy computed by agent machine `A` under `O`: `π_A(1|h) = λ^O_A(1 | enc h)`. -/
noncomputable def policyOf (O : Query → ℝ) (A : Code) : Policy (Fin 2) (Fin 2) :=
  fun h => PMF.ofFintype (bern (outProb O A (enc h) true)) (bern_sum _)

end LiteralBridgeMP
open LiteralBridgeMP
open GrainOfTruth.Games.OracleLayer
open GrainOfTruth.Games.OracleConditional

/-- The literal oracle bridge `LB(δ)` (matching pennies): a reflective oracle `O` (also in step form),
its completion `cr`, an agent machine `A` (halting a.s. on every encoded history), and threshold
machines `M_{s,t}` (genuine codes) whose machine kernels satisfy the threshold-opponent laws against
`π_A` — replay `s`, then play `1` surely where `π_A(1|u) < t` and `0` surely where `π_A(1|u) > t` —
with `π_A` globally exactly Bayes-optimal under the literal completed universal prior `ζ^O` over ALL
environment machines. -/
def LitBridge (δ : ℚ) : Prop :=
  ∃ O : Query → ℝ, IsReflective O ∧ IsStepReflective O ∧
  ∃ cr : Code → List Bool → ℝ, (∀ T y, Cross O T y (cr T y)) ∧
  ∃ (A : Code) (M : Hist → ℚ → Code),
    (∀ h : Hist, outProb O A (enc h) true + outProb O A (enc h) false = 1) ∧
    (∀ (s : Hist) (t : ℚ) (u : Hist) (hu : u.length < s.length) (b : Fin 2),
      (machKernel cr (M s t)).moveMass u b =
        if b = (s.get ⟨u.length, hu⟩).2.observation then 1 else 0) ∧
    (∀ (s : Hist) (t : ℚ) (u : Hist), s.length ≤ u.length →
      (policyOf O A u 1).toReal < t → (machKernel cr (M s t)).moveMass u 1 = 1) ∧
    (∀ (s : Hist) (t : ℚ) (u : Hist), s.length ≤ u.length →
      (t : ℝ) < (policyOf O A u 1).toReal → (machKernel cr (M s t)).moveMass u 0 = 1) ∧
    ∀ (h : Hist) (ρ : Policy (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.evidence (zeta cr) h →
      matchingPenniesGame.normalizedValue (zeta cr) ρ (δ : ℝ) h ≤
        matchingPenniesGame.normalizedValue (zeta cr) (policyOf O A) (δ : ℝ) h

/-- `S2F` (Paper 3 continuation, S2 steps 6–7: policy compilation + Bellman optimality, literal
machine level, matching pennies). Fix a rational discount `0 ≤ δ < 1`. For EVERY step reflective
oracle `O` and its completion `cr` (crossing points, unique by S2C), there is an agent machine `A`
(a genuine `Nat.Partrec.Code` oracle program) that halts almost surely on every encoded history and
whose policy `π_A(1|h) = λ^O_A(1 | enc h)` is globally exactly Bayes-optimal under the literal
completed universal prior `ζ^O = Σ_T 2^{-(encode T+1)} λ̄^O_T` over ALL environment machines, at every
history of positive `ζ^O`-evidence. (WHLT Thm 18 in this setting.) -/
def S2FStatement : Prop :=
  ∀ δ : ℚ, 0 ≤ δ → δ < 1 →
    ∀ O : Query → ℝ, IsStepReflective O →
      ∀ cr : Code → List Bool → ℝ, (∀ T y, Cross O T y (cr T y)) →
        ∃ A : Code,
          (∀ h : Hist, outProb O A (enc h) true + outProb O A (enc h) false = 1) ∧
          ∀ (h : Hist) (ρ : Policy (Fin 2) (Fin 2)),
            0 < matchingPenniesGame.evidence (zeta cr) h →
            matchingPenniesGame.normalizedValue (zeta cr) ρ (δ : ℝ) h ≤
              matchingPenniesGame.normalizedValue (zeta cr) (policyOf O A) (δ : ℝ) h


/-- `S2H` (Paper 3 continuation, S2 final step: the literal bridge). Assuming only KFG, for every
rational `0 ≤ δ < 1` the literal bridge holds, and it implies the semantic `ReflectiveBridge δ` used by
the conditional headlines (the threshold semantics being built from the machine kernels). -/
def S2HStatement : Prop :=
  S2FStatement → KFG → ∀ δ : ℚ, 0 ≤ δ → δ < 1 → LitBridge δ ∧ ReflectiveBridge (δ : ℝ)

namespace StepOracleExistsProof

open Set

private abbrev Input := Code × List Bool
private abbrev State := (Query ⊕ Input) → ℝ

private def cube : Set State := pi univ (fun _ => Icc 0 1)

private def oracle (z : State) (q : Query) : ℝ := z (Sum.inl q)

private def crossing (z : State) (u : Input) : ℝ := z (Sum.inr u)

private lemma oracle_bounds {z : State} (hz : z ∈ cube) (q : Query) :
    0 ≤ oracle z q ∧ oracle z q ≤ 1 :=
  hz (Sum.inl q) (mem_univ _)

private lemma hp_le_one {O : Query → ℝ} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    (T : Code) (x : List Bool) (b : Bool) (n : ℕ) (σ : List Bool) :
    hp O T x b n σ ≤ 1 := by
  induction n generalizing σ with
  | zero => simp [hp, zero_le_one]
  | succ n ih =>
    cases h : nodeAt T x σ with
    | none => simp [hp, h, zero_le_one]
    | some node =>
      cases node with
      | coin =>
        simp only [hp, h]
        linarith only [ih (σ ++ [false]), ih (σ ++ [true])]
      | out bit =>
        simp only [hp, h]
        split <;> simp [zero_le_one]
      | query q =>
        simp only [hp, h]
        have ht := mul_le_mul_of_nonneg_left (ih (σ ++ [true])) (hO q).1
        have hf := mul_le_mul_of_nonneg_left (ih (σ ++ [false])) (sub_nonneg.mpr (hO q).2)
        linarith only [ht, hf]

private lemma hp_bdd {z : State} (hz : z ∈ cube) (u : Input) (b : Bool) :
    BddAbove (range (fun n => hp (oracle z) u.1 u.2 b n [])) := by
  use 1
  rintro _ ⟨n, rfl⟩
  exact hp_le_one (oracle_bounds hz) u.1 u.2 b n []

private lemma continuous_hp (T : Code) (x : List Bool) (b : Bool) (n : ℕ) (σ : List Bool) :
    Continuous (fun z : State => hp (oracle z) T x b n σ) := by
  induction n generalizing σ with
  | zero => exact continuous_const
  | succ n ih =>
    cases h : nodeAt T x σ with
    | none =>
      simpa only [hp, h] using (continuous_const : Continuous (fun _ : State => (0 : ℝ)))
    | some node =>
      cases node with
      | coin =>
        simp only [hp, h]
        exact ((ih _).add (ih _)).div_const 2
      | out bit =>
        simp only [hp, h]
        exact continuous_const
      | query q =>
        simp only [hp, h]
        have hq : Continuous (fun z : State => oracle z q) := continuous_apply (Sum.inl q)
        exact (hq.mul (ih _)).add ((continuous_const.sub hq).mul (ih _))

private def forces (z w : State) (q : Query) : Prop :=
  ((q.2.2 : ℝ) < crossing z (q.1, q.2.1) → oracle w q = 1) ∧
  (crossing z (q.1, q.2.1) < (q.2.2 : ℝ) → oracle w q = 0)

-- Finite-horizon inequalities present each crossing interval as an intersection of closed sets.
private def response (z : State) : Set State :=
  {w | w ∈ cube ∧ (∀ q, forces z w q) ∧ ∀ u : Input, ∀ n : ℕ,
    crossing w u ∈ Icc (hp (oracle z) u.1 u.2 true n [])
      (1 - hp (oracle z) u.1 u.2 false n [])}

private lemma cube_convex : Convex ℝ cube := convex_pi (fun _ _ => convex_Icc 0 1)

private lemma response_convex (z : State) : Convex ℝ (response z) := by
  intro v hv w hw a b ha hb hab
  obtain ⟨hvK, hvF, hvI⟩ := hv
  obtain ⟨hwK, hwF, hwI⟩ := hw
  refine ⟨cube_convex hvK hwK ha hb hab, ?_, ?_⟩
  · intro q
    change ((q.2.2 : ℝ) < crossing z (q.1, q.2.1) →
      a * oracle v q + b * oracle w q = 1) ∧
      (crossing z (q.1, q.2.1) < (q.2.2 : ℝ) →
        a * oracle v q + b * oracle w q = 0)
    exact ⟨fun h => by simpa [(hvF q).1 h, (hwF q).1 h] using hab,
      fun h => by simp [(hvF q).2 h, (hwF q).2 h]⟩
  · intro u n
    exact convex_Icc _ _ (hvI u n) (hwI u n) ha hb hab

private lemma response_nonempty {z : State} (hz : z ∈ cube) : (response z).Nonempty := by
  classical
  let answer : Query → ℝ := fun q => if (q.2.2 : ℝ) < crossing z (q.1, q.2.1) then 1 else 0
  let lower : Input → ℝ := fun u => outProb (oracle z) u.1 u.2 true
  have hprob (u : Input) := Paper3.LiteralS2A.reflective_oracle_exists.1
    (oracle z) (oracle_bounds hz) u.1 u.2
  refine ⟨Sum.elim answer lower, ?_, ?_, ?_⟩
  · intro i _
    cases i with
    | inl q =>
      change answer q ∈ Icc 0 1
      dsimp [answer]
      split <;> simp [zero_le_one]
    | inr u =>
      change lower u ∈ Icc 0 1
      exact ⟨(hprob u).2.1, (le_add_of_nonneg_left (hprob u).1).trans (hprob u).2.2⟩
  · intro q
    exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right (not_lt_of_ge h.le)⟩
  · intro u n
    refine ⟨le_ciSup (hp_bdd hz u true) n, ?_⟩
    have hfalse : hp (oracle z) u.1 u.2 false n [] ≤ outProb (oracle z) u.1 u.2 false :=
      le_ciSup (hp_bdd hz u false) n
    change lower u ≤ 1 - hp (oracle z) u.1 u.2 false n []
    dsimp [lower]
    linarith only [hfalse, (hprob u).2.2]

private lemma closed_forcing (q : Query) : IsClosed {p : State × State | forces p.1 p.2 q} := by
  have hc : Continuous (fun p : State × State => crossing p.1 (q.1, q.2.1)) :=
    (continuous_apply (Sum.inr (q.1, q.2.1))).comp continuous_fst
  have hO : Continuous (fun p : State × State => oracle p.2 q) :=
    (continuous_apply (Sum.inl q)).comp continuous_snd
  have h₁ := (isClosed_le hc (continuous_const (y := (q.2.2 : ℝ)))).union
    (isClosed_eq hO (continuous_const (y := (1 : ℝ))))
  have h₀ := (isClosed_le (continuous_const (y := (q.2.2 : ℝ))) hc).union
    (isClosed_eq hO (continuous_const (y := (0 : ℝ))))
  convert h₁.inter h₀ using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union, forces, imp_iff_not_or, not_lt]

private lemma closed_crossing (u : Input) (n : ℕ) :
    IsClosed {p : State × State | crossing p.2 u ∈
      Icc (hp (oracle p.1) u.1 u.2 true n []) (1 - hp (oracle p.1) u.1 u.2 false n [])} := by
  have hc : Continuous (fun p : State × State => crossing p.2 u) :=
    (continuous_apply (Sum.inr u)).comp continuous_snd
  have hh (b : Bool) : Continuous (fun p : State × State => hp (oracle p.1) u.1 u.2 b n []) :=
    (continuous_hp u.1 u.2 b n []).comp continuous_fst
  exact (isClosed_le (hh true) hc).inter (isClosed_le hc (continuous_const.sub (hh false)))

private lemma closed_graph (hK : IsClosed cube) :
    IsClosed {p : State × State | p.1 ∈ cube ∧ p.2 ∈ response p.1} := by
  convert (hK.prod hK).inter ((isClosed_iInter closed_forcing).inter
    (isClosed_iInter fun u => isClosed_iInter (closed_crossing u))) using 1
  ext p
  simp only [mem_ofPred_eq, response, mem_inter_iff, mem_prod, mem_iInter, and_assoc]

private lemma step_exists (hK : KFG) : ∃ O : Query → ℝ, IsStepReflective O := by
  have hcompact : IsCompact cube := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hnonempty : cube.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨z, hz, hfixed⟩ := hK State cube hcompact cube_convex hnonempty response
    (fun _ hz => ⟨response_nonempty hz, response_convex _, fun _ hw => hw.1⟩)
    (closed_graph hcompact.isClosed)
  refine ⟨oracle z, oracle_bounds hz, fun T x => ⟨crossing z (T, x), ?_, ?_, ?_⟩⟩
  · exact ciSup_le fun n => (hfixed.2.2 (T, x) n).1
  · apply le_sub_comm.mp
    exact ciSup_le fun n => le_sub_comm.mp (hfixed.2.2 (T, x) n).2
  · intro p
    exact hfixed.2.1 (T, x, p)

private lemma step_reflective (O : Query → ℝ) (h : IsStepReflective O) : IsReflective O := by
  rintro ⟨T, x, p⟩
  obtain ⟨c, hlo, hhi, hc⟩ := h.2 T x
  exact ⟨(h.1 _).1, (h.1 _).2, fun hp => (hc p).1 (hp.trans_le hlo),
    fun hp => (hc p).2 (by dsimp at hp; linarith only [hp, hhi])⟩

end StepOracleExistsProof

lemma s2h_step_oracle_exists (hK : KFG) : ∃ O : Query → ℝ, IsReflective O ∧ IsStepReflective O := by
  obtain ⟨O, hO⟩ := StepOracleExistsProof.step_exists hK
  exact ⟨O, StepOracleExistsProof.step_reflective O hO, hO⟩

namespace ThresholdMachinesProof

private lemma cross_unique {O : Query → ℝ} {T : Code} {x : List Bool} {c d : ℝ}
    (hc : Cross O T x c) (hd : Cross O T x d) : c = d := by
  have le_of_cross {a b : ℝ} (ha : Cross O T x a) (hb : Cross O T x b) : a ≤ b := by
    by_contra! h
    obtain ⟨p, hbp, hpa⟩ := exists_rat_btwn h
    have hz := (ha p).1 hpa
    rw [(hb p).2 hbp] at hz
    exact zero_ne_one hz
  exact le_antisymm (le_of_cross hc hd) (le_of_cross hd hc)

private lemma completed_eq {O : Query → ℝ} (hS : IsStepReflective O)
    {cr : Code → List Bool → ℝ} (hcr : ∀ T x, Cross O T x (cr T x))
    {T : Code} {x : List Bool}
    (hhalt : outProb O T x true + outProb O T x false = 1) :
    cr T x = outProb O T x true := by
  obtain ⟨c, hlo, hhi, hc⟩ := hS.2 T x
  rw [cross_unique (hcr T x) hc]
  linarith

private lemma policy_value {O : Query → ℝ} (hS : IsStepReflective O)
    {cr : Code → List Bool → ℝ} (hcr : ∀ T x, Cross O T x (cr T x))
    {A : Code} {u : Hist}
    (hhalt : outProb O A (enc u) true + outProb O A (enc u) false = 1) :
    (policyOf O A u 1).toReal = cr A (enc u) := by
  obtain ⟨hf, ht, _⟩ := Paper3.LiteralS2A.reflective_oracle_exists.1 O hS.1 A (enc u)
  have ht' : outProb O A (enc u) true ≤ 1 := by linarith
  rw [completed_eq hS hcr hhalt]
  simp [policyOf, bern, clip, max_eq_right ht, min_eq_right ht', ENNReal.toReal_ofReal ht]

private lemma input_index (u : Hist) : (enc u).length / 2 = u.length := by
  have h : (enc u).length = 2 * u.length := by
    induction u with
    | nil => rfl
    | cons r u ih =>
      simp only [enc, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      change 2 + (enc u).length = _
      rw [ih]
      omega
  omega

private def instruction (A : Code) (t : ℚ) (bits : List Bool) (p : List Bool × List Bool) : ℕ :=
  if p.1.length / 2 < bits.length then
    bif bits.getD (p.1.length / 2) false then 2 else 1
  else if p.2 = [] then
    Encodable.encode (A, p.1, t) + 3
  else
    bif p.2.headD false then 1 else 2

private lemma instruction_primrec (A : Code) (t : ℚ) (bits : List Bool) :
    Primrec (instruction A t bits) := by
  have hj : Primrec (fun p : List Bool × List Bool => p.1.length / 2) :=
    Primrec.nat_div.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 2)
  have hbit : Primrec (fun p : List Bool × List Bool => bits.getD (p.1.length / 2) false) :=
    (Primrec.list_getD false).comp (Primrec.const bits) hj
  have hhead : Primrec (fun p : List Bool × List Bool => p.2.headD false) := by
    apply (Primrec.list_getD false).comp Primrec.snd (Primrec.const 0) |>.of_eq
    rintro ⟨x, _ | ⟨a, σ⟩⟩ <;> rfl
  have hq : Primrec (fun p : List Bool × List Bool => Encodable.encode (A, p.1, t) + 3) :=
    by
      simp only [Encodable.encode_prod_val]
      exact Primrec.nat_add.comp
        (Primrec₂.natPair.comp (Primrec.const (Encodable.encode A))
          (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
            (Primrec.const (Encodable.encode t))))
        (Primrec.const 3)
  exact Primrec.ite (Primrec.nat_lt.comp hj (Primrec.const bits.length))
    (Primrec.cond hbit (Primrec.const 2) (Primrec.const 1))
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const [])) hq
      (Primrec.cond hhead (Primrec.const 1) (Primrec.const 2)))

private lemma program (A : Code) (t : ℚ) (bits : List Bool) :
    ∃ T : Code, ∀ x σ, nodeAt T x σ = decodeNode (instruction A t bits (x, σ)) := by
  let f : ℕ → ℕ := fun n => instruction A t bits ((Encodable.decode n).getD ([], []))
  have hf : Primrec f :=
    (instruction_primrec A t bits).comp
      (Primrec.option_getD.comp Primrec.decode (Primrec.const _))
  obtain ⟨T, hT⟩ := Code.exists_code.mp (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hf))
  refine ⟨T, fun x σ => ?_⟩
  have he : T.eval (Encodable.encode (x, σ)) = Part.some (instruction A t bits (x, σ)) := by
    rw [hT]
    simp [f]
  unfold nodeAt
  rw [he]
  simp

private lemma out_eq_of_eventually {O : Query → ℝ} {T : Code} {x : List Bool} {b : Bool}
    {v : ℝ} (hv : 0 ≤ v) (h1 : hp O T x b 1 [] ≤ v)
    (h2 : ∀ n : ℕ, hp O T x b (n + 2) [] = v) :
    outProb O T x b = v := by
  have hub (n : ℕ) : hp O T x b n [] ≤ v := by
    rcases n with _ | _ | n
    · exact hv
    · exact h1
    · exact (h2 n).le
  have hbounded : BddAbove (Set.range (fun n => hp O T x b n [])) :=
    ⟨v, by rintro _ ⟨n, rfl⟩; exact hub n⟩
  refine le_antisymm (ciSup_le hub) ?_
  rw [← h2 0]
  exact le_ciSup hbounded 2

private lemma replay_prob {O : Query → ℝ} {T : Code} {x : List Bool} {y : Bool}
    (h : nodeAt T x [] = some (.out y)) (b : Bool) :
    outProb O T x b = if y = b then 1 else 0 := by
  cases y <;> cases b <;> apply out_eq_of_eventually <;> simp [hp, h]

private lemma query_prob {O : Query → ℝ} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    {T : Code} {x : List Bool} {q : Query}
    (hq : nodeAt T x [] = some (.query q))
    (ht : nodeAt T x [true] = some (.out false))
    (hf : nodeAt T x [false] = some (.out true)) (b : Bool) :
    outProb O T x b = if b then 1 - O q else O q := by
  cases b
  · apply out_eq_of_eventually (hO q).1
    · simpa [hp, hq] using (hO q).1
    · intro n
      simp [hp, hq, ht, hf]
  · apply out_eq_of_eventually (sub_nonneg.mpr (hO q).2)
    · simpa [hp, hq] using sub_nonneg.mpr (hO q).2
    · intro n
      simp [hp, hq, ht, hf]

private lemma replay_completion {O : Query → ℝ} (hS : IsStepReflective O)
    {cr : Code → List Bool → ℝ} (hcr : ∀ T x, Cross O T x (cr T x))
    {A T : Code} {t : ℚ} {bits x : List Bool}
    (hT : ∀ x σ, nodeAt T x σ = decodeNode (instruction A t bits (x, σ)))
    (hi : x.length / 2 < bits.length) :
    cr T x = if bits.getD (x.length / 2) false then 1 else 0 := by
  have h : nodeAt T x [] = some (.out (bits.getD (x.length / 2) false)) := by
    rw [hT, instruction, ite_eq_left hi]
    cases bits.getD (x.length / 2) false <;> rfl
  have ht := replay_prob (O := O) h true
  have hf := replay_prob (O := O) h false
  have hhalt : outProb O T x true + outProb O T x false = 1 := by
    rw [ht, hf]
    cases bits.getD (x.length / 2) false <;> norm_num
  rw [completed_eq hS hcr hhalt, ht]

private lemma query_completion {O : Query → ℝ} (hS : IsStepReflective O)
    {cr : Code → List Bool → ℝ} (hcr : ∀ T x, Cross O T x (cr T x))
    {A T : Code} {t : ℚ} {bits x : List Bool}
    (hT : ∀ x σ, nodeAt T x σ = decodeNode (instruction A t bits (x, σ)))
    (hi : bits.length ≤ x.length / 2) :
    cr T x = 1 - O (A, x, t) := by
  have hq : nodeAt T x [] = some (.query (A, x, t)) := by
    simp [hT, instruction, not_lt.mpr hi, decodeNode, Encodable.encodek]
  have ht : nodeAt T x [true] = some (.out false) := by
    simp [hT, instruction, not_lt.mpr hi, decodeNode, List.headD]
  have hf : nodeAt T x [false] = some (.out true) := by
    simp [hT, instruction, not_lt.mpr hi, decodeNode, List.headD]
  have hy := query_prob hS.1 hq ht hf true
  have hn := query_prob hS.1 hq ht hf false
  have hhalt : outProb O T x true + outProb O T x false = 1 := by
    simp only [hy, hn, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [completed_eq hS hcr hhalt]
  simpa using hy

end ThresholdMachinesProof

lemma s2h_threshold_machines (O : Query → ℝ) (hS : IsStepReflective O) (cr : Code → List Bool → ℝ) (hcr : ∀ T y, Cross O T y (cr T y)) (A : Code) (hA : ∀ h : Hist, outProb O A (enc h) true + outProb O A (enc h) false = 1) : ∃ M : Hist → ℚ → Code, (∀ (s : Hist) (t : ℚ) (u : Hist) (hu : u.length < s.length) (b : Fin 2), (machKernel cr (M s t)).moveMass u b = if b = (s.get ⟨u.length, hu⟩).2.observation then 1 else 0) ∧ (∀ (s : Hist) (t : ℚ) (u : Hist), s.length ≤ u.length → (policyOf O A u 1).toReal < t → (machKernel cr (M s t)).moveMass u 1 = 1) ∧ (∀ (s : Hist) (t : ℚ) (u : Hist), s.length ≤ u.length → (t : ℝ) < (policyOf O A u 1).toReal → (machKernel cr (M s t)).moveMass u 0 = 1) := by
  classical
  open ThresholdMachinesProof in
  let bits (s : Hist) := s.map fun r => decide (r.2.observation = 1)
  have hprogram (s : Hist) (t : ℚ) := program A t (bits s)
  choose M hM using hprogram
  have hquery (s : Hist) (t : ℚ) (u : Hist) (hu : s.length ≤ u.length) :
      cr (M s t) (enc u) = 1 - O (A, enc u, t) :=
    query_completion hS hcr (hM s t) (by simpa [bits, input_index] using hu)
  refine ⟨M, ?_, ?_, ?_⟩
  · intro s t u hu b
    have hi : (enc u).length / 2 < (bits s).length := by
      simpa [bits, input_index] using hu
    have hm := replay_completion hS hcr (hM s t) hi
    have hbit : (bits s).getD ((enc u).length / 2) false =
        decide ((s.get ⟨u.length, hu⟩).2.observation = 1) := by
      rw [input_index]
      simp [bits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
    rw [hbit] at hm
    change bern (cr (M s t) (enc u)) b = _
    rw [hm]
    generalize (s.get ⟨u.length, hu⟩).2.observation = o
    fin_cases o <;> fin_cases b <;> norm_num [bern, clip]
  · intro s t u hu hlt
    rw [policy_value hS hcr (hA u)] at hlt
    have ho := (hcr A (enc u) t).2 hlt
    change bern (cr (M s t) (enc u)) 1 = 1
    simp [hquery s t u hu, ho, bern, clip]
  · intro s t u hu hlt
    rw [policy_value hS hcr (hA u)] at hlt
    have ho := (hcr A (enc u) t).1 hlt
    change bern (cr (M s t) (enc u)) 0 = 1
    norm_num [hquery s t u hu, ho, bern, clip]

lemma s2h_lit_to_reflective (δ : ℚ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hLB : LitBridge δ) : ReflectiveBridge (δ : ℝ) := by
  obtain ⟨O, -, -, cr, -, A, M, -, hrep, hbel, habv, hopt⟩ := hLB
  let S : ThresholdSemantics (policyOf O A) :=
    { Index := Code
      ζ := zeta cr
      ζ_measure := fun T h => bern_sum (cr T (enc h))
      thr := fun s t => machKernel cr (M s t)
      thr_measure := fun s t h => bern_sum (cr (M s t) (enc h))
      thr_replay := hrep
      thr_below := hbel
      thr_above := habv
      wt := fun s t => LiteralBridgeMP.wt (M s t)
      wt_pos := by
        intro s t
        exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
      dom := by
        intro s t h
        exact le_tsum
          (fun T : Code => LiteralBridgeMP.wt T *
            matchingPenniesGame.historyMass (machKernel cr T) h)
          (M s t) }
  exact ⟨policyOf O A, S, hopt⟩

theorem literal_bridge_of_agent : S2HStatement :=
  by
  show S2FStatement → KFG → ∀ δ : ℚ, 0 ≤ δ → δ < 1 → LitBridge δ ∧ ReflectiveBridge (δ : ℝ)
  intro hS2F hK δ hδ0 hδ1
  obtain ⟨O, hR, hS⟩ := s2h_step_oracle_exists hK
  have hex : ∃ cr : Code → List Bool → ℝ, ∀ T y, Cross O T y (cr T y) := by
    obtain ⟨_, hstep⟩ := hS
    exact ⟨fun T y => Classical.choose (hstep T y), fun T y => (Classical.choose_spec (hstep T y)).2.2⟩
  obtain ⟨cr, hcr⟩ := hex
  obtain ⟨A, hA, hopt⟩ := hS2F δ hδ0 hδ1 O hS cr hcr
  obtain ⟨M, h1, h2, h3⟩ := s2h_threshold_machines O hS cr hcr A hA
  have hLB : LitBridge δ := ⟨O, hR, hS, cr, hcr, A, M, hA, h1, h2, h3, hopt⟩
  exact ⟨hLB, s2h_lit_to_reflective δ hδ0 hδ1 hLB⟩

end Paper3.LiteralS2H
