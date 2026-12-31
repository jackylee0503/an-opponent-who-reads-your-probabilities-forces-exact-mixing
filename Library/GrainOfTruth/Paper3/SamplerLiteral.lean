import Library.GrainOfTruth.Paper3.MovingTarget
import Library.GrainOfTruth.Paper3.LiteralS2A

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open GrainOfTruth.Games.DetCapCollapse
open GrainOfTruth.Games.MovingTarget

namespace Paper3.SamplerLiteral

namespace SameO

/-- Abstract same-oracle sampler algebra for a fixed reflective oracle `O` and the row agent `π`
(WHLT v1 at the pinned hash, LEDGER_0 §§2–5). ONLY closure laws of machine semantics are recorded;
no field mentions optimality, ties of `π`, or any conclusion of Theorem 3.3.
* `Mach`: (codes of) probabilistic `O`-machines with binary output — countable (X4 needs a code).
* `prob M h`: completed output probability `λ̄^O_M(1|h)` in `[0,1]`; `Halts M`: halts a.s. on every
  history (then completion = actual output law, C3/X5).
* X2 `mix`: fair-coin mixture; its law is the average WHEN both branches halt a.s.
* `compl`: output complement.
* X1 `queryNot Z q`: query `O(Z, h, q)` once and output the complement of the answer
  (`λ̄_Z(1|h) > q ⇒` answer `1 ⇒` output `0`; `< q ⇒` output `1`; at `= q` unconstrained); proper.
* X6 `hardcode s M`: replay the columns of `s` for `|u| < |s|`, then run `M`.
* `fixInput h M`: ignore the input and run `M` on the hard-coded history `h`.
* D11 `agent`: the same-`O` machine `T_π` with `λ^O_{T_π}(1|h) = π(1|h)` at EVERY history.
* X4/X5 + C3: the completed universal prior `ζ` has measure components and dominates the column
  kernel of every a.s.-halting machine with a positive constant. -/
structure SamplerAlgebra (π : Policy (Fin 2) (Fin 2)) where
  Mach : Type
  mach_countable : Countable Mach
  prob : Mach → History (Fin 2) (Fin 2) → ℝ
  prob_nonneg : ∀ M h, 0 ≤ prob M h
  prob_le_one : ∀ M h, prob M h ≤ 1
  Halts : Mach → Prop
  mix : Mach → Mach → Mach
  mix_halts : ∀ M N, Halts M → Halts N → Halts (mix M N)
  mix_prob : ∀ M N, Halts M → Halts N → ∀ h, prob (mix M N) h = (prob M h + prob N h) / 2
  compl : Mach → Mach
  compl_halts : ∀ M, Halts M → Halts (compl M)
  compl_prob : ∀ M, Halts M → ∀ h, prob (compl M) h = 1 - prob M h
  queryNot : Mach → ℚ → Mach
  queryNot_halts : ∀ Z q, Halts (queryNot Z q)
  queryNot_gt : ∀ Z (q : ℚ) h, (q : ℝ) < prob Z h → prob (queryNot Z q) h = 0
  queryNot_lt : ∀ Z (q : ℚ) h, prob Z h < q → prob (queryNot Z q) h = 1
  hardcode : History (Fin 2) (Fin 2) → Mach → Mach
  hardcode_halts : ∀ s M, Halts M → Halts (hardcode s M)
  hardcode_replay : ∀ (s : History (Fin 2) (Fin 2)) M (u : History (Fin 2) (Fin 2))
    (hu : u.length < s.length),
    prob (hardcode s M) u = if (s.get ⟨u.length, hu⟩).2.observation = 1 then 1 else 0
  hardcode_after : ∀ (s : History (Fin 2) (Fin 2)) M (u : History (Fin 2) (Fin 2)),
    s.length ≤ u.length → prob (hardcode s M) u = prob M u
  fixInput : History (Fin 2) (Fin 2) → Mach → Mach
  fixInput_halts : ∀ h M, Halts M → Halts (fixInput h M)
  fixInput_prob : ∀ h M u, prob (fixInput h M) u = prob M h
  agent : Mach
  agent_halts : Halts agent
  agent_prob : ∀ h, prob agent h = (π h 1).toReal
  Index : Type
  ζ : FiniteSemimeasurePrior 2 2 Index
  ζ_measure : ∀ i, IsMeasureKernel (ζ.kernel i)
  colKernel : Mach → FiniteOpponentSemimeasure 2 2
  colKernel_one : ∀ M h, Halts M → (colKernel M).moveMass h 1 = ENNReal.ofReal (prob M h)
  colKernel_zero : ∀ M h, Halts M → (colKernel M).moveMass h 0 = ENNReal.ofReal (1 - prob M h)
  dom : ∀ M, Halts M → ∃ w : ℝ≥0∞, 0 < w ∧ ∀ h,
    w * matchingPenniesGame.historyMass (colKernel M) h ≤ matchingPenniesGame.evidence ζ h

/-- Global exact optimality of `π` under the algebra's prior (X3 / WHLT Thm 18). -/
def Optimal {π : Policy (Fin 2) (Fin 2)} (S : SamplerAlgebra π) (δ : ℝ) : Prop :=
  ∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
    0 < matchingPenniesGame.evidence S.ζ h →
    matchingPenniesGame.normalizedValue S.ζ ρ δ h ≤ matchingPenniesGame.normalizedValue S.ζ π δ h

/-- `s` is reward-consistent (valid as a hard-coded prefix). -/
def Valid (s : History (Fin 2) (Fin 2)) : Prop :=
  matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp s (fun _ => (0 : Fin 2)))) s = 1

/-- Interior constants samplable by an a.s.-halting same-`O` machine. -/
def SO {π : Policy (Fin 2) (Fin 2)} (S : SamplerAlgebra π) : Set ℝ :=
  {c | 0 < c ∧ c < 1 ∧ ∃ M, S.Halts M ∧ ∀ h, S.prob M h = c}

end SameO

open SameO


open Paper3.LiteralS2A.LiteralOracle
open Nat.Partrec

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


/-- `TLIT` (Paper 3 continuation, non-vacuity of T at the same-O sampler level). Assuming only KFG, for
every rational `0 ≤ δ < 1` there is a row policy `π` and a same-`O` sampler algebra `S` for `π` under which
`π` is globally exactly optimal (`Optimal S δ`) — so the TSAMP/TEPS hypotheses are jointly satisfiable —
and the instance is the LITERAL one: `π = π_A` for an agent machine `A` of a step reflective oracle `O`
with completion `cr`, and `S.ζ` has the same evidence as the literal universal prior `ζ^O` on every
history. -/
def TLitStatement : Prop :=
  S2FStatement → KFG → ∀ δ : ℚ, 0 ≤ δ → δ < 1 →
    ∃ (O : Query → ℝ) (cr : Code → List Bool → ℝ) (A : Code),
      IsStepReflective O ∧ (∀ T y, Cross O T y (cr T y)) ∧
      ∃ S : SamplerAlgebra (policyOf O A), Optimal S (δ : ℝ) ∧
        ∀ h : Hist, matchingPenniesGame.evidence S.ζ h = matchingPenniesGame.evidence (zeta cr) h

namespace StepOracleProof

open Set

private abbrev Oracle := Query → ℝ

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

private abbrev Input := Code × List Bool
private abbrev Point := (Query ⊕ Input) → ℝ

private def cube : Set Point := pi univ (fun _ => Icc 0 1)

private def oracle (z : Point) : Oracle := fun q => z (Sum.inl q)
private def crossing (z : Point) (i : Input) : ℝ := z (Sum.inr i)

private def queryResponse (z w : Point) (q : Query) : Prop :=
  ((q.2.2 : ℝ) < crossing z (q.1, q.2.1) → oracle w q = 1) ∧
  (crossing z (q.1, q.2.1) < (q.2.2 : ℝ) → oracle w q = 0)

private def completionResponse (z w : Point) (i : Input) (n : ℕ) : Prop :=
  crossing w i ∈ Icc (hp (oracle z) i.1 i.2 true n [])
    (1 - hp (oracle z) i.1 i.2 false n [])

private def response (z : Point) : Set Point :=
  {w | w ∈ cube ∧ (∀ q, queryResponse z w q) ∧ (∀ i n, completionResponse z w i n)}

private lemma response_nonempty {z : Point} (hz : z ∈ cube) : (response z).Nonempty := by
  classical
  have hO (q : Query) : 0 ≤ oracle z q ∧ oracle z q ≤ 1 := hz _ (mem_univ _)
  have hle (i : Input) (b : Bool) (n : ℕ) :
      hp (oracle z) i.1 i.2 b n [] ≤ outProb (oracle z) i.1 i.2 b := by
    exact le_ciSup (f := fun m => hp (oracle z) i.1 i.2 b m []) (by
      use 1
      rintro _ ⟨m, rfl⟩
      obtain ⟨hn, hs⟩ := hp_bounds hO i.1 i.2 m []
      cases b
      · exact (le_add_of_nonneg_right (hn true)).trans hs
      · exact (le_add_of_nonneg_left (hn false)).trans hs) n
  have hout (i : Input) := Paper3.LiteralS2A.reflective_oracle_exists.1
    (oracle z) hO i.1 i.2
  let w : Point := Sum.elim
    (fun q : Query => if (q.2.2 : ℝ) < crossing z (q.1, q.2.1) then 1 else 0)
    (fun i : Input => outProb (oracle z) i.1 i.2 true)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro j _
    cases j with
    | inl q =>
      change (if (q.2.2 : ℝ) < crossing z (q.1, q.2.1) then (1 : ℝ) else 0) ∈ Icc 0 1
      split <;> simp [zero_le_one]
    | inr i =>
      obtain ⟨hf, ht, hs⟩ := hout i
      exact ⟨ht, by change outProb (oracle z) i.1 i.2 true ≤ 1; linarith⟩
  · intro q
    exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right (not_lt_of_ge h.le)⟩
  · intro i n
    exact ⟨hle i true n, by
      change outProb (oracle z) i.1 i.2 true ≤ 1 - hp (oracle z) i.1 i.2 false n []
      linarith [(hout i).2.2, hle i false n]⟩

private lemma cube_convex : Convex ℝ cube :=
  convex_pi (fun _ _ => convex_Icc 0 1)

private lemma response_convex (z : Point) : Convex ℝ (response z) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨huK, huq, huc⟩ := hu
  obtain ⟨hvK, hvq, hvc⟩ := hv
  refine ⟨cube_convex huK hvK ha hb hab, ?_, ?_⟩
  · intro q
    refine ⟨fun h => ?_, fun h => ?_⟩
    · change a * oracle u q + b * oracle v q = 1
      simpa [(huq q).1 h, (hvq q).1 h] using hab
    · change a * oracle u q + b * oracle v q = 0
      simp [(huq q).2 h, (hvq q).2 h]
  · intro i n
    exact convex_Icc _ _ (huc i n) (hvc i n) ha hb hab

private lemma continuous_oracle : Continuous oracle :=
  continuous_pi fun q => continuous_apply (Sum.inl q)

private lemma response_graph_closed :
    IsClosed {p : Point × Point | p.1 ∈ cube ∧ p.2 ∈ response p.1} := by
  have hcube : IsClosed cube := isClosed_set_pi (fun _ _ => isClosed_Icc)
  have hquery (q : Query) : IsClosed {p : Point × Point | queryResponse p.1 p.2 q} := by
    have hc : Continuous (fun p : Point × Point => crossing p.1 (q.1, q.2.1)) :=
      (continuous_apply (Sum.inr (q.1, q.2.1))).comp continuous_fst
    have hq : Continuous (fun p : Point × Point => oracle p.2 q) :=
      (continuous_apply (Sum.inl q)).comp continuous_snd
    have h₁ := (isClosed_le hc (continuous_const (y := (q.2.2 : ℝ)))).union
      (isClosed_eq hq (continuous_const (y := (1 : ℝ))))
    have h₀ := (isClosed_le (continuous_const (y := (q.2.2 : ℝ))) hc).union
      (isClosed_eq hq (continuous_const (y := (0 : ℝ))))
    convert h₁.inter h₀ using 1
    ext p
    simp only [mem_ofPred_eq, queryResponse, mem_inter_iff, mem_union, ← not_lt, imp_iff_not_or]
  have hcompletion (i : Input) (n : ℕ) :
      IsClosed {p : Point × Point | completionResponse p.1 p.2 i n} := by
    have hc : Continuous (fun p : Point × Point => crossing p.2 i) :=
      (continuous_apply (Sum.inr i)).comp continuous_snd
    have hh (b : Bool) :
        Continuous (fun p : Point × Point => hp (oracle p.1) i.1 i.2 b n []) :=
      (continuous_hp i.1 i.2 b n []).comp (continuous_oracle.comp continuous_fst)
    exact (isClosed_le (hh true) hc).inter (isClosed_le hc (continuous_const.sub (hh false)))
  convert (hcube.preimage continuous_fst).inter ((hcube.preimage continuous_snd).inter
    ((isClosed_iInter hquery).inter (isClosed_iInter fun i => isClosed_iInter (hcompletion i))))
    using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, response]

theorem exists_step_oracle (fixedPoint : KFG) : ∃ O : Query → ℝ, IsStepReflective O := by
  have hcompact : IsCompact cube := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hnonempty : cube.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨z, hz, hresp⟩ := fixedPoint Point cube hcompact cube_convex hnonempty response
    (fun z hz => ⟨response_nonempty hz, response_convex z, fun _ hw => hw.1⟩)
    response_graph_closed
  obtain ⟨_, hq, hc⟩ := hresp
  refine ⟨oracle z, fun q => hz _ (mem_univ _), fun T x => ⟨crossing z (T, x), ?_, ?_, ?_⟩⟩
  · exact ciSup_le (fun n => (hc (T, x) n).1)
  · have hf : outProb (oracle z) T x false ≤ 1 - crossing z (T, x) :=
      ciSup_le fun n => by
        have hn := (hc (T, x) n).2
        change crossing z (T, x) ≤ 1 - hp (oracle z) T x false n [] at hn
        linarith only [hn]
    linarith only [hf]
  · exact fun p => hq (T, x, p)

end StepOracleProof

lemma tlit_step_oracle : KFG → ∃ O : Query → ℝ, IsStepReflective O :=
  StepOracleProof.exists_step_oracle

lemma tlit_crossing (O : Query → ℝ) (hO : IsStepReflective O) : ∃ cr : Code → List Bool → ℝ, ∀ T y, Cross O T y (cr T y) := by
  refine ⟨fun T y => Classical.choose (hO.2 T y), ?_⟩
  intro T y
  exact (Classical.choose_spec (hO.2 T y)).2.2

namespace SamplerProof

open Set Filter
open scoped Topology

private abbrev Oracle := Query → ℝ

private lemma crossing_unique {O T x c c'} (hc : Cross O T x c) (hc' : Cross O T x c') :
    c = c' := by
  have rule {a b} (ha : Cross O T x a) (hb : Cross O T x b) : a ≤ b := by
    by_contra! h
    obtain ⟨p, hp, hp'⟩ := exists_rat_btwn h
    have := (ha p).1 hp'
    have := (hb p).2 hp
    linarith
  exact le_antisymm (rule hc hc') (rule hc' hc)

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

-- Euclidean iteration with a fuel bound given by the first argument.
private def gcdStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = 0 then p else (p.2 % p.1, p.1)

private def gcdLoop (s : ℕ × ℕ) (n : ℕ) : ℕ × ℕ :=
  Nat.rec s (fun _ p => gcdStep p) n

private lemma gcdLoop_correct (n : ℕ) (s : ℕ × ℕ) (h : s.1 ≤ n) :
    (gcdLoop s n).2 = s.1.gcd s.2 := by
  induction n generalizing s with
  | zero =>
    have hz : s.1 = 0 := by omega
    simp [gcdLoop, hz]
  | succ n ih =>
    have step (s : ℕ × ℕ) :
        gcdLoop s (n + 1) = gcdLoop (if s.1 = 0 then s else (s.2 % s.1, s.1)) n := by
      generalize n = k
      induction k with
      | zero => rfl
      | succ k hk =>
        exact congrArg gcdStep hk
    rw [step]
    by_cases hz : s.1 = 0
    · simp [hz, ih s (by omega)]
    · simp only [ite_eq_right hz]
      rw [ih _ (by have := Nat.mod_lt s.2 (Nat.pos_of_ne_zero hz); omega)]
      exact (Nat.gcd_rec _ _).symm

private lemma gcd_primrec : Primrec₂ Nat.gcd := by
  have hs : Primrec (fun p : ℕ × ℕ => if p.1 = 0 then p else (p.2 % p.1, p.1)) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.id
      ((Primrec.nat_mod.comp Primrec.snd Primrec.fst).pair Primrec.fst)
  have hl : Primrec (fun p : ℕ × ℕ => gcdLoop p p.1) :=
    Primrec.nat_rec' Primrec.fst Primrec.id
      (h := fun _ p => gcdStep p.2) (hs.comp (Primrec.snd.comp Primrec.snd)).to₂
  exact ((Primrec.snd.comp hl).of_eq fun p => gcdLoop_correct _ p le_rfl).to₂

private def queryCode (T : Code) (x : List Bool) (a d : ℕ) : ℕ :=
  Encodable.encode ((T, x, mkRat (a : ℤ) d) : Query) + 3

private lemma queryCode_primrec (T : Code) :
    Primrec (fun p : List Bool × ℕ × ℕ => queryCode T p.1 p.2.1 p.2.2) := by
  have ha : Primrec (fun p : List Bool × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hd : Primrec (fun p : List Bool × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hg := gcd_primrec.comp ha hd
  have hn := Primrec.nat_div.comp ha hg
  have hden := Primrec.nat_div.comp hd hg
  have hc : Primrec (fun p : List Bool × ℕ × ℕ =>
      Nat.pair (Encodable.encode T) (Nat.pair (Encodable.encode p.1)
        (Nat.pair (2 * (p.2.1 / p.2.1.gcd p.2.2)) (p.2.2 / p.2.1.gcd p.2.2))) + 3) :=
    Primrec.nat_add.comp
      (Primrec₂.natPair.comp (Primrec.const (Encodable.encode T))
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec₂.natPair.comp (Primrec.nat_mul.comp (Primrec.const 2) hn) hden)))
      (Primrec.const 3)
  refine (Primrec.ite (Primrec.eq.comp hd (Primrec.const 0))
    (Primrec.nat_add.comp
      (Primrec₂.natPair.comp (Primrec.const (Encodable.encode T))
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.const (Encodable.encode (0 : ℚ))))) (Primrec.const 3)) hc).of_eq ?_
  rintro ⟨x, a, d⟩
  by_cases h : d = 0
  · subst d
    rfl
  · have hh : ¬ (x, a, d).2.2 = 0 := h
    rw [ite_eq_right hh]
    unfold queryCode
    congr 1
    change _ = Nat.pair (Encodable.encode T) (Nat.pair (Encodable.encode x)
      (Nat.pair (Encodable.encode (mkRat (a : ℤ) d).num) (mkRat (a : ℤ) d).den))
    rw [← Rat.normalize_eq_mkRat h, Rat.num_normalize, Rat.den_normalize]
    simp only [Int.natAbs_natCast, ← Int.natCast_ediv]
    rfl

-- The two query phases retain the interval. The coin phase selects its child.
private abbrev State := ℕ × Bool × ℕ × ℕ

private def update (s : State) (bit : Bool) : State :=
  if s.1 = 0 then (1, bit, s.2.2) else
  if s.1 = 1 then (2, bit, s.2.2) else
    (0, false, 2 * s.2.2.1 + (bif bit then 1 else 0), 2 * s.2.2.2)

private lemma update_primrec : Primrec₂ update := by
  let phase : State × Bool → ℕ := fun p => p.1.1
  let interval : State × Bool → ℕ × ℕ := fun p => p.1.2.2
  have hphase : Primrec phase := Primrec.fst.comp Primrec.fst
  have hi : Primrec interval := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hleft := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp hi)
  have hright := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp hi)
  have hbit : Primrec (fun p : State × Bool => bif p.2 then 1 else (0 : ℕ)) :=
    Primrec.cond Primrec.snd (Primrec.const 1) (Primrec.const 0)
  exact (Primrec.ite (Primrec.eq.comp hphase (Primrec.const 0))
    ((Primrec.const 1).pair (Primrec.snd.pair hi))
    (Primrec.ite (Primrec.eq.comp hphase (Primrec.const 1))
      ((Primrec.const 2).pair (Primrec.snd.pair hi))
      ((Primrec.const 0).pair ((Primrec.const false).pair
        ((Primrec.nat_add.comp hleft hbit).pair hright))))).to₂

private def state (σ : List Bool) : State := σ.foldl update (0, false, 0, 1)

private lemma state_primrec : Primrec state :=
  Primrec.list_foldl (h := fun _ p => update p.1 p.2) Primrec.id
    (Primrec.const _) (show Primrec₂ (fun (_ : List Bool) (p : State × Bool) => update p.1 p.2) from
      ((show Primrec (fun p : State × Bool => update p.1 p.2) from update_primrec).comp
        Primrec.snd).to₂)

private def instruction (T : Code) (p : List Bool × State) : ℕ :=
  if p.2.1 = 0 then queryCode T p.1 (p.2.2.2.1 + 1) p.2.2.2.2
  else if p.2.1 = 1 then
    bif p.2.2.1 then 2 else queryCode T p.1 p.2.2.2.1 p.2.2.2.2
  else bif p.2.2.1 then 0 else 1

private lemma lower_instruction_primrec (T : Code) :
    Primrec (fun p : List Bool × State => queryCode T p.1 p.2.2.2.1 p.2.2.2.2) := by
  have h : Primrec (fun p : List Bool × State => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hl := (queryCode_primrec T).comp (Primrec.fst.pair h)
  exact hl.of_eq fun p => rfl

private lemma instruction_primrec (T : Code) : Primrec (instruction T) := by
  have hphase : Primrec (fun p : List Bool × State => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hrest : Primrec (fun p : List Bool × State => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hbit : Primrec (fun p : List Bool × State => p.2.2.1) := Primrec.fst.comp hrest
  have hi : Primrec (fun p : List Bool × State => p.2.2.2) := Primrec.snd.comp hrest
  have hn : Primrec (fun p : List Bool × State => p.2.2.2.1) := Primrec.fst.comp hi
  have hd : Primrec (fun p : List Bool × State => p.2.2.2.2) := Primrec.snd.comp hi
  have hu : Primrec (fun p : List Bool × State =>
      queryCode T p.1 (p.2.2.2.1 + 1) p.2.2.2.2) :=
    (queryCode_primrec T).comp (Primrec.fst.pair ((Primrec.succ.comp hn).pair hd))
  have hl := lower_instruction_primrec T
  have hy : Primrec (fun p : List Bool × State =>
      bif p.2.2.1 then 2 else queryCode T p.1 p.2.2.2.1 p.2.2.2.2) :=
    Primrec.cond hbit (Primrec.const 2) hl
  have hz : Primrec (fun p : List Bool × State => bif p.2.2.1 then 0 else (1 : ℕ)) :=
    Primrec.cond hbit (Primrec.const 0) (Primrec.const 1)
  unfold instruction
  apply Primrec.ite (Primrec.eq.comp hphase (Primrec.const 0)) hu
  exact Primrec.ite (Primrec.eq.comp hphase (Primrec.const 1)) hy hz

private lemma compile (g : List Bool × List Bool → ℕ) (hg : Primrec g) :
    ∃ S : Code, ∀ x σ, nodeAt S x σ = decodeNode (g (x, σ)) := by
  let f : ℕ → ℕ := fun n => g ((Encodable.decode n).getD ([], []))
  have hf : Primrec f :=
    hg.comp (Primrec.option_getD.comp Primrec.decode (Primrec.const _))
  obtain ⟨S, hS⟩ := Code.exists_code.mp (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hf))
  refine ⟨S, fun x σ => ?_⟩
  have he : S.eval (Encodable.encode (x, σ)) = Part.some (g (x, σ)) := by
    rw [hS]
    change Part.some (g ((Encodable.decode (Encodable.encode (x, σ))).getD ([], []))) = _
    rw [Encodable.encodek]
    rfl
  unfold nodeAt
  rw [he]
  simp

private def sampler (T : Code) (p : List Bool × List Bool) : ℕ :=
  instruction T (p.1, state p.2)

private lemma sampler_primrec (T : Code) : Primrec (sampler T) :=
  (instruction_primrec T).comp (Primrec.fst.pair (state_primrec.comp Primrec.snd))

private noncomputable def samplerCode (T : Code) : Code :=
  Classical.choose (compile (sampler T) (sampler_primrec T))

private lemma sampler_node (T : Code) (x σ : List Bool) :
    nodeAt (samplerCode T) x σ = decodeNode (sampler T (x, σ)) :=
  Classical.choose_spec (compile (sampler T) (sampler_primrec T)) x σ

private def child (σ : List Bool) (bit : Bool) : List Bool :=
  ((σ ++ [false]) ++ [true]) ++ [bit]

private lemma state_append (σ : List Bool) (bit : Bool) :
    state (σ ++ [bit]) = update (state σ) bit := by
  simp [state, List.foldl_append]

private lemma child_state {σ : List Bool} {a d : ℕ} (h : state σ = (0, false, a, d))
    (bit : Bool) :
    state (child σ bit) = (0, false, 2 * a + (bif bit then 1 else 0), 2 * d) := by
  rw [child, state_append, state_append, state_append, h]
  rfl

private lemma query_decode (T : Code) (x : List Bool) (a d : ℕ) :
    decodeNode (queryCode T x a d) = some (.query (T, x, mkRat (a : ℤ) d)) := by
  unfold queryCode
  simp only [decodeNode, Encodable.encodek, Option.map_some]

private def pay (b result : Bool) : ℝ := if result = b then 1 else 0

private def lower (T : Code) (x : List Bool) (a d : ℕ) : Query := (T, x, mkRat (a : ℤ) d)
private def upper (T : Code) (x : List Bool) (a d : ℕ) : Query := lower T x (a + 1) d

private noncomputable def mix (u v : ℝ) (b : Bool) (h : ℝ) : ℝ :=
  u * pay b true + (1 - u) * (v * h + (1 - v) * pay b false)

private lemma hp_round {O : Oracle} {S T : Code}
    (hS : ∀ x σ, nodeAt S x σ = decodeNode (instruction T (x, state σ)))
    {σ : List Bool} {a d : ℕ} (hs : state σ = (0, false, a, d))
    (x : List Bool) (b : Bool) (n : ℕ) :
    hp O S x b (n + 3) σ =
      mix (O (upper T x a d)) (O (lower T x a d)) b
        ((hp O S x b n (child σ false) + hp O S x b n (child σ true)) / 2) := by
  have hb : nodeAt S x σ = some (.query (upper T x a d)) := by
    rw [hS, hs]
    simpa only [instruction, Prod.fst, Prod.snd, ite_true, upper, lower] using query_decode T x (a + 1) d
  have ht : nodeAt S x (σ ++ [true]) = some (.out true) := by
    rw [hS, state_append, hs]
    rfl
  have ha : nodeAt S x (σ ++ [false]) = some (.query (lower T x a d)) := by
    rw [hS, state_append, hs]
    simpa only [instruction, update, Prod.fst, Prod.snd, ite_true, Nat.reduceEqDiff,
      ite_false, Bool.cond_false, lower] using query_decode T x a d
  have hf : nodeAt S x ((σ ++ [false]) ++ [false]) = some (.out false) := by
    rw [hS, state_append, state_append, hs]
    rfl
  have hc : nodeAt S x ((σ ++ [false]) ++ [true]) = some .coin := by
    rw [hS, state_append, state_append, hs]
    rfl
  simp only [child, hp, hb, ht, ha, hc, hf, mix, pay]

private noncomputable def clip (z : ℝ) : ℝ := max 0 (min 1 z)

private noncomputable def value (b : Bool) (z : ℝ) : ℝ :=
  bif b then clip z else 1 - clip z

private lemma clip_bounds (z : ℝ) : 0 ≤ clip z ∧ clip z ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clip_zero {z : ℝ} (h : z ≤ 0) : clip z = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

private lemma clip_one {z : ℝ} (h : 1 ≤ z) : clip z = 1 := by
  rw [clip, min_eq_left h, max_eq_right zero_le_one]

private lemma clip_in {z : ℝ} (h₀ : 0 ≤ z) (h₁ : z ≤ 1) : clip z = z := by
  rw [clip, min_eq_right h₁, max_eq_right h₀]

private lemma value_bounds (b : Bool) (z : ℝ) : 0 ≤ value b z ∧ value b z ≤ 1 := by
  obtain ⟨hl, hu⟩ := clip_bounds z
  cases b <;> simp only [value, Bool.cond_false, Bool.cond_true] <;> constructor <;> linarith

private lemma value_zero (b : Bool) {z : ℝ} (h : z ≤ 0) : value b z = pay b false := by
  cases b <;> simp [value, pay, clip_zero h]

private lemma value_one (b : Bool) {z : ℝ} (h : 1 ≤ z) : value b z = pay b true := by
  cases b <;> simp [value, pay, clip_one h]

private lemma clip_split (z : ℝ) : (clip (2 * z) + clip (2 * z - 1)) / 2 = clip z := by
  by_cases h₀ : z ≤ 0
  · rw [clip_zero h₀, clip_zero (z := 2 * z) (by linarith),
      clip_zero (z := 2 * z - 1) (by linarith)]
    norm_num
  by_cases h₁ : 1 ≤ z
  · rw [clip_one h₁, clip_one (z := 2 * z) (by linarith),
      clip_one (z := 2 * z - 1) (by linarith)]
    norm_num
  rw [clip_in (by linarith : 0 ≤ z) (by linarith : z ≤ 1)]
  by_cases hm : z ≤ 1 / 2
  · rw [clip_in (z := 2 * z) (by linarith) (by linarith),
      clip_zero (z := 2 * z - 1) (by linarith)]
    ring
  · rw [clip_one (z := 2 * z) (by linarith),
      clip_in (z := 2 * z - 1) (by linarith) (by linarith)]
    ring

private lemma value_split (b : Bool) (z : ℝ) :
    (value b (2 * z) + value b (2 * z - 1)) / 2 = value b z := by
  have h := clip_split z
  cases b <;> simp only [value, Bool.cond_false, Bool.cond_true] <;> linarith

-- The only freedom at an endpoint is to continue or return the endpoint's output.
private lemma mix_value (b : Bool) {z u v : ℝ}
    (hu₀ : z < 1 → u = 0) (hu₁ : 1 < z → u = 1)
    (hv₀ : z < 0 → v = 0) (hv₁ : 0 < z → v = 1) :
    mix u v b (value b z) = value b z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · simp [mix, hu₀ (by linarith), hv₀ hz, value_zero b hz.le]
  · rw [hu₀ (by norm_num), value_zero b le_rfl]
    unfold mix
    ring
  rcases lt_trichotomy z 1 with h | rfl | h
  · simp [mix, hu₀ h, hv₁ hz]
  · rw [hv₁ (by norm_num), value_one b le_rfl]
    unfold mix
    ring
  · simp [mix, hu₁ h, value_one b h.le]

-- An interior point contributes two units. An endpoint contributes one.
private noncomputable def weight (z : ℝ) : ℝ :=
  if z < 0 ∨ 1 < z then 0 else if z = 0 ∨ z = 1 then 1 else 2

private lemma weight_split (z : ℝ) :
    weight (2 * z) + weight (2 * z - 1) ≤ weight z := by
  unfold weight
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ <;> norm_num at * <;>
    rcases lt_trichotomy z 0 with hz | hz | hz <;>
    rcases lt_trichotomy z (1 / 2) with hm | hm | hm <;>
    rcases lt_trichotomy z 1 with ht | ht | ht <;>
    (exfalso; grind)

private lemma weight_le (z : ℝ) : weight z ≤ 2 := by
  unfold weight
  split_ifs <;> norm_num

private lemma weight_ge {z : ℝ} (h₀ : 0 ≤ z) (h₁ : z ≤ 1) : 1 ≤ weight z := by
  unfold weight
  rw [ite_eq_right (not_or.mpr ⟨not_lt.mpr h₀, not_lt.mpr h₁⟩)]
  split_ifs <;> norm_num

private noncomputable def position (a d : ℕ) (c : ℝ) : ℝ := d * c - a

private lemma position_child (a d : ℕ) (c : ℝ) (bit : Bool) :
    position (2 * a + (bif bit then 1 else 0)) (2 * d) c =
      2 * position a d c - (bif bit then 1 else 0) := by
  cases bit <;> simp only [Bool.cond_false, Bool.cond_true, position] <;> push_cast <;> ring

private lemma cast_endpoint (a : ℕ) {d : ℕ} (hd : 0 < d) :
    ((mkRat (a : ℤ) d : ℚ) : ℝ) = (a : ℝ) / d := by
  rw [Rat.cast_mkRat_of_ne_zero _ (by exact_mod_cast hd.ne')]
  simp

private lemma crossing_endpoints {O T x c} (hc : Cross O T x c)
    (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (position a d c < 1 → O (upper T x a d) = 0) ∧
    (1 < position a d c → O (upper T x a d) = 1) ∧
    (position a d c < 0 → O (lower T x a d) = 0) ∧
    (0 < position a d c → O (lower T x a d) = 1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨fun h => (hc _).2 ?_, fun h => (hc _).1 ?_,
    fun h => (hc _).2 ?_, fun h => (hc _).1 ?_⟩
  all_goals
    rw [cast_endpoint _ hd]
    try simp only [Nat.cast_add, Nat.cast_one]
    first | apply (lt_div_iff₀ hd').2 | apply (div_lt_iff₀ hd').2
    unfold position at h
    linarith

private lemma mix_sub (u v : ℝ) (b : Bool) (x y : ℝ) :
    mix u v b x - mix u v b y = (1 - u) * v * (x - y) := by
  unfold mix
  ring

private lemma sampler_error {O : Oracle} {S T : Code}
    (hO : ∀ q : Query, 0 ≤ O q ∧ O q ≤ 1)
    (hS : ∀ x σ, nodeAt S x σ = decodeNode (instruction T (x, state σ)))
    {x : List Bool} {c : ℝ} (hc : Cross O T x c)
    (b : Bool) (j : ℕ) {σ : List Bool} {a d : ℕ}
    (hs : state σ = (0, false, a, d)) (hd : 0 < d) :
    0 ≤ value b (position a d c) - hp O S x b (3 * (j + 1)) σ ∧
      value b (position a d c) - hp O S x b (3 * (j + 1)) σ ≤
        weight (position a d c) * (1 / 2 : ℝ) ^ j := by
  induction j generalizing σ a d with
  | zero =>
    let z := position a d c
    let u := O (upper T x a d)
    let v := O (lower T x a d)
    obtain ⟨hu₀, hu₁, hv₀, hv₁⟩ := crossing_endpoints hc a hd
    have hu := hO (upper T x a d)
    have hv := hO (lower T x a d)
    have hr := hp_round (O := O) hS hs x b 0
    change hp O S x b 3 σ = _ at hr
    rw [hr]
    simp only [hp, zero_add, zero_div, pow_zero, mul_one]
    change 0 ≤ value b z - mix u v b 0 ∧ value b z - mix u v b 0 ≤ weight z
    have he : value b z - mix u v b 0 = (1 - u) * v * value b z := by
      conv_lhs => rw [← mix_value b hu₀ hu₁ hv₀ hv₁]
      rw [mix_sub, sub_zero]
    have hn := mul_nonneg (sub_nonneg.mpr hu.2) hv.1
    refine ⟨he ▸ mul_nonneg hn (value_bounds b z).1, ?_⟩
    by_cases h₀ : z < 0
    · have h := hv₀ h₀
      change v = 0 at h
      rw [he, h]
      simp [weight, h₀]
    by_cases h₁ : 1 < z
    · have h := hu₁ h₁
      change u = 1 at h
      rw [he, h]
      simp [weight, h₁]
    have hk : (1 - u) * v ≤ 1 :=
      (mul_le_of_le_one_left hv.1 (sub_le_self 1 hu.1)).trans hv.2
    rw [he]
    exact (mul_le_of_le_one_left (value_bounds b z).1 hk).trans
      ((value_bounds b z).2.trans (weight_ge (not_lt.mp h₀) (not_lt.mp h₁)))
  | succ j ih =>
    let z := position a d c
    let u := O (upper T x a d)
    let v := O (lower T x a d)
    obtain ⟨hu₀, hu₁, hv₀, hv₁⟩ := crossing_endpoints hc a hd
    have hu := hO (upper T x a d)
    have hv := hO (lower T x a d)
    have hd' : 0 < 2 * d := by omega
    have hl := ih (child_state hs false) hd'
    have hh := ih (child_state hs true) hd'
    rw [position_child] at hl hh
    simp only [Bool.cond_false, Bool.cond_true, sub_zero] at hl hh
    let l := hp O S x b (3 * (j + 1)) (child σ false)
    let r := hp O S x b (3 * (j + 1)) (child σ true)
    change 0 ≤ value b (2 * z) - l ∧
      value b (2 * z) - l ≤ weight (2 * z) * (1 / 2 : ℝ) ^ j at hl
    change 0 ≤ value b (2 * z - 1) - r ∧
      value b (2 * z - 1) - r ≤ weight (2 * z - 1) * (1 / 2 : ℝ) ^ j at hh
    rw [show 3 * (j + 1 + 1) = 3 * (j + 1) + 3 by omega, hp_round hS hs]
    change 0 ≤ value b z - mix u v b ((l + r) / 2) ∧
      value b z - mix u v b ((l + r) / 2) ≤ weight z * (1 / 2 : ℝ) ^ (j + 1)
    let err := ((value b (2 * z) - l) + (value b (2 * z - 1) - r)) / 2
    have he : value b z - mix u v b ((l + r) / 2) = (1 - u) * v * err := by
      conv_lhs => rw [← mix_value b hu₀ hu₁ hv₀ hv₁]
      rw [mix_sub]
      congr 1
      rw [← value_split b z]
      dsimp only [err]
      ring
    have hn : 0 ≤ err := div_nonneg (add_nonneg hl.1 hh.1) (by norm_num)
    have hk : (1 - u) * v ≤ 1 :=
      (mul_le_of_le_one_left hv.1 (sub_le_self 1 hu.1)).trans hv.2
    rw [he]
    refine ⟨mul_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) hv.1) hn,
      (mul_le_of_le_one_left hn hk).trans ?_⟩
    have hsplit := mul_le_mul_of_nonneg_right (weight_split z)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j)
    rw [pow_succ]
    dsimp only [err]
    linarith only [hl.2, hh.2, hsplit]

private lemma sampled {O : Oracle} {S T : Code}
    (hO : ∀ q : Query, 0 ≤ O q ∧ O q ≤ 1)
    (hS : ∀ x σ, nodeAt S x σ = decodeNode (instruction T (x, state σ)))
    {x : List Bool} {c : ℝ} (hc : Cross O T x c)
    (b : Bool) : outProb O S x b = value b c := by
  have herr (j : ℕ) := sampler_error hO hS hc b j (σ := []) (a := 0) (d := 1) rfl (by omega)
  simp only [position, Nat.cast_one, Nat.cast_zero, one_mul, sub_zero] at herr
  apply le_antisymm
  · apply ciSup_le
    intro n
    exact (hp_mono hO S x b [] (show n ≤ 3 * (n + 1) by omega)).trans
      (sub_nonneg.mp (herr n).1)
  · by_contra! h
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one
      (show 0 < (value b c - outProb O S x b) / 2 by linarith)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have he := (herr j).2
    have hw := mul_le_mul_of_nonneg_right (weight_le c)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j)
    have ho : hp O S x b (3 * (j + 1)) [] ≤ outProb O S x b :=
      le_ciSup (hp_bdd hO S x b) _
    linarith only [he, hw, ho, hj]

private lemma crossing_bounds {O : Oracle} (hO : IsStepReflective O)
    {T : Code} {x : List Bool} {c : ℝ} (hc : Cross O T x c) :
    outProb O T x true ≤ c ∧ c ≤ 1 - outProb O T x false := by
  obtain ⟨d, hl, hu, hd⟩ := hO.2 T x
  rw [crossing_unique hc hd]
  exact ⟨hl, hu⟩

private lemma crossing_unit {O : Oracle} (hO : IsStepReflective O)
    {T : Code} {x : List Bool} {c : ℝ} (hc : Cross O T x c) :
    0 ≤ c ∧ c ≤ 1 := by
  obtain ⟨hl, hu⟩ := crossing_bounds hO hc
  have hn (b : Bool) : 0 ≤ outProb O T x b := le_ciSup (hp_bdd hO.1 T x b) 0
  exact ⟨(hn true).trans hl, hu.trans (sub_le_self 1 (hn false))⟩

private lemma crossing_proper {O : Oracle} (hO : IsStepReflective O)
    {T : Code} {x : List Bool} {c : ℝ} (hc : Cross O T x c)
    (ht : outProb O T x true + outProb O T x false = 1) :
    c = outProb O T x true := by
  obtain ⟨hl, hu⟩ := crossing_bounds hO hc
  linarith

private lemma sampler_out {O : Oracle} (hO : IsStepReflective O)
    {T : Code} {x : List Bool} {c : ℝ} (hc : Cross O T x c) (b : Bool) :
    outProb O (samplerCode T) x b = if b then c else 1 - c := by
  obtain ⟨hl, hu⟩ := crossing_unit hO hc
  simpa only [value, clip_in hl hu, Bool.cond_eq_ite] using sampled hO.1 (sampler_node T) hc b

private noncomputable def compiled (g : List Bool × List Bool → ℕ) (hg : Primrec g) : Code :=
  Classical.choose (compile g hg)

private lemma compiled_node (g : List Bool × List Bool → ℕ) (hg : Primrec g)
    (x σ : List Bool) :
    nodeAt (compiled g hg) x σ = decodeNode (g (x, σ)) :=
  Classical.choose_spec (compile g hg) x σ

private def flipBit (flip b : Bool) : Bool := bif flip then !b else b

private def flipNode (flip : Bool) : Node → Node
  | .coin => .coin
  | .out b => .out (flipBit flip b)
  | .query q => .query q

private lemma copy_hp {O : Oracle} {S T : Code} {x y pre flip}
    (hn : ∀ τ, nodeAt S x (pre ++ τ) = (nodeAt T y τ).map (flipNode flip))
    (b : Bool) (n : ℕ) (τ : List Bool) :
    hp O S x b n (pre ++ τ) = hp O T y (flipBit flip b) n τ := by
  induction n generalizing τ with
  | zero => rfl
  | succ n ih =>
    rw [hp, hp, hn]
    cases h : nodeAt T y τ with
    | none => rfl
    | some node =>
      cases node with
      | coin => simp only [Option.map_some, flipNode, List.append_assoc, ih]
      | query q => simp only [Option.map_some, flipNode, List.append_assoc, ih]
      | out bit => cases flip <;> cases b <;> cases bit <;> rfl

private lemma tends_out {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    (S : Code) (x : List Bool) (b : Bool) :
    Tendsto (fun n => hp O S x b n []) atTop (𝓝 (outProb O S x b)) :=
  tendsto_atTop_ciSup (hp_mono hO S x b []) (hp_bdd hO S x b)

private lemma out_eq_of_shift {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    {S : Code} {x : List Bool} {b : Bool} (k : ℕ) {f : ℕ → ℝ} {v : ℝ}
    (hf : Tendsto f atTop (𝓝 v)) (he : ∀ n, hp O S x b (n + k) [] = f n) :
    outProb O S x b = v := by
  have ht := (tends_out hO S x b).comp (tendsto_add_atTop_nat k)
  exact tendsto_nhds_unique (ht.congr he) hf

private lemma copy_out {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    {S T : Code} {x y flip}
    (hn : ∀ τ, nodeAt S x τ = (nodeAt T y τ).map (flipNode flip)) (b : Bool) :
    outProb O S x b = outProb O T y (flipBit flip b) := by
  exact out_eq_of_shift hO 0 (tends_out hO T y _) (fun n => copy_hp (pre := []) hn b n [])

private lemma flipNode_false (n : Option Node) : n.map (flipNode false) = n := by
  cases n with
  | none => rfl
  | some t => cases t <;> rfl

private def swapOutput (n : ℕ) : ℕ := if n = 1 then 2 else if n = 2 then 1 else n

private lemma swapOutput_primrec : Primrec swapOutput :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const 2)
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2)) (Primrec.const 1) Primrec.id)

private lemma swapOutput_decode (n : ℕ) :
    decodeNode (swapOutput n) = (decodeNode n).map (flipNode true) := by
  rcases n with _ | _ | _ | n
  · rfl
  · rfl
  · rfl
  · change (Encodable.decode n : Option Query).map Node.query =
      ((Encodable.decode n : Option Query).map Node.query).map (flipNode true)
    cases (Encodable.decode n : Option Query) <;> rfl

private noncomputable def complCode (T : Code) : Code :=
  compiled (fun p => swapOutput (sampler T p)) (swapOutput_primrec.comp (sampler_primrec T))

private lemma compl_out {O : Oracle} (hO : IsStepReflective O)
    {T : Code} {x : List Bool} {c : ℝ} (hc : Cross O T x c) (b : Bool) :
    outProb O (complCode T) x b = if b then 1 - c else c := by
  have hn (τ : List Bool) : nodeAt (complCode T) x τ =
      (nodeAt (samplerCode T) x τ).map (flipNode true) := by
    rw [complCode, compiled_node, sampler_node, swapOutput_decode]
  rw [copy_out hO.1 hn, sampler_out hO hc]
  cases b <;> rfl

private def mixInstruction (T U : Code) (p : List Bool × List Bool) : ℕ :=
  if p.2 = [] then 0
  else bif p.2.headI then sampler U (p.1, p.2.tail) else sampler T (p.1, p.2.tail)

private lemma mixInstruction_primrec (T U : Code) : Primrec (mixInstruction T U) := by
  have ht : Primrec (fun p : List Bool × List Bool => (p.1, p.2.tail)) :=
    Primrec.fst.pair (Primrec.list_tail.comp Primrec.snd)
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const [])) (Primrec.const 0)
    (Primrec.cond (Primrec.list_headI.comp Primrec.snd)
      ((sampler_primrec U).comp ht) ((sampler_primrec T).comp ht))

private noncomputable def mixCode (T U : Code) : Code :=
  compiled (mixInstruction T U) (mixInstruction_primrec T U)

private lemma mix_out {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    (T U : Code) (x : List Bool) (b : Bool) :
    outProb O (mixCode T U) x b =
      (outProb O (samplerCode T) x b + outProb O (samplerCode U) x b) / 2 := by
  have hr : nodeAt (mixCode T U) x [] = some .coin := by
    rw [mixCode, compiled_node]
    rfl
  have hl (τ : List Bool) : nodeAt (mixCode T U) x ([false] ++ τ) =
      (nodeAt (samplerCode T) x τ).map (flipNode false) := by
    rw [mixCode, compiled_node, sampler_node, flipNode_false]
    rfl
  have hh (τ : List Bool) : nodeAt (mixCode T U) x ([true] ++ τ) =
      (nodeAt (samplerCode U) x τ).map (flipNode false) := by
    rw [mixCode, compiled_node, sampler_node, flipNode_false]
    rfl
  apply out_eq_of_shift hO 1 (((tends_out hO (samplerCode T) x b).add
    (tends_out hO (samplerCode U) x b)).div_const 2)
  intro n
  simp only [hp, hr, List.nil_append]
  rw [show [false] = [false] ++ [] by rfl, copy_hp hl b n [],
      show [true] = [true] ++ [] by rfl, copy_hp hh b n []]
  rfl

private def outputInstruction (b : Bool) : ℕ := bif b then 2 else 1

private lemma outputInstruction_primrec : Primrec outputInstruction :=
  Primrec.cond Primrec.id (Primrec.const 2) (Primrec.const 1)

private lemma output_decode (b : Bool) :
    decodeNode (outputInstruction b) = some (.out b) := by
  cases b <;> rfl

private def queryInstruction (T : Code) (q : ℚ) (p : List Bool × List Bool) : ℕ :=
  if p.2 = [] then Encodable.encode ((T, p.1, q) : Query) + 3
  else bif p.2.headI then 1 else 2

private lemma queryInstruction_primrec (T : Code) (q : ℚ) :
    Primrec (queryInstruction T q) := by
  have hquery : Primrec (fun p : List Bool × List Bool =>
      Encodable.encode ((T, p.1, q) : Query) + 3) :=
    Primrec.nat_add.comp
      (Primrec₂.natPair.comp (Primrec.const (Encodable.encode T))
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.const (Encodable.encode q)))) (Primrec.const 3)
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const [])) hquery
    (Primrec.cond (Primrec.list_headI.comp Primrec.snd) (Primrec.const 1) (Primrec.const 2))

private noncomputable def queryCodeNot (T : Code) (q : ℚ) : Code :=
  compiled (queryInstruction T q) (queryInstruction_primrec T q)

private lemma query_out {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    (T : Code) (q : ℚ) (x : List Bool) (b : Bool) :
    outProb O (queryCodeNot T q) x b = if b then 1 - O (T, x, q) else O (T, x, q) := by
  have hr : nodeAt (queryCodeNot T q) x [] = some (.query (T, x, q)) := by
    rw [queryCodeNot, compiled_node]
    simp [queryInstruction, decodeNode, Encodable.encodek]
  have hf : nodeAt (queryCodeNot T q) x [false] = some (.out true) := by
    rw [queryCodeNot, compiled_node]
    rfl
  have ht : nodeAt (queryCodeNot T q) x [true] = some (.out false) := by
    rw [queryCodeNot, compiled_node]
    rfl
  apply out_eq_of_shift hO 2 (f := fun _ => if b then 1 - O (T, x, q) else O (T, x, q))
    tendsto_const_nhds
  intro n
  cases b <;> simp [hp, hr, hf, ht]

private noncomputable def fixCode (y : List Bool) (T : Code) : Code :=
  compiled (fun p => sampler T (y, p.2))
    ((sampler_primrec T).comp ((Primrec.const y).pair Primrec.snd))

private lemma fix_out {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    (y : List Bool) (T : Code) (x : List Bool) (b : Bool) :
    outProb O (fixCode y T) x b = outProb O (samplerCode T) y b := by
  apply copy_out (flip := false) hO
  intro τ
  rw [fixCode, compiled_node, sampler_node, flipNode_false]

private def replayInstruction (bits : List Bool) (T : Code) (p : List Bool × List Bool) : ℕ :=
  if p.1.length / 2 < bits.length then outputInstruction (bits.getD (p.1.length / 2) false)
  else sampler T p

private lemma replayInstruction_primrec (bits : List Bool) (T : Code) :
    Primrec (replayInstruction bits T) := by
  have hh : Primrec (fun p : List Bool × List Bool => p.1.length / 2) :=
    Primrec.nat_div.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 2)
  exact Primrec.ite (Primrec.nat_lt.comp hh (Primrec.const bits.length))
    (outputInstruction_primrec.comp ((Primrec.list_getD false).comp (Primrec.const bits) hh))
    (sampler_primrec T)

private noncomputable def replayCode (bits : List Bool) (T : Code) : Code :=
  compiled (replayInstruction bits T) (replayInstruction_primrec bits T)

private lemma replay_out_before {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    (bits : List Bool) (T : Code) (x : List Bool) (b : Bool) (h : x.length / 2 < bits.length) :
    outProb O (replayCode bits T) x b = pay b (bits.getD (x.length / 2) false) := by
  have hn : nodeAt (replayCode bits T) x [] = some (.out (bits.getD (x.length / 2) false)) := by
    rw [replayCode, compiled_node, replayInstruction, ite_eq_left h, output_decode]
  apply out_eq_of_shift hO 1 (f := fun _ => pay b (bits.getD (x.length / 2) false))
    tendsto_const_nhds
  intro n
  simp only [hp, hn, pay]

private lemma replay_out_after {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    (bits : List Bool) (T : Code) (x : List Bool) (b : Bool) (h : bits.length ≤ x.length / 2) :
    outProb O (replayCode bits T) x b = outProb O (samplerCode T) x b := by
  apply copy_out (flip := false) hO
  intro τ
  rw [replayCode, compiled_node, replayInstruction, ite_eq_right (not_lt.mpr h), sampler_node, flipNode_false]

private lemma enc_length_half (h : Hist) : (enc h).length / 2 = h.length := by
  have hlen : (enc h).length = 2 * h.length := by
    induction h with
    | nil => rfl
    | cons r h ih =>
      change ([decide (r.1 = 1), decide (r.2.observation = 1)] ++ enc h).length =
        2 * (h.length + 1)
      simp only [List.length_append, List.length_cons, List.length_nil, ih]
      omega
  omega

private def replayBits (s : Hist) : List Bool :=
  s.map fun r => decide (r.2.observation = 1)

private lemma replay_get (s u : Hist) (h : u.length < s.length) :
    (replayBits s).getD ((enc u).length / 2) false =
      decide ((s.get ⟨u.length, h⟩).2.observation = 1) := by
  rw [enc_length_half]
  simp [List.getD, replayBits, List.getElem?_eq_getElem h, List.get_eq_getElem]

private def Proper (O : Oracle) (M : Code) : Prop :=
  ∀ h : Hist, outProb O M (enc h) true + outProb O M (enc h) false = 1

private lemma realizes {O : Oracle} (hO : IsStepReflective O)
    {cr : Code → List Bool → ℝ} (hcr : ∀ T x, Cross O T x (cr T x))
    {M : Code} {p : Hist → ℝ}
    (law : ∀ h b, outProb O M (enc h) b = if b then p h else 1 - p h) :
    Proper O M ∧ ∀ h : Hist, cr M (enc h) = p h := by
  have hp : Proper O M := by
    intro h
    rw [law h true, law h false]
    simp
  exact ⟨hp, fun h => (crossing_proper hO (hcr M _) (hp h)).trans (by simpa using law h true)⟩

private noncomputable def replayProb (s : Hist) (cr : Code → List Bool → ℝ)
    (M : Code) (u : Hist) : ℝ :=
  if hu : u.length < s.length then
    if (s.get ⟨u.length, hu⟩).2.observation = 1 then 1 else 0
  else cr M (enc u)

private lemma replay_out {O : Oracle} (hO : IsStepReflective O)
    {cr : Code → List Bool → ℝ} (hcr : ∀ T x, Cross O T x (cr T x))
    (s : Hist) (M : Code) (u : Hist) (b : Bool) :
    outProb O (replayCode (replayBits s) M) (enc u) b =
      if b then replayProb s cr M u else 1 - replayProb s cr M u := by
  by_cases hu : u.length < s.length
  · have hh : (enc u).length / 2 < (replayBits s).length := by
      simpa [enc_length_half, replayBits] using hu
    rw [replay_out_before hO.1 _ _ _ _ hh, replay_get s u hu, replayProb, dite_eq_left hu]
    simp only [List.get_eq_getElem]
    by_cases h : s[u.length].2.observation = 1 <;> cases b <;> norm_num [pay, h]
  · have hh : (replayBits s).length ≤ (enc u).length / 2 := by
      simpa [enc_length_half, replayBits] using (not_lt.mp hu)
    rw [replay_out_after hO.1 _ _ _ _ hh, sampler_out hO (hcr M _), replayProb, dite_eq_right hu]

private lemma literal_clip_in {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    LiteralBridgeMP.clip p = p := by
  rw [LiteralBridgeMP.clip, max_eq_right h₀, min_eq_right h₁]

private lemma exists_sampler (δ : ℚ) (O : Oracle) (hO : IsStepReflective O)
    (cr : Code → List Bool → ℝ) (hcr : ∀ T y, Cross O T y (cr T y))
    (A : Code) (hA : Proper O A)
    (hopt : ∀ (h : Hist) (ρ : Policy (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.evidence (zeta cr) h →
      matchingPenniesGame.normalizedValue (zeta cr) ρ (δ : ℝ) h ≤
        matchingPenniesGame.normalizedValue (zeta cr) (policyOf O A) (δ : ℝ) h) :
    ∃ S : SamplerAlgebra (policyOf O A), Optimal S (δ : ℝ) ∧
      ∀ h : Hist, matchingPenniesGame.evidence S.ζ h = matchingPenniesGame.evidence (zeta cr) h := by
  have hunit (T : Code) (x : List Bool) := crossing_unit hO (hcr T x)
  have hclip (T : Code) (x : List Bool) : LiteralBridgeMP.clip (cr T x) = cr T x :=
    literal_clip_in (hunit T x).1 (hunit T x).2
  have hm (M N : Code) :=
    realizes hO hcr (M := mixCode M N)
      (p := fun h => (cr M (enc h) + cr N (enc h)) / 2) (by
        intro h b
        rw [mix_out hO.1, sampler_out hO (hcr M _), sampler_out hO (hcr N _)]
        cases b
        · simp
          ring
        · simp)
  have hc (M : Code) :=
    realizes hO hcr (M := complCode M) (p := fun h => 1 - cr M (enc h)) (by
      intro h b
      rw [compl_out hO (hcr M _)]
      cases b <;> simp)
  have hq (Z : Code) (q : ℚ) :=
    realizes hO hcr (M := queryCodeNot Z q) (p := fun h => 1 - O (Z, enc h, q)) (by
      intro h b
      rw [query_out hO.1]
      cases b <;> simp)
  have hr (s : Hist) (M : Code) := realizes hO hcr (replay_out hO hcr s M)
  have hf (h : Hist) (M : Code) :=
    realizes hO hcr (M := fixCode (enc h) M) (p := fun _ => cr M (enc h)) (by
      intro u b
      rw [fix_out hO.1, sampler_out hO (hcr M _)])
  let S : SamplerAlgebra (policyOf O A) :=
    { Mach := Code
      mach_countable := inferInstance
      prob := fun M h => cr M (enc h)
      prob_nonneg := fun M h => (hunit M (enc h)).1
      prob_le_one := fun M h => (hunit M (enc h)).2
      Halts := Proper O
      mix := mixCode
      mix_halts := fun M N _ _ => (hm M N).1
      mix_prob := fun M N _ _ => (hm M N).2
      compl := complCode
      compl_halts := fun M _ => (hc M).1
      compl_prob := fun M _ => (hc M).2
      queryNot := queryCodeNot
      queryNot_halts := fun Z q => (hq Z q).1
      queryNot_gt := fun Z q h hlt => by
        rw [(hq Z q).2 h, (hcr Z (enc h) q).1 hlt, sub_self]
      queryNot_lt := fun Z q h hlt => by
        rw [(hq Z q).2 h, (hcr Z (enc h) q).2 hlt, sub_zero]
      hardcode := fun s M => replayCode (replayBits s) M
      hardcode_halts := fun s M _ => (hr s M).1
      hardcode_replay := fun s M u hu => by
        rw [(hr s M).2 u, replayProb, dite_eq_left hu]
      hardcode_after := fun s M u hu => by
        rw [(hr s M).2 u, replayProb, dite_eq_right (not_lt.mpr hu)]
      fixInput := fun h M => fixCode (enc h) M
      fixInput_halts := fun h M _ => (hf h M).1
      fixInput_prob := fun h M => (hf h M).2
      agent := A
      agent_halts := hA
      agent_prob := fun h => by
        have ha := crossing_proper hO (hcr A (enc h)) (hA h)
        rw [policyOf, PMF.ofFintype_apply, bern, ite_eq_left (rfl : (1 : Fin 2) = 1),
          ← ha, hclip, ENNReal.toReal_ofReal (hunit A (enc h)).1]
      Index := Code
      ζ := zeta cr
      ζ_measure := fun i h => bern_sum (cr i (enc h))
      colKernel := machKernel cr
      colKernel_one := fun M h _ => by
        change bern (cr M (enc h)) 1 = _
        simp [bern, hclip]
      colKernel_zero := fun M h _ => by
        change bern (cr M (enc h)) 0 = _
        simp [bern, hclip, show (0 : Fin 2) ≠ 1 by decide]
      dom := fun M _ => ⟨wt M, pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num)),
        fun h => le_tsum (fun i : Code =>
          wt i * matchingPenniesGame.historyMass (machKernel cr i) h) M⟩ }
  exact ⟨S, hopt, fun _ => rfl⟩

end SamplerProof

lemma tlit_sampler (δ : ℚ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (O : Query → ℝ) (hO : IsStepReflective O) (cr : Code → List Bool → ℝ) (hcr : ∀ T y, Cross O T y (cr T y)) (A : Code) (hA : ∀ h : Hist, outProb O A (enc h) true + outProb O A (enc h) false = 1) (hopt : ∀ (h : Hist) (ρ : Policy (Fin 2) (Fin 2)), 0 < matchingPenniesGame.evidence (zeta cr) h → matchingPenniesGame.normalizedValue (zeta cr) ρ (δ : ℝ) h ≤ matchingPenniesGame.normalizedValue (zeta cr) (policyOf O A) (δ : ℝ) h) : ∃ S : SamplerAlgebra (policyOf O A), Optimal S (δ : ℝ) ∧ ∀ h : Hist, matchingPenniesGame.evidence S.ζ h = matchingPenniesGame.evidence (zeta cr) h := by
  exact SamplerProof.exists_sampler δ O hO cr hcr A hA hopt

theorem sampler_literal_of_agent : TLitStatement :=
  by
  unfold TLitStatement
  intro hS2F hKFG δ hδ0 hδ1
  obtain ⟨O, hO⟩ := tlit_step_oracle hKFG
  obtain ⟨cr, hcr⟩ := tlit_crossing O hO
  obtain ⟨A, hA, hopt⟩ := hS2F δ hδ0 hδ1 O hO cr hcr
  obtain ⟨S, hSopt, hSev⟩ := tlit_sampler δ hδ0 hδ1 O hO cr hcr A hA hopt
  exact ⟨O, cr, A, hO, hcr, S, hSopt, hSev⟩

end Paper3.SamplerLiteral
