import Library.GrainOfTruth.Paper3.LiteralS2A
import Library.GrainOfTruth.Paper3.MatchingPenniesDiscountCountability

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open Paper3.LiteralS2A.LiteralOracle
open Nat.Partrec

namespace Paper3.LiteralS2F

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

namespace CompileGreedyProof

open Set Filter RewardableZeroCounterGame
open scoped Topology

private abbrev Oracle := Query → ℝ

private lemma crossing_unique {O : Oracle} {T : Code} {x : List Bool} {c c' : ℝ} (hc : Cross O T x c) (hc' : Cross O T x c') :
    c = c' := by
  have rule {a b : ℝ} (ha : Cross O T x a) (hb : Cross O T x b) : a ≤ b := by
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

private lemma hp_bdd {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    (T : Code) (x : List Bool) (b : Bool) (σ : List Bool) :
    BddAbove (range (fun n => hp O T x b n σ)) := by
  use 1
  rintro _ ⟨n, rfl⟩
  obtain ⟨hn, hs⟩ := hp_bounds hO T x n σ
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

private lemma queryCode_primrec :
    Primrec (fun p : ℕ × List Bool × ℕ × ℕ => queryCode (Denumerable.ofNat Code p.1) p.2.1 p.2.2.1 p.2.2.2) := by
  have ha : Primrec (fun p : ℕ × List Bool × ℕ × ℕ => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hd : Primrec (fun p : ℕ × List Bool × ℕ × ℕ => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hg := gcd_primrec.comp ha hd
  have hn := Primrec.nat_div.comp ha hg
  have hden := Primrec.nat_div.comp hd hg
  have hc : Primrec (fun p : ℕ × List Bool × ℕ × ℕ =>
      Nat.pair p.1 (Nat.pair (Encodable.encode p.2.1)
        (Nat.pair (2 * (p.2.2.1 / p.2.2.1.gcd p.2.2.2)) (p.2.2.2 / p.2.2.1.gcd p.2.2.2))) + 3) :=
    Primrec.nat_add.comp
      (Primrec₂.natPair.comp Primrec.fst
        (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
          (Primrec₂.natPair.comp (Primrec.nat_mul.comp (Primrec.const 2) hn) hden)))
      (Primrec.const 3)
  refine (Primrec.ite (Primrec.eq.comp hd (Primrec.const 0))
    (Primrec.nat_add.comp
      (Primrec₂.natPair.comp Primrec.fst
        (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.const (Encodable.encode (0 : ℚ))))) (Primrec.const 3)) hc).of_eq ?_
  rintro ⟨m, x, a, d⟩
  have hm := Denumerable.encode_ofNat (α := Code) m
  by_cases h : d = 0
  · subst d
    change Nat.pair m _ + 3 = Nat.pair (Encodable.encode (Denumerable.ofNat Code m)) _ + 3
    rw [hm]
    change Nat.pair m (Nat.pair (Encodable.encode x) (Encodable.encode (0 : ℚ))) + 3 =
      Nat.pair m (Nat.pair (Encodable.encode x) (Encodable.encode (mkRat (a : ℤ) 0))) + 3
    rw [Rat.mkRat_zero]
  · have hh : ¬ (m, x, a, d).2.2.2 = 0 := h
    rw [ite_eq_right hh]
    unfold queryCode
    congr 1
    change _ = Nat.pair (Encodable.encode (Denumerable.ofNat Code m)) (Nat.pair (Encodable.encode x)
      (Nat.pair (Encodable.encode (mkRat (a : ℤ) d).num) (mkRat (a : ℤ) d).den))
    rw [hm, ← Rat.normalize_eq_mkRat h, Rat.num_normalize, Rat.den_normalize]
    simp only [Int.natAbs_natCast, ← Int.natCast_ediv]
    rfl

private lemma crossing_bounds {O : Oracle} (hO : IsStepReflective O)
    (cr : Code → List Bool → ℝ) (hc : ∀ T y, Cross O T y (cr T y)) (T : Code) (y : List Bool) :
    outProb O T y true ≤ cr T y ∧ cr T y ≤ 1 - outProb O T y false := by
  obtain ⟨c, hl, hr, hcross⟩ := hO.2 T y
  rw [crossing_unique (hc T y) hcross]
  exact ⟨hl, hr⟩

private lemma crossing_unit {O : Oracle} (hO : IsStepReflective O)
    (cr : Code → List Bool → ℝ) (hc : ∀ T y, Cross O T y (cr T y)) (T : Code) (y : List Bool) :
    0 ≤ cr T y ∧ cr T y ≤ 1 := by
  have hn (a : Bool) : 0 ≤ outProb O T y a := le_ciSup (hp_bdd hO.1 T y a []) 0
  have hb := crossing_bounds hO cr hc T y
  exact ⟨(hn true).trans hb.1, by linarith [hb.2, hn false]⟩

private noncomputable def bitProb (c : ℝ) (b : Bool) : ℝ := if b then c else 1 - c

private lemma bitProb_bounds {c : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) (b : Bool) :
    0 ≤ bitProb c b ∧ bitProb c b ≤ 1 := by
  cases b
  · simp only [bitProb, Bool.false_eq_true, ite_false]
    constructor <;> linarith [hc.1, hc.2]
  · simpa [bitProb]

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

private noncomputable def unitClip (z : ℝ) : ℝ := max 0 (min 1 z)

private lemma unitClip_bounds (z : ℝ) : 0 ≤ unitClip z ∧ unitClip z ≤ 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

private lemma unitClip_of_unit {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) : unitClip z = z := by
  simp [unitClip, min_eq_right hz.2, max_eq_right hz.1]

private lemma unitClip_left {z : ℝ} (hz : z ≤ 1 / 2) : unitClip z = unitClip (2 * z) / 2 := by
  by_cases he : z ≤ 0
  · have zero {t : ℝ} (ht : t ≤ 0) : unitClip t = 0 :=
      max_eq_left ((min_le_right 1 t).trans ht)
    rw [zero he, zero (show 2 * z ≤ 0 by linarith), zero_div]
  · have hz' : 0 ≤ z ∧ z ≤ 1 := ⟨by linarith, by linarith⟩
    have hz₂ : 0 ≤ 2 * z ∧ 2 * z ≤ 1 := ⟨by linarith, by linarith⟩
    rw [unitClip_of_unit hz', unitClip_of_unit hz₂]
    ring

private lemma unitClip_right {z : ℝ} (hz : 1 / 2 ≤ z) : unitClip z = (1 + unitClip (2 * z - 1)) / 2 := by
  by_cases he : 1 ≤ z
  · have hh : 1 ≤ 2 * z - 1 := by linarith
    norm_num [unitClip, min_eq_left he, min_eq_left hh]
  · have hz' : 0 ≤ z ∧ z ≤ 1 := ⟨by linarith, by linarith⟩
    have hz₂ : 0 ≤ 2 * z - 1 ∧ 2 * z - 1 ≤ 1 := ⟨by linarith, by linarith⟩
    rw [unitClip_of_unit hz', unitClip_of_unit hz₂]
    ring

private noncomputable def blend (c x y : ℝ) : ℝ := c * x + (1 - c) * y

private lemma blend_mono {c x y u v : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) (hx : x ≤ u) (hy : y ≤ v) :
    blend c x y ≤ blend c u v :=
  add_le_add (mul_le_mul_of_nonneg_left hx hc.1)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hc.2))

private lemma blend_bounds {c x y : ℝ} (hc : 0 ≤ c ∧ c ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) : 0 ≤ blend c x y ∧ blend c x y ≤ 1 := by
  have hl := blend_mono hc hx.1 hy.1
  have hu := blend_mono hc hx.2 hy.2
  rw [show blend c 0 0 = 0 by simp [blend]] at hl
  rw [show blend c 1 1 = 1 by unfold blend; ring] at hu
  exact ⟨hl, hu⟩

private lemma halve_error {a x y u v e : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (hx : |x - u| ≤ e) (hy : |y - v| ≤ e) :
    |blend a x y / 2 - blend a u v / 2| ≤ e / 2 := by
  have ⟨hxl, hxu⟩ := abs_le.mp hx
  have ⟨hyl, hyu⟩ := abs_le.mp hy
  rw [abs_le]
  have hl := blend_mono ha hxl hyl
  have hu := blend_mono ha hxu hyu
  unfold blend at *
  constructor <;> linarith

-- Bounded solutions agree when each unfolding halves a uniform error bound.
private lemma unique_halving {α : Type} (P : α → Prop) (v u : α → ℝ)
    (hv : ∀ s, P s → 0 ≤ v s ∧ v s ≤ 1) (hu : ∀ s, P s → 0 ≤ u s ∧ u s ≤ 1)
    (contract : ∀ e : ℝ, (∀ s, P s → |v s - u s| ≤ e) → ∀ s, P s → |v s - u s| ≤ e / 2)
    (s : α) (hs : P s) : v s = u s := by
  have estimate (n : ℕ) : ∀ s, P s → |v s - u s| ≤ (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero =>
      intro s hs
      have := hv s hs
      have := hu s hs
      rw [pow_zero, abs_le]
      constructor <;> linarith
    | succ n ih =>
      rw [pow_succ, mul_one_div]
      exact contract _ ih
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he := le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun n => estimate n s hs)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))

-- At the midpoint itself either answer gives the same value. In either case
-- one coin branch returns immediately and the other continues in a child interval.
private lemma interval_identity {z a x y : ℝ}
    (hl : z < 1 / 2 → a = 0) (hr : 1 / 2 < z → a = 1) :
    blend (unitClip z) x y =
      blend a ((x + blend (unitClip (2 * z - 1)) x y) / 2)
        ((blend (unitClip (2 * z)) x y + y) / 2) := by
  rcases lt_trichotomy z (1 / 2) with h | h | h
  · rw [hl h]
    conv_lhs => rw [unitClip_left h.le]
    unfold blend
    ring
  · rw [h]
    have h₀ : unitClip 0 = 0 := unitClip_of_unit (by norm_num)
    have h₁ : unitClip 1 = 1 := unitClip_of_unit (by norm_num)
    have hm : unitClip (1 / 2) = 1 / 2 := unitClip_of_unit (by norm_num)
    rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, h₀, h₁, hm]
    unfold blend
    ring
  · rw [hr h]
    conv_lhs => rw [unitClip_right h.le]
    unfold blend
    ring

private noncomputable def geoWeight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

private lemma geoWeight_nn (n : ℕ) : 0 ≤ geoWeight n := by unfold geoWeight; positivity

private lemma geoWeight_summable : Summable geoWeight := by
  change Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1))
  simpa only [pow_succ] using summable_geometric_two.mul_right (1 / 2)

private lemma geoWeight_sum : ∑' n, geoWeight n = 1 := by
  simp only [geoWeight, pow_succ, tsum_mul_right, tsum_geometric_two]
  norm_num

private lemma geo_summable {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n ∧ g n ≤ 1) :
    Summable fun n => geoWeight n * g n :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (geoWeight_nn n) (hg n).1)
    (fun n => mul_le_of_le_one_right (geoWeight_nn n) (hg n).2) geoWeight_summable

private lemma geo_formula (v g : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1)
    (hg : ∀ n, 0 ≤ g n ∧ g n ≤ 1) (hr : ∀ n, v n = (v (n + 1) + g n) / 2) :
    v 0 = ∑' n, geoWeight n * g n := by
  let u (m : ℕ) := ∑' n, geoWeight n * g (m + n)
  have hu_rec (m : ℕ) : u m = (u (m + 1) + g m) / 2 := by
    have hs := (geo_summable (fun n => hg (m + n))).tsum_eq_zero_add
    change u m = _ at hs
    rw [hs]
    have htail : (∑' n, geoWeight (n + 1) * g (m + (n + 1))) = u (m + 1) * (1 / 2) := by
      rw [← tsum_mul_right]
      apply tsum_congr
      intro n
      simp only [geoWeight, pow_succ (1 / 2 : ℝ) (n + 1),
        show m + (n + 1) = m + 1 + n by omega]
      ring
    rw [htail, Nat.add_zero]
    norm_num [geoWeight]
    ring
  have hu (m : ℕ) : 0 ≤ u m ∧ u m ≤ 1 := by
    have hs := geo_summable (fun n => hg (m + n))
    exact ⟨tsum_nonneg (fun n => mul_nonneg (geoWeight_nn n) (hg _).1),
      geoWeight_sum ▸ hs.tsum_le_tsum (fun n => mul_le_of_le_one_right (geoWeight_nn n) (hg _).2)
        geoWeight_summable⟩
  have h := unique_halving (fun _ : ℕ => True) v u (fun n _ => hv n) (fun n _ => hu n)
    (fun e he n _ => ?_) 0 trivial
  · simpa [u] using h
  · rw [hr n, hu_rec n, show (v (n + 1) + g n) / 2 - (u (n + 1) + g n) / 2 =
        (v (n + 1) - u (n + 1)) / 2 by ring, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (he (n + 1) trivial) (by norm_num)

private def agentQuery (d : Code) (x : List Bool) : Query := (d, x, 1 / 2)

private lemma agent_code (d : Code) :
    ∃ A : Code, ∀ x σ, nodeAt A x σ =
      match σ with
      | [] => some (.query (agentQuery d x))
      | b :: _ => some (.out b) := by
  let g (p : List Bool × List Bool) :=
    if p.2 = [] then queryCode d p.1 1 2
    else bif p.2.getD 0 false then 2 else 1
  have hg : Primrec g := by
    refine Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const [])) ?_ ?_
    · have h : Primrec (fun p : List Bool × List Bool =>
        queryCode (Denumerable.ofNat Code (Encodable.encode d)) p.1 1 2) := queryCode_primrec.comp
        ((Primrec.const (Encodable.encode d)).pair (Primrec.fst.pair (Primrec.const (1, 2))))
      exact h.of_eq fun _ => by rw [Denumerable.ofNat_encode]
    · exact Primrec.cond ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 0))
        (Primrec.const 2) (Primrec.const 1)
  obtain ⟨A, hA⟩ := compile g hg
  refine ⟨A, fun x σ => ?_⟩
  rw [hA]
  cases σ with
  | nil =>
    have hm : mkRat 1 2 = (1 / 2 : ℚ) := by
      rw [Rat.mkRat_eq_div]
      norm_num
    simp [g, queryCode, decodeNode, Encodable.encodek, agentQuery, hm]
  | cons b σ => cases b <;> simp [g, decodeNode, List.getD]

private lemma agent_prob {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) {d A : Code}
    (hA : ∀ x σ, nodeAt A x σ =
      match σ with
      | [] => some (.query (agentQuery d x))
      | b :: _ => some (.out b))
    (x : List Bool) (b : Bool) :
    outProb O A x b = bitProb (O (agentQuery d x)) b := by
  have hstep (n : ℕ) :
      hp O A x b (n + 2) [] = bitProb (O (agentQuery d x)) b := by
    cases b <;> simp [hp, hA, bitProb]
  apply le_antisymm
  · apply ciSup_le
    intro n
    match n with
    | 0 => exact (bitProb_bounds (hO _) b).1
    | 1 => simpa [hp, hA] using (bitProb_bounds (hO _) b).1
    | n + 2 => exact (hstep n).le
  · rw [← hstep 0]
    exact le_ciSup (hp_bdd hO A x b []) 2

private lemma agent_halts {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) {d A : Code}
    (hA : ∀ x σ, nodeAt A x σ =
      match σ with
      | [] => some (.query (agentQuery d x))
      | b :: _ => some (.out b))
    (x : List Bool) :
    outProb O A x true + outProb O A x false = 1 := by
  rw [agent_prob hO hA x true, agent_prob hO hA x false]
  simp [bitProb]

section Value

variable {m n : ℕ} {Index : Type*}
variable (G : RewardableZeroCounterGame m n) (P : FiniteSemimeasurePrior m n Index)

local notation "H" => History (Fin m) (Fin n)
local notation "Pol" => Policy (Fin m) (Fin n)

private noncomputable def deviation (π : Pol) (h : H) (a : Fin m) : Pol :=
  fun g => @ite _ (g = h) (Classical.propDecidable _) (PMF.pure a) (π g)

private theorem finiteValue_deviation_later (π : Pol) (δ : ℝ) (h : H) (a : Fin m)
    (k : ℕ) (g : H) (hg : h.length < g.length) :
    G.finiteValue P (deviation π h a) δ k g = G.finiteValue P π δ k g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [finiteValue, finiteValue]
    have hne : g ≠ h := fun he => (ne_of_gt hg) (congrArg List.length he)
    simp only [deviation, ite_eq_right hne]
    refine Finset.sum_congr rfl fun r _ => congrArg (fun v => (π g r).toReal * v) ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih (g ++ [(r, G.percept r b)]) (by simpa using hg.trans (Nat.lt_succ_self g.length))]

variable [NeZero m] [NeZero n]

private theorem horizon_bdd (π : Pol) {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ < 1) (h : H) :
    BddAbove (Set.range fun k => G.finiteValue P π δ k h) := by
  refine ⟨(1 - δ)⁻¹, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (finite_value_bounds G P π δ hd0 hd1).2.2 k h

private theorem horizon_limit (π : Pol) {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ < 1) (h : H) :
    Tendsto (fun k => G.finiteValue P π δ k h) atTop (𝓝 (G.discountedValue P π δ h)) :=
  tendsto_atTop_ciSup ((finite_value_bounds G P π δ hd0 hd1).2.1 h)
    (horizon_bdd G P π hd0 hd1 h)

private theorem deviation_value (π : Pol) {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ < 1)
    (h : H) (a : Fin m) :
    G.discountedValue P (deviation π h a) δ h =
      stageActionVal G P δ (G.discountedValue P π δ) h a := by
  have hstep (k : ℕ) :
      G.finiteValue P (deviation π h a) δ (k + 1) h =
        stageActionVal G P δ (G.finiteValue P π δ k) h a := by
    have hhere : deviation π h a h = PMF.pure a := by simp [deviation]
    rw [finiteValue, hhere, Finset.sum_eq_single a]
    · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, stageActionVal, finiteChild]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [finiteValue_deviation_later G P π δ h a k _ (by simp)]
    · intro r _ hra
      simp [PMF.pure_apply_of_ne _ _ hra]
    · simp
  have hdev := (horizon_limit G P (deviation π h a) hd0 hd1 h).comp
    (tendsto_add_atTop_nat 1)
  have haction : Tendsto (fun k => stageActionVal G P δ (G.finiteValue P π δ k) h a)
      atTop (𝓝 (stageActionVal G P δ (G.discountedValue P π δ) h a)) := by
    unfold stageActionVal
    exact tendsto_finsetSum _ fun b _ =>
      tendsto_const_nhds.mul (tendsto_const_nhds.add
        (tendsto_const_nhds.mul (horizon_limit G P π hd0 hd1 _)))
  exact tendsto_nhds_unique (by simpa only [Function.comp_def, hstep] using hdev) haction

private theorem policy_value (π : Pol) {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ < 1)
    (h : H) :
    G.normalizedValue P π δ h =
      ∑ a : Fin m, (π h a).toReal * G.normalizedValue P (deviation π h a) δ h := by
  have hlim :
      Tendsto (fun k => G.finiteValue P π δ (k + 1) h) atTop
        (𝓝 (G.discountedValue P π δ h)) :=
    (horizon_limit G P π hd0 hd1 h).comp (tendsto_add_atTop_nat 1)
  have heq :
      G.discountedValue P π δ h =
        ∑ a : Fin m, (π h a).toReal * stageActionVal G P δ (G.discountedValue P π δ) h a := by
    refine tendsto_nhds_unique hlim ?_
    change Tendsto
      (fun k => ∑ a : Fin m, (π h a).toReal * stageActionVal G P δ (G.finiteValue P π δ k) h a)
      atTop _
    exact tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun b _ => tendsto_const_nhds.mul (tendsto_const_nhds.add
        (tendsto_const_nhds.mul (horizon_limit G P π hd0 hd1 _))))
  rw [normalizedValue, heq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [normalizedValue, deviation_value G P π hd0 hd1]
  ring

end Value

private lemma agent_policy {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) {d A : Code}
    (hA : ∀ x σ, nodeAt A x σ =
      match σ with
      | [] => some (.query (agentQuery d x))
      | b :: _ => some (.out b))
    (h : Hist) (a : Fin 2) :
    (policyOf O A h a).toReal =
      bitProb (O (agentQuery d (enc h))) (decide (a = 1)) := by
  have hu := hO (agentQuery d (enc h))
  have he := agent_prob hO hA (enc h) true
  simp only [bitProb, ite_true] at he
  simp only [policyOf, PMF.ofFintype_apply, bern, he, clip, max_eq_right hu.1,
    min_eq_right hu.2, bitProb, decide_eq_true_eq]
  by_cases ha : a = 1
  · simp [ha, ENNReal.toReal_ofReal hu.1]
  · simp [ha, ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2)]

private lemma greedy_of_comparison {O : Oracle} (hO : IsStepReflective O) {d A : Code}
    (hA : ∀ x σ, nodeAt A x σ =
      match σ with
      | [] => some (.query (agentQuery d x))
      | b :: _ => some (.out b))
    (cr : Code → List Bool → ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h : Hist) (a : Fin 2)
    (halts : outProb O d (enc h) true + outProb O d (enc h) false = 1)
    {w : ℝ} (hw : 0 < w)
    (comparison : outProb O d (enc h) true =
      1 / 2 + w *
        (matchingPenniesGame.normalizedValue (zeta cr) (deviation (policyOf O A) h 1) δ h -
         matchingPenniesGame.normalizedValue (zeta cr) (deviation (policyOf O A) h 0) δ h)) :
    matchingPenniesGame.normalizedValue (zeta cr) (deviation (policyOf O A) h a) δ h ≤
      matchingPenniesGame.normalizedValue (zeta cr) (policyOf O A) δ h := by
  let V (a : Fin 2) :=
    matchingPenniesGame.normalizedValue (zeta cr) (deviation (policyOf O A) h a) δ h
  let q := O (agentQuery d (enc h))
  change outProb O d (enc h) true = 1 / 2 + w * (V 1 - V 0) at comparison
  have hv : matchingPenniesGame.normalizedValue (zeta cr) (policyOf O A) δ h =
      (1 - q) * V 0 + q * V 1 := by
    rw [policy_value matchingPenniesGame (zeta cr) (policyOf O A) hδ0 hδ1 h,
      Fin.sum_univ_two, agent_policy hO.1 hA, agent_policy hO.1 hA]
    rfl
  obtain ⟨c, hlow, hhigh, hc⟩ := hO.2 d (enc h)
  have he : c = 1 / 2 + w * (V 1 - V 0) := by linarith
  have hhalf : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  change V a ≤ _
  rw [hv]
  rcases lt_trichotomy (V 0) (V 1) with hlt | heq | hgt
  · have hq : q = 1 := (hc (1 / 2)).1 (by
      rw [hhalf, he]
      linarith [mul_pos hw (sub_pos.mpr hlt)])
    rw [hq]
    simp only [sub_self, zero_mul, one_mul, zero_add]
    fin_cases a
    · exact hlt.le
    · rfl
  · rw [← heq]
    ring_nf
    fin_cases a
    · rfl
    · exact heq.symm.le
  · have hq : q = 0 := (hc (1 / 2)).2 (by
      rw [hhalf, he]
      linarith [mul_neg_of_pos_of_neg hw (sub_neg.mpr hgt)])
    rw [hq]
    simp only [sub_zero, zero_mul, one_mul, add_zero]
    fin_cases a
    · rfl
    · exact hgt.le

section Machine

private abbrev Interval := ℕ × ℕ
-- Index, replay position, rollout prefix, first action, current action, last column.
private abbrev Payload := ℕ × ℕ × List Bool × Bool × Bool × Bool
-- Phases 0 through 8 draw a code, replay the history, draw the first row, query a later row,
-- sample a column, sample the stopping coin, use the fair fallback, or emit false/true.
-- The other fields hold the midpoint answer (2 means pending), interval, and payload.
private abbrev State := ℕ × ℕ × Interval × Payload

private def go (t : ℕ) (j : Payload) : State := (t, 2, (0, 1), j)
private def seed (m : ℕ) : Payload := (m, 0, [], false, false, false)
private def emit (b : Bool) : State := go (bif b then 8 else 7) (seed 0)

private def replayState (x : List Bool) (j : Payload) : State :=
  if 2 * j.2.1 < x.length then go 1 j
  else go 2 (j.1, 0, x, false, false, false)

private def finishSample (x : List Bool) (t : ℕ) (j : Payload) (b : Bool) : State :=
  if t = 1 then
    if b = x.getD (2 * j.2.1 + 1) false then
      replayState x (j.1, j.2.1 + 1, [], false, false, false)
    else go 6 (seed 0)
  else if t = 4 then
    go 5 (j.1, 0, j.2.2.1 ++ [j.2.2.2.2.1, b], j.2.2.2.1, j.2.2.2.2.1, b)
  else
    bif b then go 3 j else
      emit (decide (decide (j.2.2.2.2.1 = j.2.2.2.2.2) = j.2.2.2.1))

private def midpointSide (num den : ℕ) (i : Interval) : Bool :=
  decide ((2 * i.1 + 1) * den < 2 * i.2 * num)

private def childInterval (i : Interval) (b : Bool) : Interval :=
  (2 * i.1 + (bif b then 1 else 0), 2 * i.2)

private def sampleStep (num den : ℕ) (x : List Bool) (s : State) (b : Bool) : State :=
  let (t, mode, i, j) := s
  if mode = 2 then
    let a := if t = 5 then midpointSide num den i else b
    (t, bif a then 1 else 0, i, j)
  else
    if b = decide (mode = 1) then (t, 2, childInterval i b, j)
    else finishSample x t j (decide (mode = 1))

private def transition (num den : ℕ) (x : List Bool) (s : State) (b : Bool) : State :=
  let (t, _, _, j) := s
  if t = 0 then bif b then replayState x j else go 0 (seed (j.1 + 1))
  else if t = 2 then go 4 (j.1, 0, j.2.2.1, b, b, false)
  else if t = 3 then go 4 (j.1, 0, j.2.2.1, j.2.2.2.1, b, false)
  else if t = 6 then emit b
  else sampleStep num den x s b

private def columnInput (x : List Bool) (t : ℕ) (j : Payload) : List Bool :=
  if t = 1 then x.take (2 * j.2.1) else j.2.2.1

private def threshold (i : Interval) : ℚ := mkRat (↑(2 * i.1 + 1) : ℤ) (2 * i.2)

private def instruction (d : Code) (x : List Bool) (s : State) : ℕ :=
  let (t, mode, i, j) := s
  if t = 7 then 1
  else if t = 8 then 2
  else if t = 3 then queryCode d j.2.2.1 1 2
  else if (t = 1 ∨ t = 4) ∧ mode = 2 then
    queryCode (Denumerable.ofNat Code j.1) (columnInput x t j) (2 * i.1 + 1) (2 * i.2)
  else 0

private lemma go_primrec : Primrec₂ go :=
  (Primrec.fst.pair ((Primrec.const 2).pair ((Primrec.const (0, 1)).pair Primrec.snd))).to₂

private lemma seed_primrec : Primrec seed :=
  Primrec.id.pair (Primrec.const _)

private lemma emit_primrec : Primrec emit :=
  go_primrec.comp (Primrec.cond Primrec.id (Primrec.const 8) (Primrec.const 7))
    (Primrec.const _)

private lemma replayState_primrec : Primrec₂ replayState := by
  have hx : Primrec (fun p : List Bool × Payload => p.1) := Primrec.fst
  have hj : Primrec (fun p : List Bool × Payload => p.2) := Primrec.snd
  have hi := Primrec.fst.comp (Primrec.snd.comp hj)
  exact (Primrec.ite (Primrec.nat_lt.comp (Primrec.nat_mul.comp (Primrec.const 2) hi)
    (Primrec.list_length.comp hx)) (go_primrec.comp (Primrec.const 1) hj)
    (go_primrec.comp (Primrec.const 2)
      ((Primrec.fst.comp hj).pair ((Primrec.const 0).pair (hx.pair (Primrec.const _)))))).to₂

private lemma finishSample_primrec :
    Primrec (fun p : List Bool × ℕ × Payload × Bool => finishSample p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hx : Primrec (fun p : List Bool × ℕ × Payload × Bool => p.1) := Primrec.fst
  have ht := Primrec.fst.comp (Primrec.snd : Primrec (Prod.snd : List Bool × ℕ × Payload × Bool → _))
  have hj := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd : Primrec (Prod.snd : List Bool × ℕ × Payload × Bool → _)))
  have hb : Primrec (fun p : List Bool × ℕ × Payload × Bool => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hm := Primrec.fst.comp hj
  have hi := Primrec.fst.comp (Primrec.snd.comp hj)
  have hh := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hj))
  have hf := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hj)))
  have ha := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hj))))
  have hc := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hj))))
  have hidx := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hi)
  have happ := Primrec.list_append.comp hh (Primrec.list_cons.comp ha
    (Primrec.list_cons.comp hb (Primrec.const [])))
  have hout := Primrec.eq.decide.comp (Primrec.eq.decide.comp ha hc) hf
  refine Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) ?_ ?_
  · refine Primrec.ite (Primrec.eq.comp hb ((Primrec.list_getD false).comp hx hidx)) ?_
      (Primrec.const _)
    exact replayState_primrec.comp hx
      (hm.pair ((Primrec.succ.comp hi).pair (Primrec.const _)))
  · exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 4))
      (go_primrec.comp (Primrec.const 5)
        (hm.pair ((Primrec.const 0).pair (happ.pair (hf.pair (ha.pair hb))))))
      (Primrec.cond hb (go_primrec.comp (Primrec.const 3) hj)
        (emit_primrec.comp hout))

private lemma midpointSide_primrec (num den : ℕ) : Primrec (midpointSide num den) :=
  Primrec.nat_lt.decide.comp
    (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))
      (Primrec.const den))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const num))

private lemma childInterval_primrec : Primrec₂ childInterval := by
  have hk : Primrec (fun p : Interval × Bool => p.1.1) := Primrec.fst.comp Primrec.fst
  have hd : Primrec (fun p : Interval × Bool => p.1.2) := Primrec.snd.comp Primrec.fst
  exact ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hk)
    (Primrec.cond Primrec.snd (Primrec.const 1) (Primrec.const 0))).pair
    (Primrec.nat_mul.comp (Primrec.const 2) hd)).to₂

private lemma sampleStep_primrec (num den : ℕ) :
    Primrec (fun p : List Bool × State × Bool => sampleStep num den p.1 p.2.1 p.2.2) := by
  have hs : Primrec (fun p : List Bool × State × Bool => p.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun p : List Bool × State × Bool => p.2.2) := Primrec.snd.comp Primrec.snd
  have ht := Primrec.fst.comp hs
  have hmode := Primrec.fst.comp (Primrec.snd.comp hs)
  have hi := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hs))
  have hj := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hs))
  have htrue := Primrec.eq.decide.comp hmode (Primrec.const 1)
  have ha := Primrec.ite (Primrec.eq.comp ht (Primrec.const 5))
    ((midpointSide_primrec num den).comp hi) hb
  exact Primrec.ite (Primrec.eq.comp hmode (Primrec.const 2))
    (ht.pair ((Primrec.cond ha (Primrec.const 1) (Primrec.const 0)).pair (hi.pair hj)))
    (Primrec.ite (Primrec.eq.comp hb htrue)
      (ht.pair ((Primrec.const 2).pair ((childInterval_primrec.comp hi hb).pair hj)))
      (finishSample_primrec.comp (Primrec.fst.pair (ht.pair (hj.pair htrue)))))

private lemma transition_primrec (num den : ℕ) :
    Primrec (fun p : List Bool × State × Bool => transition num den p.1 p.2.1 p.2.2) := by
  have hs : Primrec (fun p : List Bool × State × Bool => p.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun p : List Bool × State × Bool => p.2.2) := Primrec.snd.comp Primrec.snd
  have ht := Primrec.fst.comp hs
  have hj := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hs))
  have hm := Primrec.fst.comp hj
  have hh := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hj))
  have hf := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hj)))
  have hcol (f : List Bool × State × Bool → Bool) (h : Primrec f) :=
    go_primrec.comp (Primrec.const 4)
      (hm.pair ((Primrec.const 0).pair (hh.pair (h.pair (hb.pair (Primrec.const false))))))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0))
    (Primrec.cond hb (replayState_primrec.comp Primrec.fst hj)
      (go_primrec.comp (Primrec.const 0) (seed_primrec.comp (Primrec.succ.comp hm))))
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) (hcol _ hb)
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) (hcol _ hf)
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const 6)) (emit_primrec.comp hb)
          (sampleStep_primrec num den))))

private lemma instruction_primrec :
    Primrec (fun p : Code × List Bool × State => instruction p.1 p.2.1 p.2.2) := by
  have hx : Primrec (fun p : Code × List Bool × State => p.2.1) := Primrec.fst.comp Primrec.snd
  have hs : Primrec (fun p : Code × List Bool × State => p.2.2) := Primrec.snd.comp Primrec.snd
  have ht := Primrec.fst.comp hs
  have hmode := Primrec.fst.comp (Primrec.snd.comp hs)
  have hi := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hs))
  have hj := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hs))
  have hm := Primrec.fst.comp hj
  have hr := Primrec.fst.comp (Primrec.snd.comp hj)
  have hh := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hj))
  have hinput := Primrec.ite (Primrec.eq.comp ht (Primrec.const 1))
    (Primrec.list_take.comp (Primrec.nat_mul.comp (Primrec.const 2) hr) hx) hh
  have hnum := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp hi))
  have hden := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp hi)
  have hagent : Primrec (fun p : Code × List Bool × State => queryCode p.1 p.2.2.2.2.2.2.2.1 1 2) :=
    (queryCode_primrec.comp ((Primrec.encode.comp Primrec.fst).pair
      (hh.pair (Primrec.const (1, 2))))).of_eq fun _ => by rw [Denumerable.ofNat_encode]
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 7)) (Primrec.const 1)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 8)) (Primrec.const 2)
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) hagent
        (Primrec.ite (((Primrec.eq.comp ht (Primrec.const 1)).or
          (Primrec.eq.comp ht (Primrec.const 4))).and (Primrec.eq.comp hmode (Primrec.const 2)))
          (queryCode_primrec.comp (hm.pair (hinput.pair (hnum.pair hden))))
          (Primrec.const 0))))

private def replay (num den : ℕ) (x σ : List Bool) : State :=
  σ.foldl (transition num den x) (go 0 (seed 0))

private lemma replay_primrec (num den : ℕ) :
    Primrec (fun p : Code × List Bool × List Bool => replay num den p.2.1 p.2.2) := by
  have ht : Primrec₂ (fun (p : Code × List Bool × List Bool) (s : State × Bool) =>
      transition num den p.2.1 s.1 s.2) :=
    ((transition_primrec num den).comp ((Primrec.fst.comp
      (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)).to₂
  exact Primrec.list_foldl (Primrec.snd.comp Primrec.snd) (Primrec.const _) ht

private lemma decider_code (num den : ℕ) :
    ∃ d : Code, ∀ x σ, nodeAt d x σ =
      decodeNode (instruction d x (replay num den x σ)) := by
  let g (p : Code × List Bool × List Bool) := instruction p.1 p.2.1 (replay num den p.2.1 p.2.2)
  let f (d : Code) (n : ℕ) :=
    g (d, ((Encodable.decode n : Option (List Bool × List Bool)).getD ([], [])))
  have hg : Primrec g :=
    instruction_primrec.comp (Primrec.fst.pair
      ((Primrec.fst.comp Primrec.snd).pair (replay_primrec num den)))
  have hf : Primrec₂ f :=
    (hg.comp (Primrec.fst.pair ((Primrec.option_getD.comp Primrec.decode
      (Primrec.const ([], []))).comp Primrec.snd))).to₂
  obtain ⟨d, hd⟩ := Code.fixed_point₂ hf.to_comp.partrec₂
  refine ⟨d, fun x σ => ?_⟩
  have he : d.eval (Encodable.encode (x, σ)) = Part.some (g (d, x, σ)) := by
    rw [hd]
    change Part.some (g (d, ((Encodable.decode (Encodable.encode (x, σ)) :
      Option (List Bool × List Bool)).getD ([], [])))) = _
    rw [Encodable.encodek]
    rfl
  unfold nodeAt
  rw [he]
  simp [g]

variable (d : Code) (num den : ℕ)

private noncomputable def bell (O : Oracle) (h : List Bool) (b : Bool)
    (v : State → ℝ) (s : State) : ℝ :=
  match decodeNode (instruction d h s) with
  | Option.none => 0
  | some (.out a) => if a = b then 1 else 0
  | some .coin => (v (transition num den h s false) + v (transition num den h s true)) / 2
  | some (.query q) => O q * v (transition num den h s true) + (1 - O q) * v (transition num den h s false)

private noncomputable def run (O : Oracle) (h : List Bool) (b : Bool) : ℕ → State → ℝ
  | 0 => fun _ => 0
  | n + 1 => bell d num den O h b (run O h b n)

private lemma run_eq (hQ : ∀ h σ, nodeAt d h σ =
    decodeNode (instruction d h (replay num den h σ))) (O : Oracle) (h : List Bool) (b : Bool)
    (n : ℕ) (σ : List Bool) : run d num den O h b n (replay num den h σ) = hp O d h b n σ := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih =>
    have next (a : Bool) : replay num den h (σ ++ [a]) = transition num den h (replay num den h σ) a := by
      simp [replay, List.foldl_append]
    simp only [run, hp, hQ, bell, ← next, ih]
    cases decodeNode (instruction d h (replay num den h σ)) with
    | none => rfl
    | some a => cases a <;> rfl

private lemma bell_bounds {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) (h : List Bool)
    (b : Bool) {v : State → ℝ} (hv : ∀ s, 0 ≤ v s ∧ v s ≤ 1) (s : State) :
    0 ≤ bell d num den O h b v s ∧ bell d num den O h b v s ≤ 1 := by
  unfold bell
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · split <;> norm_num
  · have := hv (transition num den h s false)
    have := hv (transition num den h s true)
    constructor <;> linarith
  · rename_i q _
    have ht := hv (transition num den h s true)
    have hf := hv (transition num den h s false)
    have hq := hO q
    have hq' := sub_nonneg.mpr hq.2
    exact ⟨add_nonneg (mul_nonneg hq.1 ht.1) (mul_nonneg hq' hf.1), by
      have ht' := mul_le_mul_of_nonneg_left ht.2 hq.1
      have hf' := mul_le_mul_of_nonneg_left hf.2 hq'
      linarith⟩

private lemma bell_mono {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) (h : List Bool)
    (b : Bool) {v u : State → ℝ} (hv : v ≤ u) : bell d num den O h b v ≤ bell d num den O h b u := by
  intro s
  unfold bell
  split
  · rfl
  · rfl
  · exact div_le_div_of_nonneg_right (add_le_add (hv _) (hv _)) (by norm_num)
  · rename_i q _
    exact add_le_add (mul_le_mul_of_nonneg_left (hv _) (hO q).1)
      (mul_le_mul_of_nonneg_left (hv _) (sub_nonneg.mpr (hO q).2))

private lemma run_bounds {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) (h : List Bool)
    (b : Bool) (n : ℕ) (s : State) : 0 ≤ run d num den O h b n s ∧ run d num den O h b n s ≤ 1 := by
  induction n generalizing s with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ n ih => exact bell_bounds d num den hO h b ih s

private noncomputable def value (O : Oracle) (h : List Bool) (b : Bool) (s : State) : ℝ :=
  ⨆ n, run d num den O h b n s

private lemma run_bdd {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) (h : List Bool)
    (b : Bool) (s : State) : BddAbove (range (fun n => run d num den O h b n s)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact (run_bounds d num den hO h b n s).2⟩

private lemma value_bounds {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) (h : List Bool)
    (b : Bool) (s : State) : 0 ≤ value d num den O h b s ∧ value d num den O h b s ≤ 1 :=
  ⟨le_ciSup (run_bdd d num den hO h b s) 0, ciSup_le fun n => (run_bounds d num den hO h b n s).2⟩

-- Monotone convergence transfers the finite-node equations to the halting probabilities.
private lemma value_bell {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) (h : List Bool)
    (b : Bool) (s : State) : value d num den O h b s = bell d num den O h b (value d num den O h b) s := by
  have hm : Monotone (run d num den O h b) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact fun s => (run_bounds d num den hO h b 1 s).1
    | succ n ih => exact bell_mono d num den hO h b ih
  have lim (s' : State) : Tendsto (fun n => run d num den O h b n s') atTop (𝓝 (value d num den O h b s')) :=
    tendsto_atTop_ciSup (fun _ _ hij => hm hij s') (run_bdd d num den hO h b s')
  have lhs : Tendsto (fun n => bell d num den O h b (run d num den O h b n) s) atTop (𝓝 (value d num den O h b s)) :=
    (lim s).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique lhs
  unfold bell
  split
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact ((lim _).add (lim _)).div_const _
  · exact (tendsto_const_nhds.mul (lim _)).add (tendsto_const_nhds.mul (lim _))

local notation "V[" O "," x "," b "]" => value d num den O x b

private def columnQuery (x : List Bool) (t : ℕ) (j : Payload) (i : Interval) : Query :=
  (Denumerable.ofNat Code j.1, columnInput x t j, threshold i)

private noncomputable def midpointProb (O : Oracle) (x : List Bool) (t : ℕ)
    (j : Payload) (i : Interval) : ℝ :=
  if t = 5 then if midpointSide num den i then 1 else 0 else O (columnQuery x t j i)

private lemma sample_toss {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) (x : List Bool)
    (b : Bool) {t : ℕ} (ht : t = 1 ∨ t = 4 ∨ t = 5) (j : Payload) (i : Interval) (a : Bool) :
    V[O,x,b] (t, (bif a then 1 else 0), i, j) =
      (V[O,x,b] (finishSample x t j a) + V[O,x,b] (t, 2, childInterval i a, j)) / 2 := by
  have he := value_bell d num den hO x b (t, (bif a then 1 else 0), i, j)
  rcases ht with rfl | rfl | rfl <;> cases a <;>
    simp [bell, instruction, decodeNode, transition, sampleStep,
      add_comm] at he ⊢ <;> exact he

private lemma sample_eq {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) (x : List Bool)
    (b : Bool) {t : ℕ} (ht : t = 1 ∨ t = 4 ∨ t = 5) (j : Payload) (i : Interval) :
    V[O,x,b] (t, 2, i, j) = blend (midpointProb num den O x t j i)
      ((V[O,x,b] (finishSample x t j true) + V[O,x,b] (t, 2, childInterval i true, j)) / 2)
      ((V[O,x,b] (finishSample x t j false) + V[O,x,b] (t, 2, childInterval i false, j)) / 2) := by
  rw [← sample_toss d num den hO x b ht j i true, ← sample_toss d num den hO x b ht j i false]
  conv_lhs => rw [value_bell d num den hO x b]
  rcases ht with rfl | rfl | rfl
  · simp [bell, instruction, decodeNode, queryCode, columnQuery, threshold, Encodable.encodek,
      transition, sampleStep, blend, midpointProb]
  · simp [bell, instruction, decodeNode, queryCode, columnQuery, threshold, Encodable.encodek,
      transition, sampleStep, blend, midpointProb]
  · cases h : midpointSide num den i <;>
      simp [bell, instruction, decodeNode, transition, sampleStep, blend, midpointProb, h]

private lemma sample_formula {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) (x : List Bool)
    (b : Bool) {t : ℕ} (ht : t = 1 ∨ t = 4 ∨ t = 5) (j : Payload)
    {c : ℝ} (hc : 0 ≤ c ∧ c ≤ 1)
    (hmid : ∀ k n : ℕ, 0 < n →
      ((n : ℝ) * c - k < 1 / 2 → midpointProb num den O x t j (k, n) = 0) ∧
      (1 / 2 < (n : ℝ) * c - k → midpointProb num den O x t j (k, n) = 1)) :
    V[O,x,b] (go t j) = blend c (V[O,x,b] (finishSample x t j true))
      (V[O,x,b] (finishSample x t j false)) := by
  let v : Interval → ℝ := fun i => V[O,x,b] (t, 2, i, j)
  let yes := V[O,x,b] (finishSample x t j true)
  let no := V[O,x,b] (finishSample x t j false)
  let u : Interval → ℝ := fun i => blend (unitClip ((i.2 : ℝ) * c - i.1)) yes no
  have heq : v (0, 1) = u (0, 1) := by
    apply unique_halving (fun i : Interval => 0 < i.2) v u
      (fun i _ => value_bounds d num den hO x b _)
      (fun i _ => blend_bounds (unitClip_bounds _) (value_bounds d num den hO x b _)
        (value_bounds d num den hO x b _)) _ _ (by decide)
    rintro e he ⟨k, n⟩ hn
    let a := midpointProb num den O x t j (k, n)
    have ha : 0 ≤ a ∧ a ≤ 1 := by
      unfold a midpointProb
      split
      · split <;> norm_num
      · exact hO _
    obtain ⟨hl, hr⟩ := hmid k n hn
    have hu : u (k, n) = blend a ((yes + u (2 * k + 1, 2 * n)) / 2)
        ((u (2 * k, 2 * n) + no) / 2) := by
      simpa [u, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
        show ∀ z l r : ℝ, 2 * l * z - (2 * r + 1) = 2 * (l * z - r) - 1 by intros; ring,
        show ∀ z l r : ℝ, 2 * l * z - 2 * r = 2 * (l * z - r) by intros; ring]
        using interval_identity (x := yes) (y := no) hl hr
    have hv : v (k, n) = blend a ((yes + v (2 * k + 1, 2 * n)) / 2)
        ((v (2 * k, 2 * n) + no) / 2) := by
      simpa [v, a, yes, no, childInterval, add_comm] using sample_eq d num den hO x b ht j (k, n)
    rw [hu, hv]
    have hn' : 0 < 2 * n := Nat.mul_pos (by decide) hn
    convert halve_error ha (he (2 * k + 1, 2 * n) hn') (he (2 * k, 2 * n) hn') using 2
    unfold blend
    ring
  simpa [v, u, go, yes, no, unitClip_of_unit hc] using heq

private lemma column_sample {O : Oracle} (hO : IsStepReflective O) (cr : Code → List Bool → ℝ)
    (hcr : ∀ T y, Cross O T y (cr T y)) (x : List Bool) (b : Bool)
    {t : ℕ} (ht : t = 1 ∨ t = 4) (j : Payload) :
    V[O,x,b] (go t j) = blend (cr (Denumerable.ofNat Code j.1) (columnInput x t j))
      (V[O,x,b] (finishSample x t j true)) (V[O,x,b] (finishSample x t j false)) := by
  let c := cr (Denumerable.ofNat Code j.1) (columnInput x t j)
  refine sample_formula d num den hO.1 x b (ht.imp id Or.inl) j
    (crossing_unit hO cr hcr _ _) ?_
  intro k n hn
  have ht' : t ≠ 5 := by rcases ht with rfl | rfl <;> decide
  simp only [midpointProb, ht', ite_false]
  have hcast : ((threshold (k, n) : ℚ) : ℝ) = (2 * (k : ℝ) + 1) / (2 * (n : ℝ)) := by
    unfold threshold
    rw [Rat.cast_mkRat_of_ne_zero]
    · push_cast
      rfl
    · exact_mod_cast (show 2 * n ≠ 0 by omega)
  have hn' : 0 < (2 : ℝ) * n := by positivity
  constructor
  · intro hl
    apply (hcr _ _ _).2
    change c < (threshold (k, n) : ℝ)
    rw [hcast, lt_div_iff₀ hn']
    linarith
  · intro hr
    apply (hcr _ _ _).1
    change (threshold (k, n) : ℝ) < c
    rw [hcast, div_lt_iff₀ hn']
    linarith

private lemma stop_sample {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) (x : List Bool)
    (b : Bool) (j : Payload) (hd : 0 < den) (hc : 0 ≤ (num : ℝ) / den ∧ (num : ℝ) / den ≤ 1) :
    V[O,x,b] (go 5 j) = blend ((num : ℝ) / den)
      (V[O,x,b] (go 3 j))
      (V[O,x,b] (emit (decide (decide (j.2.2.2.2.1 = j.2.2.2.2.2) = j.2.2.2.1)))) := by
  have hm (k n : ℕ) : 0 < n →
      ((n : ℝ) * ((num : ℝ) / den) - k < 1 / 2 →
        midpointProb num den O x 5 j (k, n) = 0) ∧
      (1 / 2 < (n : ℝ) * ((num : ℝ) / den) - k →
        midpointProb num den O x 5 j (k, n) = 1) := by
    intro _
    have hd' : 0 < (den : ℝ) := by exact_mod_cast hd
    have aux (hh : (1 / 2 : ℝ) < n * ((num : ℝ) / den) - k) :
        (2 * k + 1) * den < 2 * n * num := by
      have hh' : ((2 : ℝ) * k + 1) * den < 2 * n * num := by
        have hh₁ : (2 : ℝ) * k + 1 < (2 * n * num) / den := by
          rw [mul_div_assoc, mul_assoc]
          linarith
        exact (lt_div_iff₀ hd').mp hh₁
      exact_mod_cast hh'
    have aux' (hh : (n : ℝ) * ((num : ℝ) / den) - k < 1 / 2) :
        ¬ (2 * k + 1) * den < 2 * n * num := by
      have hh' : (2 : ℝ) * n * num < (2 * k + 1) * den := by
        apply (div_lt_iff₀ hd').mp
        rw [mul_div_assoc, mul_assoc]
        linarith
      exact (not_lt_of_ge (le_of_lt (by exact_mod_cast hh' :
        2 * n * num < (2 * k + 1) * den)))
    exact ⟨fun h => by simp [midpointProb, midpointSide, aux' h],
      fun h => by simp [midpointProb, midpointSide, aux h]⟩
  simpa [finishSample] using sample_formula d num den hO x b (t := 5) (Or.inr (Or.inr rfl)) j hc hm

private noncomputable abbrev G := matchingPenniesGame
private def bit (a : Fin 2) : Bool := decide (a = 1)

private lemma bit_zero : bit 0 = false := by decide
private lemma bit_one : bit 1 = true := by decide

private lemma enc_append (h g : Hist) : enc (h ++ g) = enc h ++ enc g := by
  simp [enc]

private lemma enc_length (h : Hist) : (enc h).length = 2 * h.length := by
  induction h with
  | nil => rfl
  | cons r rs ih =>
    change (enc rs).length + 1 + 1 = 2 * (r :: rs).length
    simp only [ih, List.length_cons]
    omega

private lemma enc_child (h : Hist) (a c : Fin 2) :
    enc (finiteChild G h a c) = enc h ++ [bit a, bit c] := by
  simp [finiteChild, enc, bit, percept]

private noncomputable def colProb (cr : Code → List Bool → ℝ) (T : Code) (h : Hist) (c : Fin 2) : ℝ :=
  bitProb (cr T (enc h)) (bit c)

private noncomputable def actProb (O : Oracle) (d : Code) (h : Hist) (a : Fin 2) : ℝ :=
  bitProb (O (agentQuery d (enc h))) (bit a)

private lemma colProb_sum (cr : Code → List Bool → ℝ) (T : Code) (h : Hist) :
    ∑ c, colProb cr T h c = 1 := by
  simp [Fin.sum_univ_two, colProb, bit_zero, bit_one, bitProb]

private lemma actProb_sum (O : Oracle) (d : Code) (h : Hist) :
    ∑ a, actProb O d h a = 1 := by
  simp [Fin.sum_univ_two, actProb, bit_zero, bit_one, bitProb]

private noncomputable def later (O : Oracle) (x : List Bool) (out first : Bool)
    (m : ℕ) (h : Hist) : ℝ := V[O,x,out] (go 3 (m, 0, enc h, first, false, false))

private noncomputable def column (O : Oracle) (x : List Bool) (out first : Bool)
    (m : ℕ) (h : Hist) (a : Fin 2) : ℝ := V[O,x,out] (go 4 (m, 0, enc h, first, bit a, false))

private noncomputable def reward (out first : Bool) (a c : Fin 2) : ℝ :=
  if out = first then (G.payoff a c : ℝ) else 1 - (G.payoff a c : ℝ)

private lemma emitted_reward (out first : Bool) (a c : Fin 2) :
    (if decide (decide (bit a = bit c) = first) = out then (1 : ℝ) else 0) =
      reward out first a c := by
  cases out <;> cases first <;> fin_cases a <;> fin_cases c <;>
    norm_num [reward, G, matchingPenniesGame, bit]

private lemma value_emit {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) (x : List Bool)
    (out b : Bool) : V[O,x,out] (emit b) = if b = out then 1 else 0 := by
  have he := value_bell d num den hO x out (emit b)
  cases b <;> simpa [bell, instruction, emit, go, decodeNode] using he

private lemma value_reject {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) (x : List Bool)
    (out : Bool) : V[O,x,out] (go 6 (seed 0)) = 1 / 2 := by
  have he := value_bell d num den hO x out (go 6 (seed 0))
  simp only [bell, instruction, go, transition, decodeNode] at he
  change V[O,x,out] (go 6 (seed 0)) = (V[O,x,out] (emit false) + V[O,x,out] (emit true)) / 2 at he
  rw [value_emit d num den hO, value_emit d num den hO] at he
  cases out <;> simpa using he

private lemma value_later {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) (x : List Bool)
    (out first : Bool) (m : ℕ) (h : Hist) (i : ℕ) (a c : Bool) :
    V[O,x,out] (go 3 (m, i, enc h, first, a, c)) =
      ∑ r, actProb O d h r * column d num den O x out first m h r := by
  have hmk : mkRat 1 2 = (1 / 2 : ℚ) := by rw [Rat.mkRat_eq_div]; norm_num
  have ht := value_bell d num den hO x out (go 3 (m, i, enc h, first, a, c))
  simp [bell, instruction, transition, go, decodeNode, queryCode, hmk, Encodable.encodek] at ht
  rw [Fin.sum_univ_two, add_comm]
  simpa [actProb, column, bit_zero, bit_one, bitProb, agentQuery, go] using ht

private lemma later_eq {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1) (x : List Bool)
    (out first : Bool) (m : ℕ) (h : Hist) :
    later d num den O x out first m h =
      ∑ a, actProb O d h a * column d num den O x out first m h a :=
  value_later d num den hO x out first m h 0 false false

private lemma column_eq {O : Oracle} (hO : IsStepReflective O) (cr : Code → List Bool → ℝ)
    (hcr : ∀ T y, Cross O T y (cr T y)) (x : List Bool) (out first : Bool)
    (m : ℕ) (h : Hist) (a : Fin 2) (hd : 0 < den)
    (hc : 0 ≤ (num : ℝ) / den ∧ (num : ℝ) / den ≤ 1) :
    column d num den O x out first m h a =
      ∑ c, colProb cr (Denumerable.ofNat Code m) h c *
        ((1 - (num : ℝ) / den) * reward out first a c +
          ((num : ℝ) / den) * later d num den O x out first m (finiteChild G h a c)) := by
  have he := column_sample d num den hO cr hcr x out (t := 4) (Or.inr rfl)
    (m, 0, enc h, first, bit a, false)
  change column d num den O x out first m h a = _ at he
  rw [he, Fin.sum_univ_two, add_comm]
  have hstop (c : Fin 2) :
      V[O,x,out] (go 5 (m, 0, enc h ++ [bit a, bit c], first, bit a, bit c)) =
        (1 - (num : ℝ) / den) * reward out first a c +
          ((num : ℝ) / den) * later d num den O x out first m (finiteChild G h a c) := by
    rw [stop_sample d num den hO.1 x out _ hd hc, value_emit d num den hO.1,
      emitted_reward]
    rw [← enc_child]
    rw [value_later d num den hO.1, ← later_eq d num den hO.1]
    simp [blend, add_comm]
  simp only [columnInput, show ¬ (4 : ℕ) = 1 by decide, ite_false, finishSample,
    ite_true, colProb, bit_zero, bit_one, bitProb, blend]
  rw [← bit_zero, ← bit_one, hstop 0, hstop 1]
  simp [bit_zero, bit_one]

private lemma root_eq {O : Oracle} (hO : ∀ q, 0 ≤ O q ∧ O q ≤ 1)
    (out : Bool) (m : ℕ) (h : Hist) :
    V[O,enc h,out] (go 2 (m, 0, enc h, false, false, false)) =
      (column d num den O (enc h) out false m h 0 +
        column d num den O (enc h) out true m h 1) / 2 := by
  simpa [bell, instruction, transition, go, decodeNode, column, bit_zero, bit_one] using
    value_bell d num den hO (enc h) out (go 2 (m, 0, enc h, false, false, false))

private def Consistent (h : Hist) : Prop :=
  ∀ r ∈ h, r.2.reward = G.payoff r.1 r.2.observation

private lemma evidence_consistent (cr : Code → List Bool → ℝ) (h : Hist)
    (he : 0 < G.evidence (zeta cr) h) : Consistent h := by
  by_contra hn
  have hz (T : Code) : G.historyMass (machKernel cr T) h = 0 := by
    clear he
    induction h using List.reverseRecOn with
    | nil => exact False.elim (hn (by simp [Consistent]))
    | append_singleton pre r ih =>
      rw [historyMass, List.reverseRecOn_concat]
      change G.historyMass (machKernel cr T) pre * _ = 0
      by_cases hp : Consistent pre
      · have hr : r.2.reward ≠ G.payoff r.1 r.2.observation := by
          intro hr
          apply hn
          intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact hp q hq
          · rw [List.mem_singleton.mp hq]; exact hr
        simp [percept, hr]
      · simp [ih hp]
  exact (ne_of_gt he) (by simp [evidence, zeta, hz])

private lemma kernel_real {O : Oracle} (hO : IsStepReflective O) (cr : Code → List Bool → ℝ)
    (hcr : ∀ T y, Cross O T y (cr T y)) (T : Code) (h : Hist) (a : Fin 2) :
    ((machKernel cr T).moveMass h a).toReal = colProb cr T h a := by
  have hu := crossing_unit hO cr hcr T (enc h)
  simp only [machKernel, bern, clip, max_eq_right hu.1, min_eq_right hu.2,
    colProb, bitProb, bit, decide_eq_true_eq]
  split <;> simp [ENNReal.toReal_ofReal hu.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2)]

private noncomputable def mass (cr : Code → List Bool → ℝ) (T : Code) (h : Hist) : ℝ :=
  (G.historyMass (machKernel cr T) h).toReal

private lemma mass_bounds (cr : Code → List Bool → ℝ) (T : Code) (h : Hist) :
    0 ≤ mass cr T h ∧ mass cr T h ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, by
    simpa [mass] using ENNReal.toReal_mono ENNReal.one_ne_top (finite_historyMass_le_one G (machKernel cr T) h)⟩

private lemma mass_step {O : Oracle} (hO : IsStepReflective O) (cr : Code → List Bool → ℝ)
    (hcr : ∀ T y, Cross O T y (cr T y)) (T : Code) (h : Hist) (r : Fin 2 × Percept (Fin 2))
    (hr : r.2.reward = G.payoff r.1 r.2.observation) :
    mass cr T (h ++ [r]) = mass cr T h * colProb cr T h r.2.observation := by
  unfold mass
  rw [historyMass, List.reverseRecOn_concat]
  change (G.historyMass (machKernel cr T) h * (if r.2.reward = (G.percept r.1 r.2.observation).reward
    then (machKernel cr T).moveMass h r.2.observation else 0)).toReal = _
  simp [percept, hr, ENNReal.toReal_mul, kernel_real hO cr hcr]

private lemma replay_eq {O : Oracle} (hO : IsStepReflective O) (cr : Code → List Bool → ℝ)
    (hcr : ∀ T y, Cross O T y (cr T y)) (out : Bool) (m : ℕ) (pre rest : Hist)
    (hc : Consistent (pre ++ rest)) :
    let T := Denumerable.ofNat Code m
    let x := enc (pre ++ rest)
    let root := go 2 (m, 0, x, false, false, false)
    mass cr T pre *
        (V[O,x,out] (replayState x (m, pre.length, [], false, false, false)) - 1 / 2) =
      mass cr T (pre ++ rest) * (V[O,x,out] root - 1 / 2) := by
  induction rest generalizing pre with
  | nil => simp [replayState, enc_length]
  | cons r rs ih =>
    let T := Denumerable.ofNat Code m
    let h := pre ++ r :: rs
    let x := enc h
    let j : Payload := (m, pre.length, [], false, false, false)
    let next : Payload := (m, pre.length + 1, [], false, false, false)
    have hlen : 2 * pre.length < x.length := by
      simp only [x, h, enc_length, List.length_append, List.length_cons]
      omega
    have htake : x.take (2 * pre.length) = enc pre := by
      rw [show x = enc pre ++ enc (r :: rs) by exact enc_append _ _, ← enc_length,
        List.take_append_length]
    have hget : x.getD (2 * pre.length + 1) false = bit r.2.observation := by
      rw [show x = enc pre ++ enc (r :: rs) by exact enc_append _ _, ← enc_length,
        List.getD, List.getElem?_append_right (by omega)]
      rw [show (enc pre).length + 1 - (enc pre).length = 1 by omega]
      rfl
    have hR : replayState x j = go 1 j := by simp [replayState, j, hlen]
    have hF (a : Bool) : finishSample x 1 j a =
        if a = bit r.2.observation then replayState x next else go 6 (seed 0) := by
      simp only [finishSample, j, next, ite_true, hget]
    have hV := column_sample d num den hO cr hcr x out (t := 1) (Or.inl rfl) j
    rw [hF true, hF false] at hV
    have hQ : columnInput x 1 j = enc pre := htake
    rw [hQ] at hV
    change V[O,x,out] (go 1 j) = blend (cr T (enc pre)) _ _ at hV
    have hreject := value_reject d num den hO.1 x out
    have hdiff : V[O,x,out] (go 1 j) - 1 / 2 =
        colProb cr T pre r.2.observation * (V[O,x,out] (replayState x next) - 1 / 2) := by
      rw [hV]
      cases ha : bit r.2.observation <;>
        simp [colProb, bitProb, ha, blend, hreject] <;> ring
    have hhist : (pre ++ [r]) ++ rs = h := by simp [h, List.append_assoc]
    have hnext : (pre ++ [r]).length = pre.length + 1 := by simp
    have hh := ih (pre ++ [r]) (hhist.symm ▸ hc)
    simp only [hhist, hnext] at hh
    change mass cr T pre * (V[O,x,out] (replayState x j) - 1 / 2) =
      mass cr T h * (V[O,x,out] (go 2 (m, 0, x, false, false, false)) - 1 / 2)
    rw [hR, hdiff, ← mul_assoc, ← mass_step hO cr hcr _ _ _ (hc r (by simp))]
    exact hh

-- One prior draw suffices. A rejected replay emits a fair bit, so the accepted rollouts
-- contribute their deviation from one half in proportion to the history evidence.
private lemma root_mixture {O : Oracle} (hO : IsStepReflective O) (cr : Code → List Bool → ℝ)
    (hcr : ∀ T y, Cross O T y (cr T y)) (out : Bool) (h : Hist) (hc : Consistent h) :
    V[O,enc h,out] (go 0 (seed 0)) =
      ∑' m, geoWeight m * (1 / 2 + mass cr (Denumerable.ofNat Code m) h *
        (((column d num den O (enc h) out false m h 0 +
            column d num den O (enc h) out true m h 1) / 2) - 1 / 2)) := by
  let v m := V[O,enc h,out] (go 0 (seed m))
  let g m := V[O,enc h,out] (replayState (enc h) (seed m))
  have hs (m : ℕ) : v m = (v (m + 1) + g m) / 2 := by
    simpa [v, g, bell, instruction, decodeNode, go, seed, transition] using
      value_bell d num den hO.1 (enc h) out (go 0 (seed m))
  rw [show V[O,enc h,out] (go 0 (seed 0)) = v 0 by rfl,
    geo_formula v g (fun m => value_bounds d num den hO.1 _ _ _)
      (fun m => value_bounds d num den hO.1 _ _ _) hs]
  apply tsum_congr
  intro m
  have he := replay_eq d num den hO cr hcr out m [] h (by simpa using hc)
  have hn : mass cr (Denumerable.ofNat Code m) [] = 1 := by simp [mass, historyMass]
  simp only [List.nil_append, List.length_nil, hn, one_mul] at he
  rw [root_eq d num den hO.1] at he
  congr 1
  change V[O,enc h,out] (replayState (enc h) (m, 0, [], false, false, false)) = _
  linarith only [he]

private noncomputable def orient (out first : Bool) (x : ℝ) : ℝ :=
  if out = first then x else 1 - x

private lemma orient_mean (out first : Bool) (p f : Fin 2 → ℝ) (hp : ∑ i, p i = 1) :
    orient out first (∑ i, p i * f i) = ∑ i, p i * orient out first (f i) := by
  by_cases hb : out = first
  · simp [orient, hb]
  · simp only [orient, hb, ite_false, mul_sub, mul_one, Finset.sum_sub_distrib, hp]

private lemma orient_stage (out first : Bool) (δ v : ℝ) (a c : Fin 2) :
    (1 - δ) * reward out first a c + δ * orient out first v =
      orient out first ((1 - δ) * (G.payoff a c : ℝ) + δ * v) := by
  by_cases he : out = first <;> simp [reward, orient, he]; ring

private lemma mean_error (p f g : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ε : ℝ) (he : ∀ i, |f i - g i| ≤ ε) :
    |(∑ i, p i * f i) - ∑ i, p i * g i| ≤ ε := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |p i * f i - p i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p i * ε := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (he i) (hp i)
    _ = ε := by rw [← Finset.sum_mul, hs, one_mul]

private noncomputable def stageFinite (cr : Code → List Bool → ℝ) (T : Code)
    (π : Policy (Fin 2) (Fin 2)) (δ : ℝ) (k : ℕ) (h : Hist) (a : Fin 2) : ℝ :=
  ∑ c, colProb cr T h c *
    ((1 - δ) * (G.payoff a c : ℝ) +
      δ * ((1 - δ) * componentFinite G (machKernel cr T) π δ k (finiteChild G h a c)))

private lemma component_deviation_later (K : FiniteOpponentSemimeasure 2 2)
    (π : Policy (Fin 2) (Fin 2)) (δ : ℝ) (h : Hist) (a : Fin 2)
    (k : ℕ) (g : Hist) (hg : h.length < g.length) :
    componentFinite G K (deviation π h a) δ k g = componentFinite G K π δ k g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [componentFinite, componentFinite]
    have hne : g ≠ h := fun he => (ne_of_gt hg) (congrArg List.length he)
    simp only [deviation, ite_eq_right hne]
    refine Finset.sum_congr rfl fun r _ => congrArg (fun v => (π g r).toReal * v) ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih (finiteChild G g r b) (by simp [finiteChild]; omega)]

private lemma stageFinite_eq {O : Oracle} (hO : IsStepReflective O) (cr : Code → List Bool → ℝ)
    (hcr : ∀ T y, Cross O T y (cr T y)) (T : Code) (π : Policy (Fin 2) (Fin 2))
    (δ : ℝ) (k : ℕ) (h : Hist) (a : Fin 2) :
    stageFinite cr T π δ k h a =
      (1 - δ) * componentFinite G (machKernel cr T) (deviation π h a) δ (k + 1) h := by
  rw [componentFinite, Finset.sum_eq_single a]
  · simp only [show deviation π h a h = PMF.pure a by simp [deviation],
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul, Finset.mul_sum, stageFinite]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [component_deviation_later _ π δ h a k _ (by simp [finiteChild]),
      kernel_real hO cr hcr]
    ring
  · intro r _ hra
    have hhere : deviation π h a h = PMF.pure a := by simp [deviation]
    simp [hhere, PMF.pure_apply_of_ne _ _ hra]
  · simp

-- A horizon truncation changes the stopped reward only when the rollout continues at
-- every one of its first k + 1 rounds, an event of probability δ^(k + 1).
private lemma rollout_error {O : Oracle} (hO : IsStepReflective O) (cr : Code → List Bool → ℝ)
    (hcr : ∀ T y, Cross O T y (cr T y)) (x : List Bool) (out first : Bool) (m : ℕ)
    (A : Code) (hA : ∀ x σ, nodeAt A x σ =
      match σ with
      | [] => some (.query (agentQuery d x))
      | b :: _ => some (.out b))
    (hd : 0 < den) {δ : ℝ} (hδ : (num : ℝ) / den = δ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (k : ℕ) (h : Hist) (a : Fin 2) :
    |column d num den O x out first m h a -
      orient out first ((1 - δ) * componentFinite G (machKernel cr (Denumerable.ofNat Code m))
        (deviation (policyOf O A) h a) δ (k + 1) h)| ≤ δ ^ (k + 1) := by
  let T := Denumerable.ofNat Code m
  let K := machKernel cr T
  let π := policyOf O A
  let F (k : ℕ) (h : Hist) := (1 - δ) * componentFinite G K π δ k h
  have ha (h : Hist) (a : Fin 2) : (π h a).toReal = actProb O d h a :=
    agent_policy hO.1 hA h a
  have hp (h : Hist) (c : Fin 2) : 0 ≤ colProb cr T h c := by
    rw [← kernel_real hO cr hcr]
    exact ENNReal.toReal_nonneg
  have hu (k : ℕ) (h : Hist) :
      F (k + 1) h = ∑ a, actProb O d h a * stageFinite cr T π δ k h a := by
    simp only [F, componentFinite, Finset.mul_sum, stageFinite, K, kernel_real hO cr hcr, ha]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hc : 0 ≤ (num : ℝ) / den ∧ (num : ℝ) / den ≤ 1 := hδ ▸ ⟨hδ0, hδ1.le⟩
  have stage_error (k : ℕ)
      (ih : ∀ g, |later d num den O x out first m g - orient out first (F k g)| ≤ δ ^ k)
      (h : Hist) (a : Fin 2) :
      |column d num den O x out first m h a - orient out first (stageFinite cr T π δ k h a)|
        ≤ δ ^ (k + 1) := by
    rw [column_eq d num den hO cr hcr x out first m h a hd hc, hδ, stageFinite,
      orient_mean out first _ _ (colProb_sum cr T h)]
    refine mean_error _ _ _ (hp h) (colProb_sum cr T h) _ fun c => ?_
    rw [← orient_stage, show ∀ v w z, |z + δ * v - (z + δ * w)| = δ * |v - w| by
      intro v w z
      rw [show z + δ * v - (z + δ * w) = δ * (v - w) by ring, abs_mul, abs_of_nonneg hδ0]]
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (ih _) hδ0
  have later_error (k : ℕ) (g : Hist) :
      |later d num den O x out first m g - orient out first (F k g)| ≤ δ ^ k := by
    induction k generalizing g with
    | zero =>
      have hb := value_bounds d num den hO.1 x out (go 3 (m, 0, enc g, first, false, false))
      change 0 ≤ later d num den O x out first m g ∧ later d num den O x out first m g ≤ 1 at hb
      by_cases he : out = first
      · rw [show orient out first (F 0 g) = 0 by simp [orient, he, F, componentFinite],
          sub_zero, pow_zero, abs_of_nonneg hb.1]
        exact hb.2
      · simp only [F, componentFinite, mul_zero, orient, he, ite_false, sub_zero, pow_zero]
        exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
    | succ k ih =>
      rw [later_eq d num den hO.1, hu, orient_mean out first _ _ (actProb_sum O d g)]
      refine mean_error _ _ _ (fun a => ?_) (actProb_sum O d g) _ (stage_error k ih g)
      rw [← ha]
      exact ENNReal.toReal_nonneg
  rw [← stageFinite_eq hO cr hcr]
  exact stage_error k (later_error k) h a

private lemma normalized_component_bounds (K : FiniteOpponentSemimeasure 2 2)
    (π : Policy (Fin 2) (Fin 2)) {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ < 1) (k : ℕ) (h : Hist) :
    0 ≤ (1 - δ) * componentFinite G K π δ k h ∧
      (1 - δ) * componentFinite G K π δ k h ≤ 1 := by
  obtain ⟨hl, hr⟩ := component_finite_bound G K π δ hd0 hd1 k h
  have hp := sub_pos.mpr hd1
  refine ⟨mul_nonneg hp.le hl, ?_⟩
  calc
    _ ≤ (1 - δ) * (1 - δ)⁻¹ := mul_le_mul_of_nonneg_left hr hp.le
    _ = 1 := mul_inv_cancel₀ hp.ne'

private lemma real_wt (T : Code) : (wt T).toReal = geoWeight (Encodable.encode T) := by
  simp [wt, geoWeight, ENNReal.toReal_pow]

private lemma reindex (cr : Code → List Bool → ℝ) (h : Hist) (f : Code → ℝ) :
    (∑' m : ℕ, geoWeight m * mass cr (Denumerable.ofNat Code m) h * f (Denumerable.ofNat Code m)) =
      ∑' T : Code, ((zeta cr).weight T * G.historyMass ((zeta cr).kernel T) h).toReal * f T := by
  have he := (Denumerable.eqv Code).symm.tsum_eq
    (fun T => ((zeta cr).weight T * G.historyMass ((zeta cr).kernel T) h).toReal * f T)
  simpa [Function.comp_def, Denumerable.eqv, zeta, ENNReal.toReal_mul, real_wt, mass]
    using he

private lemma evidence_sum (cr : Code → List Bool → ℝ) (h : Hist) :
    HasSum (fun T : Code => ((zeta cr).weight T * G.historyMass ((zeta cr).kernel T) h).toReal)
      (evidenceReal G (zeta cr) h) := by
  have ht : G.evidence (zeta cr) h ≠ ⊤ :=
    ((finite_evidence_le_one G (zeta cr) h).trans_lt ENNReal.one_lt_top).ne
  change HasSum _ (∑' T : Code, (zeta cr).weight T * G.historyMass ((zeta cr).kernel T) h).toReal
  rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top ht)]
  exact ENNReal.hasSum_toReal ht

private lemma real_mass_sum (cr : Code → List Bool → ℝ) (h : Hist) :
    ∑' m : ℕ, geoWeight m * mass cr (Denumerable.ofNat Code m) h =
      evidenceReal G (zeta cr) h := by
  simpa using (reindex cr h (fun _ => 1)).trans (by simpa using (evidence_sum cr h).tsum_eq)

private lemma weighted_orient_finite (cr : Code → List Bool → ℝ) (out first : Bool)
    (π : Policy (Fin 2) (Fin 2)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (k : ℕ) (h : Hist) :
    (∑' m, geoWeight m * mass cr (Denumerable.ofNat Code m) h *
        orient out first ((1 - δ) * componentFinite G (machKernel cr (Denumerable.ofNat Code m)) π δ k h)) =
      evidenceReal G (zeta cr) h * orient out first ((1 - δ) * G.finiteValue (zeta cr) π δ k h) := by
  let f (T : Code) := (1 - δ) * componentFinite G (machKernel cr T) π δ k h
  let w (T : Code) := ((zeta cr).weight T * G.historyMass ((zeta cr).kernel T) h).toReal
  let E := evidenceReal G (zeta cr) h
  let j := (1 - δ) * G.finiteValue (zeta cr) π δ k h
  change (∑' m, geoWeight m * mass cr (Denumerable.ofNat Code m) h *
    orient out first (f (Denumerable.ofNat Code m))) = E * orient out first j
  rw [reindex cr h (fun T => orient out first (f T))]
  change (∑' T, w T * orient out first (f T)) = E * orient out first j
  have hw : HasSum w E := evidence_sum cr h
  have hz : HasSum (fun T => w T * f T) (E * j) := by
    have hs := (weighted_finiteValue_eq G (zeta cr) π δ hδ0 hδ1 k h).mul_left (1 - δ)
    have hs' := hs.congr_fun (g := fun T => w T * f T) (fun T => by
      change w T * ((1 - δ) * componentFinite G (machKernel cr T) π δ k h) =
        (1 - δ) * (w T * componentFinite G (machKernel cr T) π δ k h)
      ring)
    rw [show (1 - δ) * (E * G.finiteValue (zeta cr) π δ k h) = E * j by dsimp [j]; ring] at hs'
    exact hs'
  by_cases ho : out = first
  · simpa [orient, ho] using hz.tsum_eq
  · simp only [orient, ho, ite_false, mul_sub, mul_one]
    rw [hw.summable.tsum_sub hz.summable, hw.tsum_eq, hz.tsum_eq]

private lemma weighted_column {O : Oracle} (hO : IsStepReflective O) (cr : Code → List Bool → ℝ)
    (hcr : ∀ T y, Cross O T y (cr T y)) (x : List Bool) (out first : Bool)
    (A : Code) (hA : ∀ x σ, nodeAt A x σ =
      match σ with
      | [] => some (.query (agentQuery d x))
      | b :: _ => some (.out b))
    (hd : 0 < den) {δ : ℝ} (hδ : (num : ℝ) / den = δ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (h : Hist) (a : Fin 2) :
    (∑' m, geoWeight m * mass cr (Denumerable.ofNat Code m) h *
        column d num den O x out first m h a) =
      evidenceReal G (zeta cr) h *
        orient out first (G.normalizedValue (zeta cr) (deviation (policyOf O A) h a) δ h) := by
  let π := deviation (policyOf O A) h a
  let W (m : ℕ) := geoWeight m * mass cr (Denumerable.ofNat Code m) h
  let F (k : ℕ) (T : Code) := (1 - δ) * componentFinite G (machKernel cr T) π δ (k + 1) h
  let J (k : ℕ) := (1 - δ) * G.finiteValue (zeta cr) π δ (k + 1) h
  let E := evidenceReal G (zeta cr) h
  have hw (m : ℕ) : 0 ≤ W m ∧ W m ≤ geoWeight m :=
    ⟨mul_nonneg (geoWeight_nn m) (mass_bounds cr _ h).1,
      mul_le_of_le_one_right (geoWeight_nn m) (mass_bounds cr _ h).2⟩
  have hlim (m : ℕ) : Tendsto (fun k => W m * orient out first (F k (Denumerable.ofNat Code m)))
      atTop (𝓝 (W m * column d num den O x out first m h a)) := by
    apply Tendsto.const_mul
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).comp (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => dist_nonneg) fun k => ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact rollout_error d num den hO cr hcr x out first m A hA hd hδ hδ0 hδ1 k h a
  have hdom (k m : ℕ) : ‖W m * orient out first (F k (Denumerable.ofNat Code m))‖ ≤ geoWeight m := by
    have hb := normalized_component_bounds (machKernel cr (Denumerable.ofNat Code m)) π hδ0 hδ1 (k + 1) h
    change 0 ≤ F k (Denumerable.ofNat Code m) ∧ F k (Denumerable.ofNat Code m) ≤ 1 at hb
    have ho : |orient out first (F k (Denumerable.ofNat Code m))| ≤ 1 := by
      unfold orient
      split
      · rw [abs_of_nonneg hb.1]; exact hb.2
      · rw [abs_of_nonneg (sub_nonneg.mpr hb.2)]; linarith [hb.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw m).1]
    exact (mul_le_of_le_one_right (hw m).1 ho).trans (hw m).2
  have hleft := tendsto_tsum_of_dominated_convergence geoWeight_summable hlim
    (Filter.Eventually.of_forall hdom)
  have heq (k : ℕ) :
      (∑' m, W m * orient out first (F k (Denumerable.ofNat Code m))) =
        E * orient out first (J k) :=
    weighted_orient_finite cr out first π hδ0 hδ1 (k + 1) h
  have hright : Tendsto (fun k => E * orient out first (J k)) atTop
      (𝓝 (E * orient out first (G.normalizedValue (zeta cr) π δ h))) := by
    apply Tendsto.const_mul
    have hJ : Tendsto J atTop (𝓝 (G.normalizedValue (zeta cr) π δ h)) :=
      ((horizon_limit G (zeta cr) π hδ0 hδ1 h).comp (tendsto_add_atTop_nat 1)).const_mul _
    by_cases ho : out = first
    · simpa [orient, ho] using hJ
    · simpa only [orient, ho, ite_false] using tendsto_const_nhds.sub hJ
  have heq' : (fun k => ∑' m, W m * orient out first (F k (Denumerable.ofNat Code m))) =
      fun k => E * orient out first (J k) := funext heq
  rw [heq'] at hleft
  exact tendsto_nhds_unique hleft hright

private lemma decider_law {O : Oracle} (hO : IsStepReflective O) (cr : Code → List Bool → ℝ)
    (hcr : ∀ T y, Cross O T y (cr T y))
    (hD : ∀ x σ, nodeAt d x σ = decodeNode (instruction d x (replay num den x σ)))
    (A : Code) (hA : ∀ x σ, nodeAt A x σ =
      match σ with
      | [] => some (.query (agentQuery d x))
      | b :: _ => some (.out b))
    (hd : 0 < den) {δ : ℝ} (hδ : (num : ℝ) / den = δ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (h : Hist) (hE : 0 < G.evidence (zeta cr) h)
    (out : Bool) :
    outProb O d (enc h) out =
      1 / 2 + evidenceReal G (zeta cr) h / 2 *
        (orient out false (G.normalizedValue (zeta cr) (deviation (policyOf O A) h 0) δ h) +
          orient out true (G.normalizedValue (zeta cr) (deviation (policyOf O A) h 1) δ h) - 1) := by
  have hv : outProb O d (enc h) out = V[O,enc h,out] (go 0 (seed 0)) := by
    simp only [outProb, value, ← run_eq d num den hD]
    rfl
  rw [hv, root_mixture d num den hO cr hcr out h (evidence_consistent cr h hE)]
  let M (m : ℕ) := mass cr (Denumerable.ofNat Code m) h
  let C₀ (m : ℕ) := column d num den O (enc h) out false m h 0
  let C₁ (m : ℕ) := column d num den O (enc h) out true m h 1
  have hs₀ : Summable (fun m => geoWeight m * (M m * C₀ m)) := geo_summable fun m => by
    have hm := mass_bounds cr (Denumerable.ofNat Code m) h
    have hb : 0 ≤ C₀ m ∧ C₀ m ≤ 1 := value_bounds d num den hO.1 _ _ _
    exact ⟨mul_nonneg hm.1 hb.1, (mul_le_of_le_one_right hm.1 hb.2).trans hm.2⟩
  have hs₁ : Summable (fun m => geoWeight m * (M m * C₁ m)) := geo_summable fun m => by
    have hm := mass_bounds cr (Denumerable.ofNat Code m) h
    have hb : 0 ≤ C₁ m ∧ C₁ m ≤ 1 := value_bounds d num den hO.1 _ _ _
    exact ⟨mul_nonneg hm.1 hb.1, (mul_le_of_le_one_right hm.1 hb.2).trans hm.2⟩
  have hs : Summable (fun m => geoWeight m * M m) := geo_summable fun m => mass_bounds cr _ h
  have hlaw₀ := weighted_column d num den hO cr hcr (enc h) out false A hA hd hδ hδ0 hδ1 h 0
  have hlaw₁ := weighted_column d num den hO cr hcr (enc h) out true A hA hd hδ hδ0 hδ1 h 1
  calc
    _ = ∑' m, (geoWeight m * (1 / 2) +
        ((geoWeight m * (M m * C₀ m)) + (geoWeight m * (M m * C₁ m)) -
          geoWeight m * M m) * (1 / 2)) := by
      refine tsum_congr fun m => ?_
      dsimp [M, C₀, C₁]
      ring
    _ = _ := by
      rw [(geoWeight_summable.mul_right _).tsum_add (((hs₀.add hs₁).sub hs).mul_right _),
        tsum_mul_right, tsum_mul_right, geoWeight_sum,
        (hs₀.add hs₁).tsum_sub hs, hs₀.tsum_add hs₁, real_mass_sum cr h]
      simp only [C₀, C₁, M, ← mul_assoc, hlaw₀, hlaw₁]
      ring

end Machine

end CompileGreedyProof

open CompileGreedyProof in
lemma s2f_compile_greedy (δ : ℚ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (O : Query → ℝ) (hO : IsStepReflective O) (cr : Code → List Bool → ℝ) (hcr : ∀ T y, Cross O T y (cr T y)) :
    ∃ A : Code,
      (∀ h : Hist, outProb O A (enc h) true + outProb O A (enc h) false = 1) ∧
      ∀ (h : Hist) (a : Fin 2), 0 < matchingPenniesGame.evidence (zeta cr) h →
        matchingPenniesGame.normalizedValue (zeta cr)
            (fun (g : Hist) => @ite _ (g = h) (Classical.propDecidable _) (PMF.pure a) (policyOf O A g)) (δ : ℝ) h ≤
          matchingPenniesGame.normalizedValue (zeta cr) (policyOf O A) (δ : ℝ) h := by
  have hd : 0 < δ.den := δ.den_pos
  have hδ : (δ.num.toNat : ℝ) / δ.den = (δ : ℝ) := by
    rw [Rat.cast_def, ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hδ0)]
  have hδ0' : 0 ≤ (δ : ℝ) := by exact_mod_cast hδ0
  have hδ1' : (δ : ℝ) < 1 := by exact_mod_cast hδ1
  obtain ⟨d, hD⟩ := decider_code δ.num.toNat δ.den
  obtain ⟨A, hA⟩ := agent_code d
  refine ⟨A, fun h => agent_halts hO.1 hA (enc h), ?_⟩
  intro h a he
  have ht := decider_law d δ.num.toNat δ.den hO cr hcr hD A hA hd hδ hδ0' hδ1' h he true
  have hf := decider_law d δ.num.toNat δ.den hO cr hcr hD A hA hd hδ hδ0' hδ1' h he false
  simp [orient] at ht hf
  have hsum : outProb O d (enc h) true + outProb O d (enc h) false = 1 := by
    rw [ht, hf]
    ring
  have hp : 0 < evidenceReal G (zeta cr) h :=
    ENNReal.toReal_pos he.ne' ((finite_evidence_le_one G (zeta cr) h).trans_lt
      ENNReal.one_lt_top).ne
  refine greedy_of_comparison hO hA cr hδ0' hδ1' h a hsum (half_pos hp) ?_
  rw [ht]
  ring

namespace OneShotOptimalProof

open RewardableZeroCounterGame Filter
open scoped Topology

variable {m n : ℕ} {Index : Type*}
variable (G : RewardableZeroCounterGame m n) (P : FiniteSemimeasurePrior m n Index)

local notation "H" => History (Fin m) (Fin n)
local notation "Pol" => Policy (Fin m) (Fin n)

private noncomputable def deviation (π : Pol) (h : H) (a : Fin m) : Pol :=
  fun g => @ite _ (g = h) (Classical.propDecidable _) (PMF.pure a) (π g)

private theorem finiteValue_deviation_later (π : Pol) (δ : ℝ) (h : H) (a : Fin m)
    (k : ℕ) (g : H) (hg : h.length < g.length) :
    G.finiteValue P (deviation π h a) δ k g = G.finiteValue P π δ k g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [finiteValue, finiteValue]
    have hne : g ≠ h := fun he => (ne_of_gt hg) (congrArg List.length he)
    simp only [deviation, ite_eq_right hne]
    refine Finset.sum_congr rfl fun r _ => congrArg (fun v => (π g r).toReal * v) ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih (g ++ [(r, G.percept r b)]) (by simpa using hg.trans (Nat.lt_succ_self g.length))]

variable [NeZero m] [NeZero n]

private theorem horizon_bdd (π : Pol) {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ < 1) (h : H) :
    BddAbove (Set.range fun k => G.finiteValue P π δ k h) := by
  refine ⟨(1 - δ)⁻¹, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (finite_value_bounds G P π δ hd0 hd1).2.2 k h

private theorem horizon_limit (π : Pol) {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ < 1) (h : H) :
    Tendsto (fun k => G.finiteValue P π δ k h) atTop (𝓝 (G.discountedValue P π δ h)) :=
  tendsto_atTop_ciSup ((finite_value_bounds G P π δ hd0 hd1).2.1 h)
    (horizon_bdd G P π hd0 hd1 h)

private theorem deviation_value (π : Pol) {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ < 1)
    (h : H) (a : Fin m) :
    G.discountedValue P (deviation π h a) δ h =
      stageActionVal G P δ (G.discountedValue P π δ) h a := by
  have hstep (k : ℕ) :
      G.finiteValue P (deviation π h a) δ (k + 1) h =
        stageActionVal G P δ (G.finiteValue P π δ k) h a := by
    have hhere : deviation π h a h = PMF.pure a := by simp [deviation]
    rw [finiteValue, hhere, Finset.sum_eq_single a]
    · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, stageActionVal, finiteChild]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [finiteValue_deviation_later G P π δ h a k _ (by simp)]
    · intro r _ hra
      simp [PMF.pure_apply_of_ne _ _ hra]
    · simp
  have hdev := (horizon_limit G P (deviation π h a) hd0 hd1 h).comp
    (tendsto_add_atTop_nat 1)
  have haction : Tendsto (fun k => stageActionVal G P δ (G.finiteValue P π δ k) h a)
      atTop (𝓝 (stageActionVal G P δ (G.discountedValue P π δ) h a)) := by
    unfold stageActionVal
    exact tendsto_finsetSum _ fun b _ =>
      tendsto_const_nhds.mul (tendsto_const_nhds.add
        (tendsto_const_nhds.mul (horizon_limit G P π hd0 hd1 _)))
  exact tendsto_nhds_unique (by simpa only [Function.comp_def, hstep] using hdev) haction

theorem normalized_optimal (π : Pol) {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ < 1)
    (hπ : ∀ (h : H) (a : Fin m), 0 < G.evidence P h →
      G.normalizedValue P (deviation π h a) δ h ≤ G.normalizedValue P π δ h) :
    ∀ (h : H) (ρ : Pol), 0 < G.evidence P h →
      G.normalizedValue P ρ δ h ≤ G.normalizedValue P π δ h := by
  have hdiscount : 0 < 1 - δ := sub_pos.mpr hd1
  have haction (h : H) (a : Fin m) (he : 0 < G.evidence P h) :
      stageActionVal G P δ (G.discountedValue P π δ) h a ≤ G.discountedValue P π δ h := by
    rw [← deviation_value G P π hd0 hd1 h a]
    exact le_of_mul_le_mul_left (hπ h a he) hdiscount
  have hchild {h : H} (a : Fin m) (b : Fin n) (he : 0 < G.evidence P h)
      (hb : 0 < G.predictReal P h b) : 0 < G.evidence P (finiteChild G h a b) := by
    have hfinite := ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne
    have hp : 0 < evidenceReal G P (finiteChild G h a b) := by
      rw [← (finite_evidence_step G P h a).1 b]
      exact mul_pos (ENNReal.toReal_pos he.ne' hfinite) hb
    exact (ENNReal.toReal_pos_iff.mp hp).1
  intro h ρ he
  have hfinite (k : ℕ) (g : H) (hg : 0 < G.evidence P g) :
      G.finiteValue P ρ δ k g ≤ G.discountedValue P π δ g := by
    induction k generalizing g with
    | zero => exact le_ciSup (horizon_bdd G P π hd0 hd1 g) 0
    | succ k ih =>
      rw [finiteValue]
      calc
        _ ≤ ∑ a : Fin m, (ρ g a).toReal * G.discountedValue P π δ g := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine le_trans ?_ (haction g a hg)
          unfold stageActionVal
          refine Finset.sum_le_sum fun b _ => ?_
          by_cases hb : G.predictReal P g b = 0
          · simp [hb]
          · have hpos : 0 < G.predictReal P g b := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb)
            exact mul_le_mul_of_nonneg_left
              (add_le_add_right (mul_le_mul_of_nonneg_left
                (ih _ (hchild a b hg hpos)) hd0) _) hpos.le
        _ = G.discountedValue P π δ g := by
          rw [← Finset.sum_mul, finite_policy_toReal_sum, one_mul]
  exact mul_le_mul_of_nonneg_left (ciSup_le fun k => hfinite k h he) hdiscount.le

end OneShotOptimalProof

lemma s2f_one_shot_optimal (δ : ℚ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (cr : Code → List Bool → ℝ) (π : Policy (Fin 2) (Fin 2))
    (hπ : ∀ (h : Hist) (a : Fin 2), 0 < matchingPenniesGame.evidence (zeta cr) h →
      matchingPenniesGame.normalizedValue (zeta cr)
          (fun (g : Hist) => @ite _ (g = h) (Classical.propDecidable _) (PMF.pure a) (π g)) (δ : ℝ) h ≤
        matchingPenniesGame.normalizedValue (zeta cr) π (δ : ℝ) h) :
    ∀ (h : Hist) (ρ : Policy (Fin 2) (Fin 2)), 0 < matchingPenniesGame.evidence (zeta cr) h →
      matchingPenniesGame.normalizedValue (zeta cr) ρ (δ : ℝ) h ≤
        matchingPenniesGame.normalizedValue (zeta cr) π (δ : ℝ) h := by
  exact OneShotOptimalProof.normalized_optimal matchingPenniesGame (zeta cr) π
    (by exact_mod_cast hδ0) (by exact_mod_cast hδ1) hπ

theorem optimal_agent : S2FStatement :=
  by
  unfold S2FStatement
  intro δ hδ0 hδ1 O hO cr hcr
  obtain ⟨A, hhalt, hgreedy⟩ := s2f_compile_greedy δ hδ0 hδ1 O hO cr hcr
  exact ⟨A, hhalt, fun h ρ hev => s2f_one_shot_optimal δ hδ0 hδ1 cr (policyOf O A) hgreedy h ρ hev⟩

end Paper3.LiteralS2F
