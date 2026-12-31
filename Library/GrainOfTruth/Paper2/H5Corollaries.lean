import Library.GrainOfTruth.Paper2.H5AbstractImpossibility
import Library.GrainOfTruth.Paper2.Task1b2
import Library.GrainOfTruth.Paper2.Task3A

/-!
# H5-A corollaries: Task1b2 and Task 3A re-derived from the abstract theorem

`H5Abstract.abstract_impossibility` is instantiated at two closed classes:
* `computableClass` (`mem = Computable`) gives `Task1b2Statement`;
* `oracleClass X` (`mem = ComputableIn (oracleSet X)`) gives `Task3ARelativizedStatement`.
Neither proof uses `Task1b2.target` or `Task3A.target`: the conclusions come from H5-A alone,
because `DetEst`, `CoversPureIn` and `SelfDomIn` unfold to the instance-specific definitions.
-/

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite

namespace H5Corollaries

section Closure

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {O : Set (ℕ →. ℕ)}

theorem computableIn_comp {f : β → γ} {g : α → β}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => f (g a)) := by
  unfold ComputableIn RecursiveIn at *
  apply (Nat.RecursiveIn.comp hf hg).of_eq
  intro n
  cases Encodable.decode (α := α) n <;> simp [Encodable.encodek]

theorem computableIn_pair {f : α → β} {g : α → γ}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => (f a, g a)) := by
  unfold ComputableIn RecursiveIn at *
  apply (Nat.RecursiveIn.pair hf hg).of_eq
  intro n
  cases Encodable.decode (α := α) n <;> simp [Seq.seq]

theorem computableIn_natRec {g : α → β} {step : α × ℕ × β → β}
    (hg : ComputableIn O g) (hs : ComputableIn O step) :
    ComputableIn O (fun p : α × ℕ =>
      Nat.rec (motive := fun _ => β) (g p.1) (fun k b => step (p.1, k, b)) p.2) := by
  unfold ComputableIn RecursiveIn at hg hs ⊢
  apply (Nat.RecursiveIn.prec hg hs).of_eq
  intro x
  rcases hu : Nat.unpair x with ⟨a, k⟩
  have hx : x = Nat.pair a k := by
    simpa only [hu] using (Nat.pair_unpair x).symm
  subst x
  rw [Encodable.decode_prod_val]
  simp only [Nat.unpair_pair, Encodable.decode_nat]
  clear hu
  cases ha : Encodable.decode (α := α) a with
  | none =>
    simp only [Option.bind_none]
    induction k with
    | zero => simp
    | succ k ih =>
      change Part.bind _ _ = _
      rw [ih]
      simp
  | some a' =>
    simp only [Option.bind_some, Option.map_some]
    induction k with
    | zero => rfl
    | succ k ih =>
      change Part.bind _ _ = _
      rw [ih]
      simp [ha]

end Closure

/-- `Computable` is a closed class (the Task1b2 instance). -/
def computableClass : H5Abstract.ClosedClass where
  mem f := Computable f
  of_computable h := h
  comp hf hg := hf.comp hg
  pair hf hg := hf.pair hg
  nat_rec hg hs :=
    Computable.nat_rec Computable.snd (hg.comp Computable.fst)
      (hs.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂

/-- `ComputableIn (oracleSet X)` is a closed class for every oracle `X` (the Task 3A instance). -/
def oracleClass (X : ℕ → Bool) : H5Abstract.ClosedClass where
  mem f := ComputableIn (GrainOfTruth.Games.Task3A.oracleSet X) f
  of_computable h := h.computableIn
  comp := computableIn_comp
  pair := computableIn_pair
  nat_rec := computableIn_natRec

/-- Task1b2 as a corollary of H5-A. -/
theorem task1b2_of_abstract : GrainOfTruth.Games.Task1b2.Task1b2Statement := by
  intro m n _ _ Index P hcov hself G
  obtain ⟨ε, hε, h⟩ := H5Abstract.abstract_impossibility computableClass m n Index P hcov hself G
  exact ⟨ε, hε, fun δ hδ0 hδ1 π hπ => h δ hδ0 hδ1 π hπ⟩

/-- Task 3A (every deterministic oracle `X`) as a corollary of H5-A. -/
theorem task3a_of_abstract : GrainOfTruth.Games.Task3A.Task3ARelativizedStatement := by
  intro X m n _ _ Index P hcov hself G
  obtain ⟨ε, hε, h⟩ :=
    H5Abstract.abstract_impossibility (oracleClass X) m n Index P hcov hself G
  exact ⟨ε, hε, fun δ hδ0 hδ1 π hπ => h δ hδ0 hδ1 π hπ⟩

end H5Corollaries
