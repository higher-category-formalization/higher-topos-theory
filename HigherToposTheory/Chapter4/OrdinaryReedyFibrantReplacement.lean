module

public import HigherToposTheory.Chapter1.ReedyModelStructure
public import HigherToposTheory.Chapter1.ReedyQuillenEquivalences

/-!
# Pointwise fibrant replacement of ordinary Reedy diagrams

The corrected Reedy model structure of
[HTT Proposition A.2.9.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=859)
gives a strict natural replacement for diagrams in the original model category. Factoring
the map to the terminal diagram gives a natural transformation whose components
are trivial cofibrations and whose target has fibrant values.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite

universe u v w z

namespace HigherToposTheory.ReedyCategory

variable {I : Type u} [Category.{v} I] {A : Type w} [Category.{z} A] [ModelCategory A]
  [HasLimitsOfSize.{v, max u v} A] [HasColimitsOfSize.{v, max u v} A]

/-- The Reedy factorization of a natural transformation as a trivial
cofibration and a fibration gives both properties at every component. -/
theorem exists_pointwiseFactorization {R : ReedyCategory I}
    (hEndo : R.HasTrivialEndomorphisms) {X Y : I ⥤ A} (f : X ⟶ Y) :
    ∃ (Q : I ⥤ A) (i : X ⟶ Q) (p : Q ⟶ Y),
      i ≫ p = f ∧ ∀ j, trivialCofibrations A (i.app j) ∧ Fibration (p.app j) := by
  obtain ⟨M, hC, hF, hW, _, _⟩ := exists_reedyModelCategory R A hEndo
  let : ModelCategory (I ⥤ A) := M
  let d := factorizationData (trivialCofibrations (I ⥤ A)) (fibrations (I ⥤ A)) f
  have hiC := injectiveCofibrations_of_relativeLatchingMap
    (fun _ e he ↦ hEndo.right_eq_id e he)
    ((hC d.i).1 ((cofibration_iff _).2 d.hi.1))
  have hiW := (hW d.i).1 ((weakEquivalence_iff _).2 d.hi.2)
  have hp : reedyFibrations R A d.p :=
    fun j ↦ (fibration_iff _).1 ((hF d.p).1 ((fibration_iff _).2 d.hp) j)
  -- Pass to the opposite to use the sieve-colimit proof for the matching condition.
  have hpOp := (reedyFibrations_iff_op d.p).1 hp
  have hpC := injectiveCofibrations_of_relativeLatchingMap
    (fun _ e he ↦ hEndo.op.right_eq_id e he) (f := NatTrans.op d.p)
    (fun j ↦ (cofibration_iff _).2 (hpOp j))
  refine ⟨d.Z, d.i, d.p, d.fac, fun j ↦ ⟨(mem_trivialCofibrations_iff _).2
    ⟨(injectiveCofibrations_iff d.i).1 hiC j, hiW j⟩, ?_⟩⟩
  exact (cofibration_op_iff _).1 ((injectiveCofibrations_iff _).1 hpC (Opposite.op j))

/-- A strict diagram on a Reedy category with trivial distinguished endomorphisms
admits a natural transformation to a pointwise fibrant diagram whose components
are trivial cofibrations. In particular, pointwise cofibrancy is preserved. -/
theorem exists_pointwiseFibrantReplacement {R : ReedyCategory I}
    (hEndo : R.HasTrivialEndomorphisms) (G₀ : I ⥤ A) :
    ∃ (G : I ⥤ A) (i : G₀ ⟶ G), (∀ j, IsFibrant (G.obj j)) ∧
      (∀ j, Cofibration (i.app j) ∧ WeakEquivalence (i.app j)) := by
  obtain ⟨G, i, p, _, h⟩ := exists_pointwiseFactorization hEndo (terminal.from G₀)
  refine ⟨G, i, fun j ↦ ?_, fun j ↦ (mem_trivialCofibrations_iff _).1 (h j).1⟩
  exact (isFibrant_iff_of_isTerminal (p.app j)
    (terminalIsTerminal.isTerminalObj ((evaluation I A).obj j) _)).2
    (h j).2

end HigherToposTheory.ReedyCategory
