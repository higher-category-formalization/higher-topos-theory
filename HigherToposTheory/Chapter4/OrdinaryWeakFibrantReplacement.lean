module

public import HigherToposTheory.Chapter4.OrdinaryWeightedCofibrantCover
public import HigherToposTheory.Chapter1.SimplicialModelCategoryOpposite
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Weak fibrant replacement of ordinary diagrams

A strict diagram in the original simplicial model category has a natural
pointwise weak equivalence to a pointwise fibrant strict diagram. The
construction is dual to the weighted cofibrant cover and uses the
original cotensors and small limits.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite

namespace HigherToposTheory

universe u v w

variable {I : Type u} [SmallCategory I] {A : Type v} [Category.{w} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- A strict replacement with fibrant values and weak-equivalence components. -/
structure WeakFibrantDiagramReplacement (X : I ⥤ A) where
  target : I ⥤ A
  η : X ⟶ target
  fibrant : ∀ j, IsFibrant (target.obj j)
  weakEquivalence : ∀ j, WeakEquivalence (η.app j)

/-- The original small limits and simplicial model axioms give weak fibrant
replacement on any small ordinary index. -/
theorem nonempty_weakFibrantDiagramReplacement [HasLimitsOfSize.{u,u} A]
    (hA : IsSimplicialModelCategory.{u} A) (X : I ⥤ A) :
    Nonempty (WeakFibrantDiagramReplacement X) := by
  obtain ⟨Q, q, hQ, hq⟩ :=
    OrdinaryWeightedCofibrantCover.exists_pointwiseWeakCofibrantCover hA.op X.op
  let η := X.opUnopIso.inv ≫ NatTrans.unop (F := Q) (G := X.op) q
  refine ⟨Q.unop, η, fun j ↦ ?_, fun j ↦ ?_⟩
  · exact (isFibrant_iff_of_isTerminal (initial.to (Q.obj (op j))).unop
      initialIsInitial.unop).2 ((fibration_unop_iff _).2 (hQ (op j)))
  · let : WeakEquivalence (q.app (op j)).unop := (weakEquivalences_unop_iff _).2 (hq (op j))
    change WeakEquivalence (X.opUnopIso.inv.app j ≫ (q.app (op j)).unop)
    infer_instance

/-- Choose a strict weak fibrant replacement with values in the given model category. -/
noncomputable def weakFibrantDiagramReplacement [HasLimitsOfSize.{u,u} A]
    (hA : IsSimplicialModelCategory.{u} A) (X : I ⥤ A) : WeakFibrantDiagramReplacement X :=
  (nonempty_weakFibrantDiagramReplacement hA X).some

end HigherToposTheory
