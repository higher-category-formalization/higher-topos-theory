module
import HigherToposTheory.Chapter7.UniversalColimitProducts

/-!
Narrow-import witnesses for HTT Remark 5.5.8.12: the hypotheses of HTT Lemma 5.5.8.11.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace UniversalColimitProductsImportTests

-- The empty colimit: in an ∞-topos the product with an initial object is initial.
example {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X}
    (hb : IsBinaryProductFamily b)
    (y : (Δ[0] : SSet.{u + 1}) ⟶ X) (c : simplicialRightCone (nerve PEmpty.{u + 2}) ⟶ X)
    (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ CartesianMonoidalCategory.lift (𝟙 X)
      (stdSimplex.isTerminalObj₀.from X ≫ y) ≫ b ≫
        evalAtVertex (simplicialLeftConeVertex binaryProductShape) X) := by
  have : FunctorToTypes.Small.{u} (nerve PEmpty.{u + 2}) := fun d ↦
    have : IsEmpty ((nerve PEmpty.{u + 2}).obj d) := ⟨fun F ↦ (F.obj 0).elim⟩
    inferInstance
  exact (hX.binaryProductPreservesColimitsSeparately hb).1 y c hc

end UniversalColimitProductsImportTests

/-! Resolve these names explicitly to keep the name checks. -/
example : List Lean.Name := [
  ``areHomotopic_binaryProductApex,
  ``HasUniversalColimitsOfShape.binaryProductPreservesColimitsSeparately,
  ``spaces_binaryProductPreservesColimitsSeparately,
  ``spaces_exists_colimitFunctor_preservesFiniteProducts_of_sifted,
  ``HigherToposTheory.IsInfinityTopos.exists_colimitFunctor_preservesFiniteProducts_of_sifted]
