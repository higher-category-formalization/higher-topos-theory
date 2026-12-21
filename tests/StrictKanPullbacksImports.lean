module

import HigherToposTheory.Chapter4.StrictKanPullbacks

/-!
Narrow-import witnesses for the strict pullback squares of Kan complexes in `spaces` (the
`Λ²₂` case of HTT Theorem 4.2.4.1 for spaces). This file is itself a module, so it sees only
what `HigherToposTheory.Chapter4.StrictKanPullbacks` exports publicly: the square, the
pullback theorem, the cone charts and the section computation are all available, and the
hypotheses are stated with the exported names alone.
-/

open CategoryTheory Limits SSet HomotopicalAlgebra HigherToposTheory
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse sectionSpaceRestriction uliftHornIso)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace StrictKanPullbacksImportTests

/-- The square of a strict pullback is a pullback square, and its cone restricts to the
lifted cospan on `Λ²₂`. -/
example {P A B S : SSet.{u}} [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    (fst : P ⟶ A) (snd : P ⟶ B) (f : A ⟶ S) (g : B ⟶ S) (h : IsPullback fst snd f g)
    [Fibration f] :
    IsPullbackSquare (strictKanSquareNerve fst snd f g h.w) ∧
      simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ liftedSquareConeChart =
        (uliftHornIso.{u, u + 1} 2 2).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map
          (horn22IsoNerveCospan.hom ≫ nerveMap cospanPosetInclusion) :=
  ⟨isPullbackSquare_strictKanSquareNerve fst snd f g h, liftedSquareConeChart_base⟩

/-- The section computation for the relative nerve uses only exported names. -/
example (H : SquarePoset.{u} ⥤ SSet.{u}) (hH : ∀ a, (H.obj a).KanComplex)
    (f₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩) (f₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩)
    (g₁ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) (g₂ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩)
    (hpb : IsPullback (H.map f₁) (H.map f₂) (H.map g₁) (H.map g₂)) [Fibration (H.map g₁)] :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction
      (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})) (relativeNerveProjection H)
      squareConeChart) ∧
    IsLimitDiagram (liftedSquareConeChart ≫ strictKanDiagramNerve H hH) :=
  ⟨hasSimplicialHomotopyInverse_relativeNerve_squareConeRestriction H hH f₁ f₂ g₁ g₂ hpb,
    isLimitDiagram_strictKanSquare H hH f₁ f₂ g₁ g₂ hpb⟩

end StrictKanPullbacksImportTests

/-! Resolve all public declaration names explicitly. -/
example : List Lean.Name := [
  ``HigherToposTheory.RelativeNerve.LiesAbove,
  ``HigherToposTheory.RelativeNerve.LiesAbove.comp,
  ``HigherToposTheory.RelativeNerve.LiesAbove.of_le,
  ``HigherToposTheory.RelativeNerve.liesAbove_of_vertices,
  ``HigherToposTheory.RelativeNerve.strictSection,
  ``HigherToposTheory.RelativeNerve.strictSection_restriction,
  ``HigherToposTheory.RelativeNerve.map_strictSection,
  ``HigherToposTheory.RelativeNerve.isIso_strictSection_point,
  ``HigherToposTheory.cospanPosetInclusion,
  ``HigherToposTheory.squareConeChart,
  ``HigherToposTheory.squareConeChart_apex,
  ``HigherToposTheory.squareConeChart_base,
  ``HigherToposTheory.hasSimplicialHomotopyInverse_relativeNerve_squareConeRestriction,
  ``HigherToposTheory.strictKanDiagram_relativeNerve_classifies,
  ``HigherToposTheory.liftedSquareConeChart,
  ``HigherToposTheory.liftedSquareConeChart_base,
  ``HigherToposTheory.liftedSquareConeChart_apex,
  ``HigherToposTheory.isLimitDiagram_strictKanSquare,
  ``HigherToposTheory.isPullbackSquare_strictKanDiagram,
  ``HigherToposTheory.strictSquareDiagram,
  ``HigherToposTheory.strictSquareDiagram_kanComplex,
  ``HigherToposTheory.strictKanSquareNerve,
  ``HigherToposTheory.isPullbackSquare_strictKanSquareNerve]
