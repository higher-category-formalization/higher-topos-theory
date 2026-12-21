module

import HigherToposTheory.Chapter4.StrictKanPullbacks

/-!
Narrow-import witnesses for the strict pullback squares of Kan complexes in `spaces` (the
`Λ²₂` case of HTT Theorem 4.2.4.1 for spaces). This file is itself a module, so it sees only
what `HigherToposTheory.Chapter4.StrictKanPullbacks` exports publicly. It checks that a
consumer can identify the square: its diagram, its vertices and its edges are computed from
the exported names alone.
-/

open CategoryTheory Limits SSet HomotopicalAlgebra HigherToposTheory Opposite EnrichedCategory
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse sectionSpaceRestriction uliftHornIso)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace StrictKanPullbacksImportTests

section Square

variable {P A B S : SSet.{u}} (fst : P ⟶ A) (snd : P ⟶ B) (f : A ⟶ S) (g : B ⟶ S)
  (w : fst ≫ f = snd ≫ g)

/-- The diagram of the square is exposed: its corners are the given simplicial sets. -/
example : (strictSquareDiagram fst snd f g w).obj ⟨(0, 0)⟩ = P ∧
    (strictSquareDiagram fst snd f g w).obj ⟨(1, 0)⟩ = A ∧
    (strictSquareDiagram fst snd f g w).obj ⟨(0, 1)⟩ = B ∧
    (strictSquareDiagram fst snd f g w).obj ⟨(1, 1)⟩ = S :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Its arrows are the given maps. -/
example (φ₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩)
    (φ₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩)
    (φ₃ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩)
    (φ₄ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) :
    (strictSquareDiagram fst snd f g w).map φ₁ = fst ∧
      (strictSquareDiagram fst snd f g w).map φ₂ = snd ∧
      (strictSquareDiagram fst snd f g w).map φ₃ = f ∧
      (strictSquareDiagram fst snd f g w).map φ₄ = g := by
  simp

variable [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]

/-- The square in `spaces` unfolds to the nerve of the strict diagram. -/
example : strictKanSquareNerve fst snd f g w = horn22LeftConeIsoSquare.inv ≫
    liftedSquareConeChart ≫ strictKanDiagramNerve (strictSquareDiagram fst snd f g w)
      (strictSquareDiagram_kanComplex fst snd f g w) :=
  rfl

/-- The four vertices of the square in `spaces`. -/
example :
    (strictKanSquareNerve fst snd f g w).app (op ⦋0⦌) (squareTensorVertex 0 0) =
        spaces.ofKan ⟨P, inferInstance⟩ ∧
      (strictKanSquareNerve fst snd f g w).app (op ⦋0⦌) (squareTensorVertex 1 0) =
        spaces.ofKan ⟨A, inferInstance⟩ ∧
      (strictKanSquareNerve fst snd f g w).app (op ⦋0⦌) (squareTensorVertex 0 1) =
        spaces.ofKan ⟨B, inferInstance⟩ ∧
      (strictKanSquareNerve fst snd f g w).app (op ⦋0⦌) (squareTensorVertex 1 1) =
        spaces.ofKan ⟨S, inferInstance⟩ :=
  ⟨strictKanSquareNerve_vertex₀₀ .., strictKanSquareNerve_vertex₁₀ ..,
    strictKanSquareNerve_vertex₀₁ .., strictKanSquareNerve_vertex₁₁ ..⟩

/-- The edge from `(0, 0)` to `(1, 0)` is the nerve edge of an arrow whose enriched hom map is
constant at `fst`. -/
example (φ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩) :
    (strictKanSquareNerve fst snd f g w).app (op ⦋1⦌)
        (squareTensorEdge 0 0 1 0 (by decide) (by decide)) =
        (strictKanDiagramNerve (strictSquareDiagram fst snd f g w)
          (strictSquareDiagram_kanComplex fst snd f g w)).app (op ⦋1⦌)
            (ULift.up (ComposableArrows.mk₁ φ)) ∧
      ((strictKanDiagramNerve (strictSquareDiagram fst snd f g w)
          (strictSquareDiagram_kanComplex fst snd f g w)).app (op ⦋1⦌)
            (ULift.up (ComposableArrows.mk₁ φ))).map
          (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up 1)) =
        CartesianMonoidalCategory.toUnit _ ≫
          eHomEquiv SSet.{u} (ObjectProperty.homMk fst : (⟨P, inferInstance⟩ : KanCat.{u}) ⟶
            ⟨A, inferInstance⟩) := by
  refine ⟨strictKanSquareNerve_edge₁ .., ?_⟩
  rw [strictKanDiagramNerve_edge]
  congr 2

/-- The other three edges. -/
example (φ₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩)
    (φ₃ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩)
    (φ₄ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) :
    (strictKanSquareNerve fst snd f g w).app (op ⦋1⦌)
        (squareTensorEdge 0 0 0 1 (by decide) (by decide)) =
        (strictKanDiagramNerve (strictSquareDiagram fst snd f g w)
          (strictSquareDiagram_kanComplex fst snd f g w)).app (op ⦋1⦌)
            (ULift.up (ComposableArrows.mk₁ φ₂)) ∧
      (strictKanSquareNerve fst snd f g w).app (op ⦋1⦌)
          (squareTensorEdge 1 0 1 1 (by decide) (by decide)) =
        (strictKanDiagramNerve (strictSquareDiagram fst snd f g w)
          (strictSquareDiagram_kanComplex fst snd f g w)).app (op ⦋1⦌)
            (ULift.up (ComposableArrows.mk₁ φ₃)) ∧
      (strictKanSquareNerve fst snd f g w).app (op ⦋1⦌)
          (squareTensorEdge 0 1 1 1 (by decide) (by decide)) =
        (strictKanDiagramNerve (strictSquareDiagram fst snd f g w)
          (strictSquareDiagram_kanComplex fst snd f g w)).app (op ⦋1⦌)
            (ULift.up (ComposableArrows.mk₁ φ₄)) :=
  ⟨strictKanSquareNerve_edge₂ .., strictKanSquareNerve_edge₃ .., strictKanSquareNerve_edge₄ ..⟩

end Square

/-- The square of a strict pullback is a pullback square for either fibration leg, and its cone
restricts to the lifted cospan on `Λ²₂`. The corner `P` needs no separate Kan hypothesis. -/
example {P A B S : SSet.{u}} [A.KanComplex] [B.KanComplex] [S.KanComplex]
    (fst : P ⟶ A) (snd : P ⟶ B) (f : A ⟶ S) (g : B ⟶ S) (h : IsPullback fst snd f g) :
    (∀ [Fibration f], haveI : P.KanComplex := kanComplex_of_isPullback h
      IsPullbackSquare (strictKanSquareNerve fst snd f g h.w)) ∧
    (∀ [Fibration g], haveI : P.KanComplex := kanComplex_of_isPullback h.flip
      IsPullbackSquare (strictKanSquareNerve fst snd f g h.w)) ∧
      simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ liftedSquareConeChart =
        (uliftHornIso.{u, u + 1} 2 2).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map
          (horn22IsoNerveCospan.hom ≫ nerveMap cospanPosetInclusion) :=
  ⟨isPullbackSquare_strictKanSquareNerve fst snd f g h,
    isPullbackSquare_strictKanSquareNerve_of_fibration_bottom fst snd f g h,
    liftedSquareConeChart_base⟩

/-- The section computation and the cone form use only exported names. -/
example (H : SquarePoset.{u} ⥤ SSet.{u}) (hH : ∀ a, (H.obj a).KanComplex)
    (f₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩) (f₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩)
    (g₁ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) (g₂ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩)
    (hpb : IsPullback (H.map f₁) (H.map f₂) (H.map g₁) (H.map g₂))
    (hfib : Fibration (H.map g₁) ∨ Fibration (H.map g₂)) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction
      (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})) (relativeNerveProjection H)
      squareConeChart) ∧
    IsLimitDiagram (liftedSquareConeChart ≫ strictKanDiagramNerve H hH) :=
  ⟨hasSimplicialHomotopyInverse_relativeNerve_squareConeRestriction H hH f₁ f₂ g₁ g₂ hpb hfib,
    isLimitDiagram_strictKanSquare H hH f₁ f₂ g₁ g₂ hpb hfib⟩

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
  ``HigherToposTheory.squarePosetDiagram,
  ``HigherToposTheory.strictSquareDiagram,
  ``HigherToposTheory.strictSquareDiagram_obj₀₀,
  ``HigherToposTheory.strictSquareDiagram_obj₁₀,
  ``HigherToposTheory.strictSquareDiagram_obj₀₁,
  ``HigherToposTheory.strictSquareDiagram_obj₁₁,
  ``HigherToposTheory.strictSquareDiagram_map₁,
  ``HigherToposTheory.strictSquareDiagram_map₂,
  ``HigherToposTheory.strictSquareDiagram_map₃,
  ``HigherToposTheory.strictSquareDiagram_map₄,
  ``HigherToposTheory.strictSquareDiagram_kanComplex,
  ``HigherToposTheory.strictKanSquareNerve,
  ``HigherToposTheory.squareTensorVertex,
  ``HigherToposTheory.squareTensorEdge,
  ``HigherToposTheory.strictKanSquareNerve_vertex₀₀,
  ``HigherToposTheory.strictKanSquareNerve_vertex₁₀,
  ``HigherToposTheory.strictKanSquareNerve_vertex₀₁,
  ``HigherToposTheory.strictKanSquareNerve_vertex₁₁,
  ``HigherToposTheory.strictKanSquareNerve_edge₁,
  ``HigherToposTheory.strictKanSquareNerve_edge₂,
  ``HigherToposTheory.strictKanSquareNerve_edge₃,
  ``HigherToposTheory.strictKanSquareNerve_edge₄,
  ``HigherToposTheory.kanComplex_of_isPullback,
  ``HigherToposTheory.isPullbackSquare_strictKanSquareNerve,
  ``HigherToposTheory.isPullbackSquare_strictKanSquareNerve_of_fibration_bottom]
