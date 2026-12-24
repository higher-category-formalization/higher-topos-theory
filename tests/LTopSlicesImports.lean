module

import HigherToposTheory.Chapter6.LTopSliceMappingSpaces
import HigherToposTheory.Chapter6.LTopSlicePushouts
import HigherToposTheory.Chapter6.SquareCorners

/-!
Narrow import test for slices in `LTop`: the public names, seen from a module that imports only the
final files.
-/

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``SimplicialSubcategory.toSimplicialCategory,
  ``SimplicialSubcategory.mono_nerve_inclusion,
  ``isLimitDiagram_strictKanCone_iff_of_natTrans,
  ``isLimitDiagram_strictKanCone_square_of_homotopyPullback,
  ``lTopSubcategory,
  ``lTopSimplicial,
  ``lTopNerveIso,
  ``lTopNerveIso_hom_ι,
  ``lTopHomIso,
  ``kanComplex_lTopSimplicial_hom,
  ``lTopArrow,
  ``lTopArrow_ι,
  ``lTopArrow_eComp_lTopHomIso,
  ``lTopHomIso_lTopArrow,
  ``isPushoutSquare_of_homotopyPullback,
  ``isPushoutSquare_commSquareDiagram,
  ``LTopStrict.eHomWhiskerRight_hom,
  ``lTopSquare,
  ``isPushoutSquare_lTopSquare,
  ``lTopEdge,
  ``vertexEquiv_lTopVertex,
  ``lTopEdgeFunctor,
  ``lTopEdgeFunctor_lTopEdge,
  ``isInverseImageFunctor_lTopEdgeFunctor,
  ``lTopEdge_lTopEdgeFunctor,
  ``areHomotopic_of_homMk_lTopEdge_eq,
  ``homMk_lTopEdge_comp,
  ``isIso_homMk_lTopEdge,
  ``isSquareWithSides_lTopSquare,
  ``IsSquareWithSides.exists_replace_corner,
  ``sectionPair_fst,
  ``sectionPair_snd,
  ``sectionComparison_inverseImageVertex,
  ``IsMapOfSectionPairs,
  ``IsMapOfSectionPairs.areHomotopic,
  ``IsMapOfSectionPairs.unique,
  ``IsInducedOnSlices,
  ``IsInducedOnSlices.unique,
  ``exists_isPushoutSquare_slice,
  ``exists_isPushoutSquare_lTop_slice,
  ``exists_mappingSpace_equivalence_sectionPairs_fiber,
  ``lTopSectionPairs,
  ``lTopSectionPairsProjection,
  ``lTopSectionEvaluation,
  ``lTopSectionEvaluation_projection,
  ``fibration_lTopSectionPairsProjection,
  ``exists_mappingSpace_equivalence_lTopSectionPairs_fiber,
  ``categoricalEquivalences_lTopSectionEvaluation_slice]

/-- The evaluation at a section determines the composition with `p` on every mapping space. -/
example {X A : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1} (hp : IsInverseImageFunctor p)
    {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌} (α : Edge o (p.app (op ⦋0⦌) U))
    (ho : LeanFormalizations.Quasicategories.IsFinal A.val.1 o) (Z : LTopStrict.{u})
    (k l : (A ⟶[SSet.{u + 2}] Z) _⦋0⦌)
    (h : (lTopSectionEvaluation hp α ho Z).app _ k = (lTopSectionEvaluation hp α ho Z).app _ l) :
    (eHomWhiskerRight SSet.{u + 2} (LTopStrict.hom hp) Z).app _ k =
      (eHomWhiskerRight SSet.{u + 2} (LTopStrict.hom hp) Z).app _ l := by
  rw [← lTopSectionEvaluation_projection hp α ho Z]
  exact congrArg ((lTopSectionPairsProjection U Z).app _) h

/-- An importing module recovers the functors from the edges: a commutative triangle of edges in the
homotopy category of `LTop` is a triangle of functors up to equivalence. -/
example {X Y Z : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1} {g : Y.val.1 ⟶ Z.val.1}
    {h : X.val.1 ⟶ Z.val.1} (hf : IsInverseImageFunctor f) (hg : IsInverseImageFunctor g)
    (hh : IsInverseImageFunctor h) (w : HomotopyCategory.homMk (lTopEdge hf) ≫
      HomotopyCategory.homMk (lTopEdge hg) = HomotopyCategory.homMk (lTopEdge hh)) :
    AreHomotopic (f ≫ g) h :=
  areHomotopic_of_homMk_lTopEdge_eq (X := X) (Y := Z) ((homMk_lTopEdge_comp hf hg).symm.trans w)
