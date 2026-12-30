module

import all HigherToposTheory.Chapter6.KanSliceNerveAdjoints
import all HigherToposTheory.Chapter2.EnrichedCartesianSquares
import all HigherToposTheory.Chapter6.BifibrantSliceNerve

open CategoryTheory Opposite Limits SSet HigherToposTheory
open CategoryTheory.MonoidalClosed CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

open KanSliceBaseChange SplitUniverseQuillen SimplicialSliceAdjoints

private def strictOverPoint {S : SSet.{u}} {A B : KanSlice S} (f : A.val ⟶ B.val) :
    𝟙_ SSet.{u} ⟶ (A ⟶[SSet.{u}] B) :=
  (SSet.unitHomEquiv _).symm ⟨fst _ _ ≫ f.left, by rw [Category.assoc, Over.w]⟩

def strictSliceNerveEdge {S : SSet.{u}} {A B : KanSlice S} (f : A.val ⟶ B.val) :
    CoherentNerveEdge (C := lifted.{u,u+1} (KanSlice S)) A B :=
  coherentNerveEdgeOfPoint
    (liftPointEquiv.{u,u+1} _ (strictOverPoint f))

set_option backward.isDefEq.respectTransparency false in
private theorem strictOverPoint_pullback {S T : SSet.{u}} (p : T ⟶ S)
    {A B : KanSlice S} (f : A.val ⟶ B.val) :
    strictOverPoint f ≫ (kanPullback p).map A B =
      strictOverPoint (A := (kanPullback p).obj A) (B := (kanPullback p).obj B) ((Over.pullback p).map f) := by
  apply (SSet.unitHomEquiv _).injective
  rw [show SSet.unitHomEquiv _ (strictOverPoint f ≫ (kanPullback p).map A B) =
    ((kanPullback p).map A B).app (op ⦋0⦌) (SSet.unitHomEquiv _ (strictOverPoint f)) from rfl]
  simp only [strictOverPoint, Equiv.apply_symm_apply]
  change pullbackFamily p _ = _
  apply Subtype.ext
  apply pullback.hom_ext
  · simp only [pullbackFamily_fst, Over.pullback_map_left, pullback.lift_fst,
      Category.assoc]
    change pullback.fst A.val.hom p ▷ (Δ[0] : SSet.{u}) ≫ fst _ _ ≫ f.left =
      fst (pullback A.val.hom p) _ ≫ pullback.fst A.val.hom p ≫ f.left
    rw [whiskerRight_fst_assoc]
  · simp only [pullbackFamily_snd, Over.pullback_map_left, pullback.lift_snd, Category.assoc]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- On a strict map over the given base, the nerve reindexing uses the
ordinary slice pullback of that very map. -/
theorem strictSliceNerveEdge_pullback {S T : SSet.{u}} (p : T ⟶ S)
    {A B : KanSlice S} (f : A.val ⟶ B.val) :
    (strictSliceNerveEdge f).map (liftFunctor.{u,u+1} _ (kanPullback p)) =
      strictSliceNerveEdge (A := (kanPullback p).obj A) (B := (kanPullback p).obj B)
        ((Over.pullback p).map f) := by
  let C := lifted.{u,u+1} (KanSlice S)
  let D := lifted.{u,u+1} (KanSlice T)
  let P : C ⟶ D := liftFunctor _ (kanPullback p)
  let v : 𝟙_ SSet.{u+1} ⟶ (SSet.uliftFunctor.{u+1,u}).obj (A ⟶[SSet.{u}] B) :=
    liftPointEquiv _ (strictOverPoint f)
  have h := coherentNerveEdgeOfPoint_map (C := C) (D := D) P v
  change (coherentNerveEdgeOfPoint v).map P = _
  rw [h]
  congr 1
  change v ≫ (SSet.uliftFunctor.{u+1,u}).map ((kanPullback p).map A B) = _
  rw [show v = _ from liftPointEquiv_apply _ _, liftPointEquiv_apply, Category.assoc,
    ← Functor.map_comp, strictOverPoint_pullback]

set_option backward.isDefEq.respectTransparency false in
/-- View the same coherent nerve map as a simplicial edge. -/
def strictSliceEdge {S : SSet.{u}} {A B : KanSlice S} (f : A.val ⟶ B.val) :
    Edge ((coherentNerveVertexEquiv (lifted.{u,u+1} (KanSlice S))).symm A)
      ((coherentNerveVertexEquiv (lifted.{u,u+1} (KanSlice S))).symm B) := by
  let C := lifted.{u,u+1} (KanSlice S)
  let v : 𝟙_ SSet.{u+1} ⟶ (SSet.uliftFunctor.{u+1,u}).obj (A ⟶[SSet.{u}] B) :=
    liftPointEquiv _ (strictOverPoint f)
  exact BifibrantSliceNerve.ordinaryPointEdge (C := C) ((eHomEquiv SSet.{u+1}).symm v)

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
private theorem strictSliceEdge_edge {S : SSet.{u}} {A B : KanSlice S} (f : A.val ⟶ B.val) :
    (strictSliceEdge f).edge = SSet.yonedaEquiv (strictSliceNerveEdge f).val := by
  simp only [strictSliceEdge, BifibrantSliceNerve.ordinaryPointEdge, Equiv.apply_symm_apply,
    strictSliceNerveEdge]
  rfl

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
theorem strictSliceEdge_pullback {S T : SSet.{u}} (p : T ⟶ S)
    {A B : KanSlice S} (f : A.val ⟶ B.val) :
    ((strictSliceEdge f).map (nervePullback p)).edge =
      (strictSliceEdge (A := (kanPullback p).obj A) (B := (kanPullback p).obj B)
        ((Over.pullback p).map f)).edge := by
  have h := congrArg Subtype.val (strictSliceNerveEdge_pullback p f)
  rw [Edge.map_edge, strictSliceEdge_edge, strictSliceEdge_edge, ← SSet.yonedaEquiv_comp]
  exact congrArg SSet.yonedaEquiv h

end

end HigherToposTheory.RelativeHomotopyBoundary
