module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedSliceTriangleChart
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedTriangleStrictification

/-! Read the strict and identity faces in the same native pointed
slice as the given original face. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve RelativeHomotopyBoundary

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000

private theorem originalPointedStrictFace_comm {A B : KanCat.{u}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    (g : A ⟶ B) (hg : g.hom.app (op ⦋0⦌) a = b) :
    liftKanMap g ≫ liftKanMap (pointHom (Y := A) a) = liftKanMap (pointHom (Y := B) b) :=
  (liftKanMap_comp (pointHom (Y := A) a) g).trans
    (congrArg (fun f : onePointSpace.{u} ⟶ B => liftKanMap f) (pointHom_comp_of_strict a b g hg))

private abbrev originalPointedStrictFace {A B : KanCat.{u}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    (g : A ⟶ B) (hg : g.hom.app (op ⦋0⦌) a = b) :=
  originalStrictPointedTriangleStruct (liftKanMap g) (liftKanMap (pointHom (Y := A) a))
    (liftKanMap (pointHom (Y := B) b)) (originalPointedStrictFace_comm a b g hg)

/-- The strict face of the native tetrahedron is the actual image
of the literal strict pointed map under the strict comparison. -/
theorem originalPointedStrictSliceFace {A B : KanCat.{u}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    (g : A ⟶ B) (hg : g.hom.app (op ⦋0⦌) a = b) :
    toNativeShared.{u}.app (op ⦋1⦌) (triangleEdgeInSlice (originalPointedStrictFace a b g hg)).edge =
      (strictComparison kPoint.{u}).app (op ⦋1⦌) (simplicialNerveEdge (ordinaryStrictArrow a b g hg)).edge := by
  apply Under.UnderMorphism.ext
  apply (cancel_epi rightJoinEdgeIso.{u+1}.inv).1
  refine (originalNativeSliceTriangleChart (originalPointedStrictFace a b g hg)).trans ?_
  exact (originalStrictPointedTriangleStruct_simplex _ _ _ _).trans
    (originalPointedComparisonTriangle a b g hg).symm

private theorem liftKanMap_id (A : KanCat.{u}) :
    liftKanMap (𝟙 A) = 𝟙 (originalOppositeKanObj A) := by
  let i : originalOppositeKanObj A ⟶ originalOppositeKanObj A := 𝟙 _
  let f := descendLiftedKanMap (Y := A) (Z := A) i
  have h := liftKanMap_descend (Y := A) (Z := A) i
  have H := (liftKanMap_comp (𝟙 A) f).trans (congrArg (fun g : A ⟶ A => liftKanMap g) (Category.id_comp f))
  exact (Category.id_comp _).symm.trans
    ((congrArg (· ≫ liftKanMap (𝟙 A)) h.symm).trans (H.trans h))

private theorem originalStrictPointedMap_id {A : KanCat.{u}} (a : A.obj _⦋0⦌)
    (ha : (𝟙 A : A ⟶ A).hom.app (op ⦋0⦌) a = a) :
    originalStrictPointedMap a a (𝟙 A) ha = 𝟙 (pointObject (Y := A) a) :=
  Over.OverMorphism.ext (liftKanMap_id A)

/-- The strict radial identity triangle is the degenerate pointed
edge at its exact native pointing vertex. -/
theorem originalPointedIdentitySliceFace {A : KanCat.{u}} (a : A.obj _⦋0⦌) :
    toNativeShared.{u}.app (op ⦋1⦌)
      (triangleEdgeInSlice (originalStrictPointedTriangleStruct (𝟙 (originalOppositeKanObj A))
        (liftKanMap (pointHom (Y := A) a)) (liftKanMap (pointHom (Y := A) a)) (Category.id_comp _))).edge =
      (leftJoinExtensions nativePoint.{u}).σ 0
        ((strictComparison kPoint.{u}).app (op ⦋0⦌) (simplicialNerveVertex (C := D.{u}) (ordinaryStrictPoint a))) := by
  have ha : (𝟙 A : A ⟶ A).hom.app (op ⦋0⦌) a = a := rfl
  let I := originalStrictPointedTriangleStruct (𝟙 (originalOppositeKanObj A))
    (liftKanMap (pointHom (Y := A) a)) (liftKanMap (pointHom (Y := A) a)) (Category.id_comp _)
  have hI : (triangleEdgeInSlice I).edge =
      (triangleEdgeInSlice (originalPointedStrictFace a a (𝟙 A) ha)).edge := by
    let p := liftKanMap (pointHom (Y := A) a)
    have h (q q' : originalOppositeKanObj A ⟶ originalOppositeKanObj A) (e : q = q')
        (h : q ≫ p = p) (h' : q' ≫ p = p) :
        (triangleEdgeInSlice (originalStrictPointedTriangleStruct q p p h)).edge =
          (triangleEdgeInSlice (originalStrictPointedTriangleStruct q' p p h')).edge := by
      subst q'
      rfl
    exact h _ _ (liftKanMap_id A).symm _ _
  let v := ordinaryStrictPoint a
  let e := ordinaryStrictArrow a a (𝟙 A) ha
  let K := strictComparison kPoint.{u}
  have he : e = 𝟙 v :=
    (congrArg strictOrdinaryEquiv.functor.map (originalStrictPointedMap_id a ha)).trans
      (strictOrdinaryEquiv.functor.map_id _)
  let x := simplicialNerveVertex v
  have hσ : (simplicialNerveEdge e).edge = (SimplicialNerve D.{u}).σ 0 x :=
    (congrArg (fun h : v ⟶ v => (simplicialNerveEdge h).edge) he).trans
      (congrArg Edge.edge (simplicialNerveEdge_id v))
  have hn : K.app (op ⦋1⦌) ((SimplicialNerve D.{u}).σ 0 x) =
      (leftJoinExtensions nativePoint.{u}).σ 0 (K.app (op ⦋0⦌) x) :=
    SSet.σ_naturality_apply K 0 x
  exact (congrArg (toNativeShared.{u}.app (op ⦋1⦌)) hI).trans
    ((originalPointedStrictSliceFace a a (𝟙 A) ha).trans
      ((congrArg (K.app (op ⦋1⦌)) hσ).trans hn))

end
end HigherToposTheory.HoyoisEquivalenceRecognition
