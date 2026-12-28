module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictPointedMapClasses
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedIntervalEvaluation
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedStrictTriangleBoundary
import all HigherToposTheory.Chapter1.EnrichedDiagramHomotopyEvaluation
import all HigherToposTheory.Chapter7.NisnevichExcision

/-! The exact lifted interval supplies the face of the pointed
strictification tetrahedron incident to the identity of the target. -/

open CategoryTheory Opposite MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open CoherentNerveBoundaryFillers EnrichedFunctorCategory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

private abbrev pointedIntervalLift {M : SSet.{u}} (r : (Δ[1] : SSet.{u}) ⟶ M) :=
  (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ L.map r

private theorem liftedPointedInterval_end {A B : KanCat.{u}} (i : Fin 2)
    (f : A ⟶ B) (r : (Δ[1] : SSet.{u}) ⟶ (ihom A.obj).obj B.obj)
    (h : stdSimplex.δ i ≫ r = functionSpaceDiagramPoint f.hom) :
    (L.obj ((ihom A.obj).obj B.obj)).δ i (SSet.yonedaEquiv (pointedIntervalLift r)) =
      pointOf (D := KOp.{u}) (liftKanMap f) := by
  have e : SSet.yonedaEquiv (pointedIntervalLift r) = ULift.up (SSet.yonedaEquiv r) := rfl
  rw [e]
  change ULift.up (((ihom A.obj).obj B.obj).δ i (SSet.yonedaEquiv r)) = _
  rw [← stdSimplex.yonedaEquiv_δ_comp, h]
  exact (liftedKanMapPoint f).symm

/-- The full strictification interval and the literal identity edge give
an actual strict-boundary coherent 2-simplex in the opposite Kan chart. -/
theorem exists_originalPointedIntervalTriangle {A B : KanCat.{u}} (f g : A ⟶ B)
    (r : (Δ[1] : SSet.{u}) ⟶ (ihom A.obj).obj B.obj)
    (h₁ : stdSimplex.δ (1 : Fin 2) ≫ r = functionSpaceDiagramPoint g.hom)
    (h₀ : stdSimplex.δ (0 : Fin 2) ≫ r = functionSpaceDiagramPoint f.hom) :
    ∃ t : (Δ[2] : SSet.{u+1}) ⟶ simplicialNerveFunctor.obj KOp.{u},
      stdSimplex.δ (2 : Fin 3) ≫ t =
        SSet.yonedaEquiv.symm (simplicialNerveEdge
          (𝟙 (ForgetEnrichment.of SSet.{u+1} (show KOp.{u} from op B)))).edge ∧
      stdSimplex.δ (0 : Fin 3) ≫ t = SSet.yonedaEquiv.symm (simplicialNerveEdge (liftKanMap f)).edge ∧
      stdSimplex.δ (1 : Fin 3) ≫ t = SSet.yonedaEquiv.symm (simplicialNerveEdge (liftKanMap g)).edge ∧
      ∃ k : ((SSet.yonedaEquiv t).obj ⟨ULift.up 0⟩ ⟶[SSet.{u+1}]
        (SSet.yonedaEquiv t).obj ⟨ULift.up 2⟩) = L.obj ((ihom A.obj).obj B.obj),
        coherentNerveTrianglePath t ≫ eqToHom k = pointedIntervalLift r := by
  let B' := ForgetEnrichment.of SSet.{u+1} (show KOp.{u} from op B)
  let f' := liftKanMap f
  let g' := liftKanMap g
  apply exists_markedStrictTriangle_with_interval (D := KOp.{u}) (𝟙 B') f' g' (pointedIntervalLift r)
  · exact liftedPointedInterval_end 1 g r h₁
  · exact (liftedPointedInterval_end 0 f r h₀).trans (congrArg pointOf (Category.id_comp f')).symm

private theorem pointedIntervalLift_whisker {A B : KanCat.{u}} (y : A.obj _⦋0⦌)
    (r : (Δ[1] : SSet.{u}) ⟶ (ihom A.obj).obj B.obj)
    (q : (Δ[1] : SSet.{u}) ⟶ (ihom onePointSpace.{u}.obj).obj B.obj)
    (h : r ≫ (MonoidalClosed.pre (pointHom (Y := A) y).hom).app B.obj = q) :
    pointedIntervalLift r ≫ eHomWhiskerLeft SSet.{u+1}
        (ForgetEnrichment.of SSet.{u+1} (show KOp.{u} from op B)) (liftKanMap (pointHom (Y := A) y)) =
      pointedIntervalLift q := by
  have hh := whiskerLeft_transport L (op B) (pointHom (Y := A) y).op
  have hpre := (whiskerLeft_opposite (V := SSet.{u}) (pointHom (Y := A) y) B).trans
    (NisnevichExcision.eHomWhiskerRight_kanCat (pointHom (Y := A) y) B)
  have hsmall : eHomWhiskerLeft SSet.{u} (op B) (pointHom (Y := A) y).op =
      (MonoidalClosed.pre (pointHom (Y := A) y).hom).app B.obj := hpre
  change ((uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ L.map r) ≫ _ =
    (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ L.map q
  rw [hh, hsmall, Category.assoc, ← L.map_comp, h]

end
end HigherToposTheory.HoyoisEquivalenceRecognition
