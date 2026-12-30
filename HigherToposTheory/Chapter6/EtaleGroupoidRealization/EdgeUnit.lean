module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.KeepUnit
import all HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.CartesianCocartesianAdjoints
open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial
namespace HigherToposTheory
universe u
variable {K S : SSet.{u}} (r : K ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S)
local notation "A" => IntervalCorrespondence.ofEdge r e
local notation "C" => pullback r (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S)
local notation "D" => pullback r (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)
private theorem edgeUnit (hr : IsCartesianFibration r)
    (f : C ⟶ D) (g : D ⟶ C)
    (F : (A).Cylinder (A).sourceInclusion (f ≫ (A).targetInclusion))
    (G : (A).Cylinder (g ≫ (A).sourceInclusion) (A).targetInclusion)
    (hF : ∀ x, IsCocartesianEdge (A).projection (IntervalCorrespondence.intervalEdge x ≫ F.hom))
    (hG : ∀ y, IsCartesianEdge (A).projection (IntervalCorrespondence.intervalEdge y ≫ G.hom)) :
    let _ := hr.innerFibration
    ∃ (η : AdjunctionUnitTransformation f g) (T : C ⊗ (Δ[2] : SSet.{u}) ⟶ (A).total),
      η.IsUnit ∧
      C ◁ stdSimplex.δ (0 : Fin 3) ≫ T = f ▷ (Δ[1] : SSet.{u}) ≫ G.hom ∧
      C ◁ stdSimplex.δ (1 : Fin 3) ≫ T = F.hom ∧
      T ≫ (A).projection = CartesianMonoidalCategory.snd C Δ[2] ≫ stdSimplex.σ (0 : Fin 2) ∧
      η.h ≫ (A).sourceInclusion = C ◁ stdSimplex.δ (2 : Fin 3) ≫ T := by
  let _ := hr.innerFibration
  have : IsIso (A).source := by
    change IsIso (SimplicialCorrespondence.edgeEndpointFiberIso r e 0).inv
    infer_instance
  have : IsIso (A).target := by
    change IsIso (SimplicialCorrespondence.edgeEndpointFiberIso r e 1).inv
    infer_instance
  have hM := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback r e) hr
  let : InnerFibration (A).projection := hM.innerFibration
  let : (A).total.Quasicategory := quasicategory_of_innerFibration (A).projection
  let : (C).Quasicategory := quasicategory_of_innerFibration (pullback.snd r _)
  let : (D).Quasicategory := quasicategory_of_innerFibration (pullback.snd r _)
  exact IntervalCorrespondence.unitWithTriangle F hF G hG hM

end HigherToposTheory
