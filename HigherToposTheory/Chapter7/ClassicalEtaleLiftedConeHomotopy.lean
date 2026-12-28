module

import all HigherToposTheory.Chapter7.ClassicalEtaleChartedApexNaturality
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap
import all HigherToposTheory.Chapter7.BoundedHypercoverSourceTransport

/-! Read coefficient homotopies on the whole cone and on its original base. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open SliceClassification

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem liftedCylinderIso_pre {T U : SSet.{v}} (f : T ⟶ U) :
    ((SSet.uliftFunctor.{v+1,v}).map f ▷ (Δ[1] : SSet.{v+1})) ≫ (liftedCylinderIso U).inv =
      (liftedCylinderIso T).inv ≫ (SSet.uliftFunctor.{v+1,v}).map (f ▷ (Δ[1] : SSet.{v})) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem liftMappingHomotopy_pre_h {T U : SSet.{u+1}} {a b : U ⟶ spaces.{u}}
    (f : T ⟶ U) (H : SSet.Homotopy a b) :
    (homotopyPrecomp (UL.map f) (liftMappingHomotopy H)).h =
      (liftMappingHomotopy (homotopyPrecomp f H)).h := by
  change (UL.map f ▷ _) ≫ (liftedCylinderIso U).inv ≫ UL.map H.h ≫ spacesValueUniverseLift.{u} =
    (liftedCylinderIso T).inv ≫ UL.map ((f ▷ _) ≫ H.h) ≫ spacesValueUniverseLift.{u}
  rw [reassoc_of% (liftedCylinderIso_pre f), Functor.map_comp, Category.assoc]

private theorem liftMappingHomotopy_component_edge {T : SSet.{u+1}} {a b : T ⟶ spaces.{u}}
    (H : SSet.Homotopy a b) (j : T _⦋0⦌) :
    (homEdge (liftMappingHomotopy H) (ULift.up j)).edge =
      spacesValueUniverseLift.{u}.app (op ⦋1⦌) (ULift.up (homEdge H j).edge) := by
  rw [liftMappingHomotopy, homEdge_liftedHomotopy_edge]
  have h := congrArg SSet.yonedaEquiv (homEdge_yoneda H j)
  rw [Equiv.apply_symm_apply] at h
  change spacesValueUniverseLift.app _ (ULift.up (SSet.yonedaEquiv
    (CartesianMonoidalCategory.lift (SSet.const j) (𝟙 _) ≫ H.h))) = _
  rw [h]

private theorem apexComponentsMap_of_coneHomotopy
    {T : SSet.{v+1}} [T.Quasicategory]
    {q r : simplicialJoin T (Δ[0] : SSet.{v+1}) ⟶ spaces.{v}}
    (hq : IsColimitDiagram q) (H : SSet.Homotopy q r) :
    apexComponentsMap (T := T) hq
      (natTransHom (homotopyPrecomp (simplicialRightConeDiagram.app T) H)) =
      spacesπ₀.map (apexCast q ≫ homMk (homEdge H (simplicialRightConeVertex T)) ≫ inv (apexCast r)) := by
  apply (isColimit_spaceComponentsCocone (K := T) hq).hom_ext
  intro j
  induction j using HomotopyCategory.rec with | mk j
  change spacesπ₀.map (homMk (colimitConeLeg q j)) ≫ _ =
    spacesπ₀.map (homMk (colimitConeLeg q j)) ≫ _
  rw [apexComponentsMap_leg (T := T), stageValueHom_homotopy, homEdge_homotopyPrecomp,
    ← Functor.map_comp, ← Functor.map_comp]
  apply congrArg spacesπ₀.map
  apply (cancel_mono (apexCast r)).1
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, leg_comp_apexCast]
  have h := functionSpaceEdgeValue_naturality (natTransEdge H) (rightConeEdge j)
  have hval (k : (simplicialRightCone T) _⦋0⦌) :
      homMk (functionSpaceEdgeValue (natTransEdge H) k) = homMk (homEdge H k) := by
    rw [← stageValueHom_edge]
    exact stageValueHom_homotopy H k
  rw [hval, hval] at h
  refine h.symm.trans ?_
  rw [← Category.assoc, leg_comp_apexCast]
  rfl

end

end HigherToposTheory.HoyoisTestSpaceNaturality
