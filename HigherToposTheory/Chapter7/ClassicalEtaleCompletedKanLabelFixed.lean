module

import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedKanLabelRestrictions
import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedHomSlice
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointComparison
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedProductNerve

/-! Fixed coefficient restrictions recover the literal original Kan labels. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisLocalizedComparison HypercoverIndex HypercoverExInfinity
  EnrichedFunctorCategory NativeCoherentOpposite LocalModelStructure

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] diagramSimplicialEnrichment

set_option quotPrecheck false in
local notation "N" => simplicialNerveFunctor.{u + 1}

variable (C : Type u) [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private abbrev fixedCompletedPairInput (P : Cᵒᵖ ⥤ SSet.{u}) :=
  SimplicialCategoryProduct.pair
    (constantLabel (R C) (NativeCoherentOpposite.O (R C)) (fixedOppositeVertex C P)) (𝟙 (R C))

private theorem completedProductMap_congr
    {G F : EnrichedFunctor SSet.{u + 1} (R C) KanCat.{u + 1}} (h : G = F)
    {x y : R C} (hx : G.obj x = F.obj x) (hy : G.obj y = F.obj y) :
    G.map x y ≫ eqToHom (by rw [hx, hy]) = F.map x y := by
  subst G
  simp

set_option maxHeartbeats 650000 in
/-- The smaller Kan label on a fixed coefficient is the existing enriched
represented Hom, with its original action on refinement simplices. -/
private theorem completedPairKanLabels_fixed (P : Cᵒᵖ ⥤ SSet.{u}) :
    (fixedCompletedPairInput C P).comp SSet.{u + 1} (completedPairKanLabels C) =
      (liftCompletedOpposite C).comp SSet.{u + 1} (raisedRawRepresented C P) := by
  let G := (fixedCompletedPairInput C P).comp SSet.{u + 1} (completedPairKanLabels C)
  let F := (liftCompletedOpposite C).comp SSet.{u + 1} (raisedRawRepresented C P)
  have h : G.comp SSet.{u + 1} rawKanLift.{u} = F.comp SSet.{u + 1} rawKanLift.{u} := by
    change ((fixedCompletedPairInput C P).comp _ (completedPairKanLabels C)).comp _ rawKanLift =
      raisedCompletedRepresented C P
    rw [EnrichedFunctor.comp_assoc, completedPairKanLabels_raw]
    exact fixedProductLabel_eq C P
  change G = F
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  rw [eqToHom_refl, Category.comp_id]
  let : IsIso (rawKanLift.{u}.map (F.obj x) (F.obj y)) := isIso_simplicialULiftExpComparison _ _
  apply (cancel_mono (rawKanLift.{u}.map (F.obj x) (F.obj y))).1
  have hh := completedProductMap_congr C h (x := x) (y := y) rfl rfl
  simp only [eqToHom_refl, Category.comp_id, EnrichedFunctor.comp_map] at hh
  exact hh

set_option maxHeartbeats 650000 in
/-- A fixed coefficient restricts the whole chart label to the original
`fixedCompletedKanLabel`, on all simplices of the bounded refinement index. -/
private theorem completedKanLabelOn_fixed (P : Cᵒᵖ ⥤ SSet.{u}) :
    completedKanLabelOn C J X (𝟙 _) (SSet.const (completedCoefficientVertex C P)) =
      fixedCompletedKanLabel C J X P := by
  let g := boundedRaisedHomProjection C J X
  let v := fixedOppositeNerveVertex C P
  let A := NativeCoherentOpposite.O (R C)
  let T := BoundedMappingIndex J X
  let t : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  have h : lift (SSet.const v : T ⟶ _) g ≫ nerveProductPair A (R C) =
      g ≫ N.map (fixedCompletedPairInput C P) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    let z := (SSet.const t : T ⟶ Δ[0]).app d x
    have hconst : (SSet.const v : T ⟶ _).app d x = (SSet.const v : Δ[0] ⟶ _).app d z := by
      have ht : (SSet.const t : T ⟶ Δ[0]) ≫ SSet.const v = SSet.const v := SSet.comp_const _ _
      exact ConcreteCategory.congr_hom (NatTrans.congr_app ht.symm d) x
    change SimplicialCategoryProduct.pair ((SSet.const v : T ⟶ _).app d x) (g.app d x) =
      (g.app d x).comp _ (fixedCompletedPairInput C P)
    rw [hconst, nerve_const_label]
    congr 1
  unfold completedKanLabelOn
  rw [Category.id_comp, fixedCoefficientLabel_reverse, ← Category.assoc _ (nerveProductPair _ _),
    h, Category.assoc, ← Functor.map_comp]
  change UL.map (g ≫ N.map ((fixedCompletedPairInput C P).comp _ (completedPairKanLabels C))) = _
  rw [completedPairKanLabels_fixed, raisedCompletedRepresented_base]

/-- Substituting a constant coefficient into any coefficient family that takes
that vertex gives the literal strict label. -/
private theorem pairedKanLabel_fixed (hX : IsTerminal X) (Y : KanCat.{u}) :
    UL.map (boundedSourceTestSlice J X Y) ≫
        completedKanLabelOn C J X (stageProjection J (X := X)) (coefficientToChart J hX) =
      fixedCompletedKanLabel C J X (constantCoefficient Y.obj) := by
  rw [completedKanLabelOn_pre]
  have hs : boundedSourceTestSlice J X Y ≫ stageProjection J (X := X) = 𝟙 _ :=
    CartesianMonoidalCategory.lift_fst _ _
  have hq : boundedSourceTestSlice J X Y ≫ coefficientToChart J hX =
      SSet.const (completedCoefficientVertex C (constantCoefficient Y.obj)) := by
    rw [coefficientToChart, ← Category.assoc]
    change (lift (𝟙 _) (SSet.const (spaces.ofKan Y)) ≫ snd _ _) ≫ raisedConstantTest C hX = _
    rw [CartesianMonoidalCategory.lift_snd, SSet.const_comp, raisedConstantTest_vertex]
  rw [hs, hq, completedKanLabelOn_fixed]

end

end HigherToposTheory.HoyoisTestSpaceNaturality
