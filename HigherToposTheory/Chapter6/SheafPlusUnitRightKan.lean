module

public import HigherToposTheory.Chapter6.SheafPlusUnitLocality
import all HigherToposTheory.Chapter6.SheafPlusUnitLocality
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter6.SheafPlusUnit
import HigherToposTheory.Chapter5.PresheafAmbient
/-!
# Restriction into a sheaf on the cover category

For HTT Lemma 6.2.2.14, pulling back an actual sheaf along the projection
from the cover category exhibits a pointwise right Kan extension along the
section selecting maximal sieves. The original outgoing comma is computed
through its incoming counterpart on the opposite index.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod
universe u v
namespace HigherToposTheory.CoveringSievePlus
noncomputable section
open PointwiseKanExtension

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_rightMappingSpace_pre_of_pointwiseRight
    {B D : SSet.{u+1}} [B.Quasicategory] [D.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (F G : B ⟶ D)
    (hG : IsPointwiseRelativeRightKanExtension P ((fullSubcategory B P).ι ≫ G)
      (terminal.from D) (terminal.from B) G) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap ((pre (fullSubcategory B P).ι).app D)
      (functionSpaceVertexEquiv B D F) (functionSpaceVertexEquiv B D G)) := by
  let O := SSet.opFunctor
  let T := (⊤_ SSet.{u+1})
  let : T.Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  let : B.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : SSet.InnerFibration (terminal.from D) :=
    (quasicategory_iff_innerFibration D).1 inferInstance
  let A := (fullSubcategory B P : SSet.{u+1})
  let i : A ⟶ B := (fullSubcategory B P).ι
  let P' := oppositeObjectProperty P
  let A' := (fullSubcategory B.op P' : SSet.{u+1})
  let j : A' ⟶ B.op := (fullSubcategory B.op P').ι
  let E := fullSubcategoryOppositeIso P
  have hSelf := (isPointwiseRelativeRightKanExtension_iff_opposite P _ _ _ G).1 hG
  have hPref : oppositeFullSubcategoryDiagram P (i ≫ G) = j ≫ O.map G := by
    unfold oppositeFullSubcategoryDiagram
    rw [Functor.map_comp, ← Category.assoc, ← fullSubcategoryOppositeIso_hom_ι,
      Iso.inv_hom_id_assoc]
  rw [hPref] at hSelf
  have hOpTerminal : IsTerminal T.op := terminalIsTerminal.isTerminalObj O
  have hc (x : B.op _⦋0⦌) : IsColimitDiagram (inducedCommaCone P' (O.map G) x) := by
    have hh := hSelf.pointwise x
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared] at hh
    exact (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hOpTerminal _ _).1 hh
  have hLeft : IsPointwiseRelativeLeftKanExtension P' (j ≫ O.map G)
      (terminal.from D.op) (terminal.from B.op) (O.map G) :=
    ⟨rfl, terminalIsTerminal.hom_ext _ _, fun x ↦ by
      rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
        ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
      exact hc x⟩
  let v := functionSpaceVertexEquiv B.op D.op (O.map G)
  let w := functionSpaceVertexEquiv B.op D.op (O.map F)
  have ht := trivialKanFibrations_rightMappingSpace_pre_of_pointwise P' (O.map G) (O.map F) hLeft
  have hGeom : simplicialGeometricWeakEquivalences
      (HigherToposTheory.rightMappingSpaceMap ((pre j).app D.op) v w) :=
    simplicialGeometricWeakEquivalences_of_trivialKanFibrations ht
  have hfac : ((pre (O.map i)).app D.op) = ((pre j).app D.op) ≫ ((pre E.hom).app D.op) := by
    rw [← NatTrans.comp_app, ← pre_map, fullSubcategoryOppositeIso_hom_ι]
  let L : ((ihom A').obj D.op) ≅ (ihom A.op).obj D.op :=
    { hom := (pre E.hom).app D.op
      inv := (pre E.inv).app D.op
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, E.inv_hom_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, E.hom_inv_id, pre_id]; rfl }
  have hv : simplicialGeometricWeakEquivalences (rightMappingSpaceMap ((pre (O.map i)).app D.op) v w) := by
    rw [hfac, rightMappingMap_comp]
    refine simplicialGeometricWeakEquivalences.comp_mem _ _ hGeom ?_
    let : IsIso (rightMappingSpaceMap L.hom (((pre j).app D.op).app (op ⦋0⦌) v)
      (((pre j).app D.op).app (op ⦋0⦌) w)) := isIso_rightMappingSpaceMap_of_iso L _ _
    exact MorphismProperty.of_isIso _ _
  apply geometric_rightMappingSpaceMap_of_op
  refine (geometric_rightMappingSpaceMap_iff_iso_square _ _ (functionSpaceOpIso B D)
    (functionSpaceOpIso A D) (functionSpaceOpIso_pre i) _ _).2 ?_
  rw [functionSpaceOpIso_vertex, functionSpaceOpIso_vertex]
  exact hv


section MaximalCoverFull

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

private abbrev maximalProperty (y : (covInfinityCat J).HomotopyCategory) : Prop :=
  (chosenCover J (HomotopyCategory.objEquiv y)).sieve = ⊤

set_option backward.isDefEq.respectTransparency false in
private theorem maximalCoverFunctor_postcomp {T : Type v} [SmallCategory T]
    (F : T ⥤ CovCat (ordinaryJ J)) (h : ∀ t, (F.obj t).sieve = ⊤) :
    (F ⋙ CovCat.forget (ordinaryJ J)) ⋙ maximalCoverFunctor J = F := by
  let hObj (t : T) : ((F ⋙ CovCat.forget (ordinaryJ J)) ⋙ maximalCoverFunctor J).obj t =
      F.obj t := maximalCoverAt_eq J (F.obj t) (h t)
  refine CategoryTheory.Functor.ext hObj ?_
  intro x y f
  apply CovCat.Hom.ext
  change (F.map f).hom = (CovCat.forget (ordinaryJ J)).map (eqToHom (hObj x)) ≫
     (F.map f).hom ≫ (CovCat.forget (ordinaryJ J)).map (eqToHom (hObj y).symm)
  rw [eqToHom_map, eqToHom_map]
  change (F.map f).hom = eqToHom (rfl : (F.obj x).obj = _) ≫
    (F.map f).hom ≫ eqToHom (rfl : (F.obj y).obj = _)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem maximalCoverSection_range :
    Subcomplex.range (maximalCoverSection J) ≤ fullSubcategory _ (maximalProperty J) := by
  apply range_le_fullSubcategory_of_vertices
  exact maximalCoverSection_chosenCover J

set_option backward.isDefEq.respectTransparency false in
private def maximalCoverFullIso :
    C ≅ (fullSubcategory (covInfinityCat J) (maximalProperty J) : SSet.{u}) where
  hom := (fullSubcategory _ (maximalProperty J)).lift _ (maximalCoverSection_range J)
  inv := (fullSubcategory _ (maximalProperty J)).ι ≫ covForget J
  hom_inv_id := by
    rw [← Category.assoc, Subcomplex.lift_ι, maximalCoverSection_covForget]
  inv_hom_id := by
    let i := (fullSubcategory _ (maximalProperty J)).ι
    apply (cancel_mono i).1
    change (i ≫ covForget J) ≫ (fullSubcategory _ (maximalProperty J)).lift _ (maximalCoverSection_range J) ≫ i =
      𝟙 _ ≫ i
    rw [Subcomplex.lift_ι, Category.id_comp]
    apply pullback.hom_ext
    · change (i ≫ covForget J) ≫ maximalCoverSection J ≫ covForget J = i ≫ covForget J
      rw [maximalCoverSection_covForget, Category.comp_id]
    · change (i ≫ covForget J) ≫ maximalCoverSection J ≫ coverNerveProjection J = i ≫ coverNerveProjection J
      rw [maximalCoverSection_snd, Category.assoc, ← Category.assoc (f := covForget J)]
      have h := pullback.condition (f := nerveAdjunction.unit.app C)
        (g := nerveMap (CovCat.forget (ordinaryJ J)))
      change covForget J ≫ nerveAdjunction.unit.app C =
        coverNerveProjection J ≫ nerveMap (CovCat.forget (ordinaryJ J)) at h
      rw [h, ← Category.assoc i, Category.assoc]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro t
      change ((coverNerveProjection J).app d t.val ⋙ CovCat.forget (ordinaryJ J)) ⋙
        maximalCoverFunctor J = (coverNerveProjection J).app d t.val
      apply maximalCoverFunctor_postcomp
      intro j
      let vertex := SimplexCategory.const ⦋0⦌ d.unop j
      change (((coverNerveProjection J).app d t.val).obj (vertex.toOrderHom 0)).sieve = ⊤
      rw [nerve_vertex_app]
      exact t.property vertex

set_option backward.isDefEq.respectTransparency false in
private theorem maximalCoverFullIso_hom_ι :
    (maximalCoverFullIso J).hom ≫ (fullSubcategory _ (maximalProperty J)).ι =
      maximalCoverSection J := Subcomplex.lift_ι _ (maximalCoverSection_range J)


private abbrev shapeLift := SSet.uliftFunctor.{u+1,u}

private def liftedProperty {B : SSet.{u}} (P : ObjectProperty B.HomotopyCategory) :
    ObjectProperty (shapeLift.obj B).HomotopyCategory :=
  fun x ↦ P (SSet.HomotopyCategory.mk (SSet.HomotopyCategory.objEquiv x).down)

set_option backward.isDefEq.respectTransparency false in
private def liftedFullIso {B : SSet.{u}} (P : ObjectProperty B.HomotopyCategory) :
    shapeLift.obj (fullSubcategory B P : SSet.{u}) ≅
      (fullSubcategory (shapeLift.obj B) (liftedProperty P) : SSet.{u+1}) := by
  have h (d : SimplexCategoryᵒᵖ) (x : B.obj d) :
    x ∈ (fullSubcategory B P).obj d ↔ ULift.up x ∈ (fullSubcategory _ (liftedProperty P)).obj d := by
    rw [mem_fullSubcategory_obj, mem_fullSubcategory_obj]
    rfl
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val, (h d _).1 x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨x.val.down, (h d _).2 x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) ?_
  intro d e f
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftedFullIso_hom_ι {B : SSet.{u}} (P : ObjectProperty B.HomotopyCategory) :
    (liftedFullIso P).hom ≫ (fullSubcategory _ (liftedProperty P)).ι =
      shapeLift.map (fullSubcategory _ P).ι := rfl

private abbrev maximalPresheafProperty :
    ObjectProperty (shapeLift.obj (covInfinityCat J).op).HomotopyCategory :=
  liftedProperty (PointwiseKanExtension.oppositeObjectProperty (maximalProperty J))

private def maximalCoverOppositeFullIso :
    shapeLift.obj C.op ≅ (fullSubcategory _ (maximalPresheafProperty J) : SSet.{u+1}) :=
  shapeLift.mapIso (SSet.opFunctor.mapIso (maximalCoverFullIso J) ≪≫
    PointwiseKanExtension.fullSubcategoryOppositeIso (maximalProperty J)) ≪≫
      liftedFullIso (PointwiseKanExtension.oppositeObjectProperty (maximalProperty J))

set_option backward.isDefEq.respectTransparency false in
private theorem maximalCoverOppositeFullIso_hom_ι :
    (maximalCoverOppositeFullIso J).hom ≫ (fullSubcategory _ (maximalPresheafProperty J)).ι =
      shapeLift.map (SSet.opFunctor.map (maximalCoverSection J)) := by
  simp only [maximalCoverOppositeFullIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    liftedFullIso_hom_ι, ← Functor.map_comp]
  rw [PointwiseKanExtension.fullSubcategoryOppositeIso_hom_ι, ← Functor.map_comp,
    maximalCoverFullIso_hom_ι]


end MaximalCoverFull

open PointwiseKanExtension

section RightKanCoverGeometry

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

private def maximalCoverLiftedFullIso :
    U.obj C ≅ (fullSubcategory (U.obj (covInfinityCat J)) (liftedProperty (maximalProperty J)) : SSet.{u+1}) :=
  U.mapIso (maximalCoverFullIso J) ≪≫ liftedFullIso (maximalProperty J)

set_option backward.isDefEq.respectTransparency false in
private theorem maximalCoverLiftedFullIso_hom_ι :
    (maximalCoverLiftedFullIso J).hom ≫ (fullSubcategory _ (liftedProperty (maximalProperty J))).ι =
      U.map (maximalCoverSection J) := by
  rw [maximalCoverLiftedFullIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    liftedFullIso_hom_ι, ← Functor.map_comp, maximalCoverFullIso_hom_ι]

private abbrev maximalLiftedComma (y : (covInfinityCat J) _⦋0⦌) :=
  relativeLink (fullSubcategory _ (liftedProperty (maximalProperty J))).ι
    (SSet.const (X := Δ[0]) (Y := U.obj (covInfinityCat J)) (ULift.up y))

set_option backward.isDefEq.respectTransparency false in
private theorem maximalLiftedComma_isPullback (y : (covInfinityCat J) _⦋0⦌) :
    IsPullback
      (U.map (pullback.fst (simplicialOvercategoryProjection (SSet.const (X := Δ[0]) y)) (maximalCoverSection J)) ≫
        (RepresentableSubobjects.pointSliceLiftIso.{u,u+1} y).hom)
      (U.map (pullback.snd (simplicialOvercategoryProjection (SSet.const (X := Δ[0]) y)) (maximalCoverSection J)) ≫ (maximalCoverLiftedFullIso J).hom)
      (simplicialOvercategoryProjection (SSet.const (X := Δ[0])
        (Y := U.obj (covInfinityCat J)) (ULift.up y)))
      (fullSubcategory _ (liftedProperty (maximalProperty J))).ι := by
  let y' : (U.obj (covInfinityCat J)) _⦋0⦌ := ULift.up y
  let π := simplicialOvercategoryProjection (SSet.const (X := Δ[0]) y)
  let L := RepresentableSubobjects.pointSliceLiftIso.{u,u+1} y
  let E := maximalCoverLiftedFullIso J
  let : PreservesLimitsOfShape WalkingCospan U := by unfold U SSet.uliftFunctor; infer_instance
  apply ((IsPullback.of_hasPullback π (maximalCoverSection J)).map U).of_iso
    (Iso.refl _) L E (Iso.refl _)
  · simp
    rfl
  · simp
    rfl
  · rw [Iso.refl_hom, Category.comp_id, RepresentableSubobjects.pointSliceLiftIso_projection]
  · rw [Iso.refl_hom, Category.comp_id, maximalCoverLiftedFullIso_hom_ι]

private def maximalLiftedCommaIso (y : (covInfinityCat J) _⦋0⦌) :
    U.obj (maximalCoverComma J y) ≅ maximalLiftedComma J y :=
  (maximalLiftedComma_isPullback J y).isoPullback

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem maximalLiftedCommaCone_eq (y : (covInfinityCat J) _⦋0⦌) :
    simplicialRightConeFunctor.map (maximalLiftedCommaIso J y).hom ≫
      linkEvaluation (fullSubcategory _ (liftedProperty (maximalProperty J))).ι
        (SSet.const (X := Δ[0]) (Y := U.obj (covInfinityCat J)) (ULift.up y)) =
      (uliftRightConeIso.{u,u+1} (maximalCoverComma J y)).inv ≫ U.map
        (linkEvaluation (maximalCoverSection J) (SSet.const (X := Δ[0]) y)) := by
  let E := maximalLiftedCommaIso J y
  let i := (fullSubcategory _ (liftedProperty (maximalProperty J))).ι
  let p' := SSet.const (X := Δ[0]) (Y := U.obj (covInfinityCat J)) (ULift.up y)
  change simplicialJoinBifunctor.map (E.hom ×ₘ 𝟙 Δ[0]) ≫ linkEvaluation i p' = _
  rw [linkEvaluation_on_probe]
  have he : E.hom ≫ pullback.fst (simplicialOvercategoryProjection p') i =
      U.map (pullback.fst (simplicialOvercategoryProjection (SSet.const (X := Δ[0]) y)) (maximalCoverSection J)) ≫
        (RepresentableSubobjects.pointSliceLiftIso.{u,u+1} y).hom :=
    (maximalLiftedComma_isPullback J y).isoPullback_hom_fst
  rw [he, pointSliceLift_probe]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem maximalCoverCommaCone_eq_original (y : (covInfinityCat J) _⦋0⦌) :
    simplicialRightConeFunctor.map (maximalCoverCommaIsoOriginalSieve J y).hom ≫
      sieveCocone ((covForget J).app (op ⦋0⦌) y) (originalCover J y) =
      linkEvaluation (maximalCoverSection J) (SSet.const (X := Δ[0]) y) ≫ covForget J := by
  let F := covForget J
  let c := F.app (op ⦋0⦌) y
  let q := pullback.fst (simplicialOvercategoryProjection (SSet.const (X := Δ[0]) y)) (maximalCoverSection J)
  let S := originalCover J y
  let E := maximalCoverCommaIsoOriginalSieve J y
  change simplicialJoinBifunctor.map (E.hom ×ₘ 𝟙 Δ[0]) ≫
    (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) c) _ S.subcomplex.ι).val =
      (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) y) _ q).val ≫ F
  rw [← simplicialOvercategoryHomEquiv_naturality, maximalCoverCommaIsoOriginalSieve_ι]
  exact sliceMap_probe F rfl q

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_reparametrize {K K' D : SSet.{u}} [D.Quasicategory]
    (e : simplicialRightCone K' ≅ simplicialRightCone K) (a : K' ≅ K)
    (h : simplicialRightConeDiagram.app K' ≫ e.hom = a.hom ≫ simplicialRightConeDiagram.app K)
    (q : simplicialRightCone K ⟶ D) :
    IsColimitDiagram (e.hom ≫ q) ↔ IsColimitDiagram q := by
  let : D.op.Quasicategory := quasicategory_op
  exact (isColimitDiagram_iff_isLimitDiagram_opposite (e.hom ≫ q)).trans
    ((congrArg (fun c ↦ IsLimitDiagram c) (oppositeRightConeReparam_diagram e q).symm).to_iff.trans
      ((isLimitDiagram_reparametrize (oppositeRightConeReparam e) (opFunctor.mapIso a)
        (oppositeRightConeReparam_base e a h) _).trans
        (isColimitDiagram_iff_isLimitDiagram_opposite q).symm))

private def liftRightConeReparam {K K' : SSet.{u}}
    (e : simplicialRightCone K' ≅ simplicialRightCone K) :
    simplicialRightCone (U.obj K') ≅ simplicialRightCone (U.obj K) :=
  (uliftRightConeIso.{u,u+1} K').symm ≪≫ U.mapIso e ≪≫ uliftRightConeIso.{u,u+1} K

set_option backward.isDefEq.respectTransparency false in
private theorem liftRightConeReparam_base {K K' : SSet.{u}}
    (e : simplicialRightCone K' ≅ simplicialRightCone K) (a : K' ≅ K)
    (h : simplicialRightConeDiagram.app K' ≫ e.hom = a.hom ≫ simplicialRightConeDiagram.app K) :
    simplicialRightConeDiagram.app (U.obj K') ≫ (liftRightConeReparam e).hom =
      (U.mapIso a).hom ≫ simplicialRightConeDiagram.app (U.obj K) := by
  change _ ≫ ((uliftRightConeIso.{u,u+1} K').inv ≫ _) = _
  rw [← uliftRightConeIso_base, Category.assoc, Iso.hom_inv_id_assoc]
  change _ ≫ U.map e.hom ≫ _ = _
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc, uliftRightConeIso_base]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftRightConeReparam_diagram {K K' D : SSet.{u}}
    (e : simplicialRightCone K' ≅ simplicialRightCone K) (q : simplicialRightCone K ⟶ D) :
    (liftRightConeReparam e).hom ≫
        ((uliftRightConeIso.{u,u+1} K).inv ≫ U.map q) =
      (uliftRightConeIso.{u,u+1} K').inv ≫ U.map (e.hom ≫ q) := by
  simp only [liftRightConeReparam, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]

private def undoLiftedOpposite (A : SSet.{u}) : (U.obj A.op).op ≅ U.obj A :=
  SSet.opFunctor.mapIso (liftedOpposite A) ≪≫ SSet.opFunctorCompOpFunctorIso.app (U.obj A)

private def ordinaryReversePresheaf (G : (presheaves C) _⦋0⦌) : U.obj C ⟶ spaces.{u}.op :=
  (undoLiftedOpposite C).inv ≫ SSet.opFunctor.map (presheaves.vertexEquiv C G)

omit [C.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryReversePresheaf_opp (G : (presheaves C) _⦋0⦌) :
    (liftedOpposite C).hom ≫ SSet.opFunctor.map (ordinaryReversePresheaf G) =
      presheaves.vertexEquiv C G ≫ (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).inv := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem colimit_liftedSieveCone_of_sheaf (G : (presheaves C) _⦋0⦌)
    (hG : IsSheaf J G) (c : C _⦋0⦌) (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    IsColimitDiagram
      ((uliftRightConeIso.{u,u+1} (S.subcomplex : SSet.{u})).inv ≫ U.map (sieveCocone c S) ≫
        ordinaryReversePresheaf G) := by
  let K := (S.subcomplex : SSet.{u})
  let q := sieveCocone c S
  let Q := (uliftRightConeIso.{u,u+1} K).inv ≫ U.map q
  let f := ordinaryReversePresheaf G
  let e := oppositeOfLiftRightConeIso K
  let a := liftedOpposite K
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  let : spaces.{u}.op.op.Quasicategory := quasicategory_op
  have hEq : e.hom ≫ oppositeCoconeDiagram (Q ≫ f) =
      sieveValueCone G c S ≫ (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).inv := by
    rw [oppositeCoconeDiagram_postcomp, ← Category.assoc, oppositeOfLiftRightConeIso_diagram]
    rw [Category.assoc, Category.assoc, ordinaryReversePresheaf_opp]
    rfl
  have hLim := sieveValueCone_isLimit J G hG c S hS
  have hOpp : IsLimitDiagram (e.hom ≫ oppositeCoconeDiagram (Q ≫ f)) := by
    rw [hEq]
    exact (isLimitDiagram_iff_of_iso_right (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).symm _).2 hLim
  exact (isColimitDiagram_iff_isLimitDiagram_opposite (Q ≫ f)).2
    ((isLimitDiagram_reparametrize e a (oppositeOfLiftRightConeIso_base K) _).1 hOpp)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem colimit_maximalCoverComma_of_sheaf (G : (presheaves C) _⦋0⦌) (hG : IsSheaf J G)
    (y : (covInfinityCat J) _⦋0⦌) :
    IsColimitDiagram (linkEvaluation (fullSubcategory _ (liftedProperty (maximalProperty J))).ι
      (SSet.const (X := Δ[0]) (Y := U.obj (covInfinityCat J)) (ULift.up y)) ≫
        (U.map (covForget J) ≫ ordinaryReversePresheaf G)) := by
  let M := maximalCoverComma J y
  let c := (covForget J).app (op ⦋0⦌) y
  let S := originalCover J y
  let Q := linkEvaluation (fullSubcategory _ (liftedProperty (maximalProperty J))).ι
    (SSet.const (X := Δ[0]) (Y := U.obj (covInfinityCat J)) (ULift.up y))
  let q := linkEvaluation (maximalCoverSection J) (SSet.const (X := Δ[0]) y)
  let F := ordinaryReversePresheaf G
  let e := maximalLiftedCommaIso J y
  let a := maximalCoverCommaIsoOriginalSieve J y
  let A := simplicialRightConeFunctor.mapIso a
  let E := simplicialRightConeFunctor.mapIso e
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  have hE : simplicialRightConeDiagram.app (U.obj M) ≫ E.hom =
      e.hom ≫ simplicialRightConeDiagram.app (maximalLiftedComma J y) :=
    (simplicialRightConeDiagram.naturality e.hom).symm
  have hA : simplicialRightConeDiagram.app M ≫ A.hom =
      a.hom ≫ simplicialRightConeDiagram.app (S.subcomplex : SSet.{u}) :=
    (simplicialRightConeDiagram.naturality a.hom).symm
  have h₁ := colimit_liftedSieveCone_of_sheaf J G hG c S (originalCover_mem J y)
  let L := liftRightConeReparam A
  let T := (uliftRightConeIso.{u,u+1} (S.subcomplex : SSet.{u})).inv ≫ U.map (sieveCocone c S)
  have h₂ := (isColimitDiagram_reparametrize L (U.mapIso a) (liftRightConeReparam_base A a hA) (T ≫ F)).2 h₁
  have hNorm₁ : L.hom ≫ T ≫ F =
      (uliftRightConeIso.{u,u+1} M).inv ≫ U.map q ≫ U.map (covForget J) ≫ F := by
    rw [← Category.assoc, liftRightConeReparam_diagram]
    change _ ≫ U.map (simplicialRightConeFunctor.map a.hom ≫ sieveCocone c S) ≫ F = _
    rw [maximalCoverCommaCone_eq_original, Functor.map_comp, Category.assoc]
  rw [hNorm₁] at h₂
  apply (isColimitDiagram_reparametrize E e hE (Q ≫ U.map (covForget J) ≫ F)).1
  change IsColimitDiagram (simplicialRightConeFunctor.map e.hom ≫ Q ≫ U.map (covForget J) ≫ F)
  rw [← Category.assoc, maximalLiftedCommaCone_eq, Category.assoc]
  exact h₂

set_option backward.isDefEq.respectTransparency false in
private theorem pointwise_left_maximalCover_of_sheaf (G : (presheaves C) _⦋0⦌) (hG : IsSheaf J G) :
    let Y := U.obj (covInfinityCat J)
    let P := liftedProperty (maximalProperty J)
    let F := U.map (covForget J) ≫ ordinaryReversePresheaf G
    IsPointwiseRelativeLeftKanExtension P ((fullSubcategory Y P).ι ≫ F)
      (terminal.from spaces.{u}.op) (F ≫ terminal.from spaces.{u}.op) F := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨y⟩
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
    isRelativeColimitDiagram_terminal_iff]
  unfold inducedCommaCone
  let Y := U.obj (covInfinityCat J)
  let Test (t : (Δ[0] : SSet.{u+1}) ⟶ Y) := IsColimitDiagram
    (linkEvaluation (fullSubcategory _ (liftedProperty (maximalProperty J))).ι t ≫
      U.map (covForget J) ≫ ordinaryReversePresheaf G)
  let y' : Y _⦋0⦌ := ULift.up y
  have hy : SSet.yonedaEquiv.symm y' = SSet.const y' := SSet.yonedaEquiv_symm_zero y'
  show Test (SSet.yonedaEquiv.symm y')
  exact (congrArg Test hy).mpr (colimit_maximalCoverComma_of_sheaf J G hG y)

set_option backward.isDefEq.respectTransparency false in
private theorem undoLiftedOpposite_natural {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.opFunctor.map (U.map (SSet.opFunctor.map f)) ≫ (undoLiftedOpposite B).hom =
      (undoLiftedOpposite A).hom ≫ U.map f := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

end RightKanCoverGeometry

set_option backward.isDefEq.respectTransparency false in
private theorem rightKan_of_pointwiseLeft_transport {B B' D : SSet.{u}}
    [B.Quasicategory] [B'.Quasicategory] [D.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (P' : ObjectProperty B'.HomotopyCategory)
    (g : B.op ≅ B')
    (g₀ : (fullSubcategory _ (oppositeObjectProperty P) : SSet.{u}) ≅ (fullSubcategory _ P' : SSet.{u}))
    (F : B ⟶ D) (F' : B' ⟶ D.op)
    (hg : (fullSubcategory _ (oppositeObjectProperty P)).ι ≫ g.hom =
      g₀.hom ≫ (fullSubcategory _ P').ι)
    (hF : SSet.opFunctor.map F = g.hom ≫ F')
    (hLeft : IsPointwiseRelativeLeftKanExtension P' ((fullSubcategory _ P').ι ≫ F')
      (terminal.from D.op) (F' ≫ terminal.from D.op) F') :
    IsPointwiseRelativeRightKanExtension P ((fullSubcategory _ P).ι ≫ F)
      (terminal.from D) (terminal.from B) F := by
  let O := SSet.opFunctor
  let T := ⊤_ SSet.{u}
  let hT : IsTerminal T := terminalIsTerminal
  let hT' : IsTerminal T.op := hT.isTerminalObj O
  let e := hT'.uniqueUpToIso hT
  let : T.Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 T) hT).2 ⟨innerFibrations.id_mem _⟩
  let : T.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let p := O.map (terminal.from D)
  let p' := terminal.from D.op
  let : InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
  let : InnerFibration p := (quasicategory_iff_of_isTerminal p hT').1 inferInstance
  let : InnerFibration p' := (quasicategory_iff_innerFibration D.op).1 inferInstance
  have hp : p ≫ e.hom = 𝟙 D.op ≫ p' := hT.hom_ext _ _
  have hF' : O.map F ≫ 𝟙 D.op = g.hom ≫ F' := (Category.comp_id _).trans hF
  have hP (x : B.op _⦋0⦌) :
      PointwiseKanExtension.IsRelativeColimitDiagram p (inducedCommaCone (oppositeObjectProperty P) (O.map F) x) :=
    (isRelativeColimitDiagram_inducedCommaCone_iff_of_categoricalEquivalences hg hF' hp
      (SSet.categoricalEquivalences.of_isIso g₀.hom) (SSet.categoricalEquivalences.of_isIso g.hom)
      (SSet.categoricalEquivalences.id_mem D.op) (SSet.categoricalEquivalences.of_isIso e.hom) x).2
      (hLeft.pointwise (g.hom.app (op ⦋0⦌) x))
  exact (isPointwiseRelativeRightKanExtension_iff_opposite P ((fullSubcategory B P).ι ≫ F)
    (terminal.from D) (terminal.from B) F).2
      ⟨(oppositeFullSubcategoryDiagram_prefix_iff P _ F).2 rfl, hT'.hom_ext _ _, hP⟩


variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

private def maximalCoverOppositeTwiceIso :
    (fullSubcategory _ (oppositeObjectProperty (maximalPresheafProperty J)) : SSet.{u+1}) ≅
      (fullSubcategory _ (liftedProperty (maximalProperty J)) : SSet.{u+1}) :=
  (fullSubcategoryOppositeIso (maximalPresheafProperty J)).symm ≪≫
    SSet.opFunctor.mapIso ((maximalCoverOppositeFullIso J).symm) ≪≫
    undoLiftedOpposite C ≪≫ maximalCoverLiftedFullIso J

set_option backward.isDefEq.respectTransparency false in
private theorem maximalCoverOppositeTwiceIso_ι :
    (fullSubcategory _ (oppositeObjectProperty (maximalPresheafProperty J))).ι ≫
      (undoLiftedOpposite (covInfinityCat J)).hom =
      (maximalCoverOppositeTwiceIso J).hom ≫
        (fullSubcategory _ (liftedProperty (maximalProperty J))).ι := by
  let B := U.obj (covInfinityCat J).op
  let P := maximalPresheafProperty J
  let Y := U.obj (covInfinityCat J)
  let P' := liftedProperty (maximalProperty J)
  let O := SSet.opFunctor
  let i := (fullSubcategory B P).ι
  let i' := (fullSubcategory Y P').ι
  let i'' := (fullSubcategory B.op (oppositeObjectProperty P)).ι
  let o := fullSubcategoryOppositeIso P
  let s := maximalCoverOppositeFullIso J
  let t := maximalCoverLiftedFullIso J
  let a := U.map (maximalCoverSection J)
  let a' := U.map (SSet.opFunctor.map (maximalCoverSection J))
  let k := undoLiftedOpposite (covInfinityCat J)
  let kC := undoLiftedOpposite C
  have h₀ : o.hom ≫ i'' = O.map i := fullSubcategoryOppositeIso_hom_ι P
  have h₁ : t.hom ≫ i' = a := maximalCoverLiftedFullIso_hom_ι J
  have h₂ : O.map a' ≫ k.hom = kC.hom ≫ a := undoLiftedOpposite_natural (maximalCoverSection J)
  have h₃ : s.hom ≫ i = a' := maximalCoverOppositeFullIso_hom_ι J
  have h4 : s.inv ≫ a' = i :=
    (congrArg (s.inv ≫ ·) h₃).symm.trans (Iso.inv_hom_id_assoc s i)
  have h5 : o.inv ≫ O.map i = i'' :=
    (congrArg (o.inv ≫ ·) h₀).symm.trans (Iso.inv_hom_id_assoc o i'')
  have hChain : O.map s.inv ≫ kC.hom ≫ t.hom ≫ i' = O.map i ≫ k.hom := by
    rw [h₁, ← h₂, ← Category.assoc, ← Functor.map_comp, h4]
  have hTotal : o.inv ≫ (O.map s.inv ≫ kC.hom ≫ t.hom ≫ i') = i'' ≫ k.hom := by
    rw [hChain, ← Category.assoc, h5]
  have hIso : (maximalCoverOppositeTwiceIso J).hom ≫ i' =
      o.inv ≫ (O.map s.inv ≫ kC.hom ≫ t.hom ≫ i') := by
    simp only [maximalCoverOppositeTwiceIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    rfl
  exact (hIso.trans hTotal).symm

set_option backward.isDefEq.respectTransparency false in
private theorem opposite_forgetRestriction (G : (presheaves C) _⦋0⦌) :
    SSet.opFunctor.map
        (presheaves.vertexEquiv (covInfinityCat J) ((forgetRestriction J).app (op ⦋0⦌) G)) =
      (undoLiftedOpposite (covInfinityCat J)).hom ≫ (U.map (covForget J) ≫ ordinaryReversePresheaf G) := by
  have h := restrict_vertex (covForget J) G
  change _ = U.map (SSet.opFunctor.map (covForget J)) ≫ presheaves.vertexEquiv C G at h
  rw [h]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- The pullback of a sheaf to the cover category is the pointwise right Kan
extension of the original presheaf along the opposite maximal-sieve section. -/
private theorem pointwise_right_maximalCover_of_sheaf (G : (presheaves C) _⦋0⦌) (hG : IsSheaf J G) :
    let B := U.obj (covInfinityCat J).op
    let P := maximalPresheafProperty J
    let F := (presheaves.vertexEquiv (covInfinityCat J)) ((forgetRestriction J).app (op ⦋0⦌) G)
    IsPointwiseRelativeRightKanExtension P ((fullSubcategory B P).ι ≫ F)
      (terminal.from spaces.{u}) (terminal.from B) F := by
  let : (covInfinityCat J).Quasicategory := quasicategory_covInfinityCat J
  let : (covInfinityCat J).op.Quasicategory := quasicategory_op
  let : (U.obj (covInfinityCat J)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (U.obj (covInfinityCat J).op).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  exact rightKan_of_pointwiseLeft_transport (maximalPresheafProperty J) (liftedProperty (maximalProperty J))
    (undoLiftedOpposite (covInfinityCat J)) (maximalCoverOppositeTwiceIso J) _ _
    (maximalCoverOppositeTwiceIso_ι J) (opposite_forgetRestriction J G)
    (pointwise_left_maximalCover_of_sheaf J G hG)

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting maps into the pullback of a sheaf along the maximal-sieve
section is a geometric weak equivalence of the original mapping spaces. -/
theorem geometric_maximalCover_restriction_of_sheaf
    (H : (presheaves (covInfinityCat J)) _⦋0⦌) (G : (presheaves C) _⦋0⦌) (hG : IsSheaf J G) :
    simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap
      (restrict (maximalCoverSection J)) H ((forgetRestriction J).app (op ⦋0⦌) G)) := by
  let B := U.obj (covInfinityCat J).op
  let P := maximalPresheafProperty J
  let A := (fullSubcategory B P : SSet.{u+1})
  let E := maximalCoverOppositeFullIso J
  let i := (fullSubcategory B P).ι
  let D := spaces.{u}
  let F := presheaves.vertexEquiv (covInfinityCat J) H
  let F' := presheaves.vertexEquiv (covInfinityCat J) ((forgetRestriction J).app (op ⦋0⦌) G)
  let : (covInfinityCat J).Quasicategory := quasicategory_covInfinityCat J
  let : (covInfinityCat J).op.Quasicategory := quasicategory_op
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have h := geometric_rightMappingSpace_pre_of_pointwiseRight P F F'
    (pointwise_right_maximalCover_of_sheaf J G hG)
  have hH : functionSpaceVertexEquiv B D F = H := Equiv.apply_symm_apply _ _
  have hG' : functionSpaceVertexEquiv B D F' = (forgetRestriction J).app (op ⦋0⦌) G :=
    Equiv.apply_symm_apply _ _
  rw [hH, hG'] at h
  unfold restrict
  rw [← maximalCoverOppositeFullIso_hom_ι, pre_map, NatTrans.comp_app, rightMappingMap_comp]
  refine simplicialGeometricWeakEquivalences.comp_mem _ _ h ?_
  let J' := (internalHom.mapIso E.op).app D
  let : IsIso (HigherToposTheory.rightMappingSpaceMap ((pre E.hom).app D)
      (((pre i).app D).app (op ⦋0⦌) H)
      (((pre i).app D).app (op ⦋0⦌) ((forgetRestriction J).app (op ⦋0⦌) G))) :=
    isIso_rightMappingSpaceMap_of_iso J' _ _
  exact simplicialGeometricWeakEquivalences.of_isIso _

end
end HigherToposTheory.CoveringSievePlus
