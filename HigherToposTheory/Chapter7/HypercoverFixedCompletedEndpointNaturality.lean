module

public import HigherToposTheory.Chapter7.HypercoverCompletedCoefficientPath
import all HigherToposTheory.Chapter7.HypercoverCompletedCoefficientPath
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointComparison
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter7.HypercoverFixedLocalHomEquivalence
import all HigherToposTheory.Chapter7.HypercoverFixedConstantHomEquivalence
import all HigherToposTheory.Chapter7.HypercoverFixedNativeCoefficient
import all HigherToposTheory.Chapter7.HypercoverMappingSpaces
import all HigherToposTheory.Chapter7.HypercoverMappingTransformations
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter4.CorepresentableLeftFibrations
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import HigherToposTheory.Chapter2.EnrichedCartesianSquares

/-!
# Naturality of the coherent fixed endpoint

Read the strict completed coefficient path as the Kan label of the literal
original transformation. The two endpoint comparisons restrict the same
whole-chart comparison.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open BraidedCategory
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisLocalizedComparison CoherentHypercoverIndex HypercoverIndex NativeCoherentOpposite SliceClassification
  StrictHypercoverMapping LocalModelStructure HypercoverExInfinity EnrichedFunctorCategory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable (C : Type u) [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private def boundedOriginalCoefficient {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    SSet.Homotopy (boundedInclusionOp J X ≫ mappingSpaces P)
      (boundedInclusionOp J X ≫ mappingSpaces Q) :=
  homotopyPrecomp (boundedInclusionOp J X) (simplicialHomotopyOfCylinder
    (coherentCoefficient f) (coherentCoefficient_source f) (coherentCoefficient_target f))

private def completedKanLabelPath {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    SSet.Homotopy (fixedCompletedKanLabel C J X P) (fixedCompletedKanLabel C J X Q) :=
  let H := homotopyPostcomp kanNerveLiftIso.inv (boundedOriginalCoefficient C J X f)
  liftedHomotopy (UL.map H.h)
    (by rw [← UL.map_comp]; exact congrArg UL.map H.h₀)
    (by rw [← UL.map_comp]; exact congrArg UL.map H.h₁)

/-- The original coefficient cylinder is the value-lifted image of its chart label. -/
private theorem completedKanLabelPath_lifted {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    (homotopyPostcomp completedLiftedValue.{u} (completedKanLabelPath C J X f)).h =
      (liftMappingHomotopy (boundedOriginalCoefficient C J X f)).h := by
  change ((liftedCylinderIso _).inv ≫ UL.map
    ((boundedOriginalCoefficient C J X f).h ≫ kanNerveLiftIso.inv)) ≫
      completedLiftedValue.{u} =
    (liftedCylinderIso _).inv ≫ (UL.map (boundedOriginalCoefficient C J X f).h ≫
      spacesValueUniverseLift.{u})
  simp only [spacesValueUniverseLift, UL.map_comp, Category.assoc]

private theorem interchange_with_four_endpoints {T D Y : SSet.{u}} {F G : D ⟶ Y}
    {a b : T ⟶ D} (W : SSet.Homotopy F G) (E : SSet.Homotopy a b)
    {A₀ A₁ B₀ B₁ : T ⟶ Y} (hA₀ : a ≫ F = A₀) (hA₁ : b ≫ F = A₁)
    (hB₀ : a ≫ G = B₀) (hB₁ : b ≫ G = B₁)
    (raw : SSet.Homotopy A₀ A₁) (valued : SSet.Homotopy B₀ B₁)
    (s : SSet.Homotopy A₀ B₀) (t : SSet.Homotopy A₁ B₁)
    (hr : raw.h = (homotopyPostcomp F E).h) (hv : valued.h = (homotopyPostcomp G E).h)
    (hs : s.h = (homotopyPrecomp a W).h) (ht : t.h = (homotopyPrecomp b W).h) :
    natTransHom raw ≫ natTransHom t = natTransHom s ≫ natTransHom valued := by
  subst A₀ A₁ B₀ B₁
  rw [natTransHom_congr hr, natTransHom_congr hv, natTransHom_congr hs, natTransHom_congr ht]
  exact natTransHom_interchange W E

private theorem completedKanLabelPath_naturality {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q)
    (raw : SSet.Homotopy (strictEndpoint C J X P) (strictEndpoint C J X Q))
    (hraw : raw.h = (homotopyPostcomp completedRawValue.{u} (completedKanLabelPath C J X f)).h) :
    (fixedCompletedHomEndpointIso C J X P).hom ≫
        natTransHom (liftMappingHomotopy (boundedOriginalCoefficient C J X f)) =
      natTransHom raw ≫ (fixedCompletedHomEndpointIso C J X Q).hom := by
  let E := completedKanLabelPath C J X f
  let W := completedRawValueComparison.{u}
  change natTransHom (fixedCompletedHomEndpointComparison C J X P) ≫ _ =
    _ ≫ natTransHom (fixedCompletedHomEndpointComparison C J X Q)
  exact (interchange_with_four_endpoints W E
    (fixedCompletedKanLabel_raw C J X P) (fixedCompletedKanLabel_raw C J X Q)
    (fixedCompletedKanLabel_lifted C J X P) (fixedCompletedKanLabel_lifted C J X Q)
    raw (liftMappingHomotopy (boundedOriginalCoefficient C J X f))
    (fixedCompletedHomEndpointComparison C J X P) (fixedCompletedHomEndpointComparison C J X Q)
    hraw (completedKanLabelPath_lifted C J X f).symm rfl rfl).symm

attribute [local instance] diagramSimplicialEnrichment
local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

/-- The forward mixed Hom of the original coefficient cylinder first applies the
completed postcomposition at the source stage, then the target diagram action.
The equality is on the full enriched Hom of refinements. -/
private theorem coherentCoefficient_mixedAction {J : GrothendieckTopology C} {X : C}
    {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) (a b : Index (ObjectClass.split J X)) :
    let I := (KanIndex (ObjectClass.split J X))ᵒᵖ
    let F := EnrichedFunctor.id SSet.{u} I
    let t := EnrichedMappingCylinder.desc F (T := mappingDiagram Q) (coefficientTransformation f)
    uncurry (t.map (.inl (op (complete b))) (.inr (op (complete a)))) =
      eHomWhiskerLeft SSet.{u} (C := Completed.{u} (Cᵒᵖ ⥤ SSet.{u})) b.obj.left f ▷ _ ≫
        uncurry ((mappingDiagram Q).map (op (complete b)) (op (complete a))) := by
  let x := op (complete b)
  let y := op (complete a)
  let m : (mappingDiagram P).obj x ⟶ (mappingDiagram Q).obj x :=
    ObjectProperty.homMk (exInfinity.map (simplicialPresheafMappingPostcomp b.obj.left f))
  change uncurry ((mappingDiagram Q).map x y ≫ (λ_ _).inv ≫
    (coefficientTransformation f).app x ▷ _ ≫ eComp SSet.{u}
      ((mappingDiagram P).obj x) ((mappingDiagram Q).obj x) ((mappingDiagram Q).obj y)) = _
  rw [show (coefficientTransformation f).app x = eHomEquiv SSet.{u} m from
    coefficientTransformation_app f b]
  change uncurry ((mappingDiagram Q).map x y ≫
    eHomWhiskerRight SSet.{u} m ((mappingDiagram Q).obj y)) = _
  rw [kanPre, uncurry_pre_app, completedStrictPostcomp]
  rfl


private abbrev raisedOppositeIndex :=
  simplicialEnrichmentULift.{u, u + 1} ((KanIndex (ObjectClass.split J X))ᵒᵖ)

private abbrev raisedOppositeIndexLabel :
    BoundedMappingIndex J X ⟶ simplicialNerveFunctor.obj (raisedOppositeIndex C J X) :=
  boundedInclusionOp J X ≫ (simplicialNerveOppositeIso (KanIndex (ObjectClass.split J X))).hom ≫
    (nerveIso ((KanIndex (ObjectClass.split J X))ᵒᵖ)).inv

private def raisedOppositeProjection :
    raisedOppositeIndex C J X ⟶ oppositeCompletedCategory C :=
  simplicialEnrichmentULiftMap _ (completedProjectionOp (J := J) (X := X)) ≫
    lowerOpposite (CompletedPresheaves C)

private theorem raisedOppositeProjection_label :
    raisedOppositeIndexLabel C J X ≫ simplicialNerveFunctor.map (raisedOppositeProjection C J X) =
      boundedRaisedHomProjection C J X := by
  have h : liftCompletedOpposite C ≫ lowerOpposite (CompletedPresheaves C) = 𝟙 _ := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ ?_)
    change (𝟙 _ ≫ 𝟙 _) ≫ eqToHom rfl = eqToHom rfl ≫ 𝟙 _
    simp
  rw [← Category.comp_id (boundedRaisedHomProjection C J X), ← simplicialNerveFunctor.map_id, ← h,
    simplicialNerveFunctor.map_comp, ← Category.assoc, boundedRaisedHomProjection_liftOpposite]
  let p := completedProjectionOp (J := J) (X := X)
  have hn := simplicialNerveEnrichmentULiftIso_naturality.{u, u + 1} ((KanIndex (ObjectClass.split J X))ᵒᵖ) p
  change simplicialNerveFunctor.map (simplicialEnrichmentULiftMap _ p) ≫ (nerveIso _).hom =
    (nerveIso ((KanIndex (ObjectClass.split J X))ᵒᵖ)).hom ≫ SimplicialNerve.map p at hn
  have h' : (nerveIso ((KanIndex (ObjectClass.split J X))ᵒᵖ)).inv ≫
      simplicialNerveFunctor.map (simplicialEnrichmentULiftMap _ p) =
      SimplicialNerve.map p ≫ (nerveIso (CompletedPresheaves C)ᵒᵖ).inv := by
    apply (cancel_mono (nerveIso (CompletedPresheaves C)ᵒᵖ).hom).1
    rw [Category.assoc, hn, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  simp only [raisedOppositeIndexLabel, raisedOppositeProjection, liftedCompletedProjectionOp,
    Functor.map_comp, Category.assoc]
  rw [reassoc_of% h']
  rfl

private abbrev completedDoubleOppositeEdge {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :=
  ((completedPresheafEdge C f).map (NativeCoherentOpposite.toOpOpHom (raisedCompletedPresheaves C))).val

private def completedIndexCollageHom {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    EnrichedFunctor SSet.{u + 1} (simplicialCollage (𝟙 (raisedOppositeIndex C J X))) KanCat.{u + 1} :=
  (enrichedCylinderPair (completedDoubleOppositeEdge C f) (raisedOppositeProjection C J X)).comp _
    (coherentTwoVariableHom (oppositeCompletedCategory C)
      (fun x y ↦ raisedCompletedPresheaves_kan C y.unop x.unop))

private theorem completedIndexCollageHom_nerve {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    (homotopyPostcomp (oppositeStrictPairing C)
      (liftedBoundedCompletedHomPath C J X (completedCoefficientPath C J X f))).h =
    (liftedCylinderIso _).inv ≫
      UL.map ((raisedOppositeIndexLabel C J X ▷ (Δ[1] : SSet.{u + 1})) ≫
        (coherentIdentityCollageIso (raisedOppositeIndex C J X)).inv) ≫
      liftedSimplicialNerveMap (completedIndexCollageHom C J X f) := by
  rw [completedCoefficientPath_strict_cylinder]
  let R := oppositeCompletedCategory C
  let q := completedDoubleOppositeEdge C f
  let p := raisedOppositeProjection C J X
  let b := raisedOppositeIndexLabel C J X
  let g : BoundedMappingIndex J X ⟶ simplicialNerveFunctor.obj R := boundedRaisedHomProjection C J X
  let H := coherentTwoVariableHom R (fun x y ↦ raisedCompletedPresheaves_kan C y.unop x.unop)
  change _ = _ ≫ UL.map (b ▷ _ ≫ (coherentIdentityCollageIso _).inv) ≫
    liftedSimplicialNerveMap ((enrichedCylinderPair q p).comp _ H)
  have h : (g ▷ (Δ[1] : SSet.{u + 1})) ≫ (coherentIdentityCollageIso R).inv ≫
      simplicialNerveFunctor.map (enrichedCylinderPair q (𝟙 R)) =
      (b ▷ (Δ[1] : SSet.{u + 1})) ≫ (coherentIdentityCollageIso _).inv ≫
        simplicialNerveFunctor.map (enrichedCylinderPair q p) := by
    rw [enrichedCylinderPair_nerve, enrichedCylinderPair_nerve,
      CartesianMonoidalCategory.comp_lift_assoc, CartesianMonoidalCategory.comp_lift_assoc]
    simp only [CartesianMonoidalCategory.whiskerRight_snd_assoc,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
    rw [show Nerve.map (𝟙 R) = 𝟙 _ from Nerve.map_id R, Category.comp_id]
    rw [show b ≫ simplicialNerveFunctor.map p = g from raisedOppositeProjection_label C J X]
  simp only [completedCoefficientCollageHom, ← StrictDiagram.liftedSimplicialNerveMap_precomp,
    Category.assoc, ← UL.map_comp_assoc]
  exact congrArg (fun z ↦ (liftedCylinderIso _).inv ≫ UL.map z ≫ liftedSimplicialNerveMap H) h


private theorem completedDoubleOppositeEdge_yoneda {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    SSet.yonedaEquiv (completedDoubleOppositeEdge C f) =
      (ordinaryChainSimplex (ComposableArrows.mk₁ ((toRaisedCompletedPresheaves C).map f))).comp _
        (NativeCoherentOpposite.toOpOpHom (raisedCompletedPresheaves C)) := by
  change SSet.yonedaEquiv ((completedPresheafEdge C f).val ≫
    simplicialNerveFunctor.map (NativeCoherentOpposite.toOpOpHom (raisedCompletedPresheaves C))) = _
  rw [SSet.yonedaEquiv_comp, completedPresheafEdge_yoneda]
  rfl


private theorem completedIndexHom_action (P : Cᵒᵖ ⥤ SSet.{u})
    (a b : (KanIndex (ObjectClass.split J X))ᵒᵖ) :
    uncurry ((mappingDiagram P).map a b) =
      (β_ _ _).hom ≫
        (completedProjectionOp.map a b ▷ _) ≫
          eComp SSet.{u} (C := CompletedPresheaves C) b.unop.obj.left a.unop.obj.left P := by
  have hmap : HEq ((mappingDiagram P).map a b) ((completedRepresentedMapping P).map a b) := by
    rw [completedRepresentedMapping_eq]
  rw [eq_of_heq hmap]
  change uncurry (completedProjectionOp.map a b ≫ curry
    (eComp SSet.{u} (C := (CompletedPresheaves C)ᵒᵖ)
      (op P) (completedProjectionOp.obj a) (completedProjectionOp.obj b))) = _
  rw [uncurry_natural_left, uncurry_curry, eComp_op_eq]
  exact (braiding_naturality_assoc (𝟙 _) (completedProjectionOp.map a b) _).trans (by
    rw [tensorHom_id]
    rfl)


private abbrev coefficientHomLift := SSet.uliftFunctor.{u + 1, u}

private theorem completedIndexHom_raisedAction {P Q : Cᵒᵖ ⥤ SSet.{u}}
    (f : P ⟶ Q) (a b : (KanIndex (ObjectClass.split J X))ᵒᵖ) :
    let F := coefficientHomLift.{u}
    let I := raisedOppositeIndex C J X
    let p := raisedOppositeProjection C J X
    let A := (mappingDiagram P).obj a
    let x := (fixedOppositeVertex C P, p.obj (show I from a))
    let y := (fixedOppositeVertex C Q, p.obj (show I from b))
    let k : ((show I from a) ⟶[SSet.{u + 1}] (show I from b)) ⟶
        (fixedOppositeVertex C P ⟶[SSet.{u + 1}] fixedOppositeVertex C Q) :=
      CartesianMonoidalCategory.toUnit _ ≫ Functor.LaxMonoidal.ε F ≫
        F.map (eHomEquiv SSet.{u} (C := CompletedPresheaves C) f)
    uncurry (lift k (p.map _ _) ≫ curry (homAction (B := oppositeCompletedCategory C) x y)) =
      Functor.LaxMonoidal.μ F A.obj (a ⟶[SSet.{u}] b) ≫
        F.map ((eHomWhiskerLeft SSet.{u} (C := CompletedPresheaves C) a.unop.obj.left f ▷ _) ≫
          uncurry ((mappingDiagram Q).map a b)) := by
  dsimp only
  rw [uncurry_natural_left, uncurry_curry, completedIndexHom_action]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨h⟩, ⟨r⟩⟩
  let A : CompletedPresheaves C := a.unop.obj.left
  let B : CompletedPresheaves C := b.unop.obj.left
  let r' : (B ⟶[SSet.{u}] A).obj n := (completedProjectionOp.map a b).app n r
  let q := (eHomEquiv SSet.{u} (C := CompletedPresheaves C) f).app n PUnit.unit
  let R := oppositeCompletedCategory C
  let a' : R := op A
  let b' : R := op B
  let p' : R := op P
  let t' : R := op Q
  let h' : (p' ⟶[SSet.{u + 1}] a').obj n := ⟨h⟩
  let r'' : (a' ⟶[SSet.{u + 1}] b').obj n := ⟨r'⟩
  let q' : (t' ⟶[SSet.{u + 1}] p').obj n := ⟨q⟩
  change (eComp SSet.{u + 1} t' p' b').app n
    (q', (eComp SSet.{u + 1} p' a' b').app n (h', r'')) = _
  rw [liftComposition_op B P Q, liftComposition_op B A P]
  change ((Functor.LaxMonoidal.μ coefficientHomLift _ _ ≫
      coefficientHomLift.map (eComp SSet.{u} (C := (CompletedPresheaves C)ᵒᵖ) (op Q) (op P) (op B))).app n)
    (q', ((Functor.LaxMonoidal.μ coefficientHomLift _ _ ≫
      coefficientHomLift.map (eComp SSet.{u} (C := (CompletedPresheaves C)ᵒᵖ) (op P) (op A) (op B))).app n)
      (h', r'')) = _
  rw [uliftFunctor_transport_comp_app, uliftFunctor_transport_comp_app]
  erw [uliftFunctor_transport_comp_app, eComp_op_eq, eComp_op_eq]
  change ULift.up ((eComp SSet.{u} (C := CompletedPresheaves C) B P Q).app n
    ((eComp SSet.{u} (C := CompletedPresheaves C) B A P).app n (r', h), q)) =
    ULift.up ((eComp SSet.{u} (C := CompletedPresheaves C) B A Q).app n
      (r', (eComp SSet.{u} (C := CompletedPresheaves C) A P Q).app n (h, q)))
  exact congrArg ULift.up (congr($(e_assoc SSet.{u} (C := CompletedPresheaves C) B A P Q).app n (r', h, q)))

private theorem completedCoefficientHomPoint {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    eHomEquiv SSet.{u + 1} ((toRaisedCompletedPresheaves C).map f) =
      Functor.LaxMonoidal.ε coefficientHomLift.{u} ≫ coefficientHomLift.{u}.map
        (eHomEquiv SSet.{u} (C := CompletedPresheaves C) f) := by
  change ForgetEnrichment.homTo SSet.{u + 1}
    ((SplitUniverseQuillen.ordinaryEquiv.{u, u + 1} (CompletedPresheaves C)).functor.map
      ((toCompletedPresheaves C).map f)) = _
  rw [SplitUniverseQuillen.ordinaryEquiv_homTo]
  dsimp only [toCompletedPresheaves, Functor.comp_map, EnrichedFunctor.forget,
    ForgetEnrichment.equivInverse]
  simp only [ForgetEnrichment.homTo_homOf]
  rw [completedPoint]
  rfl

private theorem completedIndexCollageHom_eq {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    completedIndexCollageHom C J X f =
      (cylinderDesc (coefficientTransformation (A := ObjectClass.split J X) f)).comp _ rawKanLift := by
  unfold completedIndexCollageHom enrichedCylinderPair
  rw [completedDoubleOppositeEdge_yoneda]
  let I := raisedOppositeIndex C J X
  let p := raisedOppositeProjection C J X
  let F := coefficientHomLift.{u}
  let c := ComposableArrows.mk₁ ((toRaisedCompletedPresheaves C).map f)
  let label := identityCollageIntervalProjection I ≫
    (ordinaryChainSimplex c).comp _ (NativeCoherentOpposite.toOpOpHom (raisedCompletedPresheaves C))
  have hId (j : enrichedCollageInterval.{u + 1}) :
      (ordinaryChainSimplex c).map j j = CartesianMonoidalCategory.toUnit _ ≫
        eId SSet.{u + 1} ((ordinaryChainSimplex c).obj j) := by
    rw [ordinaryChainSimplex_map c j j le_rfl,
      show homOfLE (le_rfl : j.as.down ≤ j.as.down) = 𝟙 _ from Subsingleton.elim _ _,
      c.map_id, eHomEquiv_id]
    rfl
  refine EnrichedFunctor.ext _ (fun x ↦ ?_) (fun x y ↦ ?_)
  · rcases x with (x | x) <;> rfl
  · rcases x with (a | a) <;> rcases y with (b | b)
    all_goals simp only [eqToHom_refl, Category.comp_id]
    case inr.inl => exact SimplicialEnrichedCollage.emptyIsInitial.hom_ext _ _
    case inl.inr =>
      let x := (fixedOppositeVertex C P, p.obj a)
      let y := (fixedOppositeVertex C Q, p.obj b)
      let D := EnrichedMappingCylinder.desc (EnrichedFunctor.id SSet.{u} ((KanIndex (ObjectClass.split J X))ᵒᵖ))
        (T := mappingDiagram Q) (coefficientTransformation f)
      let l := label.map (.inl a) (.inr b)
      apply uncurry_injective
      change uncurry (lift l (𝟙 _ ≫ p.map a b) ≫ curry (homAction (B := oppositeCompletedCategory C) x y)) =
        uncurry ((𝟙 _ ≫ F.map (D.map (.inl a) (.inr b))) ≫ simplicialULiftExpComparison _ _)
      rw [Category.id_comp, Category.id_comp, uncurry_map_simplicialULiftExpComparison]
      have hm := coherentCoefficient_mixedAction C f b.unop a.unop
      change uncurry (D.map (.inl a) (.inr b)) =
        eHomWhiskerLeft SSet.{u} (C := CompletedPresheaves C) a.unop.obj.left f ▷ _ ≫
          uncurry ((mappingDiagram Q).map a b) at hm
      rw [hm]
      have hl : l = CartesianMonoidalCategory.toUnit _ ≫ Functor.LaxMonoidal.ε F ≫
          F.map (eHomEquiv SSet.{u} (C := CompletedPresheaves C) f) := by
        change (CartesianMonoidalCategory.toUnit _ ≫ SimplicialThickening.pathVertex _) ≫
          ((ordinaryChainSimplex c).map coherentIntervalSource coherentIntervalTarget ≫ 𝟙 _) = _
        rw [Category.comp_id, ordinaryChainSimplex_map c _ _ (by decide),
          CartesianMonoidalCategory.comp_toUnit_assoc]
        change CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u + 1} ((toRaisedCompletedPresheaves C).map f) = _
        rw [completedCoefficientHomPoint]
      rw [hl]
      exact completedIndexHom_raisedAction C J X f a b
    case inl.inl =>
      let l := label.map (.inl a) (.inl b)
      let x := (fixedOppositeVertex C P, p.obj a)
      let y := (fixedOppositeVertex C P, p.obj b)
      apply uncurry_injective
      change uncurry (lift l (𝟙 _ ≫ p.map a b) ≫ curry (homAction (B := oppositeCompletedCategory C) x y)) =
        uncurry ((𝟙 _ ≫ F.map ((mappingDiagram P).map a b)) ≫ simplicialULiftExpComparison _ _)
      rw [Category.id_comp, Category.id_comp, uncurry_map_simplicialULiftExpComparison]
      have hl : l = CartesianMonoidalCategory.toUnit _ ≫ Functor.LaxMonoidal.ε F ≫
          F.map (eHomEquiv SSet.{u} (C := CompletedPresheaves C) (𝟙 (show CompletedPresheaves C from P))) := by
        change (CartesianMonoidalCategory.toUnit _ ≫ SimplicialThickening.pathVertex _) ≫
          ((ordinaryChainSimplex c).map coherentIntervalSource coherentIntervalSource ≫ 𝟙 _) = _
        rw [Category.comp_id, hId, CartesianMonoidalCategory.comp_toUnit_assoc, eHomEquiv_id]
        rfl
      rw [hl]
      have h := completedIndexHom_raisedAction C J X (𝟙 P) a b
      rw [eHomWhiskerLeft_id, id_whiskerRight] at h
      exact h.trans (congrArg (fun m ↦ Functor.LaxMonoidal.μ F _ _ ≫ F.map m)
        (Category.id_comp (uncurry ((mappingDiagram P).map a b))))
    case inr.inr =>
      let l := label.map (.inr a) (.inr b)
      let x := (fixedOppositeVertex C Q, p.obj a)
      let y := (fixedOppositeVertex C Q, p.obj b)
      apply uncurry_injective
      change uncurry (lift l (𝟙 _ ≫ p.map a b) ≫ curry (homAction (B := oppositeCompletedCategory C) x y)) =
        uncurry ((𝟙 _ ≫ F.map ((mappingDiagram Q).map a b)) ≫ simplicialULiftExpComparison _ _)
      rw [Category.id_comp, Category.id_comp, uncurry_map_simplicialULiftExpComparison]
      have hl : l = CartesianMonoidalCategory.toUnit _ ≫ Functor.LaxMonoidal.ε F ≫
          F.map (eHomEquiv SSet.{u} (C := CompletedPresheaves C) (𝟙 (show CompletedPresheaves C from Q))) := by
        change (CartesianMonoidalCategory.toUnit _ ≫ SimplicialThickening.pathVertex _) ≫
          ((ordinaryChainSimplex c).map coherentIntervalTarget coherentIntervalTarget ≫ 𝟙 _) = _
        rw [Category.comp_id, hId, CartesianMonoidalCategory.comp_toUnit_assoc, eHomEquiv_id]
        rfl
      rw [hl]
      have h := completedIndexHom_raisedAction C J X (𝟙 Q) a b
      rw [eHomWhiskerLeft_id, id_whiskerRight] at h
      exact h.trans (congrArg (fun m ↦ Functor.LaxMonoidal.μ F _ _ ≫ F.map m)
        (Category.id_comp (uncurry ((mappingDiagram Q).map a b))))
private theorem identityCollageMap_id (A : SmallSimplicialCategory.{u}) :
    SimplicialEnrichedCollage.identityCollageMap (𝟙 A) =
      EnrichedFunctor.id SSet.{u} (SimplicialEnrichedCollage (EnrichedFunctor.id SSet.{u} A)) := by
  refine EnrichedFunctor.ext _ (fun x ↦ ?_) (fun x y ↦ ?_)
  · rcases x with (x | x) <;> rfl
  · rcases x with (a | a) <;> rcases y with (b | b) <;> rfl

private theorem completedKanLabelPath_nerve {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    (completedKanLabelPath C J X f).h =
      (liftedCylinderIso _).inv ≫
        UL.map ((raisedOppositeIndexLabel C J X ▷ (Δ[1] : SSet.{u + 1})) ≫
          (coherentIdentityCollageIso (raisedOppositeIndex C J X)).inv) ≫
        UL.map (simplicialNerveFunctor.map (cylinderDesc (coefficientTransformation f))) := by
  let A := raisedOppositeIndex C J X
  let b := raisedOppositeIndexLabel C J X
  let σ := cylinderDesc (coefficientTransformation (A := ObjectClass.split J X) f)
  change (liftedCylinderIso _).inv ≫ UL.map ((boundedOriginalCoefficient C J X f).h ≫
    kanNerveLiftIso.inv) = (liftedCylinderIso _).inv ≫
      UL.map (b ▷ _ ≫ (coherentIdentityCollageIso A).inv) ≫ UL.map (simplicialNerveFunctor.map σ)
  rw [← UL.map_comp]
  apply congrArg (fun m ↦ (liftedCylinderIso _).inv ≫ UL.map m)
  change ((boundedInclusionOp J X ▷ _) ≫ (HoyoisLocalizedComparison.oppositeChart ▷ _) ≫
    (nerveIso ((KanIndex (ObjectClass.split J X))ᵒᵖ)).inv ▷ _ ≫ coherentCollageCylinder (𝟙 A) ≫
      simplicialNerveFunctor.map σ ≫ kanNerveLiftIso.hom) ≫ kanNerveLiftIso.inv = _
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, coherentCollageCylinder,
    identityCollageMap_id, ← comp_whiskerRight_assoc]
  rfl


private theorem completedKanLabelPath_raw {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    (homotopyPostcomp (oppositeStrictPairing C)
      (liftedBoundedCompletedHomPath C J X (completedCoefficientPath C J X f))).h =
    (homotopyPostcomp completedRawValue.{u} (completedKanLabelPath C J X f)).h := by
  rw [completedIndexCollageHom_nerve, completedIndexCollageHom_eq]
  change _ = (completedKanLabelPath C J X f).h ≫ completedRawValue.{u}
  rw [completedKanLabelPath_nerve, ← StrictDiagram.liftedSimplicialNerveMap_precomp]
  rfl

/-- The one endpoint assignment is natural on the whole original coefficient diagram. -/
private theorem completedCoefficientEndpointNaturality {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    (fixedCompletedHomEndpointIso C J X P).hom ≫
        natTransHom (liftMappingHomotopy (boundedOriginalCoefficient C J X f)) =
      fixedCompletedStrictPathClass C J X f ≫ (fixedCompletedHomEndpointIso C J X Q).hom :=
  completedKanLabelPath_naturality C J X f _ (completedKanLabelPath_raw C J X f)

/-- The literal original replacement cylinder is the composite of the two raised
strict cylinders transported by the single coherent endpoint assignment. -/
private theorem fixedOriginalCoefficientCylinder_coherent
    (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (dM : letI := M; MorphismProperty.FunctorialFactorizationData
      (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
    (dI : letI := I; MorphismProperty.FunctorialFactorizationData
      (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
    (K : KanCat.{u}) (f : injectiveFixedTest I dI K ⟶ localCoefficient M dM K.obj)
    (hf : fixedInjectiveUnit I dI K ≫ f = coefficientUnit M dM K.obj) :
    let s := fixedCompletedHomEndpointIso C J X (constantCoefficient K.obj)
    let t := fixedCompletedHomEndpointIso C J X (localCoefficient M dM K.obj)
    natTransHom (liftMappingHomotopy (originalCoefficientAt J X M dM K)) =
      s.inv ≫ (fixedCompletedStrictPathClass C J X (fixedInjectiveUnit I dI K) ≫
        fixedCompletedStrictPathClass C J X f) ≫ t.hom := by
  dsimp only
  rw [fixedCompletedStrictPathClass_comp C J X, hf]
  apply (Iso.eq_inv_comp _).2
  exact completedCoefficientEndpointNaturality C J X (coefficientUnit M dM K.obj)


end
end HigherToposTheory.HoyoisTestSpaceNaturality
