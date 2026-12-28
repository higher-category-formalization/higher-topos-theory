module

public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedStageComponents
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.CoherentComponentTransitions
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiteralComponentStageFunctor
import all HigherToposTheory.Chapter7.HypercoverFixedColimitMate
import all HigherToposTheory.Chapter7.HypercoverGlobalSectionsEndpoint
import all HigherToposTheory.Chapter7.HypercoverZeroTensor
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import all HigherToposTheory.Chapter7.HypercoverMappingTransformations
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom

/-! The two literal cylinder components in the chosen lifted Kan chart. -/

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet
open CategoryTheory.Limits HomotopicalAlgebra MorphismProperty
open CartesianMonoidalCategory (lift)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverIndex CoherentHypercoverIndex
open HypercoverDisplayedColimit LocalModelStructure HypercoverFiniteRefinement
open HypercoverZeroTensor (originalCoefficient originalReplacement originalUnit)

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
attribute [local instance] kanQuillenModelCategory

private abbrev CK := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}

private def liftedCoherentEdge {X Y : CK.{u}} (e : CoherentNerveEdge X Y) :
    Edge (spaces.ofKan (kanValueUniverseLift.obj X)) (spaces.ofKan (kanValueUniverseLift.obj Y)) := by
  let s : spaces.{u + 1} _⦋1⦌ := (SSet.yonedaEquiv e.val).comp SSet.{u + 1} kanValueUniverseLift
  let hx := (coherentNerveEdge_source e.val).symm.trans e.property.1
  let hy := (coherentNerveEdge_target e.val).symm.trans e.property.2
  refine Edge.mk s ?_ ?_
  · apply spaces.vertexEquiv.injective
    exact congrArg kanValueUniverseLift.obj hx
  · apply spaces.vertexEquiv.injective
    exact congrArg kanValueUniverseLift.obj hy

private theorem liftedCoherentEdge_vertex {X Y : CK.{u}} (e : CoherentNerveEdge X Y) :
    SSet.unitHomEquiv _ (eHomEquiv SSet.{u + 1} (spacesHom (liftedCoherentEdge e))) =
      (kanValueUniverseLift.map X Y).app (op ⦋0⦌) (coherentNerveEdgeEquiv X Y e) := by
  rw [coherentNerveEdgeEquiv_apply]
  let two := SimplicialThickening (ULift.{u + 1} (Fin 2))
  let i : two := ⟨⟨0⟩⟩
  let j : two := ⟨⟨1⟩⟩
  have hpath : coherentIntervalPathIso.hom =
      eHomEquiv SSet.{u + 1} (thickenedIntervalPath : i ⟶ j) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    let := subsingleton_hom_app i j n
    exact Subsingleton.elim _ _
  rw [hpath]
  have key (f : EnrichedFunctor SSet.{u + 1} two CK.{u}) (s t : CK.{u})
      (hs : f.obj i = s) (ht : f.obj j = t) :
      SSet.unitHomEquiv _ (eHomEquiv SSet.{u + 1}
        (eqToHom (congrArg kanValueUniverseLift.obj hs).symm ≫
         simplicialNerveEdgeHom (f.comp SSet.{u + 1} kanValueUniverseLift) ≫
         eqToHom (congrArg kanValueUniverseLift.obj ht))) =
      (kanValueUniverseLift.map s t).app (op ⦋0⦌)
        (SSet.unitHomEquiv _ (eHomEquiv SSet.{u + 1} (thickenedIntervalPath : i ⟶ j) ≫
          homMap (A := cosimplicialThickening.{u + 1}.obj ⦋1⦌) (B := CK.{u}) f
            (a := i) (b := j) hs ht)) := by
    subst s t
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    erw [eHomEquiv_thickeningFunctorHom (f.comp SSet.{u + 1} kanValueUniverseLift) thickenedIntervalPath]
    rfl
  exact key _ _ _ _ _

private theorem liftedCoherentEdge_hom {X Y : CK.{u}} (e : CoherentNerveEdge X Y)
    (f : (show KanCat.{u} from X) ⟶ (show KanCat.{u} from Y))
    (h : coherentNerveEdgeEquiv X Y e = ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f))) :
    spacesHom (liftedCoherentEdge e) =
      (liftKanObjIso X).inv ≫ ObjectProperty.homMk (X := rawKanLift.obj X) (Y := rawKanLift.obj Y)
        ((SSet.uliftFunctor.{u + 1, u}).map f.hom) ≫
        (liftKanObjIso Y).hom := by
  apply (eHomEquiv SSet.{u + 1}).injective
  apply (SSet.unitHomEquiv _).injective
  rw [liftedCoherentEdge_vertex, h]
  change ((simplicialULiftExpComparison X.obj Y.obj ≫
    (Iso.eHomCongr _ (liftKanObjIso X) (liftKanObjIso Y)).hom).app (op ⦋0⦌))
      (ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f))) = _
  rw [NatTrans.comp_app, types_comp_apply]
  erw [kanPoint_eq_functionSpaceVertex f, simplicialULiftExpComparison_vertex f.hom]
  let g : rawKanLift.obj X ⟶ rawKanLift.obj Y :=
    ObjectProperty.homMk ((SSet.uliftFunctor.{u + 1, u}).map f.hom)
  change (Iso.eHomCongr SSet.{u + 1} (liftKanObjIso X) (liftKanObjIso Y)).hom.app (op ⦋0⦌)
    (functionSpaceVertexEquiv _ _ g.hom) = _
  rw [← kanPoint_eq_functionSpaceVertex g, ← unitHomEquiv_comp, Iso.eHomCongr_hom,
    ← Category.assoc, ← eHomEquiv_comp_eHomWhiskerRight, ← eHomEquiv_comp_eHomWhiskerLeft]
  exact kanPoint_eq_functionSpaceVertex _

private theorem liftKanSpaceOf (X : KanCat.{u}) :
    spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (spaces.ofKan X)) =
      spaces.ofKan (kanValueUniverseLift.obj X) := by
  let e := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let x := e.inv.app (op ⦋0⦌) (spaces.ofKan X)
  have hx : x.obj ⟨⟨0⟩⟩ = X := by
    rw [← coherentNerveVertexEquiv_eval x, ← simplicialNerveEnrichmentULiftIso_vertex]
    change spaces.vertexEquiv (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) _)) = _
    rw [Iso.inv_hom_id_app_apply, spaces.vertexEquiv_ofKan]
  apply spaces.vertexEquiv.injective
  exact congrArg kanValueUniverseLift.obj hx

private theorem liftKanSpaceOf_chart (X : KanCat.{u}) :
    (liftedSpaceValueIso X).inv ≫
      eqToHom (congrArg (fun v => (spaces.vertexEquiv v).obj) (liftKanSpaceOf X)) =
      (liftKanObjIso X).hom.hom := by
  let Fx (k : CK.{u}) := (kanValueUniverseLift.obj k).obj
  have key (k l a : CK.{u}) (h : l = k) (h' : l = a)
      {B : SSet.{u + 1}} (e : Fx a ≅ B) :
      (Eq.mpr (congrArg (fun j => Fx j ≅ B) h.symm)
        (Eq.mpr (congrArg (fun j => Fx j ≅ B) h') e)).inv ≫
          eqToHom (congrArg Fx (h.symm.trans h')) = e.inv := by
    cases h
    cases h'
    exact Category.comp_id _
  let e := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let x := e.inv.app (op ⦋0⦌) (spaces.ofKan X)
  have hx : coherentNerveVertexEquiv CK.{u} x = X := by
    rw [← simplicialNerveEnrichmentULiftIso_vertex KanCat.{u} x]
    change spaces.vertexEquiv (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) _)) = _
    rw [Iso.inv_hom_id_app_apply, spaces.vertexEquiv_ofKan]
  unfold liftedSpaceValueIso
  exact key _ _ _ (coherentNerveVertexEquiv_eval x) hx
    ((ObjectProperty.ι _).mapIso (liftKanObjIso X).symm)

private theorem spacesHom_of_edge {x y : spaces.{u} _⦋0⦌} {X Y : KanCat.{u}}
    (e : Edge x y) (hs : x = spaces.ofKan X) (ht : y = spaces.ofKan Y)
    (f : X ⟶ Y) (h : e.edge = (spacesEdgeOfHom f).edge) :
    (spacesHom e).hom = eqToHom (congrArg (fun v => (spaces.vertexEquiv v).obj) hs) ≫
      f.hom ≫ eqToHom (congrArg (fun v => (spaces.vertexEquiv v).obj) ht.symm) := by
  subst x y
  have he : e = spacesEdgeOfHom f := Edge.ext h
  simp only [he, spacesHom_spacesEdgeOfHom, eqToHom_refl, Category.id_comp, Category.comp_id]

variable {I : Type (u + 1)} [EnrichedCategory SSet.{u} I]
    {F G : EnrichedFunctor SSet.{u} I KanCat.{u}}

private theorem liftedVertical_edge
    (η : GradedNatTrans (𝟙_ (Center SSet.{u})) F G) (a : I) :
    spacesValueUniverseLift.{u}.app (op ⦋1⦌)
      (ULift.up (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (SSet.const
          ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} I)).symm a))
          (𝟙 (Δ[1] : SSet.{u + 1})) ≫ coherentTransformation η))) =
      (liftedCoherentEdge (liftedVertical η a)).edge := by
  rw [coherentTransformation_vertical]
  change ((SSet.uliftFunctor.{u + 2, u + 1}).map
    (nerveIso.{u} KanCat.{u}).inv ≫ liftedSimplicialNerveMap kanValueUniverseLift).app (op ⦋1⦌)
     (ULift.up (SSet.yonedaEquiv
       ((liftedVertical η a).val ≫ (nerveIso.{u} KanCat.{u}).hom))) = _
  rw [SSet.yonedaEquiv_comp]
  change ((nerveIso.{u} KanCat.{u}).inv.app (op ⦋1⦌)
    ((nerveIso.{u} KanCat.{u}).hom.app (op ⦋1⦌)
      (SSet.yonedaEquiv (liftedVertical η a).val))).comp SSet.{u + 1} kanValueUniverseLift = _
  rw [Iso.hom_inv_id_app_apply]
  rfl

private abbrev kanLiftChart {x : spaces.{u + 1} _⦋0⦌} {A : KanCat.{u}}
    (h : x = spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (spaces.ofKan A))) :
    (SSet.uliftFunctor.{u + 1, u}).obj A.obj ⟶ (spaces.vertexEquiv x).obj :=
  (liftedSpaceValueIso A).inv ≫ eqToHom (congrArg (fun v => (spaces.vertexEquiv v).obj) h.symm)

private theorem kanLiftChart_edge {x y : spaces.{u + 1} _⦋0⦌} {A B : KanCat.{u}}
    (r : Edge x y) (hs : x = spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (spaces.ofKan A)))
    (ht : y = spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (spaces.ofKan B)))
    (e : CoherentNerveEdge (C := CK.{u}) A B) (f : A ⟶ B)
    (h : coherentNerveEdgeEquiv _ _ e = ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f)))
    (hr : r.edge = (liftedCoherentEdge e).edge) :
    kanLiftChart hs ≫ (spacesHom r).hom =
      (SSet.uliftFunctor.{u + 1, u}).map f.hom ≫ kanLiftChart ht := by
  subst x y
  let g := spacesHom (liftedCoherentEdge e)
  have hg := liftedCoherentEdge_hom e f h
  have hgg : g.hom = (liftKanObjIso A).inv.hom ≫
      (SSet.uliftFunctor.{u + 1, u}).map f.hom ≫ (liftKanObjIso B).hom.hom :=
    congrArg (fun k => k.hom) hg
  have hmap := spacesHom_of_edge r (liftKanSpaceOf A) (liftKanSpaceOf B) g
    (hr.trans (congrArg (fun k => k.edge) (spacesEdgeOfHom_spacesHom (liftedCoherentEdge e)).symm))
  rw [hmap, hgg]
  let h₁ := (ObjectProperty.ι _).mapIso (liftKanObjIso A)
  let h₂ := (ObjectProperty.ι _).mapIso (liftKanObjIso B)
  let i₁ := eqToIso (congrArg (fun v => (spaces.vertexEquiv v).obj) (liftKanSpaceOf A))
  let i₂ := eqToIso (congrArg (fun v => (spaces.vertexEquiv v).obj) (liftKanSpaceOf B))
  simp only [kanLiftChart, eqToHom_refl, Category.comp_id, Category.assoc]
  change (liftedSpaceValueIso A).inv ≫ i₁.hom ≫ h₁.inv ≫
      ((SSet.uliftFunctor.{u + 1, u}).map f.hom) ≫ h₂.hom ≫ i₂.inv =
    ((SSet.uliftFunctor.{u + 1, u}).map f.hom) ≫ (liftedSpaceValueIso B).inv
  have ha : (liftedSpaceValueIso A).inv ≫ i₁.hom = h₁.hom := liftKanSpaceOf_chart A
  have hb : (liftedSpaceValueIso B).inv ≫ i₂.hom = h₂.hom := liftKanSpaceOf_chart B
  rw [← Category.assoc (liftedSpaceValueIso A).inv, ha, Iso.hom_inv_id_assoc, ← hb,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

open CartesianMonoidalCategory (lift lift_whiskerRight)
attribute [local instance] kanQuillenModelCategory

private abbrev liftSpaceEdge {x y : spaces.{u} _⦋0⦌} (e : Edge x y) :=
  (edgeULiftUp.{u + 2} e).map spacesValueUniverseLift.{u}

private def liftSpaceEdge_comp {x y z : spaces.{u} _⦋0⦌}
    {e : Edge x y} {f : Edge y z} {g : Edge x z} (h : Edge.CompStruct e f g) :
    Edge.CompStruct (liftSpaceEdge e) (liftSpaceEdge f) (liftSpaceEdge g) :=
  (compStructULiftUp h).map spacesValueUniverseLift.{u}

private theorem homMk_ofEq_middle {Y : SSet.{u}} {x y y' z : Y _⦋0⦌}
    (p : Edge x y) (q : Edge y z) (e : y = y') :
    homMk (p.ofEq rfl e) ≫ homMk (q.ofEq e rfl) = homMk p ≫ homMk q := by
  cases e
  rfl

private theorem homMk_ofEq_end {Y : SSet.{u}} {x y y' : Y _⦋0⦌}
    (p : Edge x y) (e : y = y') :
    homMk (p.ofEq rfl e) = homMk p ≫ eqToHom (congrArg HomotopyCategory.mk e) := by
  cases e
  exact (Category.comp_id _).symm

private abbrev stageLift := SSet.uliftFunctor.{u + 1, u}

private theorem liftVertexIso_atKan (A : KanCat.{u}) :
    stageLift.map (eqToHom (congrArg (fun B : KanCat.{u} => B.obj) (spaces.vertexEquiv_ofKan A).symm)) ≫
      (liftVertexIso (spaces.ofKan A)).hom =
    (liftedSpaceValueIso A).inv := by
  let h₀ := congrArg (fun v => (spaces.vertexEquiv v).obj) (liftKanSpaceOf A)
  have h₁ : (liftedSpaceValueIso A).inv ≫ eqToHom h₀ = (liftKanObjIso A).hom.hom :=
    liftKanSpaceOf_chart A
  have h₂ :
      stageLift.map (eqToHom (congrArg (fun B : KanCat.{u} => B.obj) (spaces.vertexEquiv_ofKan A).symm)) ≫
        (liftVertexIso (spaces.ofKan A)).hom ≫ eqToHom h₀ = (liftKanObjIso A).hom.hom := by
    let B := spaces.vertexEquiv (spaces.ofKan A)
    let h : B = A := spaces.vertexEquiv_ofKan A
    have aux (B A : KanCat.{u}) (h : B = A) :
        stageLift.map (eqToHom (congrArg (fun B : KanCat.{u} => B.obj) h.symm)) ≫
          (liftKanObjIso B).hom.hom ≫
            eqToHom (congrArg (fun B : KanCat.{u} => (liftKanObj B).obj) h) =
          (liftKanObjIso A).hom.hom := by
      subst B
      simp
    unfold liftVertexIso
    simp only [Iso.trans_hom, Category.assoc]
    change stageLift.map (eqToHom _) ≫ (liftKanObjIso B).hom.hom ≫
      eqToHom (liftVertex_value (spaces.ofKan A)).symm ≫ eqToHom h₀ = _
    rw [eqToHom_trans]
    exact aux B A h
  have hi : IsIso (eqToHom h₀) := inferInstance
  apply (cancel_mono (eqToHom h₀)).1
  exact (by simpa only [Category.assoc] using h₂.trans h₁.symm)

private theorem componentLiftEquiv_vertexChart {A : KanCat.{u}} {v : spaces.{u} _⦋0⦌}
    (h : v = spaces.ofKan A) (x : A.obj _⦋0⦌) :
    componentLiftEquiv v (ULift.up (vertexChart h (π₀.mk x))) =
      π₀.mk ((kanLiftChart
        (congrArg (fun v => spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up v)) h)).app
          (op ⦋0⦌) (ULift.up x)) := by
  subst v
  have hmk {B C : SSet.{u}} (h : B = C) (x : B _⦋0⦌) :
      Equiv.cast (congrArg (fun W : SSet.{u} => π₀ W) h) (π₀.mk x) =
        mapπ₀ (eqToHom h) (π₀.mk x) := by
    subst C
    simp
  let hA := congrArg (fun B : KanCat.{u} => B.obj) (spaces.vertexEquiv_ofKan A).symm
  have hv : vertexChart (A := A) rfl (π₀.mk x) = mapπ₀ (eqToHom hA) (π₀.mk x) := by
    exact hmk hA x
  rw [hv, mapπ₀_mk]
  change mapπ₀ (liftVertexIso (spaces.ofKan A)).hom
      (π₀.mk (ULift.up ((eqToHom hA).app (op ⦋0⦌) x))) =
    π₀.mk (((liftedSpaceValueIso A).inv ≫ eqToHom rfl).app (op ⦋0⦌) (ULift.up x))
  rw [mapπ₀_mk]
  have hv := (liftVertexIso_atKan A).trans (Category.comp_id (liftedSpaceValueIso A).inv).symm
  exact congrArg (fun f => π₀.mk (f.app (op ⦋0⦌) (ULift.up x))) hv

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

private abbrev stageVertex (a : Index (ObjectClass.split J X)) : (comparisonIndex J X) _⦋0⦌ :=
  (originalLiftedStage a).down

private theorem largeStrictDiagram_stage (a : Index (ObjectClass.split J X)) :
    (largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage a) =
      spacesValueUniverseLift.{u}.app (op ⦋0⦌)
        (ULift.up (spaces.ofKan (stageKan (originalCoefficient K.obj) a))) := by
  change spacesValueUniverseLift.{u}.app (op ⦋0⦌)
    (ULift.up ((strictDiagram K).app (op ⦋0⦌) (stageVertex a))) = _
  rw [show stageVertex a = refinementStage a from congrArg ULift.down (originalLiftedStage_eq a),
    stageValue (originalCoefficient K.obj) a]

private abbrev stageComparison (a : Index (ObjectClass.split J X)) :
    Edge ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage a)) (largeTarget M dM (X := X) K) :=
  (liftSpaceEdge (SliceClassification.homEdge (comparisonCylinder M dM hMcof hMw K)
    (stageVertex a))).ofEq rfl (congrArg (fun y ↦ spacesValueUniverseLift.app (op ⦋0⦌) (ULift.up y))
      (constMap_app_vertex (value M dM (X := X) K) (stageVertex a)))

/-- The lifted augmentation edge at a literal hypercover is part of the original comparison. -/
abbrev originalStageAugmentation (a : Index (ObjectClass.split J X)) :=
  (liftSpaceEdge (SliceClassification.homEdge (augmentationHomotopy M dM K) (stageVertex a))).ofEq
    (congrArg (fun y ↦ spacesValueUniverseLift.app (op ⦋0⦌) (ULift.up y))
      (constMap_app_vertex (value M dM (X := X) K) (stageVertex a))) rfl

/-- The lifted coefficient edge at a literal hypercover is part of the original comparison. -/
abbrev originalStageCoefficient (a : Index (ObjectClass.split J X)) :=
  liftSpaceEdge (SliceClassification.homEdge (coefficientHomotopy M dM K) (stageVertex a))

private theorem stageComparison_eq (a : Index (ObjectClass.split J X)) :
    stageComparison M hMcof hMw dM K a =
      (SliceClassification.homEdge (largeComparisonCylinder M dM hMcof hMw K)
        (originalLiftedStage a)).ofEq rfl (constMap_app_vertex _ _) := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  change _ = SSet.yonedaEquiv.symm (SliceClassification.homEdge
    (largeComparisonCylinder M dM hMcof hMw K) (ULift.up (stageVertex a))).edge
  rw [largeComparisonCylinder_component_yoneda]
  let e := (SliceClassification.homEdge (comparisonCylinder M dM hMcof hMw K)
    (stageVertex a)).edge
  have h : SSet.yonedaEquiv ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.yonedaEquiv.symm e)) = ULift.up e := by
    trans ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e))
    · with_unfolding_all rfl
    · rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.yonedaEquiv_comp, h, Equiv.apply_symm_apply]
  rfl

private theorem oppositeChart_stage (a : Index (ObjectClass.split J X)) :
    (oppositeChart (J := J) (X := X)).app (op ⦋0⦌) (stageVertex a) =
      (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} (KanIndex (ObjectClass.split J X))ᵒᵖ)).symm (op (complete a)) := by
  apply (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} (KanIndex (ObjectClass.split J X))ᵒᵖ)).injective
  rw [Equiv.apply_symm_apply]
  rfl

private theorem stageCoefficient_edge (a : Index (ObjectClass.split J X)) :
    (originalStageCoefficient M dM K a).edge =
      (liftedCoherentEdge (liftedVertical (coefficientTransformation (coefficientUnit M dM K.obj))
        (op (complete a)))).edge := by
  change spacesValueUniverseLift.app (op ⦋1⦌)
    (ULift.up (SliceClassification.homEdge (coefficientHomotopy M dM K) (stageVertex a)).edge) = _
  have he := congrArg SSet.yonedaEquiv
    (SliceClassification.homEdge_yoneda (coefficientHomotopy (J := J) (X := X) M dM K) (stageVertex a))
  rw [Equiv.apply_symm_apply] at he
  rw [he]
  change spacesValueUniverseLift.app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv
    (lift (SSet.const (stageVertex a)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      coherentCoefficient (coefficientUnit M dM K.obj)))) = _
  rw [coherentCoefficient, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
  erw [oppositeChart_stage a]
  exact liftedVertical_edge _ _

private theorem stageAugmentation_edge (a : Index (ObjectClass.split J X)) :
    (originalStageAugmentation M dM K a).edge =
      (liftedCoherentEdge (liftedVertical (augmentationTransformation (localCoefficient M dM K.obj))
        (op (complete a)))).edge := by
  change spacesValueUniverseLift.app (op ⦋1⦌)
    (ULift.up (SliceClassification.homEdge (augmentationHomotopy M dM K) (stageVertex a)).edge) = _
  have he := congrArg SSet.yonedaEquiv
    (SliceClassification.homEdge_yoneda (augmentationHomotopy (J := J) (X := X) M dM K) (stageVertex a))
  rw [Equiv.apply_symm_apply] at he
  rw [he]
  change spacesValueUniverseLift.app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv
    (lift (SSet.const (stageVertex a)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      coherentAugmentation (localCoefficient M dM K.obj)))) = _
  rw [coherentAugmentation, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
  erw [oppositeChart_stage a]
  exact liftedVertical_edge _ _

private abbrev localStageKan (a : Index (ObjectClass.split J X)) : KanCat.{u} :=
  (mappingDiagram (localCoefficient M dM K.obj)).obj (op (complete a))

private theorem localDiagram_stage (a : Index (ObjectClass.split J X)) :
    (localDiagram M dM K).app (op ⦋0⦌) (stageVertex a) = spaces.ofKan (localStageKan M dM K a) := by
  apply spaces.vertexEquiv.injective
  rfl

private theorem largeLocalDiagram_stage (a : Index (ObjectClass.split J X)) :
    spacesValueUniverseLift.{u}.app (op ⦋0⦌)
      (ULift.up ((localDiagram M dM K).app (op ⦋0⦌) (stageVertex a))) =
    spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (spaces.ofKan (localStageKan M dM K a))) :=
  congrArg (fun x => spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up x)) (localDiagram_stage M dM K a)

private abbrev completedKan (Y : SSet.{u}) : KanCat.{u} :=
  ⟨exInfinity.obj Y, kanComplex_exInfinity Y⟩

private abbrev rawToStage {Y : SSet.{u}} {x : spaces.{u + 1} _⦋0⦌}
    (h : x = spacesValueUniverseLift.{u}.app (op ⦋0⦌)
      (ULift.up (spaces.ofKan (completedKan Y)))) :
    (SSet.uliftFunctor.{u + 1, u}).obj Y ⟶ (spaces.vertexEquiv x).obj :=
  (SSet.uliftFunctor.{u + 1, u}).map (exInfinityUnit.app Y) ≫ kanLiftChart h

private theorem rawToStage_edge {X Y : SSet.{u}} {x y : spaces.{u + 1} _⦋0⦌}
    (r : Edge x y)
    (hs : x = spacesValueUniverseLift.{u}.app (op ⦋0⦌)
      (ULift.up (spaces.ofKan (completedKan X))))
    (ht : y = spacesValueUniverseLift.{u}.app (op ⦋0⦌)
      (ULift.up (spaces.ofKan (completedKan Y))))
    (e : CoherentNerveEdge (C := CK.{u})
      (completedKan X)
      (completedKan Y))
    (f : X ⟶ Y)
    (h : coherentNerveEdgeEquiv _ _ e = ULift.up (SSet.unitHomEquiv _
      (eHomEquiv SSet.{u} (ObjectProperty.homMk (exInfinity.map f) :
        completedKan X ⟶
          completedKan Y))))
    (hr : r.edge = (liftedCoherentEdge e).edge) :
    rawToStage hs ≫ (spacesHom r).hom = (SSet.uliftFunctor.{u + 1, u}).map f ≫ rawToStage ht := by
  change _ ≫ kanLiftChart hs ≫ (spacesHom r).hom = _ ≫ _ ≫ kanLiftChart ht
  rw [kanLiftChart_edge r hs ht e _ h hr]
  let L := SSet.uliftFunctor.{u + 1, u}
  have hnat : exInfinityUnit.app X ≫ exInfinity.map f = f ≫ exInfinityUnit.app Y :=
    (exInfinityUnit.naturality f).symm
  have hnat' := congrArg (fun k : X ⟶ exInfinity.obj Y => L.map k ≫ kanLiftChart ht) hnat
  change L.map (exInfinityUnit.app X) ≫ (L.map (exInfinity.map f) ≫ kanLiftChart ht) = _
  simpa only [Functor.map_comp, Category.assoc] using hnat'

private abbrev rawLocalStage (a : Index (ObjectClass.split J X)) :=
  rawToStage (largeLocalDiagram_stage M dM K a)

/-- The original point is obtained from the literal presheaf map by Ex∞ and
the Kan coordinate of the actual lifted stage. -/
public def originalComparisonStagePoint (a : Index (ObjectClass.split J X))
    (v : a.obj.left ⟶ originalCoefficient K.obj) :
    (spaces.vertexEquiv ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage a))).obj _⦋0⦌ :=
  (rawToStage (largeStrictDiagram_stage K a)).app (op ⦋0⦌)
    (ULift.up (simplicialPresheafMappingVertexEquiv _ _ v))

private abbrev rawReplacementToLarge :=
  rawToStage (Y := simplicialPresheafMappingSpace (representableSSet X)
    (originalReplacement M dM K.obj)) (x := largeTarget M dM (X := X) K) rfl

/-- The coefficient edge is the chart of literal postcomposition in every degree. -/
theorem originalStageCoefficient_raw (a : Index (ObjectClass.split J X)) :
    rawToStage (largeStrictDiagram_stage K a) ≫ (spacesHom (originalStageCoefficient M dM K a)).hom =
      (SSet.uliftFunctor.{u + 1, u}).map
        (simplicialPresheafMappingPostcomp a.obj.left (coefficientUnit M dM K.obj)) ≫ rawLocalStage M dM K a := by
  apply rawToStage_edge _ _ _ _ _ _ (stageCoefficient_edge M dM K a)
  erw [liftedVertical_point (coefficientTransformation (coefficientUnit M dM K.obj))
    (op (complete a)), coefficientTransformation_app]
  rfl

/-- The augmentation edge is the chart of literal restriction in every degree. -/
theorem originalStageAugmentation_raw (a : Index (ObjectClass.split J X)) :
    rawReplacementToLarge (X := X) M dM K ≫ (spacesHom (originalStageAugmentation M dM K a)).hom =
      (SSet.uliftFunctor.{u + 1, u}).map
        (simplicialPresheafMappingPrecomp (localCoefficient M dM K.obj) a.obj.hom) ≫ rawLocalStage M dM K a := by
  change rawToStage rfl ≫ _ = _
  apply rawToStage_edge _ _ _ _ _ _ (stageAugmentation_edge M dM K a)
  erw [liftedVertical_point (augmentationTransformation (localCoefficient M dM K.obj))
    (op (complete a)), augmentationTransformation_app]
  rfl

include hMcof hMw in
/-- The checked native mate recovers the literal coefficient edge after
following its original radial leg and the original augmentation edge. -/
theorem originalComparison_stageTriangle (a : Index (ObjectClass.split J X)) :
    (homMk (originalComponentLeg K a) ≫ homMk (fullColimitComparison M dM hMcof hMw K)) ≫
      homMk (originalStageAugmentation M dM K a) =
      homMk (originalStageCoefficient M dM K a) := by
  have h := comparisonCylinder_component M dM hMcof hMw K (stageVertex a)
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
  have ht := homMk_comp_homMk (liftSpaceEdge_comp t)
  have ha : homMk (stageComparison M hMcof hMw dM K a) ≫
      homMk (originalStageAugmentation M dM K a) =
      homMk (originalStageCoefficient M dM K a) := by
    rw [stageComparison, originalStageAugmentation, homMk_ofEq_middle]
    exact ht
  rw [originalComponentLeg_eq_spaceColimitLeg, fullColimitComparison_leg, ← ha, stageComparison_eq]
  exact congrArg (· ≫ homMk (originalStageAugmentation M dM K a))
    (homMk_ofEq_end (SliceClassification.homEdge (largeComparisonCylinder M dM hMcof hMw K)
      (originalLiftedStage a)) (constMap_app_vertex _ _)).symm


private theorem liftedComponentChart_mk (K : KanCat.{u}) (a : Index (ObjectClass.split J X))
    (f : a.obj.left ⟶ originalCoefficient K.obj) :
    (liftedMappingComponentsIso (J := J) (X := X) (originalCoefficient K.obj)).hom.app (op (of.{u} a))
      (ULift.up (coherentComponentStageChart (originalCoefficient K.obj) a
        (π₀.mk (simplicialPresheafMappingVertexEquiv _ _ f)))) =
      spacesπ₀.map (eqToHom (congrArg
        (fun j : (liftedComparisonIndex J X) _⦋0⦌ => HomotopyCategory.mk
          ((liftedMappingSpaces (J := J) (X := X) (originalCoefficient K.obj)).app (op ⦋0⦌) j))
        (originalLiftedStage_eq a)))
        (π₀.mk (originalComparisonStagePoint K a f)) := by
  let P : Cᵒᵖ ⥤ SSet.{u} := originalCoefficient K.obj
  let A := stageKan P a
  let v := (mappingSpaces (A := ObjectClass.split J X) P).app (op ⦋0⦌) (refinementStage a)
  let z := (exInfinityUnit.app (simplicialPresheafMappingSpace a.obj.left P)).app
    (op ⦋0⦌) (simplicialPresheafMappingVertexEquiv a.obj.left P f)
  have h := componentLiftEquiv_vertexChart (stageValue P a) z
  have compute (E F : (ComponentCategory.{u} (Index (ObjectClass.split J X)))ᵒᵖ ⥤ Type (u + 1))
      (h : E = F) (j : (ComponentCategory.{u} (Index (ObjectClass.split J X)))ᵒᵖ) :
      (eqToIso h).hom.app j = eqToHom (congrArg (fun U => U.obj j) h) := by
    subst F
    rfl
  unfold liftedMappingComponentsIso
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, compute,
    eqToHom_refl, Category.comp_id]
  change componentLiftEquiv v (ULift.up (coherentComponentStageChart P a _)) = _
  change componentLiftEquiv v (ULift.up (vertexChart (stageValue P a) (π₀.mk z))) = _
  rw [h]
  -- Compare the endpoint transports in the two descriptions of the lifted stage.
  let s := originalLiftedStage a
  let t : (liftedComparisonIndex J X) _⦋0⦌ := ULift.up (refinementStage a)
  let G := liftedMappingSpaces (J := J) (X := X) P
  let w := spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (spaces.ofKan A))
  have readback (s t : (liftedComparisonIndex J X) _⦋0⦌) (k : s = t)
      (hₛ : G.app (op ⦋0⦌) s = w) (hₜ : G.app (op ⦋0⦌) t = w) :
      spacesπ₀.map (eqToHom (congrArg (fun j => HomotopyCategory.mk (G.app (op ⦋0⦌) j)) k))
          (π₀.mk ((kanLiftChart hₛ).app (op ⦋0⦌) (ULift.up z))) =
        π₀.mk ((kanLiftChart hₜ).app (op ⦋0⦌) (ULift.up z)) := by
    subst t
    rw [eqToHom_refl]
    exact ConcreteCategory.congr_hom (spacesπ₀.map_id _) _
  exact (readback s t (originalLiftedStage_eq a) (largeStrictDiagram_stage K a)
    (congrArg (fun v => spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up v)) (stageValue P a))).symm

/-- The original strict point read through the ordinary lifted source chart
is then mapped by the actual Kan cone leg. -/
public theorem liftedStageCocone_mk (K : KanCat.{u}) (a : Index (ObjectClass.split J X))
    (f : a.obj.left ⟶ originalCoefficient K.obj) :
    (fullSourceComponents K).legs.app (liftedLiteralComponentStageFunctor.obj (op (of.{u} a)))
      ((liftedMappingComponentsIso (originalCoefficient K.obj)).hom.app (op (of.{u} a))
        (ULift.up (coherentComponentStageChart (originalCoefficient K.obj) a
          (π₀.mk (simplicialPresheafMappingVertexEquiv _ _ f))))) =
      mapπ₀ (spacesHom (originalComponentLeg K a)).hom (π₀.mk (originalComparisonStagePoint K a f)) := by
  rw [liftedComponentChart_mk]
  let C := fullSourceComponents (J := J) (X := X) K
  let H := liftedMappingSpaces (J := J) (X := X) (originalCoefficient K.obj)
  let x := HomotopyCategory.mk (originalLiftedStage a)
  let y := liftedLiteralComponentStageFunctor.obj (op (of.{u} a))
  let k : x ⟶ y := eqToHom (liftedLiteralComponentStageFunctor_obj a).symm
  have h := C.legs.naturality k
  change (mapHomotopyCategory H ⋙ spacesπ₀).map k ≫ C.legs.app y = C.legs.app x ≫ 𝟙 _ at h
  rw [Category.comp_id] at h
  have hv := ConcreteCategory.congr_hom h (π₀.mk (originalComparisonStagePoint K a f))
  change C.legs.app y ((mapHomotopyCategory H ⋙ spacesπ₀).map k _) = C.legs.app x _ at hv
  rw [Functor.comp_map, eqToHom_map] at hv
  exact hv.trans (by
    rw [fullSourceComponents_leg]
    exact spacesπ₀_map_homMk (originalComponentLeg K a) _)


end

end HigherToposTheory.HoyoisDegreeZero
