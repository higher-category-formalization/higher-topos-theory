module

public import HigherToposTheory.Chapter7.HypercoverFixedCompletedHomInvertibility
public import HigherToposTheory.Chapter7.HypercoverFixedCospanReadback
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedHomInvertibility
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap
import all HigherToposTheory.Chapter7.HypercoverCompletedPresheafChartUnit
import all HigherToposTheory.Chapter7.HypercoverCompletedPresheafHomChart
import all HigherToposTheory.Chapter7.CompletedHypercoverProjection
import all HigherToposTheory.Chapter7.HypercoverIndex
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import HigherToposTheory.Chapter7.HypercoverGlobalSectionsEndpoint
import all HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison
import all HigherToposTheory.Chapter6.LocalModelStructure.InjectivePresheafComparison
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter5.CoherentNervePostcomposition
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import all HigherToposTheory.Chapter5.CorepresentedGenerators
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
import all HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import HigherToposTheory.Chapter2.CoherentNerveEdge
import all HigherToposTheory.Chapter6.StrictPushoutSquares
import all HigherToposTheory.Chapter5.FactorizationSystems

/-!
# Equivalence at the literal local coefficient

The completed presheaf chart preserves the relevant Hom spaces into the
local replacement. Invertibility descends to the exact bounded diagram class.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SimplicialSelfEnrichment SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HypercompletePresentation LocalModelStructure SliceClassification
  HoyoisLocalizedComparison StrictHypercoverMapping NativeCoherentOpposite
  HypercoverExInfinity EnrichedFunctorCategory DerivedHypercoverColimit
  RestrictionEquivalence StrictSimplicialDiagrams

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

attribute [local instance] prodEnrichment
attribute [local instance 4000] StrictDiagram.kanEnriched StrictDiagram.kanEnrichment

private theorem stageZero_comp {A B : Type (u + 1)} [EnrichedCategory SSet.{u} A]
    [EnrichedCategory SSet.{u} B] (F : EnrichedFunctor SSet.{u} A B) :
    (HypercoverExInfinity.unit (D := A)).comp SSet.{u} (enrichedFunctorTransport exInfinity F) =
      F.comp SSet.{u} (HypercoverExInfinity.unit (D := B)) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  exact (exInfinityUnit.naturality (F.map x y)).symm

section CompletedChartEdges

variable (C : Type u) [SmallCategory C]

/-- Embed the literal presheaf arrow by its stage-zero point in the completed Hom. -/
private def completedPresheafEdge {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    CoherentNerveEdge (C := raisedCompletedPresheaves C) P Q :=
  (coherentNerveEdgeEquiv _ _).symm (SSet.unitHomEquiv _
    (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1, u}) ≫
      (SSet.uliftFunctor.{u + 1, u}).map
        (eHomEquiv SSet.{u} f ≫ exInfinityUnit.app _)))

private abbrev liftHom := SSet.uliftFunctor.{u + 1, u}

private abbrev toCompletedPresheaves :=
  ForgetEnrichment.equivInverse SSet.{u} (Cᵒᵖ ⥤ SSet.{u}) ⋙
    (HypercoverExInfinity.unit (D := Cᵒᵖ ⥤ SSet.{u})).forget

private abbrev toRaisedCompletedPresheaves :
    (Cᵒᵖ ⥤ SSet.{u}) ⥤ ForgetEnrichment SSet.{u + 1} (raisedCompletedPresheaves C) :=
  toCompletedPresheaves C ⋙
    (SplitUniverseQuillen.ordinaryEquiv.{u, u + 1} (Completed.{u} (Cᵒᵖ ⥤ SSet.{u}))).functor

private theorem completedPresheafEdge_yoneda {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    SSet.yonedaEquiv (completedPresheafEdge C f).val =
      (simplicialNerveEdge ((toRaisedCompletedPresheaves C).map f)).edge := by
  let k := (toRaisedCompletedPresheaves C).map f
  let e : CoherentNerveEdge (C := raisedCompletedPresheaves C) P Q :=
    ⟨SSet.yonedaEquiv.symm (simplicialNerveEdge k).edge, by
      rw [coherentNerveEdge_source, coherentNerveEdge_target, Equiv.apply_symm_apply]
      constructor <;> rfl⟩
  have he : coherentNerveEdgeEquiv (C := raisedCompletedPresheaves C) P Q e =
      SSet.unitHomEquiv _ (ForgetEnrichment.homTo SSet.{u + 1} k) := by
    rw [coherentNerveEdgeEquiv_apply]
    apply congrArg (SSet.unitHomEquiv _)
    have h : SSet.yonedaEquiv e.val = ordinaryChainSimplex (ComposableArrows.mk₁ k) :=
      Equiv.apply_symm_apply _ _
    have hmap (F : cosimplicialThickening.{u + 1}.obj ⦋1⦌ ⟶ raisedCompletedPresheaves C)
        (hF : SSet.yonedaEquiv e.val = F)
        (hP : F.obj coherentIntervalSource = P) (hQ : F.obj coherentIntervalTarget = Q) :
        homMap (SSet.yonedaEquiv e.val)
          ((coherentNerveEdge_source e.val).symm.trans e.property.1)
          ((coherentNerveEdge_target e.val).symm.trans e.property.2) = homMap F hP hQ := by
      subst F
      rfl
    rw [hmap _ h rfl rfl]
    simp only [homMap, eqToHom_refl, Category.comp_id]
    rw [ordinaryChainSimplex_map (C := ForgetEnrichment SSet.{u + 1} (raisedCompletedPresheaves C))
      (ComposableArrows.mk₁ k) coherentIntervalSource coherentIntervalTarget (by decide),
      ← Category.assoc, CartesianMonoidalCategory.toUnit_unique
        (coherentIntervalPathIso.hom ≫ CartesianMonoidalCategory.toUnit _) (𝟙 _),
      Category.id_comp]
    rfl
  have hm : ForgetEnrichment.homTo SSet.{u + 1} k =
      Functor.LaxMonoidal.ε liftHom.{u} ≫ liftHom.{u}.map (eHomEquiv SSet.{u} f ≫ exInfinityUnit.app _) := by
    change ForgetEnrichment.homTo SSet.{u + 1}
      ((SplitUniverseQuillen.ordinaryEquiv.{u, u + 1} (Completed.{u} (Cᵒᵖ ⥤ SSet.{u}))).functor.map
        ((toCompletedPresheaves C).map f)) = _
    rw [SplitUniverseQuillen.ordinaryEquiv_homTo]
    dsimp only [toCompletedPresheaves, Functor.comp_map, EnrichedFunctor.forget,
      ForgetEnrichment.equivInverse]
    simp only [ForgetEnrichment.homTo_homOf]
    rfl
  have hp : completedPresheafEdge C f = e := by
    apply (coherentNerveEdgeEquiv (C := raisedCompletedPresheaves C) P Q).injective
    rw [completedPresheafEdge, Equiv.apply_symm_apply, he, hm]
    rfl
  rw [hp]
  exact Equiv.apply_symm_apply _ _

variable {C}

private abbrev chartSiteOpp (C : Type u) [SmallCategory C] :=
  (SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ)

private abbrev chartSite (C : Type u) [SmallCategory C] :=
  (SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op

private def rawStrictEvaluation {T : Type v} [EnrichedCategory SSet.{u} T]
    (α : EnrichedFunctor SSet.{u} T (AllStrict C))
    (β : EnrichedFunctor SSet.{u} T (presheafIndex C)) : EnrichedFunctor SSet.{u} T SSet.{u} :=
  (prodPair α β).comp _ strictEvaluation

private theorem completedStrictEvaluation_stageZero {T : Type v} [EnrichedCategory SSet.{u} T]
    (α : EnrichedFunctor SSet.{u} T (AllStrict C))
    (β : EnrichedFunctor SSet.{u} T (presheafIndex C)) :
    completedStrictEvaluation (α.comp _ HypercoverExInfinity.unit) β =
      (rawStrictEvaluation α β).comp _ ((HypercoverExInfinity.unit (D := SSet.{u})).comp _
        kanCompletion) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  let R := strictEvaluation (C := C)
  let m := R.map (α.obj x, β.obj x) (α.obj y, β.obj y)
  let e := enrichedExpComparison exInfinity (R.obj (α.obj x, β.obj x)) (R.obj (α.obj y, β.obj y))
  change mergeMaps (α.map x y ≫ exInfinityUnit.app _) (β.map x y ≫ exInfinityUnit.app _) ≫
    (exInfinity.map m ≫ e) = (prod.lift (α.map x y) (β.map x y) ≫ m) ≫ exInfinityUnit.app _ ≫ e
  rw [mergeMaps_units]
  simp only [Category.assoc]
  have h := exInfinityUnit.naturality_assoc m e
  rw [Functor.id_map] at h
  exact congrArg (prod.lift (α.map x y) (β.map x y) ≫ ·) h.symm

private def stageZeroPresheafEdge {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    (Δ[1] : SSet.{u + 1}) ⟶ SimplicialNerve (Completed.{u} (Cᵒᵖ ⥤ SSet.{u})) :=
  SSet.yonedaEquiv.symm ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} _)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} f)))) ≫
      SimplicialNerve.map HypercoverExInfinity.unit

private abbrev rawEdge {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :=
  (ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} _)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} f)))

private abbrev degenerateSite (v : (chartSiteOpp C) _⦋0⦌) :=
  (nerveToDiscreteSimplicialNerve Cᵒᵖ).app (op ⦋1⦌)
    (SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u + 1}) ⟶ _)).down

private theorem rawStrictEvaluation_component {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q)
    (v : (chartSiteOpp C) _⦋0⦌) :
    simplicialNerveEdgeHom (C := SSet.{u})
        (rawStrictEvaluation ((rawEdge f).comp _ (strictPresheafDiagrams C))
        (degenerateSite v)) = f.app (v.down.obj 0) := by
  let α := (rawEdge f).comp SSet.{u} (strictPresheafDiagrams C)
  let β := degenerateSite v
  let E := rawStrictEvaluation α β
  let p := eHomEquiv SSet.{u} thickenedIntervalPath
  let x : SimplicialThickening (ULift.{u} (Fin 2)) := ⟨⟨0⟩⟩
  let y : SimplicialThickening (ULift.{u} (Fin 2)) := ⟨⟨1⟩⟩
  let c := v.down.obj 0
  apply (eHomEquiv SSet.{u}).injective
  have hEdge : eHomEquiv SSet.{u} (simplicialNerveEdgeHom (C := SSet.{u}) E) = p ≫ E.map x y :=
    eHomEquiv_thickeningFunctorHom (C := SSet.{u}) E _
  rw [hEdge]
  have hα : p ≫ α.map x y = eHomEquiv SSet.{u} f ≫ (presheafToStrict C).map P Q := by
    have h : p ≫ (rawEdge f).map x y = eHomEquiv SSet.{u} f := by
      rw [← eHomEquiv_thickeningFunctorHom (C := ForgetEnrichment SSet.{u} (Cᵒᵖ ⥤ SSet.{u}))
        (rawEdge f) thickenedIntervalPath]
      change ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom (rawEdge f)) = _
      rw [simplicialNerveEdgeHom_ordinaryToSimplicialNerve]
      exact ForgetEnrichment.homTo_homOf _ _
    change p ≫ (rawEdge f).map x y ≫ (presheafToStrict C).map P Q = _
    rw [← Category.assoc, h]
  have hEval : p ≫ E.map x y = (p ≫ α.map x y) ≫
      diagramEnrichedHomProjection (presheafToStrict C |>.obj P).toEnrichedFunctor
        (presheafToStrict C |>.obj Q).toEnrichedFunctor c := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    let w := (p.app n) z
    let G := (α.obj y).obj.toEnrichedFunctor
    have hb : (β.map x y).app n w = StrictSimplicialDiagrams.idAt n (A := presheafIndex C) c := by
      change v.down.map _ = 𝟙 _
      exact v.down.map_id _
    have hG : (G.map c c).app n (StrictSimplicialDiagrams.idAt n (A := presheafIndex C) c) =
        StrictSimplicialDiagrams.idAt n (G.obj c) :=
      congr($(G.map_id c).app n PUnit.unit)
    change ((strictEvaluation (C := C)).map _ _).app n
      (((prodPair α β).map x y).app n w) = _
    change ((evaluate (presheafIndex C) ⊤ ⊤ (fun _ _ ↦ trivial)
        (prodFst SSet.{u} (AllStrict C) (presheafIndex C)) (siteProjection (C := C))).map _ _).app n
      (((prodPair α β).map x y).app n w) = _
    rw [evaluate_map_app]
    have hl := ConcreteCategory.congr_hom (NatTrans.congr_app (prod.lift_fst (α.map x y) (β.map x y)) n) w
    have hr := ConcreteCategory.congr_hom (NatTrans.congr_app (prod.lift_snd (α.map x y) (β.map x y)) n) w
    change StrictSimplicialDiagrams.compAt
      ((diagramEnrichedHomProjection (α.obj x).obj.toEnrichedFunctor G (β.obj x)).app n
      ((prod.lift (α.map x y) (β.map x y) ≫ prod.fst).app n w))
      ((G.map (β.obj x) (β.obj y)).app n ((prod.lift (α.map x y) (β.map x y) ≫ prod.snd).app n w)) = _
    erw [hl, hr, hb, hG]
    exact congr($(e_comp_id SSet.{u} ((α.obj x).obj.toEnrichedFunctor.obj c) (G.obj c)).app n _)
  rw [hEval, hα]
  have hc := congrArg (eHomEquiv SSet.{u}) (component_presheafToStrict_map f c)
  rw [← diagram_eHomEquiv_π, Equiv.apply_symm_apply] at hc
  exact hc

private theorem stageZeroPresheafEdge_value {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q)
    (w : (chartSite C) _⦋0⦌) :
    let v := ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso C).inv).app (op ⦋0⦌) w
    SSet.yonedaEquiv (stageZeroPresheafEdge f ≫ completedPresheafHomChart C ≫
      evalAtVertex w spaces.{u}) =
      completedStrictEvaluation
        (((rawEdge f).comp _ (strictPresheafDiagrams C)).comp _ HypercoverExInfinity.unit)
        (degenerateSite v) := by
  let k := (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso C).inv
  let g : (Δ[1] : SSet.{u + 1}) ⟶ SimplicialNerve (Completed.{u} (AllStrict C)) :=
    stageZeroPresheafEdge f ≫
    SimplicialNerve.map (enrichedFunctorTransport exInfinity (strictPresheafDiagrams C))
  change SSet.yonedaEquiv (g ≫ (curry completedStrictEvaluationMap ≫
    (MonoidalClosed.pre k).app spaces.{u}) ≫ evalAtVertex w spaces.{u}) = _
  rw [← Category.assoc g]
  rw [comp_evalAtVertex, ← Category.assoc g, uncurry_pre_app,
    uncurry_natural_left, uncurry_curry]
  rw [← Category.assoc, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp,
    CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]
  rw [SSet.yonedaEquiv_comp]
  change completedStrictEvaluation (SSet.yonedaEquiv g) (degenerateSite _) = _
  have hg : SSet.yonedaEquiv g =
    (((rawEdge f).comp _ HypercoverExInfinity.unit).comp _
      (enrichedFunctorTransport exInfinity (strictPresheafDiagrams C))) := by
    simp only [g, stageZeroPresheafEdge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rw [hg, EnrichedFunctor.comp_assoc, stageZero_comp, ← EnrichedFunctor.comp_assoc]

private theorem stageZeroPresheafEdge_value_hom {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q)
    (v : (chartSiteOpp C) _⦋0⦌) :
    (simplicialNerveEdgeHom (C := KanCat.{u})
      (completedStrictEvaluation
        (((rawEdge f).comp _ (strictPresheafDiagrams C)).comp _ HypercoverExInfinity.unit)
        (degenerateSite v))).hom = exInfinity.map (f.app (v.down.obj 0)) := by
  have he := completedStrictEvaluation_stageZero ((rawEdge f).comp _ (strictPresheafDiagrams C))
    (degenerateSite v)
  let s := rawStrictEvaluation ((rawEdge f).comp _ (strictPresheafDiagrams C)) (degenerateSite v)
  let F := (HypercoverExInfinity.unit (D := SSet.{u})).comp _ kanCompletion
  let a := completedStrictEvaluation
    (((rawEdge f).comp _ (strictPresheafDiagrams C)).comp _ HypercoverExInfinity.unit) (degenerateSite v)
  have h₀ (a b : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) KanCat.{u})
      (h : a = b) : HEq (simplicialNerveEdgeHom (C := KanCat.{u}) a).hom
        (simplicialNerveEdgeHom (C := KanCat.{u}) b).hom := by subst h; rfl
  refine (eq_of_heq (h₀ a (s.comp _ F) he)).trans ?_
  apply (eHomEquiv SSet.{u}).injective
  change curry' ((simplicialNerveEdgeHom (C := KanCat.{u}) (s.comp _ F)).hom) =
    curry' (exInfinity.map (f.app (v.down.obj 0)))
  change eHomEquiv SSet.{u} (simplicialNerveEdgeHom (C := KanCat.{u}) (s.comp _ F)) = _
  rw [simplicialNerveEdgeHom, eHomEquiv_thickeningFunctorHom]
  change (eHomEquiv SSet.{u} thickenedIntervalPath) ≫ s.map _ _ ≫ exInfinityUnit.app _ ≫
    enrichedExpComparison exInfinity _ _ = _
  rw [← Category.assoc (eHomEquiv _ _), ← eHomEquiv_thickeningFunctorHom (C := SSet.{u}) s]
  have hm := congrArg (eHomEquiv SSet.{u}) (rawStrictEvaluation_component f v)
  refine (congrArg (fun k ↦ k ≫ exInfinityUnit.app _ ≫
    enrichedExpComparison exInfinity _ _) hm).trans ?_
  change (curry' (f.app (v.down.obj 0))) ≫ exInfinityUnit.app _ ≫
    enrichedExpComparison exInfinity _ _ = _
  have hn := exInfinityUnit.naturality_assoc (curry' (f.app (v.down.obj 0)))
    (enrichedExpComparison exInfinity _ _)
  rw [Functor.id_map, unitAtTerminal] at hn
  exact hn.trans (enrichedExpComparison_curry' exInfinity _)

/-- The actual chart sends the stage-zero arrow of an objectwise weak equivalence to
an equivalence of presheaves. The evaluated arrow is Ex∞ of the original component. -/
private theorem stageZeroPresheafEdge_chart_isEquivalence {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q)
    (h : diagramWeakEquivalences Cᵒᵖ SSet.{u} f) :
    IsEquivalenceEdge (stageZeroPresheafEdge f ≫ completedPresheafHomChart C) := by
  let e := Edge.mk' (SSet.yonedaEquiv (stageZeroPresheafEdge f ≫ completedPresheafHomChart C))
  change IsIso (homMk e)
  refine (PointwiseIsomorphisms.isIso_homMk_iff e).2 fun w ↦ ?_
  let v := ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso C).inv).app (op ⦋0⦌) w
  let e' := e.map (evalAtVertex w spaces.{u})
  have hh : simplicialGeometricWeakEquivalences (f.app (v.down.obj 0)) := h (v.down.obj 0)
  let g := simplicialNerveEdgeHom (C := KanCat.{u}) e'.edge
  refine isIso_homMk_of_edge_eq (spacesEdgeOfHom g) e'
    (ordinaryToSimplicialNerve_simplicialNerveEdgeHom e'.edge) ?_
  apply (isIso_homMk_spacesEdgeOfHom_iff _).2
  have h' : e'.edge = completedStrictEvaluation
      (((rawEdge f).comp _ (strictPresheafDiagrams C)).comp _ HypercoverExInfinity.unit)
      (degenerateSite v) := (SSet.yonedaEquiv_comp _ _).symm.trans (stageZeroPresheafEdge_value f w)
  let pred (s : spaces.{u} _⦋1⦌) :=
    simplicialGeometricWeakEquivalences ((simplicialNerveEdgeHom (C := KanCat.{u}) s).hom)
  change pred e'.edge
  rw [h']
  unfold pred
  rw [stageZeroPresheafEdge_value_hom]
  exact HoyoisLocalizedComparison.completedWeakEquivalence _ hh

private theorem completedPresheafEdge_eq_stageZero {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    (completedPresheafEdge C f).val ≫ (raisedPresheafNerveIso C).hom = stageZeroPresheafEdge f := by
  let D := Completed.{u} (Cᵒᵖ ⥤ SSet.{u})
  let E := ForgetEnrichment SSet.{u} D
  let x : ULift.{u} (Fin 2) := ⟨0⟩
  let y : ULift.{u} (Fin 2) := ⟨1⟩
  let k : x ⟶ y := homOfLE (by decide)
  let c := ComposableArrows.mk₁ k
  let F := arrPresheafFunctor f ⋙ toCompletedPresheaves C
  let G := (SplitUniverseQuillen.ordinaryEquiv.{u, u + 1} D).functor
  have hc : c ⋙ (F ⋙ G) = ComposableArrows.mk₁ ((toRaisedCompletedPresheaves C).map f) := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hlow : SSet.yonedaEquiv (stageZeroPresheafEdge f) = ordinaryChainSimplex (c ⋙ F) := by
    rw [stageZeroPresheafEdge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    let U : EnrichedFunctor SSet.{u} (ForgetEnrichment SSet.{u} (Cᵒᵖ ⥤ SSet.{u})) E :=
      HypercoverExInfinity.unit (D := Cᵒᵖ ⥤ SSet.{u})
    let f' := ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} f)
    change (ordinaryChainSimplex (ComposableArrows.mk₁ f')).comp _ U = _
    rw [ordinaryChainSimplex_comp]
    have h : (ComposableArrows.mk₁ f' ⋙ underlyingFunctor U : ComposableArrows E 1) = c ⋙ F := by
      refine ComposableArrows.ext₁ rfl rfl ?_
      change (underlyingFunctor U).map f' = eqToHom rfl ≫ F.map k ≫ eqToHom rfl
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact congrArg (fun (t : ComposableArrows E 1) ↦ ordinaryChainSimplex t) h
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, completedPresheafEdge_yoneda]
  refine Eq.trans ?_ hlow.symm
  change nerveSimplexEquiv E (op ⦋1⦌)
    (ordinaryChainSimplex (ComposableArrows.mk₁ ((toRaisedCompletedPresheaves C).map f))) = _
  apply (enrichedFunctorTransportEquiv liftHom.{u} fullyFaithfulSSetULift).injective
  change enrichedFunctorTransport liftHom.{u} (nerveSimplexEquiv E (op ⦋1⦌)
      (ordinaryChainSimplex (ComposableArrows.mk₁ ((toRaisedCompletedPresheaves C).map f)))) =
    enrichedFunctorTransport liftHom.{u} (ordinaryChainSimplex (c ⋙ F))
  rw [← hc, nerveSimplexEquiv_transport]
  exact (OriginalOrdinaryStrictModelComparison.transport_chain F c).symm

/-- The chart inverts the actual stage-zero edge of an objectwise weak equivalence,
with the same representative used by the whole coefficient square. -/
private theorem completedPresheafEdge_chart_isEquivalence {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q)
    (h : diagramWeakEquivalences Cᵒᵖ SSet.{u} f) :
    IsEquivalenceEdge ((completedPresheafEdge C f).val ≫ raisedCompletedPresheafHomChart C) := by
  rw [raisedCompletedPresheafHomChart, ← Category.assoc, completedPresheafEdge_eq_stageZero]
  exact stageZeroPresheafEdge_chart_isEquivalence f h


end CompletedChartEdges

section InjectiveChart

variable {C : Type u} [SmallCategory C] (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))

private def forgetBifibrantPresheaf :
    EnrichedFunctor SSet.{u} (BifibrantSubcategory I) (Cᵒᵖ ⥤ SSet.{u}) :=
  { obj := fun P ↦ P.val
    map := fun _ _ ↦ 𝟙 _
    map_id := fun _ ↦ Category.comp_id _
    map_comp := fun a b c ↦ (EnrichedFunctor.id SSet.{u} (Cᵒᵖ ⥤ SSet.{u})).map_comp
      a.val b.val c.val }

private def completedBifibrantPresheaf :
    bifibrantNerve I ⟶ SimplicialNerve (Completed.{u} (Cᵒᵖ ⥤ SSet.{u})) where
  app _ := ↾fun σ ↦ σ.comp SSet.{u}
    ((forgetBifibrantPresheaf I).comp _ (HypercoverExInfinity.unit (D := Cᵒᵖ ⥤ SSet.{u})))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ (fun _ ↦ EnrichedFunctor.comp_assoc _ _ _)

variable
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})

private theorem completedBifibrantPresheaf_chart :
    completedBifibrantPresheaf I ≫ completedPresheafHomChart C =
      injectiveCompletedChart C I hIcof hIw := by
  rw [completedPresheafHomChart, ← Category.assoc]
  apply congrArg (· ≫ completedStrictPresheafChart C)
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro α
  let i := forgetBifibrantPresheaf I
  let F := strictPresheafDiagrams C
  let t := toObjectwiseKan I hIcof hIw
  change ((α.comp _ (i.comp _ HypercoverExInfinity.unit)).comp _
      (enrichedFunctorTransport exInfinity F)) =
    (t.app n α).comp _ (completedKanDiagramInclusion C)
  rw [EnrichedFunctor.comp_assoc α, EnrichedFunctor.comp_assoc i, stageZero_comp F,
    ← EnrichedFunctor.comp_assoc i F, ← EnrichedFunctor.comp_assoc α (i.comp _ F),
    completedKanDiagramInclusion, ← EnrichedFunctor.comp_assoc (t.app n α) (kanDiagramInclusion C)]
  apply congrArg (fun (σ : EnrichedFunctor SSet.{u}
    (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))) (AllStrict C)) ↦
      σ.comp SSet.{u} (HypercoverExInfinity.unit (D := AllStrict C)))
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp only [i, F, t, toObjectwiseKan, ModelStructureChange.enrichedNerveMap,
    fullSubcategoryNerveIso, NatTrans.comp_app, types_comp_apply, EnrichedFunctor.comp, forgetBifibrantPresheaf,
    ModelStructureChange.secondInclusion, eitherToKan, fullSubcategoryMap, presheafToStrictFull,
    kanDiagramInclusion, strictPresheafDiagrams, eqToHom_refl, Category.id_comp, Category.comp_id]
  change _ = (((α.map x y ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ ≫
    (presheafToStrict C).map (α.obj x).val (α.obj y).val)
  simp only [Category.comp_id, Category.id_comp]

include hIcof hIw in
/-- The completed chart restricts to a fully faithful chart on the injective bifibrant nerve. -/
private theorem isFullyFaithful_completedBifibrantPresheaf_chart :
    SimplicialMap.IsFullyFaithful (completedBifibrantPresheaf I ≫ completedPresheafHomChart C) := by
  rw [completedBifibrantPresheaf_chart I hIcof hIw]
  let : (bifibrantNerve I).Quasicategory := LocalModelStructure.bifibrantNerve_quasicategory C I hIcof hIw
  let H := injectiveCompletedChartUnit C I hIcof hIw
  apply isFullyFaithful_of_areHomotopic (f := injectivePresheafComparison C I hIcof hIw)
  · apply areHomotopic_of_pointwise_isIso H.h H.h₀ H.h₁
    intro x
    refine isIso_homMk_of_edge_eq _ _ ?_ (injectiveCompletedChartUnit_isIso C I hIcof hIw x)
    apply SSet.yonedaEquiv.symm.injective
    rw [homEdge_yoneda, Edge.mk'_edge, Equiv.symm_apply_apply]
  · exact fullyFaithful_of_categorical _ (injectivePresheafComparison_categoricalEquivalence C I hIcof hIw)


end InjectiveChart

section AtPair

local notation "RMMap" => LeanFormalizations.Quasicategories.rightMappingSpaceMap
local notation "N" => simplicialNerveFunctor
local notation "Qgeom" => toSimplicialGeometricHomotopyCategory

private theorem geometric_realizationSingularFunctor_at_pair {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) (a b : A _⦋0⦌)
    (hMapf : simplicialGeometricWeakEquivalences (RMMap f a b)) :
    simplicialGeometricWeakEquivalences
      ((realizationSingularFunctor f).map (printedYonedaObject a) (printedYonedaObject b)) := by
  let CA := realizationSingularCategory A
  let CB := realizationSingularCategory B
  let : (N.obj CA).Quasicategory := nerve_quasicategory_of_locallyKan CA (rsKan A)
  let : (N.obj CB).Quasicategory := nerve_quasicategory_of_locallyKan CB (rsKan B)
  have hA : categoricalEquivalences (topUnit A) :=
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).categoricalEquivalences
  have hB : categoricalEquivalences (topUnit B) :=
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence B).categoricalEquivalences
  rw [geometric_enrichedMap_iff_rightMappingSpaceMap (rsKan A) (rsKan B),
    geometric_bookRightMappingSpaceMap_iff_shared]
  have ha : (coherentNerveVertexEquiv CA).symm (printedYonedaObject a) =
      (topUnit A).app (op ⦋0⦌) a :=
    (congrArg (coherentNerveVertexEquiv CA).symm (printedYonedaObject_unit a)).symm.trans
      (Equiv.symm_apply_apply _ _)
  have hb : (coherentNerveVertexEquiv CA).symm (printedYonedaObject b) =
      (topUnit A).app (op ⦋0⦌) b :=
    (congrArg (coherentNerveVertexEquiv CA).symm (printedYonedaObject_unit b)).symm.trans
      (Equiv.symm_apply_apply _ _)
  change simplicialGeometricWeakEquivalences (RMMap _
    ((coherentNerveVertexEquiv CA).symm (printedYonedaObject a))
    ((coherentNerveVertexEquiv CA).symm (printedYonedaObject b)))
  rw [ha, hb]
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hMapA : simplicialGeometricWeakEquivalences (RMMap (topUnit A) a b) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 hA).2 a b)
  have hMapB : simplicialGeometricWeakEquivalences
      (RMMap (topUnit B) (f.app (op ⦋0⦌) a) (f.app (op ⦋0⦌) b)) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 hB).2 _ _)
  have hComp : RMMap (topUnit A) a b ≫ RMMap (N.map (realizationSingularFunctor f))
        ((topUnit A).app (op ⦋0⦌) a) ((topUnit A).app (op ⦋0⦌) b) =
      RMMap f a b ≫ RMMap (topUnit B) (f.app (op ⦋0⦌) a) (f.app (op ⦋0⦌) b) ≫
      eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace
        (ConcreteCategory.congr_hom (NatTrans.congr_app (topUnit_naturality f) (op ⦋0⦌)) a)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (topUnit_naturality f) (op ⦋0⦌)) b)) := by
    rw [← Category.assoc, ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp,
      ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
    exact sharedRightMappingSpaceMap_congr (topUnit_naturality f).symm a b
  rw [← MorphismProperty.precomp_iff simplicialGeometricWeakEquivalences _ _ hMapA, hComp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hMapf
    (simplicialGeometricWeakEquivalences.comp_mem _ _ hMapB
      (simplicialGeometricWeakEquivalences.of_isIso _))

private theorem nervePairObject_fst (A : SSet.{u})
    (k : ((SSet.uliftFunctor.{u + 1, u}).obj (A.op ⊗ A)) _⦋0⦌) :
    (nervePairObject A k).1.unop = printedYonedaObject (opObjEquiv k.down.1) := by
  let R := realizationSingularCategory A
  let π := SimplicialCategoryProduct.π₁ (NativeCoherentOpposite.O R) R
  let d := op ⦋0⦌
  let x := opObjEquiv k.down.1
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (twoVarBase_π₁ A) d) k.down
  change (N.map π).app d ((twoVarBase A).app d k.down) =
    (reversedNerveIso R).hom.app d (opObjEquiv.symm ((topUnit A).app d x)) at h
  have hNat := coherentNerveVertexEquiv_naturality π ((twoVarBase A).app d k.down)
  change coherentNerveVertexEquiv (NativeCoherentOpposite.O R) _ = (nervePairObject A k).1 at hNat
  rw [← hNat, h, ← printedYonedaObject_unit x]
  rw [coherentNerveVertexEquiv_eval, coherentNerveVertexEquiv_eval]
  rfl

private theorem nervePairObject_snd (A : SSet.{u})
    (k : ((SSet.uliftFunctor.{u + 1, u}).obj (A.op ⊗ A)) _⦋0⦌) :
    (nervePairObject A k).2 = printedYonedaObject k.down.2 := by
  let R := realizationSingularCategory A
  let π := SimplicialCategoryProduct.π₂ (NativeCoherentOpposite.O R) R
  let d := op ⦋0⦌
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (twoVarBase_π₂ A) d) k.down
  change (N.map π).app d ((twoVarBase A).app d k.down) = (topUnit A).app d k.down.2 at h
  have hNat := coherentNerveVertexEquiv_naturality π ((twoVarBase A).app d k.down)
  change coherentNerveVertexEquiv R _ = (nervePairObject A k).2 at hNat
  rw [← hNat, h]
  exact printedYonedaObject_unit k.down.2

private theorem geometric_rightMappingSpaceMap_of_postcompose {A : SmallSimplicialCategory.{u}}
    {T : SSet.{u}} [(N.obj A).Quasicategory] [T.Quasicategory]
    (f : N.obj A ⟶ T) (x : (N.obj A) _⦋0⦌) {y z : (N.obj A) _⦋0⦌} (e : Edge y z)
    (hy : IsIso (coherentNerveRightMappingToHom x y))
    (hz : IsIso (coherentNerveRightMappingToHom x z))
    (hxy : simplicialGeometricWeakEquivalences (RMMap f x y))
    (he : IsIso (homMk (e.map f)))
    (hpost : simplicialGeometricWeakEquivalences
      (enrichedHomPostcompose (coherentNerveVertexEquiv A x) (coherentNerveEdgePoint e))) :
    simplicialGeometricWeakEquivalences (RMMap f x z) := by
  obtain ⟨i⟩ := (isIso_homMk_iff_nonempty_invStruct (e.map f)).1 he
  have hNative : IsIso ((Qgeom).map (rightMappingSpacePostcompose (f.app (op ⦋0⦌) x) (e.map f))) :=
    isIso_geometric_rightMappingSpacePostcompose _ i
  have hStrict := Localization.inverts Qgeom simplicialGeometricWeakEquivalences _ hpost
  have hStart := isIso_evaluatedEnrichedHom f x y hy hxy
  have hEnd : IsIso (evaluatedEnrichedHom f x z hz) := by
    rw [← isIso_comp_left_iff ((Qgeom).map (enrichedHomPostcompose _ (coherentNerveEdgePoint e))),
      ← evaluatedEnrichedHom_postcompose f x e hy hz]
    infer_instance
  let := hz
  have : IsIso ((Qgeom).map (RMMap f x z)) := by
    rw [← isIso_comp_left_iff (inv (coherentNerveRightMappingToHom x z))]
    exact hEnd
  exact geometric_of_isIso_localized _ this


end AtPair

section InjectivePairs

local notation "Nv" => simplicialNerveFunctor
local notation "RMv" => LeanFormalizations.Quasicategories.rightMappingSpaceMap
local notation "R" => NativeCoherentOpposite.O

variable {C : Type u} [SmallCategory C] (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))

private abbrev raisedBifibrantPresheaves := simplicialEnrichmentULift.{u, u + 1} (BifibrantSubcategory I)

private abbrev raisedStageZero : raisedBifibrantPresheaves I ⟶ raisedCompletedPresheaves C :=
  simplicialEnrichmentULiftMap (BifibrantSubcategory I)
    ((forgetBifibrantPresheaf I).comp SSet.{u} HypercoverExInfinity.unit)

private abbrev raisedStageZeroOp : R (raisedBifibrantPresheaves I) ⟶ R (raisedCompletedPresheaves C) :=
  NativeCoherentOpposite.opHom (raisedStageZero I)

private theorem geometric_raisedStageZeroOp (a b : R (raisedBifibrantPresheaves I)) :
    simplicialGeometricWeakEquivalences ((raisedStageZeroOp I).map a b) := by
  change simplicialGeometricWeakEquivalences ((SSet.uliftFunctor.{u + 1, u}).map
    (𝟙 _ ≫ exInfinityUnit.app (b.unop.val ⟶[SSet.{u}] a.unop.val)))
  rw [Category.id_comp, simplicialGeometricWeakEquivalences_uliftFunctor_map_iff]
  exact simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_exInfinityUnit _)

private theorem raisedStageZeroOp_chart :
    (Nv).map (raisedStageZeroOp I) ≫ oppositeChart C =
      (reversedNerveIso (raisedBifibrantPresheaves I)).inv ≫
        opFunctor.map ((simplicialNerveEnrichmentULiftIso.{u, u + 1}
          (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))).hom ≫
            completedBifibrantPresheaf I ≫ completedPresheafHomChart C) := by
  let e := reversedNerveIso (raisedBifibrantPresheaves I)
  apply (cancel_epi e.hom).1
  rw [oppositeChart, Iso.hom_inv_id_assoc, ← Category.assoc e.hom, ← reverseNerve_naturality,
    Category.assoc, Iso.hom_inv_id_assoc]
  simp only [← Functor.map_comp]
  apply congrArg opFunctor.map
  rw [raisedCompletedPresheafHomChart, ← Category.assoc,
    simplicialNerveEnrichmentULiftIso_naturality, Category.assoc]
  rfl

variable
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})

include hIcof hIw in
private theorem raisedBifibrantPresheaves_kan (a b : raisedBifibrantPresheaves I) :
    (a ⟶[SSet.{u + 1}] b).KanComplex := by
  apply (kanComplex_ulift_iff _).2
  let := I
  have : IsCofibrant a.val := a.property.1
  have : IsFibrant b.val := b.property.2
  exact IsSimplicialModelCategory.kanComplex_eHom
    ⟨diagramSimplicialTensorCotensor Cᵒᵖ, isModelCompatible_injective I hIcof hIw⟩ a.val b.val

include hIcof hIw in
private theorem isFullyFaithful_raisedStageZeroOp_chart :
    SimplicialMap.IsFullyFaithful ((Nv).map (raisedStageZeroOp I) ≫ oppositeChart C) := by
  let B := raisedBifibrantPresheaves I
  let e := simplicialNerveEnrichmentULiftIso.{u, u + 1}
    (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))
  let : ((Nv).obj B).Quasicategory := nerve_quasicategory_of_locallyKan B
    (raisedBifibrantPresheaves_kan I hIcof hIw)
  let : ((Nv).obj (R B)).Quasicategory := nerve_quasicategory_of_locallyKan (R B)
    fun a b ↦ raisedBifibrantPresheaves_kan I hIcof hIw b.unop a.unop
  let : (bifibrantNerve I).Quasicategory := LocalModelStructure.bifibrantNerve_quasicategory C I hIcof hIw
  rw [raisedStageZeroOp_chart]
  exact .comp (fullyFaithful_of_categorical _ (categoricalEquivalences.of_isIso _))
    (SimplicialMap.isFullyFaithful_op (.comp
      (fullyFaithful_of_categorical e.hom (categoricalEquivalences.of_isIso _))
      (isFullyFaithful_completedBifibrantPresheaf_chart I hIcof hIw)))

private abbrev oppositePresheafVertex (P : Cᵒᵖ ⥤ SSet.{u}) : (oppositeChartSource C) _⦋0⦌ :=
  (coherentNerveVertexEquiv (R (raisedCompletedPresheaves C))).symm (op P)

private theorem raisedStageZeroOp_vertex (P : Cᵒᵖ ⥤ SSet.{u}) (hP : BifibrantFor I P) :
    ((Nv).map (raisedStageZeroOp I)).app (op ⦋0⦌)
      ((coherentNerveVertexEquiv (R (raisedBifibrantPresheaves I))).symm (op ⟨P, hP⟩)) =
      oppositePresheafVertex P := by
  apply (coherentNerveVertexEquiv _).injective
  rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

include hIcof hIw in
/-- On the completed pair of injective bifibrant presheaves, the exact opposite chart
preserves the right mapping space. -/
private theorem geometric_oppositeChart_of_bifibrantPair (P P' : Cᵒᵖ ⥤ SSet.{u})
    (hP : BifibrantFor I P) (hP' : BifibrantFor I P') :
    simplicialGeometricWeakEquivalences (RMv (oppositeChart C)
      (oppositePresheafVertex P) (oppositePresheafVertex P')) := by
  let B := R (raisedBifibrantPresheaves I)
  let D := R (raisedCompletedPresheaves C)
  let hB (a b : B) := raisedBifibrantPresheaves_kan I hIcof hIw b.unop a.unop
  let hD (a b : D) := raisedCompletedPresheaves_kan C b.unop a.unop
  let : ((Nv).obj B).Quasicategory := nerve_quasicategory_of_locallyKan B hB
  let : ((Nv).obj D).Quasicategory := nerve_quasicategory_of_locallyKan D hD
  let : (presheaves (nerve C)).op.Quasicategory := quasicategory_op
  let x := (coherentNerveVertexEquiv B).symm (op ⟨P, hP⟩)
  let y := (coherentNerveVertexEquiv B).symm (op ⟨P', hP'⟩)
  let F := (Nv).map (raisedStageZeroOp I)
  have hF : simplicialGeometricWeakEquivalences (RMv F x y) := by
    apply (geometric_bookRightMappingSpaceMap_iff_shared F x y).1
    exact (geometric_enrichedMap_iff_rightMappingSpaceMap hB hD (raisedStageZeroOp I)
      (op ⟨P, hP⟩) (op ⟨P', hP'⟩)).1
      (geometric_raisedStageZeroOp I (op ⟨P, hP⟩) (op ⟨P', hP'⟩))
  have hComp : simplicialGeometricWeakEquivalences (RMv (F ≫ oppositeChart C) x y) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
        (isFullyFaithful_raisedStageZeroOp_chart I hIcof hIw) x y)
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at hComp
  let pred (v w : (oppositeChartSource C) _⦋0⦌) :=
    simplicialGeometricWeakEquivalences (RMv (oppositeChart C) v w)
  have h : pred (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) :=
    simplicialGeometricWeakEquivalences_of_comp hF hComp
  change pred (oppositePresheafVertex P) (oppositePresheafVertex P')
  rwa [← raisedStageZeroOp_vertex I P hP, ← raisedStageZeroOp_vertex I P' hP']


end InjectivePairs

section LocalCoefficient

variable {C : Type u} [SmallCategory C]

private theorem completedPresheafWhiskerRight (P : Cᵒᵖ ⥤ SSet.{u})
    {A B : Cᵒᵖ ⥤ SSet.{u}} (f : A ⟶ B) :
    eHomWhiskerRight SSet.{u} (C := CompletedPresheaves C) f P =
      exInfinity.map (simplicialPresheafMappingPrecomp P f) := by
  rw [← HypercoverIndex.whiskerRight_eq_precomp]
  simp only [eHomWhiskerRight, TransportEnrichment.eComp_eq]
  change (λ_ (exInfinity.obj (B ⟶[SSet.{u}] P))).inv ≫
      HypercoverExInfinity.points _ (eHomEquiv SSet.{u} f) ▷ exInfinity.obj (B ⟶[SSet.{u}] P) ≫
      Functor.LaxMonoidal.μ exInfinity _ _ ≫ exInfinity.map (eComp SSet.{u} A B P) =
    exInfinity.map ((λ_ (B ⟶[SSet.{u}] P)).inv ≫
      eHomEquiv SSet.{u} f ▷ (B ⟶[SSet.{u}] P) ≫ eComp SSet.{u} A B P)
  have hp := exInfinityUnit.naturality (eHomEquiv SSet.{u} f)
  rw [Functor.id_map, unitAtTerminal] at hp
  rw [points_apply, hp, comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.left_unitality_inv_assoc, Functor.map_comp, Functor.map_comp]

private abbrev raisedOppositePresheaves (C : Type u) [SmallCategory C] :=
  NativeCoherentOpposite.O (raisedCompletedPresheaves C)

private abbrev raisedStageZeroPoint {A B : Cᵒᵖ ⥤ SSet.{u}} (f : A ⟶ B) :=
  Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1, u}) ≫
    (SSet.uliftFunctor.{u + 1, u}).map (eHomEquiv SSet.{u} f ≫ exInfinityUnit.app _)

private theorem raisedCompleted_presheafPrecomp (P : Cᵒᵖ ⥤ SSet.{u})
    {A B : Cᵒᵖ ⥤ SSet.{u}} (f : A ⟶ B) :
    enrichedHomPostcompose (C := raisedOppositePresheaves C) (op P) (b := op B) (c := op A)
      (raisedStageZeroPoint f) =
      (SSet.uliftFunctor.{u + 1, u}).map (exInfinity.map (simplicialPresheafMappingPrecomp P f)) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let H := exInfinity.obj (B ⟶[SSet.{u}] P)
  let E := exInfinity.obj (A ⟶[SSet.{u}] B)
  let p : 𝟙_ SSet.{u} ⟶ E := eHomEquiv SSet.{u} f ≫ exInfinityUnit.app _
  let m : E ⊗ H ⟶ exInfinity.obj (A ⟶[SSet.{u}] P) :=
    eComp SSet.{u} (show CompletedPresheaves C from A) B P
  have hp : p = eHomEquiv SSet.{u} (C := CompletedPresheaves C) f := (points_apply _ _).symm
  rw [enrichedHomPostcompose_formula]
  change (ρ_ (L.obj H)).inv ≫ L.obj H ◁ (Functor.LaxMonoidal.ε L ≫ L.map p) ≫
      (β_ (L.obj H) (L.obj E)).hom ≫ Functor.LaxMonoidal.μ L E H ≫ L.map m = _
  rw [unit_whisker_braiding, comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.left_unitality_inv_assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg L.map ((congrArg (fun t ↦ (λ_ H).inv ≫ t ▷ H ≫ m) hp).trans
    (completedPresheafWhiskerRight P f))

private theorem completedPresheafEdge_op_eq {A B : Cᵒᵖ ⥤ SSet.{u}} (f : A ⟶ B) :
    (completedPresheafEdge C f).op = coherentNerveEdgeOfPoint
      (C := raisedOppositePresheaves C) (b := op B) (c := op A) (raisedStageZeroPoint f) := by
  apply (coherentNerveEdgeEquiv _ _).injective
  refine (coherentNerveEdgeEquiv_op (completedPresheafEdge C f)).trans ?_
  rw [completedPresheafEdge, Equiv.apply_symm_apply, coherentNerveEdgeOfPoint_eq,
    Equiv.apply_symm_apply]
  rfl

private theorem completedPresheafEdge_op_chart {A B : Cᵒᵖ ⥤ SSet.{u}} (f : A ⟶ B) :
    (completedPresheafEdge C f).op.val ≫ oppositeChart C =
      edgeOp ((completedPresheafEdge C f).val ≫ raisedCompletedPresheafHomChart C) := by
  change (edgeOp (completedPresheafEdge C f).val ≫ (reversedNerveIso _).hom) ≫ _ = _
  simp only [oppositeChart, Category.assoc, Iso.hom_inv_id_assoc, edgeOp, Functor.map_comp]


variable (J : GrothendieckTopology C) (X : C)
  (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dI : letI := I; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

include hMcof hMw hIcof hIw dI in
private theorem geometric_oppositeChart_localCoefficient (P A : Cᵒᵖ ⥤ SSet.{u})
    (hP : BifibrantFor M P) :
    simplicialGeometricWeakEquivalences (LeanFormalizations.Quasicategories.rightMappingSpaceMap
      (oppositeChart C) (oppositePresheafVertex P) (oppositePresheafVertex A)) := by
  let B := (letI := I; fibrantReplacement dI).obj A
  let g : A ⟶ B := (letI := I; fibrantReplacementUnit dI).app A
  have hg : diagramWeakEquivalences Cᵒᵖ SSet.{u} g := by
    let := I
    have h := (weakEquivalence_iff g).1 (fibrantReplacementUnit_weakEquivalence dI A)
    rwa [hIw] at h
  let D := raisedOppositePresheaves C
  let hD (a b : D) := raisedCompletedPresheaves_kan C b.unop a.unop
  let : (oppositeChartSource C).Quasicategory := nerve_quasicategory_of_locallyKan D hD
  let : (presheaves (nerve C)).op.Quasicategory := quasicategory_op
  let x := oppositePresheafVertex P
  let y := oppositePresheafVertex B
  let z := oppositePresheafVertex A
  have hx : coherentNerveVertexEquiv D x = op P := Equiv.apply_symm_apply _ _
  have hy' : coherentNerveVertexEquiv D y = op B := Equiv.apply_symm_apply _ _
  have hz' : coherentNerveVertexEquiv D z = op A := Equiv.apply_symm_apply _ _
  let p : 𝟙_ SSet.{u + 1} ⟶ (coherentNerveVertexEquiv D y ⟶[SSet.{u + 1}] coherentNerveVertexEquiv D z) :=
    raisedStageZeroPoint g ≫ homMap (𝟙 D) hy'.symm hz'.symm
  let e := coherentNerveSimplicialEdgeOfPoint p
  have e_eq : SSet.yonedaEquiv.symm e.edge = (completedPresheafEdge C g).op.val := by
    rw [completedPresheafEdge_op_eq]
    have h (b c : D) (hb : coherentNerveVertexEquiv D y = b) (hc : coherentNerveVertexEquiv D z = c)
        (q : 𝟙_ SSet.{u + 1} ⟶ (b ⟶[SSet.{u + 1}] c)) :
        SSet.yonedaEquiv.symm (coherentNerveSimplicialEdgeOfPoint
          (q ≫ homMap (𝟙 D) hb.symm hc.symm)).edge = (coherentNerveEdgeOfPoint (C := D) q).val := by
      subst b c
      simp only [homMap, eqToHom_refl, Category.comp_id]
      exact Equiv.symm_apply_apply _ _
    exact h (op B) (op A) hy' hz' (raisedStageZeroPoint g)
  have hev : IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge ≫ oppositeChart C) := by
    rw [e_eq, completedPresheafEdge_op_chart]
    exact isEquivalenceEdge_op_iff.2 (completedPresheafEdge_chart_isEquivalence g hg)
  have he : IsIso (homMk (e.map (oppositeChart C))) := by
    refine isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv
      (SSet.yonedaEquiv.symm e.edge ≫ oppositeChart C))) _ ?_ hev
    simp only [Edge.mk'_edge, Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hgPre := (mappingPrecomp_of_localEquivalence J M hMcof hMw hP.2
    (diagramWeakEquivalences_le_localEquivalences J g hg)).2.2
  have hStrict : simplicialGeometricWeakEquivalences
      (enrichedHomPostcompose (coherentNerveVertexEquiv D x) (coherentNerveEdgePoint e)) := by
    rw [coherentNerveEdgePoint_ofPoint]
    have h (a b c : D) (ha : coherentNerveVertexEquiv D x = a)
        (hb : coherentNerveVertexEquiv D y = b) (hc : coherentNerveVertexEquiv D z = c)
        (q : 𝟙_ SSet.{u + 1} ⟶ (b ⟶[SSet.{u + 1}] c)) :
        simplicialGeometricWeakEquivalences (enrichedHomPostcompose a q) →
        simplicialGeometricWeakEquivalences (enrichedHomPostcompose (coherentNerveVertexEquiv D x)
          (q ≫ homMap (𝟙 D) hb.symm hc.symm)) := by
      subst a b c
      simp only [homMap, eqToHom_refl, Category.comp_id]
      exact id
    apply h (op P) (op B) (op A) hx hy' hz' (raisedStageZeroPoint g)
    rw [raisedCompleted_presheafPrecomp, simplicialGeometricWeakEquivalences_uliftFunctor_map_iff]
    exact completedWeakEquivalence _ hgPre
  let : (coherentNerveVertexEquiv D x ⟶[SSet.{u + 1}] coherentNerveVertexEquiv D y).KanComplex := hD _ _
  let : (coherentNerveVertexEquiv D x ⟶[SSet.{u + 1}] coherentNerveVertexEquiv D z).KanComplex := hD _ _
  exact geometric_rightMappingSpaceMap_of_postcompose (oppositeChart C) x e
    (isIso_coherentNerveRightMappingToHom x y) (isIso_coherentNerveRightMappingToHom x z)
    (geometric_oppositeChart_of_bifibrantPair I hIcof hIw P B
      (bifibrantFor_injective_of_local J M I hMcof hMw hIcof hIw hP)
      (replacementBifibrant I hIcof dI A)) he hStrict

private theorem fixedCompletedHomPair_coefficient (P : Cᵒᵖ ⥤ SSet.{u})
    (k : (UL.obj (BoundedMappingIndex J X)) _⦋0⦌) :
    opObjEquiv (((UL.map (fixedCompletedHomPair J X P)).app (op ⦋0⦌) k).down.1) =
      oppositePresheafVertex P := by
  apply (coherentNerveVertexEquiv (raisedOppositePresheaves C)).injective
  rw [oppositePresheafVertex, Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
  change op ((completedCoefficientVertex C P).obj ⟨⟨0⟩⟩) = op P
  rw [← coherentNerveVertexEquiv_eval, completedCoefficientVertex, Equiv.apply_symm_apply]

include hMcof hMw hIcof hIw dI in
private theorem fixedChartHomIsGeometric_of_local (P : Cᵒᵖ ⥤ SSet.{u}) (hP : BifibrantFor M P) :
    FixedChartHomIsGeometric J X P := by
  let D := raisedOppositePresheaves C
  let : (oppositeChartSource C).Quasicategory := nerve_quasicategory_of_locallyKan D
    fun a b ↦ raisedCompletedPresheaves_kan C b.unop a.unop
  let : (presheaves (nerve C)).op.Quasicategory := quasicategory_op
  intro k
  let w := (UL.map (fixedCompletedHomPair J X P)).app (op ⦋0⦌) k
  change simplicialGeometricWeakEquivalences ((realizationSingularFunctor (oppositeChart C)).map
    (nervePairObject (oppositeChartSource C) w).1.unop (nervePairObject (oppositeChartSource C) w).2)
  rw [nervePairObject_fst, nervePairObject_snd, fixedCompletedHomPair_coefficient]
  apply geometric_realizationSingularFunctor_at_pair
  obtain ⟨a, ha⟩ := (coherentNerveVertexEquiv D).symm.surjective w.down.2
  rw [← ha]
  exact geometric_oppositeChart_localCoefficient J M I hMcof hMw hIcof hIw dI P a.unop hP

variable (dM : letI := M; MorphismProperty.FunctorialFactorizationData
  (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

include hMcof hMw hIcof hIw dI in
/-- The actual whole-diagram comparison is an equivalence at the literal local coefficient. -/
public theorem fixedCompletedHomMap_isIso_local (K : KanCat.{u}) :
    IsIso (natTransHom (fixedCompletedHomMap C J X (localCoefficient M dM K.obj))) :=
  fixedCompletedHomMap_isIso_of_chartHom J X _
    (fixedChartHomIsGeometric_of_local J X M I hMcof hMw hIcof hIw dI _
      (replacementBifibrant M hMcof dM (constantCoefficient K.obj)))


end LocalCoefficient

end
end HigherToposTheory.HoyoisTestSpaceNaturality
