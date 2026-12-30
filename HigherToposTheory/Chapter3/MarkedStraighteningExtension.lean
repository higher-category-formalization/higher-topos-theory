module

public import HigherToposTheory.Chapter3.MarkedStraighteningQuillen
public import HigherToposTheory.Chapter1.OrdinalThickeningEquivalence
import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import HigherToposTheory.Chapter1.EnrichedDiagramCofibrationGeneration
import all HigherToposTheory.Chapter3.MarkedProjectiveEnrichedModel
import all HigherToposTheory.Chapter3.MarkedUnstraighteningDetection
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter3.MarkedLimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over

/-!
# Extension, evaluation, and simplicial thickening tools for marked straightening

This module collects the reusable categorical and homotopical infrastructure for
evaluating marked enriched left Kan extensions along simplex operators and
vertex inclusions, together with pointwise colimit and cofibration properties of
`MarkedSimplicialPresheafDiagram`. These are used in HTT Lemma 3.2.3.3.
-/

universe u

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.EnrichedCategory
  Opposite SSet MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [-instance] MarkedSSet.sharpSliceEnrichment
attribute [local instance] sharpPointEnrichedOrdinary

private theorem enrichedFunctor_map_of_eq {C D : SmallSimplicialCategory.{u}}
    {F G : C ⟶ D} (h : F = G) (x y : C) :
    F.map x y = G.map x y ≫
      eqToHom (congrArg₂ (fun (a b : D) ↦ (a ⟶[SSet.{u}] b))
        (congrArg (fun K : C ⟶ D ↦ K.obj x) h.symm)
        (congrArg (fun K : C ⟶ D ↦ K.obj y) h.symm)) := by
  subst h
  simp

private theorem enrichedFunctor_map_eq_id {C : SmallSimplicialCategory.{u}}
    {F : C ⟶ C} (h : F = 𝟙 C) (x y : C) :
    F.map x y ≫
      eqToHom (congrArg₂ (fun (a b : C) ↦ (a ⟶[SSet.{u}] b))
        (congrArg (fun K : C ⟶ C ↦ K.obj x) h)
        (congrArg (fun K : C ⟶ C ↦ K.obj y) h)) = 𝟙 (x ⟶[SSet.{u}] y) := by
  subst h
  simp
  rfl

private theorem enrichedFunctor_eqToHom_comp_map {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) {x x' y y' : C} (hx : x = x') (hy : y = y') :
    eqToHom (congrArg₂ (fun (a b : C) ↦ (a ⟶[SSet.{u}] b)) hx hy) ≫ F.map x' y' =
      F.map x y ≫ eqToHom (congrArg₂ (fun (a b : D) ↦ (a ⟶[SSet.{u}] b))
        (congrArg F.obj hx) (congrArg F.obj hy)) := by
  subst hx; subst hy; simp

private def enrichedIsoHomIso {C D : SmallSimplicialCategory.{u}} (e : C ≅ D) (x y : C) :
    (x ⟶[SSet.{u}] y) ≅ (e.hom.obj x ⟶[SSet.{u}] e.hom.obj y) where
  hom := e.hom.map x y
  inv := e.inv.map (e.hom.obj x) (e.hom.obj y) ≫
    eqToHom (congrArg₂ (fun (a b : C) ↦ (a ⟶[SSet.{u}] b))
      (congrArg (fun K : C ⟶ C ↦ K.obj x) e.hom_inv_id)
      (congrArg (fun K : C ⟶ C ↦ K.obj y) e.hom_inv_id))
  hom_inv_id := enrichedFunctor_map_eq_id e.hom_inv_id x y
  inv_hom_id := by
    let idC : C ⟶ C := 𝟙 C
    change e.inv.map (e.hom.obj x) (e.hom.obj y) ≫
      eqToHom (congrArg₂ (fun (a b : C) ↦ (a ⟶[SSet.{u}] b))
        (congrArg (fun K : C ⟶ C ↦ K.obj x) e.hom_inv_id)
        (congrArg (fun K : C ⟶ C ↦ K.obj y) e.hom_inv_id)) ≫
      e.hom.map (idC.obj x) (idC.obj y) = 𝟙 (e.hom.obj x ⟶[SSet.{u}] e.hom.obj y)
    rw [enrichedFunctor_eqToHom_comp_map e.hom
      (congrArg (fun K : C ⟶ C ↦ K.obj x) e.hom_inv_id)
      (congrArg (fun K : C ⟶ C ↦ K.obj y) e.hom_inv_id)]
    exact enrichedFunctor_map_eq_id e.inv_hom_id (e.hom.obj x) (e.hom.obj y)

/-! ## Pointwise colimits, pointwise cofibrations, and pushouts of trivial cofibrations -/

section PointwiseProperties

variable {B : SmallSimplicialCategory.{u}}

private def evaluateAtViaEnrDiagIso (b : B) :
    MarkedSimplicialPresheafDiagram.evaluateAt b ≅
      toEnrichedDiagramFunctor B ⋙
        EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := Bᵒᵖ) (A := A₀.{u}) (op b) ⋙
        Over.forget (MarkedSSet.sharp.obj P₀.{u}) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    change MarkedSimplicialPresheafDiagram.component f b ≫ 𝟙 _ =
      𝟙 _ ≫ (EnrichedFunctorCategory.component ((toEnrichedDiagramFunctor B).map f) (op b)).left
    rw [Category.comp_id, Category.id_comp, toEnrichedDiagramFunctor_map_component]
    rfl)

/-- Evaluation of marked diagrams at an object preserves small colimits of any shape `J`. -/
theorem evaluateAt_preservesColimitsOfShape (b : B) {J : Type u} [Category.{u} J] :
    PreservesColimitsOfShape J (MarkedSimplicialPresheafDiagram.evaluateAt b) := by
  let E := markedPresheafDiagramEquivalence B
  let : E.functor.IsEquivalence := E.isEquivalence_functor
  let : PreservesColimitsOfShape J (toEnrichedDiagramFunctor B) :=
    (inferInstance : PreservesColimitsOfShape J E.functor)
  let : PreservesColimitsOfSize.{u, u}
      (EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := Bᵒᵖ) (A := A₀.{u}) (op b)) :=
    EnrichedFunctorCategory.evaluation_preservesColimitsOfSize sharpPointCotensors (op b)
  let : PreservesColimitsOfShape J
      (EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := Bᵒᵖ) (A := A₀.{u}) (op b)) :=
    inferInstance
  let : PreservesColimitsOfShape J (Over.forget (MarkedSSet.sharp.obj P₀.{u})) := inferInstance
  exact preservesColimitsOfShape_of_natIso (evaluateAtViaEnrDiagIso b).symm

/-- Every projective cofibration of marked diagrams is an objectwise cofibration of marked
simplicial sets. -/
theorem projectiveCofibrations_component_cofibration
    {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G)
    (hf : MarkedSimplicialPresheafDiagram.projectiveCofibrations B f) (b : B) :
    MarkedSSet.cofibrations (MarkedSimplicialPresheafDiagram.component f b) := by
  obtain ⟨MA, _, hAC, hAW, hAF, J, _, hJ⟩ := MarkedSSet.exists_cartesianModelCategory P₀.{u}
  let : ModelCategory A₀.{u} := MA
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  let : IsLocallyPresentable.{u} A₀.{u} :=
    MarkedSSet.isLocallyPresentable_over (MarkedSSet.sharp.obj P₀.{u})
  let I := MarkedSSet.sliceCofibrationGenerators P₀.{u}
  have hI : I.rlp = trivialFibrations A₀.{u} := by
    rw [← cofibrations_rlp, hAC, ← MarkedSSet.weakSaturation_sliceCofibrationGenerators P₀.{u},
      rlp_weakSaturation]
  have hJ' : J.rlp = fibrations A₀.{u} := by
    rw [← rlp_weakSaturation, ← hJ, trivialCofibrations_rlp]
  have hV : ∀ K : SSet.{u}, IsCofibrant K := fun K ↦ by
    rw [isCofibrant_iff, cofibration_iff]
    exact inferInstanceAs (Mono (initial.to K))
  obtain ⟨MD, _, hDC, hDW, hDF, _, _⟩ :=
    EnrichedFunctorCategory.exists_projectiveEnrichedDiagramModel
      (V := SSet.{u}) (C := Bᵒᵖ) (A := A₀.{u})
      sharpPointTensors.{u} sharpPointCotensors.{u} hV
      (sharpPointTensors_isModelCompatible hAC hAW) I J hI hJ'
  let : ModelCategory (EnrDiag B) := MD
  have hLe := (EnrichedFunctorCategory.enrichedDiagramCofibrationGeneration
    sharpPointTensors.{u} sharpPointCotensors.{u} hV
    (sharpPointTensors_isModelCompatible hAC hAW) MD hDC I hI).2.1
  let E := markedPresheafDiagramEquivalence B
  let : E.functor.IsEquivalence := E.isEquivalence_functor
  let : HasFiniteLimits (MarkedSimplicialPresheafDiagram B) :=
    ⟨fun J _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence E.functor⟩
  let : HasFiniteColimits (MarkedSimplicialPresheafDiagram B) :=
    ⟨fun J _ _ ↦ Adjunction.hasColimitsOfShape_of_equivalence E.functor⟩
  let M := modelCategoryInverseImageEquivalence E.functor
  let : ModelCategory (MarkedSimplicialPresheafDiagram B) := M
  have hfTriv : HomotopicalAlgebra.cofibrations (MarkedSimplicialPresheafDiagram B) f := by
    rw [← trivialFibrations_llp]
    intro X Y p hp
    apply hf p
    intro x
    have hpx : trivialFibrations A₀.{u} (MarkedSSet.overPointFunctor.map
        (MarkedSimplicialPresheafDiagram.component p x)) := by
      have h1 : fibrations (EnrDiag B) (E.functor.map p) := hp.1
      have h2 : weakEquivalences (EnrDiag B) (E.functor.map p) := hp.2
      rw [hDF] at h1
      rw [hDW] at h2
      have hx1 : fibrations A₀.{u}
          (EnrichedFunctorCategory.component ((toEnrichedDiagramFunctor B).map p) (op x)) := h1 (op x)
      have hx2 : weakEquivalences A₀.{u}
          (EnrichedFunctorCategory.component ((toEnrichedDiagramFunctor B).map p) (op x)) := h2 (op x)
      rw [toEnrichedDiagramFunctor_map_component] at hx1 hx2
      exact ⟨hx1, hx2⟩
    have hrlp : (HomotopicalAlgebra.cofibrations A₀.{u}).rlp
        (MarkedSSet.overPointFunctor.map (MarkedSimplicialPresheafDiagram.component p x)) :=
      (cofibrations_rlp A₀.{u}).symm ▸ hpx
    intro A C i hi
    let : MarkedSSet.overPointFunctor.{u}.IsEquivalence := MarkedSSet.overPointFunctor_isEquivalence
    exact (Functor.hasLiftingProperty_iff_of_isEquivalence MarkedSSet.overPointFunctor i _).1
      (hrlp _ (hAC.symm ▸ hi))
  have hProj : EnrichedFunctorCategory.projectiveCofibrations (E.functor.map f) := hDC ▸ hfTriv
  have hInj : HomotopicalAlgebra.cofibrations A₀.{u}
      (EnrichedFunctorCategory.component ((toEnrichedDiagramFunctor B).map f) (op b)) :=
    hLe _ hProj (op b)
  rw [toEnrichedDiagramFunctor_map_component, hAC] at hInj
  exact hInj

/-- A pushout of a trivial cofibration in `MarkedSSet` (a cofibration that is an absolute
Cartesian equivalence) is again an absolute Cartesian equivalence. -/
theorem absoluteCartesianEquivalence_of_isPushout_of_trivialCofibration
    {A B C D : MarkedSSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ D} {inr : C ⟶ D}
    (sq : IsPushout f g inl inr)
    (hc : MarkedSSet.cofibrations f) (hw : MarkedSSet.absoluteCartesianEquivalences f) :
    MarkedSSet.absoluteCartesianEquivalences inr := by
  obtain ⟨MM, hMC, hMW, _, _, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory MarkedSSet.{u} := MM
  have hf : trivialCofibrations MarkedSSet.{u} f := ⟨hMC.symm ▸ hc, hMW.symm ▸ hw⟩
  have hinr : trivialCofibrations MarkedSSet.{u} inr := by
    rw [← fibrations_llp] at hf ⊢
    exact MorphismProperty.of_isPushout sq.flip hf
  exact hMW ▸ hinr.2

end PointwiseProperties

/-! ## Sharp tensor preserves Kan weak equivalences -/

section SharpTensorWeakEquivalences

/-- Tensoring a marked simplicial set with a Kan weak equivalence `f : K ⟶ L` (with maximal
marking) produces an absolute Cartesian equivalence `K♯ ⊗ M ⟶ L♯ ⊗ M`. -/
theorem sharp_map_whiskerRight_absoluteCartesianEquivalence
    {K L : SSet.{u}} (f : K ⟶ L) (hf : simplicialGeometricWeakEquivalences f)
    (M : MarkedSSet.{u}) :
    MarkedSSet.absoluteCartesianEquivalences (MarkedSSet.sharp.map f ▷ M) := by
  obtain ⟨MA, _, hAC, hAW, _, _, _, _⟩ := MarkedSSet.exists_cartesianModelCategory P₀.{u}
  let : ModelCategory A₀.{u} := MA
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  let X := MarkedSSet.overPointFunctor.obj M
  have hX : IsCofibrant X := by
    rw [isCofibrant_iff, cofibration_iff, hAC]
    change MarkedSSet.cofibrations (initial.to X).left
    rw [MarkedSSet.cofibrations_iff]
    let : PreservesColimits (Over.forget (MarkedSSet.sharp.obj P₀.{u})) := inferInstance
    let : PreservesColimits MarkedSSet.forget :=
      MarkedSSet.sharpAdjunction.leftAdjoint_preservesColimits
    let hInit : IsInitial (⊥_ A₀.{u}).left.obj :=
      (initialIsInitial.isInitialObj (Over.forget _) _).isInitialObj MarkedSSet.forget _
    let e : (⊥_ A₀.{u}).left.obj ≅ ⊥_ SSet.{u} := hInit.uniqueUpToIso initialIsInitial
    have hcomp : (initial.to X).left.hom = e.hom ≫ initial.to X.left.obj := hInit.hom_ext _ _
    rw [hcomp]
    infer_instance
  have hK : IsCofibrant K := by
    rw [isCofibrant_iff, cofibration_iff]
    exact inferInstanceAs (Mono (initial.to K))
  have hL : IsCofibrant L := by
    rw [isCofibrant_iff, cofibration_iff]
    exact inferInstanceAs (Mono (initial.to L))
  let : ∀ K : SSet.{u}, PreservesColimitsOfShape (Discrete PEmpty.{1})
      (sharpPointTensors.tensorBifunctor.flip.obj K) := fun K ↦ by
    let : PreservesColimits ((MarkedSSet.sharpTensorBifunctor P₀.{u}).obj K) :=
      (MarkedSSet.sharpTensorCotensorAdjunction P₀.{u} K).leftAdjoint_preservesColimits
    exact preservesColimitsOfShape_of_natIso (sharpPointTensorsFlipIso.app K).symm
  have hModel := sharpPointTensors_isModelCompatible hAC hAW
  have hQ : IsQuillenAdjunction (sharpPointTensors.tensorParameterAdjunction X) := by
    refine ⟨fun {A C} j hj ↦ ?_, fun {A C} j hj ↦ ?_⟩
    · let P := Functor.PushoutObjObj.ofIsInitialLeft sharpPointTensors.tensorBifunctor
        (initial.to X) j initialIsInitial
      have hcX : HomotopicalAlgebra.cofibrations A₀.{u} (initial.to X) :=
        (cofibration_iff _).1 ((isCofibrant_iff X).1 hX)
      exact (hModel (initial.to X) j P hcX hj).1
    · let P := Functor.PushoutObjObj.ofIsInitialLeft sharpPointTensors.tensorBifunctor
        (initial.to X) j initialIsInitial
      have hcX : HomotopicalAlgebra.cofibrations A₀.{u} (initial.to X) :=
        (cofibration_iff _).1 ((isCofibrant_iff X).1 hX)
      exact ⟨(hModel (initial.to X) j P hcX hj.1).1,
        (hModel (initial.to X) j P hcX hj.1).2 (Or.inr hj.2)⟩
  let : WeakEquivalence f := (weakEquivalence_iff f).2 hf
  have hw : WeakEquivalence ((sharpPointTensors.tensorParameter X).map f) :=
    IsQuillenAdjunction.map_weakEquivalence_of_cofibrant hQ f
  have hw' : weakEquivalences A₀.{u} (((MarkedSSet.sharpTensorBifunctor P₀.{u}).map f).app X) := by
    rw [← sharpPointTensors_parameter_map X f]
    exact (weakEquivalence_iff _).1 hw
  rw [hAW] at hw'
  change MarkedSSet.IsCartesianEquivalence (MarkedSSet.overPointFunctor.map (MarkedSSet.sharp.map f ▷ M))
  exact hw'

end SharpTensorWeakEquivalences

/-! ## Free marked diagrams and evaluation of marked left Kan extensions -/

section FreeAndExtension

local notation "b₀" => straighteningPointObject

/-- The underlying simplicial presheaf of `freeMarkedDiagram d M`, whose value at `x` is
`(x ⟶ d) ⊗ M.obj`. -/
@[expose] def freeMarkedPresheaf {D : SmallSimplicialCategory.{u}} (d : D) (M : MarkedSSet.{u}) :
    SimplicialPresheaf D :=
  SimplicialPresheaf.ofAction
    (fun x ↦ (x ⟶[SSet.{u}] d) ⊗ M.obj)
    (fun x y ↦ (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] d) M.obj).inv ≫ (eComp SSet.{u} x y d ▷ M.obj))
    (fun x ↦ by
      rw [← Category.assoc, ← Category.assoc]
      have h2 : ((λ_ ((x ⟶[SSet.{u}] d) ⊗ M.obj)).inv ≫
          eId SSet.{u} x ▷ ((x ⟶[SSet.{u}] d) ⊗ M.obj)) ≫
          (α_ (x ⟶[SSet.{u}] x) (x ⟶[SSet.{u}] d) M.obj).inv =
          ((λ_ (x ⟶[SSet.{u}] d)).inv ≫ eId SSet.{u} x ▷ (x ⟶[SSet.{u}] d)) ▷ M.obj := by
        apply CartesianMonoidalCategory.hom_ext
        · apply CartesianMonoidalCategory.hom_ext <;> simp
        · simp
      rw [h2, ← comp_whiskerRight, Category.assoc, e_id_comp, id_whiskerRight])
    (fun x y z ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · let proj : (x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z) ⊗ (z ⟶[SSet.{u}] d) ⊗ M.obj ⟶
            (x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z) ⊗ (z ⟶[SSet.{u}] d) :=
          lift (fst _ _) (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _))
        have hL : (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) ((z ⟶[SSet.{u}] d) ⊗ M.obj)).inv ≫
            eComp SSet.{u} x y z ▷ ((z ⟶[SSet.{u}] d) ⊗ M.obj) ≫
            (α_ (x ⟶[SSet.{u}] z) (z ⟶[SSet.{u}] d) M.obj).inv ≫
            fst ((x ⟶[SSet.{u}] z) ⊗ (z ⟶[SSet.{u}] d)) M.obj =
            proj ≫ (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (z ⟶[SSet.{u}] d)).inv ≫
              eComp SSet.{u} x y z ▷ (z ⟶[SSet.{u}] d) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, whiskerRight_fst, associator_inv_fst_fst]
            rw [← Category.assoc _ _ (eComp SSet.{u} x y z),
              ← Category.assoc _ _ (eComp SSet.{u} x y z),
              ← Category.assoc _ _ (eComp SSet.{u} x y z)]
            congr 1
          · simp [proj]
        have hR : (x ⟶[SSet.{u}] y) ◁ ((α_ (y ⟶[SSet.{u}] z) (z ⟶[SSet.{u}] d) M.obj).inv ≫
              eComp SSet.{u} y z d ▷ M.obj) ≫
            (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] d) M.obj).inv ≫
            fst ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] d)) M.obj =
            proj ≫ (x ⟶[SSet.{u}] y) ◁ eComp SSet.{u} y z d := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [proj]
          · have h_eq : snd (x ⟶[SSet.{u}] y) ((y ⟶[SSet.{u}] z) ⊗ (z ⟶[SSet.{u}] d) ⊗ M.obj) ≫
                (α_ (y ⟶[SSet.{u}] z) (z ⟶[SSet.{u}] d) M.obj).inv ≫
                fst ((y ⟶[SSet.{u}] z) ⊗ (z ⟶[SSet.{u}] d)) M.obj =
                proj ≫ snd (x ⟶[SSet.{u}] y) ((y ⟶[SSet.{u}] z) ⊗ (z ⟶[SSet.{u}] d)) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [proj]
            simpa only [Category.assoc, associator_inv_fst_snd, whiskerLeft_snd_assoc,
              whiskerRight_fst, whiskerLeft_snd] using congrArg (· ≫ eComp SSet.{u} y z d) h_eq
        have hL'' : (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) ((z ⟶[SSet.{u}] d) ⊗ M.obj)).inv ≫
            eComp SSet.{u} x y z ▷ ((z ⟶[SSet.{u}] d) ⊗ M.obj) ≫
            (α_ (x ⟶[SSet.{u}] z) (z ⟶[SSet.{u}] d) M.obj).inv ≫
            fst ((x ⟶[SSet.{u}] z) ⊗ (z ⟶[SSet.{u}] d)) M.obj ≫ eComp SSet.{u} x z d =
            proj ≫ ((α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (z ⟶[SSet.{u}] d)).inv ≫
              eComp SSet.{u} x y z ▷ (z ⟶[SSet.{u}] d) ≫ eComp SSet.{u} x z d) := by
          have := congrArg (· ≫ eComp SSet.{u} x z d) hL
          simpa only [Category.assoc] using this
        have hR'' : (x ⟶[SSet.{u}] y) ◁ ((α_ (y ⟶[SSet.{u}] z) (z ⟶[SSet.{u}] d) M.obj).inv ≫
              eComp SSet.{u} y z d ▷ M.obj) ≫
            (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] d) M.obj).inv ≫
            fst ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] d)) M.obj ≫ eComp SSet.{u} x y d =
            proj ≫ ((x ⟶[SSet.{u}] y) ◁ eComp SSet.{u} y z d ≫ eComp SSet.{u} x y d) := by
          have := congrArg (· ≫ eComp SSet.{u} x y d) hR
          simpa only [Category.assoc] using this
        simp only [Category.assoc, whiskerRight_fst]
        rw [hL'', hR'', e_assoc SSet.{u} x y z d]
      · simp)

/-- The free marked simplicial presheaf diagram generated by `M` at `d : D`, whose value at
`x` is `Hom_D(x, d)♯ ⊗ M`. -/
@[expose] def freeMarkedDiagram {D : SmallSimplicialCategory.{u}} (d : D) (M : MarkedSSet.{u}) :
    MarkedSimplicialPresheafDiagram D where
  diagram := ⟨freeMarkedPresheaf d M⟩
  marked x := (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] d) ⊗ M).marked
  const_mem x := (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] d) ⊗ M).const_mem
  action_mem {x y} g {e} he := by
    rw [SimplicialPresheaf.translateSimplex_eq]
    change (lift g e ≫ (freeMarkedPresheaf d M).action x y) ∈ _
    unfold freeMarkedPresheaf
    rw [SimplicialPresheaf.ofAction_action]
    refine ⟨trivial, ?_⟩
    change ((lift g e ≫ (α_ _ _ _).inv) ≫ eComp SSet.{u} x y d ▷ M.obj) ≫ snd _ _ ∈ M.marked
    simp only [Category.assoc, whiskerRight_snd, associator_inv_snd]
    exact he.2

/-- The action of `freeMarkedDiagram d M` is composition on the first factor. -/
theorem freeMarkedDiagram_action {D : SmallSimplicialCategory.{u}} (d : D) (M : MarkedSSet.{u})
    (x y : D) :
    (freeMarkedDiagram d M).diagram.presheaf.action x y =
      (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] d) M.obj).inv ≫ (eComp SSet.{u} x y d ▷ M.obj) := by
  change (freeMarkedPresheaf d M).action x y = _
  unfold freeMarkedPresheaf
  exact SimplicialPresheaf.ofAction_action _ _ _ _ x y

/-- The value of `freeMarkedDiagram d M` at `x` is literally `(x ⟶ d)♯ ⊗ M`. -/
theorem freeMarkedDiagram_value {D : SmallSimplicialCategory.{u}} (d : D) (M : MarkedSSet.{u})
    (x : D) :
    (freeMarkedDiagram d M).value x = MarkedSSet.sharp.obj (x ⟶[SSet.{u}] d) ⊗ M := by
  rfl

/-- Functoriality of `freeMarkedDiagram d` on marked maps. -/
def freeMarkedDiagramMap {D : SmallSimplicialCategory.{u}} (d : D) {M N : MarkedSSet.{u}}
    (f : M ⟶ N) : freeMarkedDiagram d M ⟶ freeMarkedDiagram d N where
  hom := SimplicialPresheaf.Transformation.ofAction
    (P := (freeMarkedDiagram d M).diagram.presheaf)
    (Q := (freeMarkedDiagram d N).diagram.presheaf)
    (fun x ↦ (x ⟶[SSet.{u}] d) ◁ f.hom)
    (fun x y ↦ by
      rw [freeMarkedDiagram_action, freeMarkedDiagram_action, Category.assoc,
        ← whisker_exchange, ← associator_inv_naturality_right_assoc])
  map_mem := fun x e he ↦ by
    change e ≫ SimplicialPresheaf.Transformation.mapValue _ x ∈ _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    exact (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] d) ◁ f).map_mem he

/-- The free marked diagram functor at `d : D`. -/
@[expose] def freeMarkedDiagramFunctor {D : SmallSimplicialCategory.{u}} (d : D) :
    MarkedSSet.{u} ⥤ MarkedSimplicialPresheafDiagram D where
  obj := freeMarkedDiagram d
  map := freeMarkedDiagramMap d
  map_id M := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheaf.Transformation.mapValue (freeMarkedDiagramMap d (𝟙 M)).hom x =
      SimplicialPresheafDiagram.component (𝟙 _) x
    dsimp only [freeMarkedDiagramMap]
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheafDiagram.component_id]
    change (x ⟶[SSet.{u}] d) ◁ 𝟙 M.obj = 𝟙 ((x ⟶[SSet.{u}] d) ⊗ M.obj)
    rw [whiskerLeft_id]
  map_comp f g := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheaf.Transformation.mapValue (freeMarkedDiagramMap d (f ≫ g)).hom x =
      SimplicialPresheafDiagram.component ((freeMarkedDiagramMap d f).hom ≫ (freeMarkedDiagramMap d g).hom) x
    rw [SimplicialPresheafDiagram.component_comp]
    change SimplicialPresheaf.Transformation.mapValue (freeMarkedDiagramMap d (f ≫ g)).hom x =
      SimplicialPresheaf.Transformation.mapValue (freeMarkedDiagramMap d f).hom x ≫
      SimplicialPresheaf.Transformation.mapValue (freeMarkedDiagramMap d g).hom x
    dsimp only [freeMarkedDiagramMap]
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheaf.Transformation.mapValue_ofAction]
    change (x ⟶[SSet.{u}] d) ◁ (f.hom ≫ g.hom) = _
    rw [whiskerLeft_comp]

/-- The unit of the free marked diagram adjunction at `d : D`. -/
def freeMarkedDiagramUnit {D : SmallSimplicialCategory.{u}} (d : D) (M : MarkedSSet.{u}) :
    M ⟶ (freeMarkedDiagram d M).value d :=
  lift ((isTerminalTensorUnit.isTerminalObj MarkedSSet.sharp).from M ≫
    MarkedSSet.sharp.map (eId SSet.{u} d)) (𝟙 M)

private def freeMarkedDiagramDesc {D : SmallSimplicialCategory.{u}} (d : D)
    {M : MarkedSSet.{u}} {G : MarkedSimplicialPresheafDiagram D}
    (f : M ⟶ (MarkedSimplicialPresheafDiagram.evaluateAt d).obj G) :
    freeMarkedDiagram d M ⟶ G where
  hom := SimplicialPresheaf.Transformation.ofAction
    (P := (freeMarkedDiagram d M).diagram.presheaf) (Q := G.diagram.presheaf)
    (fun x ↦ (x ⟶[SSet.{u}] d) ◁ f.hom ≫ G.diagram.presheaf.action x d)
    (fun x y ↦ by
      rw [freeMarkedDiagram_action, Category.assoc]
      rw [← Category.assoc (eComp SSet.{u} x y d ▷ M.obj),
        ← whisker_exchange (eComp SSet.{u} x y d) f.hom, Category.assoc,
        ← associator_inv_naturality_right_assoc]
      change (x ⟶[SSet.{u}] y) ◁ (y ⟶[SSet.{u}] d) ◁ f.hom ≫
        (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] d) (G.diagram.presheaf.value d)).inv ≫
        eComp SSet.{u} x y d ▷ G.diagram.presheaf.value d ≫ G.diagram.presheaf.action x d = _
      rw [G.diagram.presheaf.action_comp, whiskerLeft_comp, Category.assoc])
  map_mem := fun x e he ↦ by
    change e ≫ SimplicialPresheaf.Transformation.mapValue _ x ∈ G.marked x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    exact ((MarkedSSet.sharp.obj (x ⟶[SSet.{u}] d) ◁ f) ≫ G.action x d).map_mem he

private theorem freeMarkedDiagramDesc_component {D : SmallSimplicialCategory.{u}} (d : D)
    {M : MarkedSSet.{u}} {G : MarkedSimplicialPresheafDiagram D}
    (f : M ⟶ (MarkedSimplicialPresheafDiagram.evaluateAt d).obj G) (x : D) :
    SimplicialPresheafDiagram.component (freeMarkedDiagramDesc d f).hom x =
      (x ⟶[SSet.{u}] d) ◁ f.hom ≫ G.diagram.presheaf.action x d := by
  dsimp only [freeMarkedDiagramDesc]
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

/-- The free marked diagram at `d` is left adjoint to evaluation at `d`. -/
def freeMarkedDiagramAdjunction {D : SmallSimplicialCategory.{u}} (d : D) :
    freeMarkedDiagramFunctor d ⊣ MarkedSimplicialPresheafDiagram.evaluateAt d :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M G ↦
        { toFun := fun a ↦
            freeMarkedDiagramUnit d M ≫ MarkedSimplicialPresheafDiagram.component a d
          invFun := freeMarkedDiagramDesc d
          left_inv := fun a ↦ by
            apply MarkedSimplicialPresheafDiagram.Hom.ext
            apply SimplicialPresheafDiagram.hom_ext
            intro x
            rw [freeMarkedDiagramDesc_component]
            have hnat := SimplicialPresheaf.Transformation.action_naturality a.hom x d
            change (x ⟶[SSet.{u}] d) ◁
                ((freeMarkedDiagramUnit d M).hom ≫ SimplicialPresheafDiagram.component a.hom d) ≫
                G.diagram.presheaf.action x d = _
            rw [whiskerLeft_comp, Category.assoc, ← hnat, ← Category.assoc]
            change ((x ⟶[SSet.{u}] d) ◁ (freeMarkedDiagramUnit d M).hom ≫
                (freeMarkedDiagram d M).diagram.presheaf.action x d) ≫
                SimplicialPresheafDiagram.component a.hom x = _
            rw [freeMarkedDiagram_action]
            suffices h : (x ⟶[SSet.{u}] d) ◁ (freeMarkedDiagramUnit d M).hom ≫
                (α_ (x ⟶[SSet.{u}] d) (d ⟶[SSet.{u}] d) M.obj).inv ≫
                eComp SSet.{u} x d d ▷ M.obj = 𝟙 _ by
              rw [h, Category.id_comp]
            have hcomp : (x ⟶[SSet.{u}] d) ◁ (freeMarkedDiagramUnit d M).hom ≫
                (α_ (x ⟶[SSet.{u}] d) (d ⟶[SSet.{u}] d) M.obj).inv =
                ((ρ_ (x ⟶[SSet.{u}] d)).inv ≫ (x ⟶[SSet.{u}] d) ◁ eId SSet.{u} d) ▷ M.obj := by
              have hu : (freeMarkedDiagramUnit d M).hom =
                  lift (isTerminalTensorUnit.from M.obj ≫ eId SSet.{u} d) (𝟙 M.obj) := by
                apply CartesianMonoidalCategory.hom_ext
                · simp only [freeMarkedDiagramUnit, lift_fst]
                  change ((isTerminalTensorUnit.isTerminalObj MarkedSSet.sharp).from M).hom ≫
                      eId SSet.{u} d = _
                  exact congrArg (· ≫ eId SSet.{u} d) (isTerminalTensorUnit.hom_ext _ _)
                · simp [freeMarkedDiagramUnit]
              rw [hu]
              apply CartesianMonoidalCategory.hom_ext
              · apply CartesianMonoidalCategory.hom_ext
                · simp only [Category.assoc, associator_inv_fst_fst, whiskerRight_fst]
                  exact whiskerLeft_fst _ _
                · simp only [Category.assoc, associator_inv_fst_snd, whiskerLeft_snd,
                    whiskerRight_fst]
                  change snd _ _ ≫ (isTerminalTensorUnit.from M.obj ≫ eId SSet.{u} d) =
                    fst _ _ ≫ ((ρ_ (x ⟶[SSet.{u}] d)).inv ≫ snd _ _) ≫ eId SSet.{u} d
                  rw [← Category.assoc, ← Category.assoc]
                  exact congrArg (· ≫ eId SSet.{u} d) (isTerminalTensorUnit.hom_ext _ _)
              · simp only [Category.assoc, associator_inv_snd, whiskerRight_snd]
                rw [← Category.assoc, whiskerLeft_snd, Category.assoc, lift_snd, Category.comp_id]
            rw [← Category.assoc, hcomp, ← comp_whiskerRight, Category.assoc, e_comp_id,
              id_whiskerRight]
          right_inv := fun f ↦ by
            apply MarkedSSet.hom_ext
            change (freeMarkedDiagramUnit d M).hom ≫
              SimplicialPresheafDiagram.component (freeMarkedDiagramDesc d f).hom d = f.hom
            rw [freeMarkedDiagramDesc_component, ← Category.assoc]
            have hu : (freeMarkedDiagramUnit d M).hom =
                lift (isTerminalTensorUnit.from M.obj ≫ eId SSet.{u} d) (𝟙 M.obj) := by
              apply CartesianMonoidalCategory.hom_ext
              · simp only [freeMarkedDiagramUnit, lift_fst]
                exact congrArg (· ≫ eId SSet.{u} d) (isTerminalTensorUnit.hom_ext _ _)
              · simp [freeMarkedDiagramUnit]
            have h1 : (freeMarkedDiagramUnit d M).hom ≫ ((d ⟶[SSet.{u}] d) ◁ f.hom) =
                f.hom ≫ (λ_ (G.diagram.presheaf.value d)).inv ≫
                  eId SSet.{u} d ▷ G.diagram.presheaf.value d := by
              rw [hu]
              apply CartesianMonoidalCategory.hom_ext
              · simp only [Category.assoc, whiskerLeft_fst, lift_fst]
                change (isTerminalTensorUnit.from M.obj ≫ eId SSet.{u} d) =
                  f.hom ≫ ((λ_ (G.diagram.presheaf.value d)).inv ≫ fst _ _) ≫ eId SSet.{u} d
                rw [← Category.assoc, ← Category.assoc]
                exact congrArg (· ≫ eId SSet.{u} d) (isTerminalTensorUnit.hom_ext _ _)
              · change f.hom = f.hom ≫ (λ_ (G.diagram.presheaf.value d)).inv ≫
                    eId SSet.{u} d ▷ G.diagram.presheaf.value d ≫
                    snd (d ⟶[SSet.{u}] d) (G.diagram.presheaf.value d)
                rw [whiskerRight_snd]
                change f.hom = f.hom ≫ (λ_ (G.diagram.presheaf.value d)).inv ≫
                    (λ_ (G.diagram.presheaf.value d)).hom
                rw [Iso.inv_hom_id, Category.comp_id]
            rw [h1, Category.assoc, Category.assoc, G.diagram.presheaf.action_id]
            exact Category.comp_id _ }
      homEquiv_naturality_left_symm := fun {M N G} g f ↦ by
        apply MarkedSimplicialPresheafDiagram.Hom.ext
        apply SimplicialPresheafDiagram.hom_ext
        intro x
        change SimplicialPresheafDiagram.component (freeMarkedDiagramDesc d (g ≫ f)).hom x =
          SimplicialPresheafDiagram.component ((freeMarkedDiagramMap d g).hom ≫ (freeMarkedDiagramDesc d f).hom) x
        rw [SimplicialPresheafDiagram.component_comp, freeMarkedDiagramDesc_component,
          freeMarkedDiagramDesc_component]
        have hm : SimplicialPresheafDiagram.component (freeMarkedDiagramMap d g).hom x =
            (x ⟶[SSet.{u}] d) ◁ g.hom := by
          dsimp only [freeMarkedDiagramMap]
          exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
        rw [hm, ← Category.assoc, ← whiskerLeft_comp]
        rfl
      homEquiv_naturality_right := fun {M G H} a b ↦ by
        change freeMarkedDiagramUnit d M ≫
            MarkedSimplicialPresheafDiagram.component (a ≫ b) d =
          (freeMarkedDiagramUnit d M ≫ MarkedSimplicialPresheafDiagram.component a d) ≫
            MarkedSimplicialPresheafDiagram.component b d
        rw [Category.assoc]
        exact congrArg (freeMarkedDiagramUnit d M ≫ ·)
          ((MarkedSimplicialPresheafDiagram.evaluateAt d).map_comp a b) }

private theorem restrict_component_eqToHom {C D : SmallSimplicialCategory.{u}}
    (r : C ⟶ D) {F G : MarkedSimplicialPresheafDiagram D} (a : F ⟶ G) (x : C) :
    MarkedSimplicialPresheafDiagram.component
        ((MarkedSimplicialPresheafDiagram.restrict r).map a) x ≫
      eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r G x) =
    eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r F x) ≫
      MarkedSimplicialPresheafDiagram.component a (r.obj x) := by
  apply MarkedSSet.hom_ext
  change (MarkedSimplicialPresheafDiagram.component
      ((MarkedSimplicialPresheafDiagram.restrict r).map a) x).hom ≫
      MarkedSSet.forget.map (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r G x)) =
    MarkedSSet.forget.map (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r F x)) ≫
      (MarkedSimplicialPresheafDiagram.component a (r.obj x)).hom
  rw [eqToHom_map, eqToHom_map, eqToHom_refl, eqToHom_refl]
  change (MarkedSimplicialPresheafDiagram.component
      ((MarkedSimplicialPresheafDiagram.restrict r).map a) x).hom ≫ 𝟙 _ =
    𝟙 _ ≫ (MarkedSimplicialPresheafDiagram.component a (r.obj x)).hom
  rw [Category.comp_id, Category.id_comp, MarkedSimplicialPresheafDiagram.component_hom,
    MarkedSimplicialPresheafDiagram.component_hom]
  exact SimplicialPresheafDiagram.restrict_component r a.hom x

private def pointExtendAdjunction {D : SmallSimplicialCategory.{u}}
    (i : coherentRealization.obj (straighteningBasePoint : SSet.{u}) ⟶ D) :
    markedPointConstantFunctor ⋙ MarkedSimplicialPresheafDiagram.extend i ⊣
      MarkedSimplicialPresheafDiagram.evaluateAt (i.obj b₀) :=
  let adj₁ := pointConstantAdjunction.{u}
  let adj₂ := MarkedSimplicialPresheafDiagram.extendAdjunction i
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M G ↦
        { toFun := fun a ↦
            adj₁.homEquiv M ((MarkedSimplicialPresheafDiagram.restrict i).obj G)
              (adj₂.homEquiv (markedPointConstantFunctor.obj M) G a) ≫
              eqToHom (MarkedSimplicialPresheafDiagram.restrict_value i G b₀)
          invFun := fun f ↦
            (adj₂.homEquiv (markedPointConstantFunctor.obj M) G).symm
              ((adj₁.homEquiv M ((MarkedSimplicialPresheafDiagram.restrict i).obj G)).symm
                (f ≫ eqToHom (MarkedSimplicialPresheafDiagram.restrict_value i G b₀).symm))
          left_inv := fun a ↦ by
            simp only [eqToHom_refl, Category.comp_id, Equiv.symm_apply_apply]
          right_inv := fun f ↦ by
            simp only [Equiv.apply_symm_apply, eqToHom_refl, Category.comp_id] }
      homEquiv_naturality_left_symm := fun {M N G} g f ↦ by
        change (adj₂.homEquiv _ G).symm ((adj₁.homEquiv M _).symm ((g ≫ f) ≫ _)) =
          (MarkedSimplicialPresheafDiagram.extend i).map (markedPointConstantFunctor.map g) ≫
            (adj₂.homEquiv _ G).symm ((adj₁.homEquiv N _).symm (f ≫ _))
        rw [Category.assoc, adj₁.homEquiv_naturality_left_symm, adj₂.homEquiv_naturality_left_symm]
      homEquiv_naturality_right := fun {M G H} a b ↦ by
        change adj₁.homEquiv M _ (adj₂.homEquiv _ H (a ≫ b)) ≫ _ =
          (adj₁.homEquiv M _ (adj₂.homEquiv _ G a) ≫ _) ≫
            MarkedSimplicialPresheafDiagram.component b (i.obj b₀)
        rw [adj₂.homEquiv_naturality_right, adj₁.homEquiv_naturality_right, Category.assoc,
          Category.assoc]
        exact congrArg (adj₁.homEquiv M _ (adj₂.homEquiv _ G a) ≫ ·)
          (restrict_component_eqToHom i b b₀) }

private theorem pointExtendAdjunction_homEquiv_hom {D : SmallSimplicialCategory.{u}}
    (i : coherentRealization.obj (straighteningBasePoint : SSet.{u}) ⟶ D)
    (M : MarkedSSet.{u}) (G : MarkedSimplicialPresheafDiagram D)
    (a : (markedPointConstantFunctor ⋙ MarkedSimplicialPresheafDiagram.extend i).obj M ⟶ G) :
    ((pointExtendAdjunction i).homEquiv M G a).hom =
      SimplicialPresheafDiagram.component
        (((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv
          (markedPointConstantFunctor.obj M) G a).hom) b₀ := by
  let b := (MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv
    (markedPointConstantFunctor.obj M) G a
  have h : (pointExtendAdjunction i).homEquiv M G a =
      pointConstantAdjunction.homEquiv M ((MarkedSimplicialPresheafDiagram.restrict i).obj G) b ≫
        eqToHom (MarkedSimplicialPresheafDiagram.restrict_value i G b₀) := by
    simp only [pointExtendAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  rw [h]
  change (pointConstantAdjunction.homEquiv M ((MarkedSimplicialPresheafDiagram.restrict i).obj G) b).hom ≫
      MarkedSSet.forget.map (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value i G b₀)) = _
  rw [eqToHom_map, eqToHom_refl]
  change (pointConstantAdjunction.homEquiv M ((MarkedSimplicialPresheafDiagram.restrict i).obj G) b).hom ≫ 𝟙 _ = _
  rw [Category.comp_id, Adjunction.homEquiv_unit]
  have hunit : pointConstantAdjunction.{u}.unit.app M = 𝟙 M := by
    have hc : pointEvaluationAdjunction.{u}.counit.app M = 𝟙 M :=
      MarkedSSet.hom_ext
        ((MarkedSimplicialPresheafDiagram.component_hom _ _).trans
          (SimplicialPresheafDiagram.component_id _ _))
    have hmul : pointConstantAdjunction.{u}.unit.app M ≫
        pointEvaluationAdjunction.{u}.counit.app M = 𝟙 M :=
      pointEvaluationEquivalence.{u}.counitIso.inv_hom_id_app M
    rw [hc] at hmul
    exact (Category.comp_id _).symm.trans hmul
  rw [hunit, Category.id_comp]
  rfl

/-- Enriched left Kan extension of a constant diagram on `ℭ[Δ⁰]` along `i : ℭ[Δ⁰] ⟶ D` is naturally
isomorphic to the free marked diagram at `i.obj b₀`. -/
def extendConstantIso {D : SmallSimplicialCategory.{u}}
    (i : coherentRealization.obj (straighteningBasePoint : SSet.{u}) ⟶ D) :
    markedPointConstantFunctor ⋙ MarkedSimplicialPresheafDiagram.extend i ≅
      freeMarkedDiagramFunctor (i.obj b₀) :=
  (pointExtendAdjunction i).leftAdjointUniq (freeMarkedDiagramAdjunction (i.obj b₀))

/-- Evaluating the unit of `freeMarkedDiagramAdjunction` at `d`: if `Hom_D(d, d)` is terminal
(subsingleton in every degree), then `freeMarkedDiagramUnit d M` is an isomorphism. -/
theorem isIso_freeMarkedDiagramUnit {D : SmallSimplicialCategory.{u}} (d : D)
    (hEnd : ∀ n : SimplexCategoryᵒᵖ, Subsingleton ((d ⟶[SSet.{u}] d).obj n))
    (M : MarkedSSet.{u}) :
    IsIso (freeMarkedDiagramUnit d M) := by
  let inv : (freeMarkedDiagram d M).value d ⟶ M :=
    snd (MarkedSSet.sharp.obj (d ⟶[SSet.{u}] d)) M
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · exact lift_snd _ _
  · apply MarkedSSet.hom_ext
    change (inv ≫ freeMarkedDiagramUnit d M).hom = 𝟙 ((d ⟶[SSet.{u}] d) ⊗ M.obj)
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro x
      exact (hEnd n).elim _ _
    · have h := lift_snd ((isTerminalTensorUnit.isTerminalObj MarkedSSet.sharp).from M ≫
          MarkedSSet.sharp.map (eId SSet.{u} d)) (𝟙 M)
      exact congrArg MarkedSSet.Hom.hom (by
        change inv ≫ freeMarkedDiagramUnit d M ≫ snd (MarkedSSet.sharp.obj (d ⟶[SSet.{u}] d)) M =
          snd (MarkedSSet.sharp.obj (d ⟶[SSet.{u}] d)) M
        change inv ≫ _ = inv
        rw [show freeMarkedDiagramUnit d M ≫ snd (MarkedSSet.sharp.obj (d ⟶[SSet.{u}] d)) M = 𝟙 M from h,
          Category.comp_id])

/-- For a vertex inclusion `s : Δ[0] ⟶ S` into a base whose coherent realization has subsingleton
endomorphisms at `vertexLabel (𝟙 _) s`, the fiber comparison `ψ_s^{s_! M}` is an isomorphism. -/
theorem isIso_markedStraighteningFiberComparison_vertexInclusion
    {S : SSet.{u}} (s : (Δ[0] : SSet.{u}) ⟶ S) [Mono s]
    (hEnd : ∀ n : SimplexCategoryᵒᵖ,
      Subsingleton ((vertexLabel (𝟙 (coherentRealization.obj S)) s ⟶[SSet.{u}]
        vertexLabel (𝟙 (coherentRealization.obj S)) s).obj n))
    (M : MarkedSSet.{u}) :
    IsIso (markedStraighteningFiberComparison (𝟙 (coherentRealization.obj S)) s
      ((markedVertexInclusion s).obj M)) := by
  let φ := 𝟙 (coherentRealization.obj S)
  let adj := pointExtendRightAdjunction φ s
  let adj' := freeMarkedDiagramAdjunction (vertexLabel φ s)
  have hUnit : IsIso (adj.unit.app (markedPointStraighteningFunctor.obj M)) := by
    let e := adj.leftAdjointUniq adj'
    have hEq : adj.unit.app (markedPointStraighteningFunctor.obj M) =
        adj'.unit.app (markedPointStraighteningFunctor.obj M) ≫
          (MarkedSimplicialPresheafDiagram.evaluateAt (vertexLabel φ s)).map
            (e.inv.app (markedPointStraighteningFunctor.obj M)) := by
      have hu := Adjunction.unit_leftAdjointUniq_hom_app adj' adj
        (markedPointStraighteningFunctor.obj M)
      rw [← Adjunction.leftAdjointUniq_inv_app adj adj'] at hu
      exact hu.symm
    rw [hEq]
    have h1 : IsIso (adj'.unit.app (markedPointStraighteningFunctor.obj M)) := by
      have hId : adj'.unit.app (markedPointStraighteningFunctor.obj M) =
          freeMarkedDiagramUnit (vertexLabel φ s) (markedPointStraighteningFunctor.obj M) := by
        change freeMarkedDiagramUnit (vertexLabel φ s) (markedPointStraighteningFunctor.obj M) ≫
          (MarkedSimplicialPresheafDiagram.evaluateAt (vertexLabel φ s)).map (𝟙 _) = _
        rw [(MarkedSimplicialPresheafDiagram.evaluateAt (vertexLabel φ s)).map_id]
        exact Category.comp_id _
      rw [hId]
      exact isIso_freeMarkedDiagramUnit (vertexLabel φ s) hEnd _
    infer_instance
  have hEta : IsIso ((markedVertexAdjunction s).unit.app M) := by
    refine ⟨⟨pullback.fst ((markedVertexInclusion s).obj M).hom (MarkedSSet.sharp.map s), ?_, ?_⟩⟩
    · change pullback.lift (𝟙 M) _ _ ≫ pullback.fst _ _ = 𝟙 M
      exact pullback.lift_fst _ _ _
    · apply pullback.hom_ext
      · change pullback.fst _ _ ≫ pullback.lift (𝟙 M) _ _ ≫ pullback.fst _ _ =
          𝟙 _ ≫ pullback.fst _ _
        rw [pullback.lift_fst, Category.comp_id, Category.id_comp]
      · exact MarkedSSet.isTerminalSharpPoint.hom_ext _ _
  have hComp : markedPointStraighteningFunctor.map ((markedVertexAdjunction s).unit.app M) ≫
      markedStraighteningFiberComparison φ s ((markedVertexInclusion s).obj M) =
      adj.unit.app (markedPointStraighteningFunctor.obj M) ≫
        (MarkedSimplicialPresheafDiagram.evaluateAt (vertexLabel φ s)).map
          ((markedStraighteningVertexIso φ s).inv.app M) := by
    unfold markedStraighteningFiberComparison
    change markedPointStraighteningFunctor.map ((markedVertexAdjunction s).unit.app M) ≫
        adj.homEquiv _ _ _ = _
    rw [← adj.homEquiv_naturality_left, Adjunction.homEquiv_unit]
    have hdiag : (markedPointConstantFunctor ⋙
        MarkedSimplicialPresheafDiagram.extend (coherentRealization.map s ≫ φ)).map
          (markedPointStraighteningFunctor.map ((markedVertexAdjunction s).unit.app M)) ≫
        (markedStraighteningVertexIso φ s).inv.app
          ((markedVertexFiber s).obj ((markedVertexInclusion s).obj M)) ≫
        (coherentMarkedStraighteningFunctor φ).map
          ((markedVertexAdjunction s).counit.app ((markedVertexInclusion s).obj M)) =
        (markedStraighteningVertexIso φ s).inv.app M := by
      rw [← Category.assoc]
      have hnat := (markedStraighteningVertexIso φ s).inv.naturality
        ((markedVertexAdjunction s).unit.app M)
      have hnat' : (markedPointConstantFunctor ⋙
          MarkedSimplicialPresheafDiagram.extend (coherentRealization.map s ≫ φ)).map
            (markedPointStraighteningFunctor.map ((markedVertexAdjunction s).unit.app M)) ≫
          (markedStraighteningVertexIso φ s).inv.app
            ((markedVertexFiber s).obj ((markedVertexInclusion s).obj M)) =
          (markedStraighteningVertexIso φ s).inv.app M ≫
            (coherentMarkedStraighteningFunctor φ).map
              ((markedVertexInclusion s).map ((markedVertexAdjunction s).unit.app M)) := hnat
      rw [hnat', Category.assoc, ← (coherentMarkedStraighteningFunctor φ).map_comp,
        (markedVertexAdjunction s).left_triangle_components M,
        (coherentMarkedStraighteningFunctor φ).map_id]
      exact Category.comp_id _
    exact congrArg (adj.unit.app (markedPointStraighteningFunctor.obj M) ≫ ·)
      (congrArg (MarkedSimplicialPresheafDiagram.evaluateAt (vertexLabel φ s)).map hdiag)
  have hIsoComp : IsIso (markedPointStraighteningFunctor.map ((markedVertexAdjunction s).unit.app M) ≫
      markedStraighteningFiberComparison φ s ((markedVertexInclusion s).obj M)) := by
    rw [hComp]
    infer_instance
  exact IsIso.of_isIso_comp_left
    (markedPointStraighteningFunctor.map ((markedVertexAdjunction s).unit.app M)) _

/-- Given `i : B ⟶ D` and `d : D` such that `Hom_D(d, i.obj x)` is empty for all `x : B`,
the value of `(extend i).obj F` at `d` is initial in `MarkedSSet`. -/
def isInitial_extend_value_of_isEmpty {B D : SmallSimplicialCategory.{u}}
    (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram B) (d : D)
    (hEmpty : ∀ (x : B) (k : SimplexCategoryᵒᵖ), IsEmpty ((d ⟶[SSet.{u}] i.obj x).obj k)) :
    IsInitial (((MarkedSimplicialPresheafDiagram.extend i).obj F).value d) := by
  have hEmpObj : ∀ k : SimplexCategoryᵒᵖ,
      IsEmpty ((((MarkedSimplicialPresheafDiagram.extend i).obj F).value d).obj.obj k) := by
    intro k
    refine ⟨fun z ↦ ?_⟩
    change SimplicialPresheafDiagram.Coend i F.diagram.presheaf d k at z
    exact Quot.inductionOn z fun ⟨x, h, _⟩ ↦ (hEmpty x k).false h
  refine IsInitial.ofUniqueHom
    (fun Y ↦ ⟨{ app := fun k ↦ ↾fun z ↦ (hEmpObj k).elim z
                naturality := fun _ _ _ ↦ by
                  apply ConcreteCategory.hom_ext; intro z; exact (hEmpObj _).elim z },
      fun {e} _ ↦ ((hEmpObj (op ⦋1⦌)).elim (SSet.yonedaEquiv e))⟩)
    (fun Y f ↦ by
      apply MarkedSSet.hom_ext
      apply SSet.hom_ext
      intro k
      apply ConcreteCategory.hom_ext
      intro z
      exact (hEmpObj k).elim z)

private theorem marked_eqToHom_mem {B : SmallSimplicialCategory.{u}}
    (F : MarkedSimplicialPresheafDiagram B) {x y : B} (h : x = y)
    {e : (Δ[1] : SSet.{u}) ⟶ F.diagram.presheaf.value x} (he : e ∈ F.marked x) :
    e ≫ eqToHom (congrArg F.diagram.presheaf.value h) ∈ F.marked y := by
  subst h
  simpa using he

private theorem presheaf_action_eqToHom {B : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf B) {x x' y y' : B} (hx : x = x') (hy : y = y') :
    P.action x y ≫ eqToHom (congrArg P.value hx) =
      ((x ⟶[SSet.{u}] y) ◁ eqToHom (congrArg P.value hy)) ≫
        eqToHom (congrArg₂ (fun (a b : B) ↦ (a ⟶[SSet.{u}] b)) hx hy) ▷ P.value y' ≫
          P.action x' y' := by
  subst hx; subst hy; simp

/-- If `i ≫ r = 𝟙 B`, then `F` maps isomorphically into `(restrict i).obj ((restrict r).obj F)`. -/
def restrictRetractIso {B D : SmallSimplicialCategory.{u}}
    (i : B ⟶ D) (r : D ⟶ B) (hir : i ≫ r = 𝟙 B)
    (F : MarkedSimplicialPresheafDiagram B) :
    F ≅ (MarkedSimplicialPresheafDiagram.restrict i).obj
      ((MarkedSimplicialPresheafDiagram.restrict r).obj F) := by
  have hobj (x : B) : x = r.obj (i.obj x) :=
    (congrArg (fun k : B ⟶ B ↦ k.obj x) hir).symm
  have hmap (x y : B) :
      (i.map x y ≫ r.map (i.obj x) (i.obj y)) =
        eqToHom (congrArg₂ (fun (a b : B) ↦ (a ⟶[SSet.{u}] b)) (hobj x) (hobj y)) := by
    have h := enrichedFunctor_map_eq_id hir x y
    have h' := congrArg (· ≫ eqToHom (congrArg₂ (fun (a b : B) ↦ (a ⟶[SSet.{u}] b)) (hobj x) (hobj y))) h
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp] at h'
    exact h'
  have hact (x y : B) :
      F.diagram.presheaf.action x y ≫ eqToHom (congrArg F.diagram.presheaf.value (hobj x)) =
        ((x ⟶[SSet.{u}] y) ◁ eqToHom (congrArg F.diagram.presheaf.value (hobj y))) ≫
          ((SimplicialPresheafDiagram.restrict i).obj
            ((SimplicialPresheafDiagram.restrict r).obj F.diagram)).presheaf.action x y := by
    rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction,
      SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction]
    change _ = _ ≫ i.map x y ▷ F.diagram.presheaf.value (r.obj (i.obj y)) ≫
      r.map (i.obj x) (i.obj y) ▷ F.diagram.presheaf.value (r.obj (i.obj y)) ≫
      F.diagram.presheaf.action (r.obj (i.obj x)) (r.obj (i.obj y))
    rw [← comp_whiskerRight_assoc, hmap x y]
    exact presheaf_action_eqToHom F.diagram.presheaf (hobj x) (hobj y)
  have hactInv (x y : B) :
      ((SimplicialPresheafDiagram.restrict i).obj
          ((SimplicialPresheafDiagram.restrict r).obj F.diagram)).presheaf.action x y ≫
        eqToHom (congrArg F.diagram.presheaf.value (hobj x).symm) =
        ((x ⟶[SSet.{u}] y) ◁ eqToHom (congrArg F.diagram.presheaf.value (hobj y).symm)) ≫
          F.diagram.presheaf.action x y := by
    have h := congrArg (fun k ↦ ((x ⟶[SSet.{u}] y) ◁
      eqToHom (congrArg F.diagram.presheaf.value (hobj y).symm)) ≫ k ≫
      eqToHom (congrArg F.diagram.presheaf.value (hobj x).symm)) (hact x y)
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      ← whiskerLeft_comp_assoc, whiskerLeft_id, Category.id_comp] at h
    exact h.symm
  let Q := ((MarkedSimplicialPresheafDiagram.restrict i).obj
    ((MarkedSimplicialPresheafDiagram.restrict r).obj F)).diagram.presheaf
  refine
    { hom :=
        { hom := SimplicialPresheaf.Transformation.ofAction
            (P := F.diagram.presheaf) (Q := Q)
            (fun x ↦ eqToHom (congrArg F.diagram.presheaf.value (hobj x))) hact
          map_mem := fun x e he ↦ by
            change e ≫ SimplicialPresheaf.Transformation.mapValue
              (SimplicialPresheaf.Transformation.ofAction
                (P := F.diagram.presheaf) (Q := Q)
                (fun x ↦ eqToHom (congrArg F.diagram.presheaf.value (hobj x))) hact) x ∈
                F.marked (r.obj (i.obj x))
            rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
            exact marked_eqToHom_mem F (hobj x) he }
      inv :=
        { hom := SimplicialPresheaf.Transformation.ofAction
            (P := Q) (Q := F.diagram.presheaf)
            (fun x ↦ eqToHom (congrArg F.diagram.presheaf.value (hobj x).symm)) hactInv
          map_mem := fun x e he ↦ by
            change e ≫ SimplicialPresheaf.Transformation.mapValue
              (SimplicialPresheaf.Transformation.ofAction
                (P := Q) (Q := F.diagram.presheaf)
                (fun x ↦ eqToHom (congrArg F.diagram.presheaf.value (hobj x).symm)) hactInv) x ∈
                F.marked x
            rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
            exact marked_eqToHom_mem F (hobj x).symm he }
      hom_inv_id := by
        apply MarkedSimplicialPresheafDiagram.Hom.ext
        apply SimplicialPresheafDiagram.hom_ext
        intro x
        change SimplicialPresheafDiagram.component (_ ≫ _) x =
          SimplicialPresheafDiagram.component (𝟙 _) x
        rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
        change SimplicialPresheaf.Transformation.mapValue _ x ≫
          SimplicialPresheaf.Transformation.mapValue _ x = 𝟙 _
        rw [SimplicialPresheaf.Transformation.mapValue_ofAction,
          SimplicialPresheaf.Transformation.mapValue_ofAction, eqToHom_trans, eqToHom_refl]
      inv_hom_id := by
        apply MarkedSimplicialPresheafDiagram.Hom.ext
        apply SimplicialPresheafDiagram.hom_ext
        intro x
        change SimplicialPresheafDiagram.component (_ ≫ _) x =
          SimplicialPresheafDiagram.component (𝟙 _) x
        rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
        change SimplicialPresheaf.Transformation.mapValue _ x ≫
          SimplicialPresheaf.Transformation.mapValue _ x = 𝟙 _
        rw [SimplicialPresheaf.Transformation.mapValue_ofAction,
          SimplicialPresheaf.Transformation.mapValue_ofAction, eqToHom_trans, eqToHom_refl] }

/-- If `i : B ⟶ D` has a retraction `r : D ⟶ B` (`i ≫ r = 𝟙 B`) and `i.map y x` is an
isomorphism for all `x : B`, then the unit component of `extend i ⊣ restrict i` at `y` is an
isomorphism in `MarkedSSet`. -/
theorem isIso_extendUnit_of_retract {B D : SmallSimplicialCategory.{u}}
    (i : B ⟶ D) (r : D ⟶ B) (hir : i ≫ r = 𝟙 B)
    (y : B) (hff : ∀ x : B, IsIso (i.map y x))
    (F : MarkedSimplicialPresheafDiagram B) :
    IsIso (MarkedSimplicialPresheafDiagram.component
      ((MarkedSimplicialPresheafDiagram.extendAdjunction i).unit.app F) y) := by
  let ρ : (MarkedSimplicialPresheafDiagram.extend i).obj F ⟶
      (MarkedSimplicialPresheafDiagram.restrict r).obj F :=
    ((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv F _).symm
      (restrictRetractIso i r hir F).hom
  let u := MarkedSimplicialPresheafDiagram.component
    ((MarkedSimplicialPresheafDiagram.extendAdjunction i).unit.app F) y
  let e : F.value (r.obj (i.obj y)) ≅ F.value y :=
    eqToIso (congrArg F.value (congrArg (fun k : B ⟶ B ↦ k.obj y) hir))
  let v : ((MarkedSimplicialPresheafDiagram.extend i).obj F).value (i.obj y) ⟶ F.value y :=
    MarkedSimplicialPresheafDiagram.component ρ (i.obj y) ≫ e.hom
  have huv : u ≫ v = 𝟙 (F.value y) := by
    have h := (MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv F _ |>.apply_symm_apply
      (restrictRetractIso i r hir F).hom
    have hy := congrArg (fun k ↦ (MarkedSimplicialPresheafDiagram.component k y).hom) h
    rw [Adjunction.homEquiv_unit] at hy
    rw [MarkedSimplicialPresheafDiagram.component_hom,
      MarkedSimplicialPresheafDiagram.component_hom] at hy
    change SimplicialPresheafDiagram.component
      (((MarkedSimplicialPresheafDiagram.extendAdjunction i).unit.app F).hom ≫
        (SimplicialPresheafDiagram.restrict i).map ρ.hom) y = _ at hy
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.restrict_component] at hy
    apply MarkedSSet.hom_ext
    change u.hom ≫ (MarkedSimplicialPresheafDiagram.component ρ (i.obj y)).hom ≫ e.hom.hom = 𝟙 _
    rw [← Category.assoc]
    have huρ : u.hom ≫ (MarkedSimplicialPresheafDiagram.component ρ (i.obj y)).hom =
        SimplicialPresheafDiagram.component (restrictRetractIso i r hir F).hom.hom y := by
      rw [MarkedSimplicialPresheafDiagram.component_hom,
        MarkedSimplicialPresheafDiagram.component_hom]
      exact hy
    rw [huρ]
    have hrc : SimplicialPresheafDiagram.component (restrictRetractIso i r hir F).hom.hom y =
        eqToHom (congrArg F.diagram.presheaf.value (congrArg (fun k : B ⟶ B ↦ k.obj y) hir).symm) := by
      dsimp only [restrictRetractIso]
      exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ y
    have he : e.hom.hom =
        eqToHom (congrArg F.diagram.presheaf.value (congrArg (fun k : B ⟶ B ↦ k.obj y) hir)) := by
      dsimp only [e]
      change MarkedSSet.forget.map (eqToHom _) = _
      rw [eqToHom_map]
    rw [hrc, he, eqToHom_trans, eqToHom_refl]
  have hvu : v ≫ u = 𝟙 (((MarkedSimplicialPresheafDiagram.extend i).obj F).value (i.obj y)) := by
    apply MarkedSSet.hom_ext
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    change SimplicialPresheafDiagram.Coend i F.diagram.presheaf (i.obj y) n at z
    refine Quot.inductionOn z ?_
    rintro ⟨x, h, val⟩
    let finv : (i.obj y ⟶[SSet.{u}] i.obj x) ⟶ (y ⟶[SSet.{u}] x) := inv (i.map y x)
    let f := finv.app n h
    have hf : SimplicialPresheafDiagram.mapH i f = h := by
      change (finv ≫ i.map y x).app n h = h
      rw [IsIso.inv_hom_id]
      rfl
    have hrel : Quot.mk (SimplicialPresheafDiagram.Balance i F.diagram.presheaf (i.obj y) n)
        ⟨y, SimplicialPresheafDiagram.lid (i.obj y) n,
          SimplicialPresheafDiagram.act F.diagram.presheaf f val⟩ =
        Quot.mk _ ⟨x, h, val⟩ := by
      have hstep := Quot.sound (SimplicialPresheafDiagram.Balance.step
        (i := i) (F := F.diagram.presheaf) (d := i.obj y) (n := n)
        (SimplicialPresheafDiagram.lid (i.obj y) n) f val)
      rw [SimplicialPresheafDiagram.comp_lid] at hstep
      exact hstep.trans (congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Prod.ext hf rfl))))
    have hu_eq : u.hom.app n (SimplicialPresheafDiagram.act F.diagram.presheaf f val) =
        Quot.mk _ ⟨x, h, val⟩ := hrel
    rw [← hu_eq]
    change u.hom.app n (v.hom.app n (u.hom.app n _)) = u.hom.app n _
    have hcancel : v.hom.app n (u.hom.app n (SimplicialPresheafDiagram.act F.diagram.presheaf f val)) =
        SimplicialPresheafDiagram.act F.diagram.presheaf f val :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg MarkedSSet.Hom.hom huv) n) _
    rw [hcancel]
  exact ⟨⟨v, huv, hvu⟩⟩

/-- Natural comparison between `freeMarkedDiagram d M` and
`restrict r (freeMarkedDiagram (r.obj d) M)`: at `x`, it is `sharp.map (r.map x d) ▷ M`. -/
def freeMarkedDiagramRestrictMap {D E : SmallSimplicialCategory.{u}}
    (r : D ⟶ E) (d : D) (M : MarkedSSet.{u}) :
    freeMarkedDiagram d M ⟶
      (MarkedSimplicialPresheafDiagram.restrict r).obj (freeMarkedDiagram (r.obj d) M) where
  hom := SimplicialPresheaf.Transformation.ofAction
    (P := (freeMarkedDiagram d M).diagram.presheaf)
    (Q := ((MarkedSimplicialPresheafDiagram.restrict r).obj (freeMarkedDiagram (r.obj d) M)).diagram.presheaf)
    (fun x ↦ r.map x d ▷ M.obj)
    (fun x y ↦ by
      rw [freeMarkedDiagram_action]
      change ((α_ _ _ _).inv ≫ (eComp SSet.{u} x y d ▷ M.obj)) ≫ (r.map x d ▷ M.obj) =
        ((x ⟶[SSet.{u}] y) ◁ (r.map y d ▷ M.obj)) ≫
          ((SimplicialPresheafDiagram.restrict r).obj (freeMarkedDiagram (r.obj d) M).diagram).presheaf.action x y
      rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction,
        freeMarkedDiagram_action]
      rw [Category.assoc, ← comp_whiskerRight, r.map_comp x y d, comp_whiskerRight]
      rw [← Category.assoc (α_ _ _ _).inv, ← Category.assoc, ← Category.assoc]
      congr 1)
  map_mem := fun x e he ↦ by
    change e ≫ SimplicialPresheaf.Transformation.mapValue
      (SimplicialPresheaf.Transformation.ofAction
        (P := (freeMarkedDiagram d M).diagram.presheaf)
        (Q := ((MarkedSimplicialPresheafDiagram.restrict r).obj (freeMarkedDiagram (r.obj d) M)).diagram.presheaf)
        (fun x ↦ r.map x d ▷ M.obj) _) x ∈ _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    exact (MarkedSSet.sharp.map (r.map x d) ▷ M).map_mem he

/-- The component of `freeMarkedDiagramRestrictMap r d M` at `x` is `sharp.map (r.map x d) ▷ M`. -/
theorem freeMarkedDiagramRestrictMap_component {D E : SmallSimplicialCategory.{u}}
    (r : D ⟶ E) (d : D) (M : MarkedSSet.{u}) (x : D) :
    MarkedSimplicialPresheafDiagram.component (freeMarkedDiagramRestrictMap r d M) x ≫
      eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r (freeMarkedDiagram (r.obj d) M) x) =
      MarkedSSet.sharp.map (r.map x d) ▷ M := by
  apply MarkedSSet.hom_ext
  change (MarkedSimplicialPresheafDiagram.component (freeMarkedDiagramRestrictMap r d M) x).hom ≫
      MarkedSSet.forget.map (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r
        (freeMarkedDiagram (r.obj d) M) x)) =
      r.map x d ▷ M.obj
  rw [eqToHom_map, eqToHom_refl]
  change (MarkedSimplicialPresheafDiagram.component (freeMarkedDiagramRestrictMap r d M) x).hom ≫
      𝟙 _ = r.map x d ▷ M.obj
  rw [Category.comp_id, MarkedSimplicialPresheafDiagram.component_hom]
  dsimp only [freeMarkedDiagramRestrictMap]
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

private theorem restrictComp_action_eq {C D E : SmallSimplicialCategory.{u}}
    (i : C ⟶ D) (r : D ⟶ E) (G : MarkedSimplicialPresheafDiagram E) (x y : C) :
    ((MarkedSimplicialPresheafDiagram.restrict (i ≫ r)).obj G).diagram.presheaf.action x y =
      ((MarkedSimplicialPresheafDiagram.restrict i).obj
        ((MarkedSimplicialPresheafDiagram.restrict r).obj G)).diagram.presheaf.action x y := by
  change ((SimplicialPresheafDiagram.restrict (i ≫ r)).obj G.diagram).presheaf.action x y =
    ((SimplicialPresheafDiagram.restrict i).obj
      ((SimplicialPresheafDiagram.restrict r).obj G.diagram)).presheaf.action x y
  rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction,
    SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction,
    SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction]
  change (i ≫ r).map x y ▷ G.diagram.presheaf.value (r.obj (i.obj y)) ≫
      G.diagram.presheaf.action (r.obj (i.obj x)) (r.obj (i.obj y)) =
    i.map x y ▷ G.diagram.presheaf.value (r.obj (i.obj y)) ≫
      r.map (i.obj x) (i.obj y) ▷ G.diagram.presheaf.value (r.obj (i.obj y)) ≫
      G.diagram.presheaf.action (r.obj (i.obj x)) (r.obj (i.obj y))
  rw [← comp_whiskerRight_assoc]
  rfl

private def restrictCompHom {C D E : SmallSimplicialCategory.{u}} (i : C ⟶ D) (r : D ⟶ E)
    (G : MarkedSimplicialPresheafDiagram E) :
    (MarkedSimplicialPresheafDiagram.restrict (i ≫ r)).obj G ⟶
      (MarkedSimplicialPresheafDiagram.restrict i).obj
        ((MarkedSimplicialPresheafDiagram.restrict r).obj G) where
  hom := SimplicialPresheaf.Transformation.ofAction
    (P := ((MarkedSimplicialPresheafDiagram.restrict (i ≫ r)).obj G).diagram.presheaf)
    (Q := ((MarkedSimplicialPresheafDiagram.restrict i).obj
      ((MarkedSimplicialPresheafDiagram.restrict r).obj G)).diagram.presheaf)
    (fun _ ↦ 𝟙 _) (fun x y ↦ by
      rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
      exact restrictComp_action_eq i r G x y)
  map_mem := fun x e he ↦ by
    change e ≫ SimplicialPresheaf.Transformation.mapValue
      (SimplicialPresheaf.Transformation.ofAction
        (P := ((MarkedSimplicialPresheafDiagram.restrict (i ≫ r)).obj G).diagram.presheaf)
        (Q := ((MarkedSimplicialPresheafDiagram.restrict i).obj
          ((MarkedSimplicialPresheafDiagram.restrict r).obj G)).diagram.presheaf)
        (fun _ ↦ 𝟙 _) _) x ∈ G.marked (r.obj (i.obj x))
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, Category.comp_id]
    exact he

private def restrictCompInv {C D E : SmallSimplicialCategory.{u}} (i : C ⟶ D) (r : D ⟶ E)
    (G : MarkedSimplicialPresheafDiagram E) :
    (MarkedSimplicialPresheafDiagram.restrict i).obj
        ((MarkedSimplicialPresheafDiagram.restrict r).obj G) ⟶
      (MarkedSimplicialPresheafDiagram.restrict (i ≫ r)).obj G where
  hom := SimplicialPresheaf.Transformation.ofAction
    (P := ((MarkedSimplicialPresheafDiagram.restrict i).obj
      ((MarkedSimplicialPresheafDiagram.restrict r).obj G)).diagram.presheaf)
    (Q := ((MarkedSimplicialPresheafDiagram.restrict (i ≫ r)).obj G).diagram.presheaf)
    (fun _ ↦ 𝟙 _) (fun x y ↦ by
      rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
      exact (restrictComp_action_eq i r G x y).symm)
  map_mem := fun x e he ↦ by
    change e ≫ SimplicialPresheaf.Transformation.mapValue
      (SimplicialPresheaf.Transformation.ofAction
        (P := ((MarkedSimplicialPresheafDiagram.restrict i).obj
          ((MarkedSimplicialPresheafDiagram.restrict r).obj G)).diagram.presheaf)
        (Q := ((MarkedSimplicialPresheafDiagram.restrict (i ≫ r)).obj G).diagram.presheaf)
        (fun _ ↦ 𝟙 _) _) x ∈ G.marked ((i ≫ r).obj x)
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, Category.comp_id]
    exact he

/-- Strict identification between `restrict (i ≫ r)` and `restrict r ⋙ restrict i`. -/
def restrictCompIso {C D E : SmallSimplicialCategory.{u}} (i : C ⟶ D) (r : D ⟶ E)
    (G : MarkedSimplicialPresheafDiagram E) :
    (MarkedSimplicialPresheafDiagram.restrict (i ≫ r)).obj G ≅
      (MarkedSimplicialPresheafDiagram.restrict i).obj
        ((MarkedSimplicialPresheafDiagram.restrict r).obj G) where
  hom := restrictCompHom i r G
  inv := restrictCompInv i r G
  hom_inv_id := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheafDiagram.component
      ((restrictCompHom i r G).hom ≫ (restrictCompInv i r G).hom) x =
      SimplicialPresheafDiagram.component (𝟙 _) x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
    have h1 : SimplicialPresheafDiagram.component (restrictCompHom i r G).hom x = 𝟙 _ := by
      dsimp only [restrictCompHom]
      exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
    have h2 : SimplicialPresheafDiagram.component (restrictCompInv i r G).hom x = 𝟙 _ := by
      dsimp only [restrictCompInv]
      exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
    rw [h1, h2, Category.id_comp]
    rfl
  inv_hom_id := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheafDiagram.component
      ((restrictCompInv i r G).hom ≫ (restrictCompHom i r G).hom) x =
      SimplicialPresheafDiagram.component (𝟙 _) x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
    have h1 : SimplicialPresheafDiagram.component (restrictCompInv i r G).hom x = 𝟙 _ := by
      dsimp only [restrictCompInv]
      exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
    have h2 : SimplicialPresheafDiagram.component (restrictCompHom i r G).hom x = 𝟙 _ := by
      dsimp only [restrictCompHom]
      exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
    rw [h1, h2, Category.id_comp]
    rfl

/-- Under `extendConstantIso`, the canonical map
`(extend i).obj (const M) ⟶ (restrict r).obj ((extend (i ≫ r)).obj (const M))`
agrees with `freeMarkedDiagramRestrictMap`. -/
theorem extendConstantIso_restrict_naturality {D E : SmallSimplicialCategory.{u}}
    (i : coherentRealization.obj (straighteningBasePoint : SSet.{u}) ⟶ D)
    (r : D ⟶ E) (M : MarkedSSet.{u}) :
    let eD := (extendConstantIso i).app M
    let eE := (extendConstantIso (i ≫ r)).app M
    let adj_i := MarkedSimplicialPresheafDiagram.extendAdjunction i
    let adj_ir := MarkedSimplicialPresheafDiagram.extendAdjunction (i ≫ r)
    let η_comp : (markedPointConstantFunctor ⋙ MarkedSimplicialPresheafDiagram.extend i).obj M ⟶
        (MarkedSimplicialPresheafDiagram.restrict r).obj
          ((markedPointConstantFunctor ⋙ MarkedSimplicialPresheafDiagram.extend (i ≫ r)).obj M) :=
      (adj_i.homEquiv _ _).symm
        (adj_ir.unit.app (markedPointConstantFunctor.obj M) ≫ (restrictCompIso i r _).hom)
    eD.inv ≫ η_comp ≫ (MarkedSimplicialPresheafDiagram.restrict r).map eE.hom =
      freeMarkedDiagramRestrictMap r (i.obj b₀) M := by
  intro eD eE adj_i adj_ir η_comp
  apply (freeMarkedDiagramAdjunction (i.obj b₀)).homEquiv M _ |>.injective
  have hR : (freeMarkedDiagramAdjunction (i.obj b₀)).homEquiv M _
      (freeMarkedDiagramRestrictMap r (i.obj b₀) M) ≫
      eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r _ (i.obj b₀)) =
      freeMarkedDiagramUnit (r.obj (i.obj b₀)) M := by
    change (freeMarkedDiagramUnit (i.obj b₀) M ≫
      MarkedSimplicialPresheafDiagram.component (freeMarkedDiagramRestrictMap r (i.obj b₀) M) (i.obj b₀)) ≫
      eqToHom _ = _
    rw [Category.assoc, freeMarkedDiagramRestrictMap_component]
    change (freeMarkedDiagramUnit (i.obj b₀) M ≫ MarkedSSet.sharp.map (r.map (i.obj b₀) (i.obj b₀)) ▷ M) =
      lift ((isTerminalTensorUnit.isTerminalObj MarkedSSet.sharp).from M ≫
        MarkedSSet.sharp.map (eId SSet.{u} (r.obj (i.obj b₀)))) (𝟙 M)
    apply CartesianMonoidalCategory.hom_ext
    · apply MarkedSSet.hom_ext
      simp only [freeMarkedDiagramUnit, Category.assoc, whiskerRight_fst, lift_fst]
      change ((isTerminalTensorUnit.isTerminalObj MarkedSSet.sharp).from M).hom ≫
          (eId SSet.{u} (i.obj b₀) ≫ r.map (i.obj b₀) (i.obj b₀)) =
        ((isTerminalTensorUnit.isTerminalObj MarkedSSet.sharp).from M).hom ≫
          eId SSet.{u} (r.obj (i.obj b₀))
      rw [r.map_id]
    · simp [freeMarkedDiagramUnit]
  let adj₁ := pointExtendAdjunction i
  let adj₂ := pointExtendAdjunction (i ≫ r)
  have h1 : (freeMarkedDiagramAdjunction (i.obj b₀)).homEquiv M _
      (eD.inv ≫ η_comp ≫ (MarkedSimplicialPresheafDiagram.restrict r).map eE.hom) =
      adj₁.homEquiv M _ (η_comp ≫ (MarkedSimplicialPresheafDiagram.restrict r).map eE.hom) := by
    have huM := Adjunction.unit_leftAdjointUniq_hom_app
      (freeMarkedDiagramAdjunction (i.obj b₀)) adj₁ M
    rw [← Adjunction.leftAdjointUniq_inv_app adj₁ (freeMarkedDiagramAdjunction (i.obj b₀))] at huM
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    change (freeMarkedDiagramAdjunction (i.obj b₀)).unit.app M ≫
        (MarkedSimplicialPresheafDiagram.evaluateAt (i.obj b₀)).map (eD.inv ≫ _) = _
    rw [(MarkedSimplicialPresheafDiagram.evaluateAt (i.obj b₀)).map_comp, ← Category.assoc]
    change ((freeMarkedDiagramAdjunction (i.obj b₀)).unit.app M ≫
        (MarkedSimplicialPresheafDiagram.evaluateAt (i.obj b₀)).map
          ((adj₁.leftAdjointUniq (freeMarkedDiagramAdjunction (i.obj b₀))).inv.app M)) ≫ _ = _
    rw [huM]
  rw [h1]
  have h2 : adj₁.homEquiv M _ (η_comp ≫ (MarkedSimplicialPresheafDiagram.restrict r).map eE.hom) ≫
      eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r _ (i.obj b₀)) =
      adj₂.homEquiv M _ eE.hom := by
    rw [Adjunction.homEquiv_naturality_right, Category.assoc]
    have hcomm := restrict_component_eqToHom r eE.hom (i.obj b₀)
    have hη : adj₁.homEquiv M _ η_comp ≫
        eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r _ (i.obj b₀)) =
        adj₂.unit.app M := by
      let X := (markedPointConstantFunctor ⋙ MarkedSimplicialPresheafDiagram.extend (i ≫ r)).obj M
      apply MarkedSSet.hom_ext
      rw [← Adjunction.homEquiv_id adj₂]
      change (adj₁.homEquiv M _ η_comp).hom ≫
          MarkedSSet.forget.map (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r X (i.obj b₀))) =
        (adj₂.homEquiv M X (𝟙 X)).hom
      rw [eqToHom_map, eqToHom_refl]
      change (adj₁.homEquiv M _ η_comp).hom ≫ 𝟙 _ = (adj₂.homEquiv M X (𝟙 X)).hom
      rw [Category.comp_id, pointExtendAdjunction_homEquiv_hom i,
        pointExtendAdjunction_homEquiv_hom (i ≫ r)]
      dsimp only [η_comp, X]
      rw [Equiv.apply_symm_apply]
      change SimplicialPresheafDiagram.component
          ((adj_ir.unit.app (markedPointConstantFunctor.obj M)).hom ≫ (restrictCompIso i r X).hom.hom) b₀ =
        SimplicialPresheafDiagram.component
          ((adj_ir.homEquiv (markedPointConstantFunctor.obj M) _ (𝟙 _)).hom) b₀
      rw [Adjunction.homEquiv_id, SimplicialPresheafDiagram.component_comp]
      have hrc : SimplicialPresheafDiagram.component (restrictCompIso i r X).hom.hom b₀ = 𝟙 _ := by
        dsimp only [restrictCompIso, restrictCompHom]
        exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ b₀
      rw [hrc]
      exact Category.comp_id _
    change adj₁.homEquiv M _ η_comp ≫
      (MarkedSimplicialPresheafDiagram.component
        ((MarkedSimplicialPresheafDiagram.restrict r).map eE.hom) (i.obj b₀) ≫
        eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r _ (i.obj b₀))) = _
    rw [hcomm, ← Category.assoc, hη, Adjunction.homEquiv_unit]
    rfl
  have h3 : adj₂.homEquiv M _ eE.hom = freeMarkedDiagramUnit (r.obj (i.obj b₀)) M := by
    have hu2M := Adjunction.unit_leftAdjointUniq_hom_app
      adj₂ (freeMarkedDiagramAdjunction (r.obj (i.obj b₀))) M
    rw [Adjunction.homEquiv_unit]
    refine hu2M.trans ?_
    change freeMarkedDiagramUnit (r.obj (i.obj b₀)) M ≫
      (MarkedSimplicialPresheafDiagram.evaluateAt (r.obj (i.obj b₀))).map (𝟙 _) = _
    rw [(MarkedSimplicialPresheafDiagram.evaluateAt (r.obj (i.obj b₀))).map_id]
    exact Category.comp_id _
  exact (cancel_mono (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r _ (i.obj b₀)))).1
    (h2.trans (h3.trans hR.symm))

end FreeAndExtension

/-! ## Coherent realization of standard simplices, last coface, and last degeneracy -/

section StandardSimplexThickening

/-- Under `coherentRealizationStdSimplexIso`, the vertex label of `stdSimplex.map (const i)`
in `coherentRealization.obj Δ[n]` maps to `⟨⟨i⟩⟩ : SimplicialThickening (ULift (Fin (n + 1)))`. -/
theorem coherentRealizationStdSimplexIso_vertexLabel {n : ℕ} (i : Fin (n + 1)) :
    (coherentRealizationStdSimplexIso.{u}.hom.app ⦋n⦌).obj
      (vertexLabel (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))) = ⟨⟨i⟩⟩ := by
  let x := vertexLabel (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))
    (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
  have h1 := coherentRealizationObjectsIso_stdSimplex.{u} ⦋n⦌ x
  have h2 : coherentRealizationObjectsIso.{u}.hom.app (Δ[n] : SSet.{u}) x =
      SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) := by
    let s := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
    have hnat := congrArg (fun f ↦ f straighteningPointObject)
      (coherentRealizationObjectsIso.{u}.hom.naturality s)
    change coherentRealizationObjectsIso.{u}.hom.app (Δ[n] : SSet.{u}) x =
      s.app (op ⦋0⦌) (coherentRealizationObjectsIso.{u}.hom.app (Δ[0] : SSet.{u})
        straighteningPointObject) at hnat
    have h0 : coherentRealizationObjectsIso.{u}.hom.app (Δ[0] : SSet.{u})
        straighteningPointObject = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
      exact (ConcreteCategory.congr_hom (coherentRealizationObjectsIso.{u}.inv_hom_id_app (Δ[0] : SSet.{u}))
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))))
    rw [hnat, h0, ← SSet.yonedaEquiv_comp, Category.id_comp]
    exact SSet.yonedaEquiv_map _
  have h3 := SSet.stdSimplex.objEquiv.{u}.symm.injective (h1.symm.trans h2)
  have h4 : ((coherentRealizationStdSimplexIso.{u}.hom.app ⦋n⦌).obj x).as.down = i :=
    congrArg (fun f : ⦋0⦌ ⟶ ⦋n⦌ ↦ f.toOrderHom 0) h3
  cases h : (coherentRealizationStdSimplexIso.{u}.hom.app ⦋n⦌).obj x with
  | mk a =>
    cases a with
    | up b =>
      dsimp only [SimplicialThickening.as] at h4
      rw [h] at h4
      subst h4
      rfl

/-- Every forward Hom object in `coherentRealization.obj Δ[n]` (for `i ≤ j`) is weakly
contractible. -/
theorem coherentRealization_stdSimplex_hom_isWeaklyContractible {n : ℕ}
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    IsWeaklyContractible
      (vertexLabel (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))
          (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ⟶[SSet.{u}]
        vertexLabel (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))
          (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j))) := by
  let e := coherentRealizationStdSimplexIso.{u}.app ⦋n⦌
  let xi := vertexLabel (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))
    (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
  let xj := vertexLabel (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))
    (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j))
  let iso := enrichedIsoHomIso e xi xj
  rw [isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences.of_isIso iso.hom)]
  change IsWeaklyContractible
    ((coherentRealizationStdSimplexIso.{u}.hom.app ⦋n⦌).obj xi ⟶[SSet.{u}]
      (coherentRealizationStdSimplexIso.{u}.hom.app ⦋n⦌).obj xj)
  rw [coherentRealizationStdSimplexIso_vertexLabel i,
    coherentRealizationStdSimplexIso_vertexLabel j]
  exact thickeningHom_isWeaklyContractible
    (⟨⟨i⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n + 1)))) ⟨⟨j⟩⟩ hij

/-- Endomorphisms of any vertex in `coherentRealization.obj Δ[n]` are subsingletons in every
simplicial degree. -/
theorem coherentRealization_stdSimplex_end_subsingleton {n : ℕ} (i : Fin (n + 1))
    (k : SimplexCategoryᵒᵖ) :
    Subsingleton
      ((vertexLabel (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))
          (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ⟶[SSet.{u}]
        vertexLabel (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))
          (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))).obj k) := by
  let e := coherentRealizationStdSimplexIso.{u}.app ⦋n⦌
  let xi := vertexLabel (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))
    (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
  have hSub : Subsingleton ((e.hom.obj xi ⟶[SSet.{u}] e.hom.obj xi).obj k) := by
    change Subsingleton
      (((coherentRealizationStdSimplexIso.{u}.hom.app ⦋n⦌).obj xi ⟶[SSet.{u}]
        (coherentRealizationStdSimplexIso.{u}.hom.app ⦋n⦌).obj xi).obj k)
    rw [coherentRealizationStdSimplexIso_vertexLabel i]
    have hP : Subsingleton (SimplicialThickening.Path (ULift.up i) (ULift.up i)) := inferInstance
    refine ⟨fun a b ↦ ?_⟩
    apply ComposableArrows.ext (fun j ↦ hP.elim _ _) (fun j hj ↦ Subsingleton.elim _ _)
  refine ⟨fun a b ↦ ?_⟩
  have hEq : (e.hom.map xi xi).app k a = (e.hom.map xi xi).app k b := hSub.elim _ _
  have hBack := congrArg ((e.inv.map (e.hom.obj xi) (e.hom.obj xi)).app k) hEq
  have hId := enrichedFunctor_map_eq_id e.hom_inv_id xi xi
  have hId_app (z : (xi ⟶[SSet.{u}] xi).obj k) :
      (eqToHom (congrArg₂ (fun (p q : coherentRealization.obj (Δ[n] : SSet.{u})) ↦ (p ⟶[SSet.{u}] q))
        (congrArg (fun F : coherentRealization.obj Δ[n] ⟶ _ ↦ F.obj xi) e.hom_inv_id)
        (congrArg (fun F : coherentRealization.obj Δ[n] ⟶ _ ↦ F.obj xi) e.hom_inv_id))).app k
        ((e.inv.map (e.hom.obj xi) (e.hom.obj xi)).app k ((e.hom.map xi xi).app k z)) = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hId k) z
  rw [← hId_app a, ← hId_app b, hBack]

/-- In `coherentRealization.obj Δ[m + 1]`, there are no morphisms from `Fin.last (m + 1)` to any
object in the image of the last coface `stdSimplex.δ (Fin.last (m + 1))`. -/
theorem coherentRealization_lastFace_empty_from_last (m : ℕ)
    (x : coherentRealization.obj (Δ[m] : SSet.{u})) (k : SimplexCategoryᵒᵖ) :
    IsEmpty
      ((vertexLabel (𝟙 (coherentRealization.obj (Δ[m + 1] : SSet.{u})))
          (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1)))) ⟶[SSet.{u}]
        (coherentRealization.map (stdSimplex.δ (Fin.last (m + 1)))).obj x).obj k) := by
  let δ := SimplexCategory.δ (Fin.last (m + 1))
  let e1 := coherentRealizationStdSimplexIso.{u}.app ⦋m + 1⦌
  let e0 := coherentRealizationStdSimplexIso.{u}.app ⦋m⦌
  let lastObj := vertexLabel (𝟙 (coherentRealization.obj (Δ[m + 1] : SSet.{u})))
    (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))))
  refine ⟨fun f ↦ ?_⟩
  let g := (e1.hom.map lastObj ((coherentRealization.map (stdSimplex.map δ)).obj x)).app k f
  have hnat := congrArg (fun F : coherentRealization.obj Δ[m] ⟶ _ ↦ F.obj x)
    (coherentRealizationStdSimplexIso.{u}.hom.naturality δ)
  have h1 : e1.hom.obj lastObj = ⟨⟨Fin.last (m + 1)⟩⟩ :=
    coherentRealizationStdSimplexIso_vertexLabel (Fin.last (m + 1))
  have h2 : e1.hom.obj ((coherentRealization.map (stdSimplex.map δ)).obj x) =
      ⟨⟨(e0.hom.obj x).as.down.castSucc⟩⟩ := by
    change ((stdSimplex ⋙ coherentRealization).map δ ≫
      coherentRealizationStdSimplexIso.{u}.hom.app ⦋m + 1⦌).obj x = _
    rw [hnat]
    exact congrArg SimplicialThickening.mk (ULift.ext (congrFun Fin.succAbove_last _))
  let p : SimplicialThickening.Path (ULift.up (Fin.last (m + 1)))
      (ULift.up (e0.hom.obj x).as.down.castSucc) :=
    cast (congrArg₂ (fun a b : SimplicialThickening (ULift.{u} (Fin (m + 2))) ↦
      SimplicialThickening.Path a.as b.as) h1 h2) (g.obj 0)
  have hle : Fin.last (m + 1) ≤ (e0.hom.obj x).as.down.castSucc := p.le
  exact Nat.not_le_of_lt (Fin.castSucc_lt_last (e0.hom.obj x).as.down) hle

private theorem lastCoface_lastDegeneracy_apply {m : ℕ} (b : Fin (m + 1))
    (t : Fin (m + 2)) (ht : t ≤ b.castSucc) :
    (SimplexCategory.δ (Fin.last (m + 1))).toOrderHom
      ((SimplexCategory.σ (Fin.last m)).toOrderHom t) = t := by
  have hlt : t.val < m + 1 := Nat.lt_of_le_of_lt ht (Fin.castSucc_lt_last b)
  let t₀ : Fin (m + 1) := ⟨t.val, hlt⟩
  have ht₀ : (SimplexCategory.δ (Fin.last (m + 1))).toOrderHom t₀ = t :=
    (congrFun Fin.succAbove_last t₀).trans (Fin.ext rfl)
  have hδσ : SimplexCategory.δ (Fin.last (m + 1)) ≫ SimplexCategory.σ (Fin.last m) = 𝟙 ⦋m⦌ :=
    SimplexCategory.δ_comp_σ_succ (i := Fin.last m)
  have hσ : (SimplexCategory.σ (Fin.last m)).toOrderHom
      ((SimplexCategory.δ (Fin.last (m + 1))).toOrderHom t₀) = t₀ :=
    congrArg (fun f : ⦋m⦌ ⟶ ⦋m⦌ ↦ f.toOrderHom t₀) hδσ
  rw [← ht₀, hσ]

private theorem cosimplicialThickening_map_eqToHom_I {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌)
    {a b : cosimplicialThickening.{u}.obj ⦋m⦌}
    {a' b' : cosimplicialThickening.{u}.obj ⦋n⦌}
    (ha : (cosimplicialThickening.{u}.map g).obj a = a')
    (hb : (cosimplicialThickening.{u}.map g).obj b = b')
    (k : SimplexCategoryᵒᵖ) (p : (a ⟶[SSet.{u}] b).obj k)
    (j : Fin (k.unop.len + 1)) :
    ((((cosimplicialThickening.{u}.map g).map a b ≫
        eqToHom (congrArg₂ (fun (u v : cosimplicialThickening.{u}.obj ⦋n⦌) ↦ (u ⟶[SSet.{u}] v))
          ha hb)).app k p).obj j).I =
      g.toOrderHom.uliftMap '' (p.obj j).I := by
  subst ha; subst hb
  rfl

/-- The last coface `coherentRealization.map (stdSimplex.δ (Fin.last (m + 1)))` is fully faithful
on Hom simplicial sets, with explicit inverse given by the last degeneracy `σ (Fin.last m)`. -/
theorem coherentRealization_lastFace_isIso_map (m : ℕ)
    (x y : coherentRealization.obj (Δ[m] : SSet.{u})) :
    IsIso ((coherentRealization.map (stdSimplex.δ (Fin.last (m + 1)))).map x y) := by
  let δ := SimplexCategory.δ (Fin.last (m + 1))
  let σ := SimplexCategory.σ (Fin.last m)
  have hδσ : δ ≫ σ = 𝟙 ⦋m⦌ := SimplexCategory.δ_comp_σ_succ (i := Fin.last m)
  have hF : coherentRealization.map (stdSimplex.map δ) ≫
      coherentRealization.map (stdSimplex.map σ) = 𝟙 _ := by
    rw [← coherentRealization.map_comp, ← stdSimplex.map_comp, hδσ,
      CategoryTheory.Functor.map_id stdSimplex ⦋m⦌, coherentRealization.map_id]
  let e0 := coherentRealizationStdSimplexIso.{u}.app ⦋m⦌
  let e1 := coherentRealizationStdSimplexIso.{u}.app ⦋m + 1⦌
  let i := coherentRealization.map (stdSimplex.map δ)
  let r := coherentRealization.map (stdSimplex.map σ)
  have hobj (z : coherentRealization.obj (Δ[m] : SSet.{u})) : r.obj (i.obj z) = z :=
    congrArg (fun F : coherentRealization.obj Δ[m] ⟶ _ ↦ F.obj z) hF
  let invMap : (i.obj x ⟶[SSet.{u}] i.obj y) ⟶ (x ⟶[SSet.{u}] y) :=
    r.map (i.obj x) (i.obj y) ≫
      eqToHom (congrArg₂ (fun (a b : coherentRealization.obj (Δ[m] : SSet.{u})) ↦ (a ⟶[SSet.{u}] b))
        (hobj x) (hobj y))
  have hL : i.map x y ≫ invMap = 𝟙 _ := enrichedFunctor_map_eq_id hF x y
  have hR : invMap ≫ i.map x y = 𝟙 _ := by
    apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro f
    suffices hT : ((invMap ≫ i.map x y ≫ e1.hom.map (i.obj x) (i.obj y)).app k f) =
        ((e1.hom.map (i.obj x) (i.obj y)).app k f) by
      have hBack := congrArg ((e1.inv.map (e1.hom.obj (i.obj x)) (e1.hom.obj (i.obj y))).app k) hT
      have hId := enrichedFunctor_map_eq_id e1.hom_inv_id (i.obj x) (i.obj y)
      have hCancel (g : (i.obj x ⟶[SSet.{u}] i.obj y).obj k) :
          (eqToHom (congrArg₂ (fun (a b : coherentRealization.obj (Δ[m + 1] : SSet.{u})) ↦ (a ⟶[SSet.{u}] b))
            (congrArg (fun F : coherentRealization.obj Δ[m + 1] ⟶ _ ↦ F.obj (i.obj x)) e1.hom_inv_id)
            (congrArg (fun F : coherentRealization.obj Δ[m + 1] ⟶ _ ↦ F.obj (i.obj y)) e1.hom_inv_id))).app k
            ((e1.inv.map (e1.hom.obj (i.obj x)) (e1.hom.obj (i.obj y))).app k
              ((e1.hom.map (i.obj x) (i.obj y)).app k g)) = g :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hId k) g
      have hBack' := congrArg (fun z ↦
        (eqToHom (congrArg₂ (fun (a b : coherentRealization.obj (Δ[m + 1] : SSet.{u})) ↦ (a ⟶[SSet.{u}] b))
          (congrArg (fun F : coherentRealization.obj Δ[m + 1] ⟶ _ ↦ F.obj (i.obj x)) e1.hom_inv_id)
          (congrArg (fun F : coherentRealization.obj Δ[m + 1] ⟶ _ ↦ F.obj (i.obj y)) e1.hom_inv_id))).app k z) hBack
      simp only [NatTrans.comp_app, types_comp_apply, hCancel] at hBack'
      exact hBack'
    have hnatδ := coherentRealizationStdSimplexIso.{u}.hom.naturality δ
    have hnatσ := coherentRealizationStdSimplexIso.{u}.hom.naturality σ
    have hri : r ≫ i ≫ e1.hom = e1.hom ≫ cosimplicialThickening.map (σ ≫ δ) := by
      rw [cosimplicialThickening.map_comp, ← Category.assoc e1.hom]
      change r ≫ i ≫ e1.hom = (coherentRealizationStdSimplexIso.{u}.hom.app ⦋m + 1⦌ ≫
        cosimplicialThickening.map σ) ≫ cosimplicialThickening.map δ
      rw [← hnatσ, Category.assoc]
      change r ≫ i ≫ e1.hom = r ≫ (coherentRealizationStdSimplexIso.{u}.hom.app ⦋m⦌ ≫
        cosimplicialThickening.map δ)
      rw [← hnatδ]
      rfl
    have hmap := enrichedFunctor_map_of_eq hri (i.obj x) (i.obj y)
    have hEq : (invMap ≫ i.map x y ≫ e1.hom.map (i.obj x) (i.obj y)) =
        (r ≫ i ≫ e1.hom).map (i.obj x) (i.obj y) ≫
          eqToHom (congrArg₂ (fun (a b : cosimplicialThickening.obj ⦋m + 1⦌) ↦ (a ⟶[SSet.{u}] b))
            (congrArg (fun z ↦ e1.hom.obj (i.obj z)) (hobj x))
            (congrArg (fun z ↦ e1.hom.obj (i.obj z)) (hobj y))) := by
      dsimp only [invMap]
      change r.map (i.obj x) (i.obj y) ≫
          eqToHom (congrArg₂ (fun (a b : coherentRealization.obj (Δ[m] : SSet.{u})) ↦ (a ⟶[SSet.{u}] b))
            (hobj x) (hobj y)) ≫
          (i ≫ e1.hom).map x y = _
      rw [enrichedFunctor_eqToHom_comp_map (i ≫ e1.hom) (hobj x) (hobj y)]
      rw [← Category.assoc]
      rfl
    rw [hEq, hmap, Category.assoc, eqToHom_trans]
    let a0 : SimplicialThickening (ULift.{u} (Fin (m + 2))) := ⟨⟨(e0.hom.obj x).as.down.castSucc⟩⟩
    let b0 : SimplicialThickening (ULift.{u} (Fin (m + 2))) := ⟨⟨(e0.hom.obj y).as.down.castSucc⟩⟩
    have ha : e1.hom.obj (i.obj x) = a0 := by
      have h := congrArg (fun F : coherentRealization.obj Δ[m] ⟶ _ ↦ F.obj x) hnatδ
      change ((stdSimplex ⋙ coherentRealization).map δ ≫
        coherentRealizationStdSimplexIso.{u}.hom.app ⦋m + 1⦌).obj x = _
      rw [h]
      exact congrArg SimplicialThickening.mk (ULift.ext (congrFun Fin.succAbove_last _))
    have hb : e1.hom.obj (i.obj y) = b0 := by
      have h := congrArg (fun F : coherentRealization.obj Δ[m] ⟶ _ ↦ F.obj y) hnatδ
      change ((stdSimplex ⋙ coherentRealization).map δ ≫
        coherentRealizationStdSimplexIso.{u}.hom.app ⦋m + 1⦌).obj y = _
      rw [h]
      exact congrArg SimplicialThickening.mk (ULift.ext (congrFun Fin.succAbove_last _))
    have hfix_a : (cosimplicialThickening.map (σ ≫ δ)).obj (e1.hom.obj (i.obj x)) =
        e1.hom.obj (i.obj x) := by
      rw [ha]
      exact congrArg SimplicialThickening.mk (ULift.ext
        (lastCoface_lastDegeneracy_apply (e0.hom.obj x).as.down _ le_rfl))
    have hfix_b : (cosimplicialThickening.map (σ ≫ δ)).obj (e1.hom.obj (i.obj y)) =
        e1.hom.obj (i.obj y) := by
      rw [hb]
      exact congrArg SimplicialThickening.mk (ULift.ext
        (lastCoface_lastDegeneracy_apply (e0.hom.obj y).as.down _ le_rfl))
    let p : (nerve (SimplicialThickening.Path (e1.hom.obj (i.obj x)).as
        (e1.hom.obj (i.obj y)).as)).obj k := (e1.hom.map (i.obj x) (i.obj y)).app k f
    change (((cosimplicialThickening.map (σ ≫ δ)).map (e1.hom.obj (i.obj x)) (e1.hom.obj (i.obj y)) ≫
        eqToHom (congrArg₂ (fun (a b : cosimplicialThickening.obj ⦋m + 1⦌) ↦ (a ⟶[SSet.{u}] b))
          hfix_a hfix_b)).app k p) = p
    apply ComposableArrows.ext (C := SimplicialThickening.Path (e1.hom.obj (i.obj x)).as
      (e1.hom.obj (i.obj y)).as)
    · intro j hj
      exact Subsingleton.elim _ _
    · intro j
      apply SimplicialThickening.Path.ext
      ext ⟨t⟩
      rw [cosimplicialThickening_map_eqToHom_I (σ ≫ δ) hfix_a hfix_b k p j]
      have hle_b : ∀ u : ULift.{u} (Fin (m + 2)), u ∈ (p.obj j).I →
          u.down ≤ (e0.hom.obj y).as.down.castSucc := fun u hu ↦ by
        have h := (p.obj j).le_right u hu
        rw [hb] at h
        exact h
      constructor
      · rintro ⟨⟨u⟩, hu, htu⟩
        have heq : δ.toOrderHom (σ.toOrderHom u) = u :=
          lastCoface_lastDegeneracy_apply (e0.hom.obj y).as.down u (hle_b ⟨u⟩ hu)
        have htu' : δ.toOrderHom (σ.toOrderHom u) = t := congrArg ULift.down htu
        rw [heq] at htu'
        subst htu'
        exact hu
      · intro ht
        refine ⟨⟨t⟩, ht, ?_⟩
        apply ULift.ext
        exact lastCoface_lastDegeneracy_apply (e0.hom.obj y).as.down t (hle_b ⟨t⟩ ht)
  exact ⟨⟨invMap, hL, hR⟩⟩

end StandardSimplexThickening

end

end HigherToposTheory
