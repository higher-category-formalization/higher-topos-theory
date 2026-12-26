module

public import HigherToposTheory.Chapter1.CoherentRealizationUniverseLift
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter1.GeometricRealizationUniverse
import all HigherToposTheory.Chapter1.CoherentRealizationUniverseLift
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter5.SimplicialObjectPresentation
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence

/-!
# Coherent adjuncts into large enriched categories
-/

public section

open CategoryTheory EnrichedCategory Opposite SSet
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open LeanFormalizations.Quasicategories

namespace HigherToposTheory

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem coherentRealizationULiftIso_on_simplex {S : SSet.{u}} {n : SimplexCategory}
    (x : S.obj (op n)) :
    coherentRealizationStdSimplexIso.{max u v}.inv.app n ≫
      coherentRealization.{max u v}.map (SSet.yonedaEquiv.symm
        (ULift.up.{v} x : ((SSet.uliftFunctor.{v, u}).obj S).obj (op n))) ≫
      coherentRealizationULiftIso.{v, u}.hom.app S =
    cosimplicialThickeningULiftIso.{v,u}.inv.app n ≫
      simplicialCategoryULift.{v,u}.map (coherentRealizationStdSimplexIso.{u}.inv.app n ≫
        coherentRealization.{u}.map (SSet.yonedaEquiv.symm x)) := by
  have h : realizedLiftSimplex.{v,u}.inv.app n ≫
      coherentRealizationULiftIso.{v,u}.hom.app (SSet.stdSimplex.{u}.obj n) =
      liftedRealizationSimplex.{v,u}.inv.app n := by
    unfold coherentRealizationULiftIso
    simp only [CategoryTheory.Functor.leftKanExtensionUniqueOfIso_hom,
      CategoryTheory.Functor.descOfIsLeftKanExtension_fac_app,
      Iso.refl_hom, Category.id_comp]
  change (coherentRealizationStdSimplexIso.{max u v}.inv.app n ≫
      coherentRealization.{max u v}.map (stdSimplexULiftIso.{u, v}.inv.app n) ≫ 𝟙 _) ≫
      coherentRealizationULiftIso.{v, u}.hom.app (SSet.stdSimplex.{u}.obj n) =
    cosimplicialThickeningULiftIso.{v, u}.inv.app n ≫
      simplicialCategoryULift.{v, u}.map (coherentRealizationStdSimplexIso.{u}.inv.app n) ≫ 𝟙 _ at h
  simp only [Category.comp_id] at h
  have hn := coherentRealizationULiftIso.{v,u}.hom.naturality (SSet.yonedaEquiv.symm x)
  change coherentRealization.{max u v}.map
      ((SSet.uliftFunctor.{v,u}).map (SSet.yonedaEquiv.symm x)) ≫
      coherentRealizationULiftIso.{v,u}.hom.app S =
    coherentRealizationULiftIso.{v,u}.hom.app (SSet.stdSimplex.{u}.obj n) ≫
      simplicialCategoryULift.{v,u}.map (coherentRealization.{u}.map (SSet.yonedaEquiv.symm x)) at hn
  rw [← stdSimplexULiftIso_inv_app_comp_map_yoneda.{u,v} x, Functor.map_comp,
    Category.assoc, hn, ← Category.assoc, ← Category.assoc, h, Category.assoc,
    ← Functor.map_comp]

attribute [local instance] objULiftEnrichment

set_option hygiene false in
set_option quotPrecheck false in
local notation "L" => SSet.uliftFunctor.{v, u}

private def realizationGenerator {S : SSet.{u}} {n : SimplexCategory}
    (x : S.obj (op n)) : cosimplicialThickening.obj n ⟶ coherentRealization.obj S :=
  (coherentRealizationStdSimplexIso.app n).inv ≫
    coherentRealization.map (SSet.yonedaEquiv.symm x)

private def upObject (X : SmallSimplicialCategory.{u}) :
    EnrichedFunctor SSet.{u} X (ULift.{max u v} X) where
  obj := ULift.up
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := (EnrichedFunctor.id SSet.{u} X).map_comp x y z

private theorem down_comp_generator_up {S : SSet.{u}} {n : SimplexCategory}
    (x : S.obj (op n)) :
    ((objULiftDown.{v, u} _).comp _ (realizationGenerator x)).comp _
      (upObject (coherentRealization.obj S)) = objULiftMap.{v} (realizationGenerator x) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ ?_)
  simp only [EnrichedFunctor.comp, objULiftMap, upObject, objULiftDown,
    eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The coherent unit evaluated on a simplex is its realization generator. -/
def realizedSimplexMap (S : SSet.{u}) : S ⟶ nerve (coherentRealization.obj S) :=
  coherentRealizationAdjunction.unit.app S

private theorem realizedSimplexMap_app {S : SSet.{u}} {n : SimplexCategory}
    (x : S.obj (op n)) : (realizedSimplexMap S).app (op n) x = realizationGenerator x := by
  have h := coherentRealizationAdjunction_generator (𝟙 (coherentRealization.obj S))
    (SSet.yonedaEquiv.symm x)
  rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, Category.comp_id, Equiv.apply_symm_apply] at h
  exact h

variable {C : Type (max u v)} [EnrichedCategory SSet.{u} C]

private abbrev target : SmallSimplicialCategory.{max u v} :=
  simplicialEnrichmentULift.{u, v} (ForgetEnrichment SSet.{u} C)

private abbrev nerveIso :
    simplicialNerveFunctor.obj (target (C := C)) ≅ nerve C :=
  simplicialNerveEnrichmentULiftIso.{u, v} (ForgetEnrichment SSet.{u} C)

private def liftedAdjunct {S : SSet.{u}} (p : (L).obj S ⟶ nerve C) :
    (simplicialCategoryULift.{v,u}).obj (coherentRealization.obj S) ⟶ target (C := C) :=
  (coherentRealizationULiftIso.{v,u}.app S).inv ≫
    (coherentRealizationAdjunction.homEquiv _ _).symm (p ≫ nerveIso.inv)

private def presentedAdjunct {S : SSet.{u}} (p : (L).obj S ⟶ nerve C) :
    EnrichedFunctor SSet.{u} (ULift.{max u v} (coherentRealization.obj S)) C :=
  (enrichedFunctorTransportEquiv L fullyFaithfulSSetULift).symm (liftedAdjunct p)

/-- The coherent adjunct of a diagram from a lifted small simplicial set
into the nerve of a large simplicial category. -/
def coherentAdjunctLarge {S : SSet.{u}} (p : (L).obj S ⟶ nerve C) :
    EnrichedFunctor SSet.{u} (coherentRealization.obj S) C :=
  (upObject (coherentRealization.obj S)).comp _ (presentedAdjunct p)

/-- The adjunct recovers the original diagram on each of its simplices. -/
theorem realizedSimplexMap_comp_coherentAdjunctLarge {S : SSet.{u}} (p : (L).obj S ⟶ nerve C)
    (n : SimplexCategoryᵒᵖ) (x : S.obj n) :
    ((realizedSimplexMap S).app n x).comp _ (coherentAdjunctLarge p) = p.app n (ULift.up x) := by
  let d := n.unop
  let j : cosimplicialThickening.{u}.obj d ⟶ coherentRealization.obj S := realizationGenerator x
  let p' := p ≫ nerveIso.inv
  let q := (coherentRealizationAdjunction.homEquiv _ _).symm p'
  let down := objULiftDown.{v,u} (cosimplicialThickening.{u}.obj d)
  let e := enrichedFunctorTransportEquiv L fullyFaithfulSSetULift
    (C := (cosimplicialThickening.{u}.obj d : Type u)) (D := C)
  have hq := coherentRealizationAdjunction_generator q
    (SSet.yonedaEquiv.symm (ULift.up.{v} x : ((L).obj S).obj n))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hq
  have hg : cosimplicialThickeningULiftHom.{v,u} d ≫ p'.app n (ULift.up x) =
      (simplicialCategoryULift.{v,u}).map j ≫ liftedAdjunct p := by
    rw [hq]
    have key := coherentRealizationULiftIso_on_simplex.{u,v} x
    change _ ≫ _ ≫ (coherentRealizationULiftIso.{v,u}.app S).hom =
      (cosimplicialThickeningULiftIso.{v,u}.app d).inv ≫ (simplicialCategoryULift.{v,u}).map j at key
    have key' := congrArg (fun f ↦ (cosimplicialThickeningULiftIso.{v,u}.app d).hom ≫ f ≫
      (coherentRealizationULiftIso.{v,u}.app S).inv ≫ q) key
    change cosimplicialThickeningULiftHom.{v,u} d ≫ _ = _ at key'
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at key'
    exact key'
  have hv := nerveSimplexEquiv_transport (ForgetEnrichment SSet.{u} C) n (p'.app n (ULift.up x))
  have hp : nerveSimplexEquiv (ForgetEnrichment SSet.{u} C) n (p'.app n (ULift.up x)) =
      p.app n (ULift.up x) := by
    have hp' : p' ≫ nerveIso.hom = p := by simp [p', Category.assoc]
    exact congr($(hp').app n (ULift.up x))
  rw [hp] at hv
  rw [realizedSimplexMap_app]
  apply e.injective
  let den := enrichedFunctorTransport L down
  have he : den.comp _ (e (j.comp _ (coherentAdjunctLarge p))) =
      den.comp _ (e (p.app n (ULift.up x))) := by
    change den.comp _ (enrichedFunctorTransport L (j.comp _ (coherentAdjunctLarge p))) =
      den.comp _ (enrichedFunctorTransport L (p.app n (ULift.up x)))
    rw [hv, ← EnrichedFunctor.comp_assoc]
    change _ = cosimplicialThickeningULiftHom.{v,u} d ≫ p'.app n (ULift.up x)
    rw [hg]
    change den.comp _ (enrichedFunctorTransport L (j.comp _ ((upObject _).comp _ (presentedAdjunct p)))) =
      (enrichedFunctorTransport L (objULiftMap.{v} j)).comp _ (liftedAdjunct p)
    rw [← enrichedFunctorTransport_comp, ← EnrichedFunctor.comp_assoc, ← EnrichedFunctor.comp_assoc,
      down_comp_generator_up, enrichedFunctorTransport_comp]
    exact congrArg (fun f ↦ (enrichedFunctorTransport L (objULiftMap.{v} j)).comp _ f)
      ((enrichedFunctorTransportEquiv L fullyFaithfulSSetULift
        (C := ULift.{max u v} (coherentRealization.obj S)) (D := C)).apply_symm_apply
        (liftedAdjunct p))
  let U : TransportEnrichment L (ULift.{max u v} (cosimplicialThickening.{u}.obj d)) ≃
      TransportEnrichment L (cosimplicialThickening.{u}.obj d) :=
    ⟨ULift.down, ULift.up, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hf (x y : _) : IsIso (den.map x y) := by
    change IsIso ((L).map (𝟙 _))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  apply (EnrichedFunctor.precompEquiv den U (fun _ ↦ rfl) hf).injective
  simpa only [EnrichedFunctor.precompEquiv_apply] using he


end

end HigherToposTheory
