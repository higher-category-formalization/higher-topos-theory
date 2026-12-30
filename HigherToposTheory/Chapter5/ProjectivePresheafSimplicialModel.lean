module

public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
public import HigherToposTheory.Chapter2.CoherentUnstraighteningEnrichment
public import HigherToposTheory.Chapter2.SimplicialPresheafProjectiveModel
public import HigherToposTheory.Chapter2.CoherentDiagramEnrichedHom
import all HigherToposTheory.Chapter2.CoherentUnstraighteningEnrichment
import all HigherToposTheory.Chapter2.CoherentDiagramMapping
import all HigherToposTheory.Chapter2.CoherentDiagramTensor
import all HigherToposTheory.Chapter2.CoherentDiagramCotensor
import all HigherToposTheory.Chapter2.CoherentDiagramEnrichedHom
import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# The projective model structure on simplicial presheaves is simplicial

For a small simplicial category `B`, the projective Kan–Quillen model structure
`SimplicialPresheafDiagram.projectiveModelCategory B` (HTT Proposition A.3.3.2) is a
simplicial model category with respect to `SimplicialPresheafDiagram.simplicialEnrichment B`.
This is the input, stated in
[HTT §5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=334), that makes
the fibrant-cofibrant objects of `Set_Δ^C` a fibrant simplicial category.

The pointwise tensors and cotensors, their adjunctions, and the projective model are
the ones of `Chapter2/CoherentDiagram*`
(`SimplicialPresheafDiagram.tensorBifunctor`, `cotensorBifunctor`,
`tensorCotensorAdjunction`, `tensorMappingHomEquiv`, `projectiveModelCategory`). This
file adds the enriched universal properties of the tensor and cotensor and the full
pushout-product axiom, so that the projective model is a `IsSimplicialModelCategory`.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.SimplicialPresheafDiagram (component component_id component_comp
  tensorObject tensorMap tensorBifunctor cotensorObject cotensorBifunctor tensorCotensorAdjunction
  tensorMappingHomEquiv tensorHomParameterizedEquiv projectiveModelCategory)
open HigherToposTheory.SimplicialPresheaf.ParameterizedTransformation (mappingHomEquiv)
open scoped Simplicial SimplicialSelfEnrichment

universe u

namespace HigherToposTheory.PresheafModels

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance (priority := 2000) kanModelSSet : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}

/-! ### Simplicial enrichment, tensors, cotensors, and simplicial model axiom -/

section SimplicialModel

variable (B : SmallSimplicialCategory.{u})

private theorem enrichedUnitHomEquiv_app {F G : SimplicialPresheafDiagram B} (a : F ⟶ G)
    (d : SimplexCategoryᵒᵖ) (x : B) (m : SimplexCategoryᵒᵖ) (v : (F.presheaf.value x).obj m)
    (k : (stdSimplex.obj d.unop).obj m) :
    ((((SimplicialPresheafDiagram.enrichedUnitHomEquiv F G a).app d PUnit.unit).app x).app m) ⟨v, k⟩ =
      (component a x).app m v := rfl

/-- `EnrichedOrdinaryCategory` instance extending `SimplicialPresheafDiagram.simplicialEnrichment`. -/
@[instance_reducible]
def simplicialPresheafEnrichedOrdinaryCategory :
    EnrichedOrdinaryCategory SSet.{u} (SimplicialPresheafDiagram B) where
  toEnrichedCategory := SimplicialPresheafDiagram.simplicialEnrichment B
  homEquiv := @SimplicialPresheafDiagram.enrichedUnitHomEquiv B
  homEquiv_id F := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    apply SimplicialPresheaf.ParameterizedTransformation.ext; funext x
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨v, k⟩
    rw [enrichedUnitHomEquiv_app, component_id]
    rfl
  homEquiv_comp {F G H} a b := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    apply SimplicialPresheaf.ParameterizedTransformation.ext; funext x
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨v, k⟩
    rw [enrichedUnitHomEquiv_app, component_comp]
    change (component b x).app m ((component a x).app m v) =
      ((((SimplicialPresheafDiagram.enrichedUnitHomEquiv G H b).app d PUnit.unit).app x).app m)
        ⟨((((SimplicialPresheafDiagram.enrichedUnitHomEquiv F G a).app d PUnit.unit).app x).app m) ⟨v, k⟩, k⟩
    rw [enrichedUnitHomEquiv_app, enrichedUnitHomEquiv_app]

attribute [local instance] simplicialPresheafEnrichedOrdinaryCategory

private theorem sset_comp_app {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (d : SimplexCategoryᵒᵖ) (x : X.obj d) :
    (f ≫ g).app d x = g.app d (f.app d x) := rfl

private theorem sset_braiding_hom_app {X Y : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (x : X.obj d) (y : Y.obj d) :
    (β_ X Y).hom.app d ⟨x, y⟩ = ⟨y, x⟩ := rfl

private theorem sset_associator_hom_app {X Y Z : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (x : X.obj d) (y : Y.obj d) (z : Z.obj d) :
    (α_ X Y Z).hom.app d ⟨⟨x, y⟩, z⟩ = ⟨x, ⟨y, z⟩⟩ := rfl

private theorem sset_whiskerLeft_app {X Y Z : SSet.{u}} (f : Y ⟶ Z) (d : SimplexCategoryᵒᵖ)
    (x : X.obj d) (y : Y.obj d) :
    (X ◁ f).app d ⟨x, y⟩ = ⟨x, f.app d y⟩ := rfl

private theorem sset_associator_inv_app {X Y Z : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (x : X.obj d) (y : Y.obj d) (z : Z.obj d) :
    (α_ X Y Z).inv.app d ⟨x, ⟨y, z⟩⟩ = ⟨⟨x, y⟩, z⟩ := rfl

private theorem sset_whiskerRight_app {X Y Z : SSet.{u}} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ)
    (x : X.obj d) (z : Z.obj d) :
    (f ▷ Z).app d ⟨x, z⟩ = ⟨f.app d x, z⟩ := rfl

/-- `mappingHomEquiv.symm` evaluated on simplices. -/
private theorem mappingHomEquiv_symm_app {F G : SimplicialPresheafDiagram B} {K : SSet.{u}}
    (f : K ⟶ SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf) (x : B)
    (d : SimplexCategoryᵒᵖ) (v : (F.presheaf.value x).obj d) (k : K.obj d) :
    ((mappingHomEquiv.symm f).app x).app d ⟨v, k⟩ =
      ((f.app d k).app x).app d ⟨v, stdSimplex.objEquiv.symm (𝟙 d.unop)⟩ := rfl

/-- `mappingHomEquiv` evaluated on simplices. -/
private theorem mappingHomEquiv_app_app {F G : SimplicialPresheafDiagram B} {K : SSet.{u}}
    (a : SimplicialPresheaf.ParameterizedTransformation F.presheaf G.presheaf K)
    (d : SimplexCategoryᵒᵖ) (k : K.obj d) (x : B) (m : SimplexCategoryᵒᵖ)
    (v : (F.presheaf.value x).obj m) (σ : (stdSimplex.obj d.unop).obj m) :
    ((((mappingHomEquiv a).app d k).app x).app m) ⟨v, σ⟩ =
      (a.app x).app m ⟨v, K.map (stdSimplex.objEquiv σ).op k⟩ := rfl

/-- The curried pointwise tensor bifunctor `tensorBifunctor B`. -/
abbrev presheafTensor : SimplicialPresheafDiagram B ⥤ SSet.{u} ⥤ SimplicialPresheafDiagram B :=
  Functor.curry.obj (tensorBifunctor B)

/-- Tensor–hom adjunction at a fixed presheaf diagram, for the enriched hom of
`SimplicialPresheafDiagram.simplicialEnrichment`. Its hom-equivalence is
`tensorMappingHomEquiv`. -/
def presheafTensorHomAdj (F : SimplicialPresheafDiagram B) :
    (presheafTensor B).obj F ⊣ (eHomFunctor SSet.{u} (SimplicialPresheafDiagram B)).obj (op F) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K G ↦ tensorMappingHomEquiv F G K
      homEquiv_naturality_left_symm := fun {K₁ K₂} G g f ↦ by
        apply (tensorMappingHomEquiv F G K₁).injective
        refine (Equiv.apply_symm_apply (tensorMappingHomEquiv F G K₁) (g ≫ f)).trans ?_
        refine Eq.trans ?_ (SimplicialPresheafDiagram.tensorMappingHomEquiv_parameter F G g _).symm
        exact congrArg (g ≫ ·) (Equiv.apply_symm_apply (tensorMappingHomEquiv F G K₂) f).symm
      homEquiv_naturality_right := fun {K G₁ G₂} a h ↦ by
        apply mappingHomEquiv.symm.injective
        change mappingHomEquiv.symm (mappingHomEquiv (tensorHomParameterizedEquiv F G₂ K (a ≫ h))) =
          mappingHomEquiv.symm (mappingHomEquiv (tensorHomParameterizedEquiv F G₁ K a) ≫
            eHomWhiskerLeft SSet.{u} F h)
        rw [Equiv.symm_apply_apply]
        apply SimplicialPresheaf.ParameterizedTransformation.ext; funext x
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨v, k⟩
        rw [mappingHomEquiv_symm_app]
        change (component (a ≫ h) x).app d ⟨v, k⟩ =
          (component h x).app d ((component a x).app d ⟨v, K.map (𝟙 d.unop).op k⟩)
        rw [component_comp]
        simp }

/-- Parametrized tensor–hom adjunction for `SimplicialPresheafDiagram B`. -/
def presheafTensorHom :
    presheafTensor B ⊣₂ eHomFunctor SSet.{u} (SimplicialPresheafDiagram B) :=
  ParametrizedAdjunction.mk' (presheafTensorHomAdj B) fun {F₁ F₂} f {K G} a ↦ by
    apply mappingHomEquiv.symm.injective
    simp only [presheafTensorHomAdj, Adjunction.mkOfHomEquiv_homEquiv]
    apply SimplicialPresheaf.ParameterizedTransformation.ext; funext x
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨v, k⟩
    rw [mappingHomEquiv_symm_app, mappingHomEquiv_symm_app]
    change (component (tensorMap f (𝟙 K) ≫ a) x).app d ⟨v, K.map (𝟙 d.unop).op k⟩ =
      (component a x).app d ⟨(component f x).app d v, K.map (𝟙 d.unop).op k⟩
    rw [component_comp, SimplicialPresheafDiagram.tensorMap_component]
    rfl

/-- The chosen tensors and cotensors of `Chapter2/CoherentDiagram*`, in the form of
`ParametrizedAdjunction`s used by `SimplicialTensorCotensor`. -/
abbrev presheafTensorCotensor :
    (presheafTensor B).flip ⊣₂ cotensorBifunctor B :=
  tensorCotensorAdjunction B

private theorem presheafTensorHom_unit_app (F : SimplicialPresheafDiagram B) (K : SSet.{u})
    (d : SimplexCategoryᵒᵖ) (k : K.obj d) (x : B) (m : SimplexCategoryᵒᵖ)
    (v : (F.presheaf.value x).obj m) (σ : (stdSimplex.obj d.unop).obj m) :
    (((((presheafTensorHom B).adj F).unit.app K).app d k).app x).app m ⟨v, σ⟩ =
      ⟨v, K.map (stdSimplex.objEquiv σ).op k⟩ := by
  simp only [presheafTensorHom, ParametrizedAdjunction.mk'_adj, presheafTensorHomAdj,
    Adjunction.mkOfHomEquiv_unit_app]
  change (component (𝟙 (tensorObject F K)) x).app m _ = _
  rw [component_id]
  rfl

private theorem counit_component_app (G : SimplicialPresheafDiagram B) (K : SSet.{u}) (x : B)
    (m : SimplexCategoryᵒᵖ) (f : ((ihom K).obj (G.presheaf.value x)).obj m) (k : K.obj m) :
    (component (((presheafTensorCotensor B).adj K).counit.app G) x).app m ⟨f, k⟩ =
      ((ihom.ev K).app (G.presheaf.value x)).app m ⟨k, f⟩ := by
  let c : tensorObject (cotensorObject K G) K ⟶ G := ((presheafTensorCotensor B).adj K).counit.app G
  have hc : SimplicialPresheafDiagram.tensorCotensorHomEquiv K (cotensorObject K G) G c = 𝟙 _ := by
    simp only [c, presheafTensorCotensor, tensorCotensorAdjunction, ParametrizedAdjunction.mk'_adj,
      Adjunction.mkOfHomEquiv_counit_app]
    erw [Equiv.apply_symm_apply]
    rfl
  change (component c x).app m ⟨f, k⟩ = _
  have h := SimplicialPresheafDiagram.powerEquiv_eval K (component c x) m f k
  have h2 := SimplicialPresheafDiagram.tensorCotensorHomEquiv_component K c x
  rw [hc, component_id] at h2
  refine h.symm.trans ?_
  exact congrArg (fun g : (cotensorObject K G).presheaf.value x ⟶ (ihom K).obj (G.presheaf.value x) ↦
    ((ihom.ev K).app (G.presheaf.value x)).app m ⟨k, g.app m f⟩) h2.symm

private theorem presheafTensorHom_counit_app (G : SimplicialPresheafDiagram B) (K : SSet.{u})
    (d : SimplexCategoryᵒᵖ) (k : K.obj d) (x : B) (m : SimplexCategoryᵒᵖ)
    (f : ((ihom K).obj (G.presheaf.value x)).obj m) (σ : (stdSimplex.obj d.unop).obj m) :
    ((((presheafTensorHom B).homEquiv (((presheafTensorCotensor B).adj K).counit.app G)).app d k).app x).app m
      ⟨f, σ⟩ = ((ihom.ev K).app (G.presheaf.value x)).app m ⟨K.map (stdSimplex.objEquiv σ).op k, f⟩ := by
  rw [ParametrizedAdjunction.homEquiv_eq]
  simp only [presheafTensorHom, ParametrizedAdjunction.mk'_adj, presheafTensorHomAdj,
    Adjunction.mkOfHomEquiv_homEquiv]
  change (component (((presheafTensorCotensor B).adj K).counit.app G) x).app m
    ⟨f, K.map (stdSimplex.objEquiv σ).op k⟩ = _
  exact counit_component_app B G K x m f _

theorem presheaf_isIso_tensor (F G : SimplicialPresheafDiagram B) (K : SSet.{u}) :
    IsIso (MonoidalClosed.curry ((((presheafTensorHom B).adj F).unit.app K ⊗ₘ
      𝟙 (((presheafTensor B).obj F).obj K ⟶[SSet.{u}] G)) ≫
        eComp SSet.{u} F (((presheafTensor B).obj F).obj K) G)) := by
  let A : SSet.{u} := SimplicialPresheaf.enrichedMapping (tensorObject F K).presheaf G.presheaf
  let C : SSet.{u} := (ihom K).obj (SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf)
  let m : A ⟶ C := MonoidalClosed.curry ((((presheafTensorHom B).adj F).unit.app K ⊗ₘ
    𝟙 A) ≫ eComp SSet.{u} F (tensorObject F K) G)
  change IsIso m
  let evP : SimplicialPresheaf.ParameterizedTransformation F.presheaf G.presheaf (K ⊗ C) :=
    mappingHomEquiv.symm ((ihom.ev K).app (SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf))
  let invP : SimplicialPresheaf.ParameterizedTransformation (tensorObject F K).presheaf
      G.presheaf C :=
    { app := fun x ↦ (α_ (F.presheaf.value x) K C).hom ≫ evP.app x
      naturality := fun x y ↦ by
        rw [SimplicialPresheafDiagram.tensorObject_action, SimplicialPresheafDiagram.tensorAction]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨h, ⟨v, k⟩, c⟩
        exact evP.naturality_app x y d h v ⟨k, c⟩ }
  let mInv : C ⟶ A := mappingHomEquiv invP
  have hm_ev : MonoidalClosed.uncurry m =
      ((((presheafTensorHom B).adj F).unit.app K ⊗ₘ 𝟙 A) ≫
        eComp SSet.{u} F (tensorObject F K) G) := MonoidalClosed.uncurry_curry _
  refine ⟨⟨mInv, ?_, ?_⟩⟩
  · apply mappingHomEquiv.symm.injective
    apply SimplicialPresheaf.ParameterizedTransformation.ext; funext x
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨v, k⟩, a⟩
    rw [mappingHomEquiv_symm_app, mappingHomEquiv_symm_app, sset_comp_app]
    have h1 : (((mInv.app d (m.app d a)).app x).app d)
        ⟨⟨v, k⟩, stdSimplex.objEquiv.symm (𝟙 d.unop)⟩ =
        (evP.app x).app d ⟨v, ⟨k, m.app d a⟩⟩ := by
      dsimp only [mInv]
      rw [mappingHomEquiv_app_app]
      dsimp only [invP]
      change (evP.app x).app d
        (((α_ (F.presheaf.value x) K C).hom.app d) ⟨⟨v, k⟩, C.map _ (m.app d a)⟩) = _
      rw [sset_associator_hom_app]
      simp
    have h2 : (evP.app x).app d ⟨v, ⟨k, m.app d a⟩⟩ =
        (((MonoidalClosed.uncurry m).app d ⟨k, a⟩).app x).app d
          ⟨v, stdSimplex.objEquiv.symm (𝟙 d.unop)⟩ := by
      dsimp only [evP]
      rw [mappingHomEquiv_symm_app, MonoidalClosed.uncurry_eq, sset_comp_app, sset_whiskerLeft_app]
    rw [h1, h2, hm_ev, sset_comp_app]
    change (a.app x).app d
      ⟨(((((presheafTensorHom B).adj F).unit.app K).app d k).app x).app d
        ⟨v, stdSimplex.objEquiv.symm (𝟙 d.unop)⟩, stdSimplex.objEquiv.symm (𝟙 d.unop)⟩ =
      (a.app x).app d ⟨⟨v, k⟩, stdSimplex.objEquiv.symm (𝟙 d.unop)⟩
    rw [presheafTensorHom_unit_app]
    simp
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, hm_ev]
    apply mappingHomEquiv.symm.injective
    apply SimplicialPresheaf.ParameterizedTransformation.ext; funext x
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨v, ⟨k, c⟩⟩
    rw [mappingHomEquiv_symm_app, mappingHomEquiv_symm_app, sset_comp_app, sset_whiskerLeft_app, sset_comp_app]
    change (((mInv.app d c).app x).app d)
        ⟨(((((presheafTensorHom B).adj F).unit.app K).app d k).app x).app d
          ⟨v, stdSimplex.objEquiv.symm (𝟙 d.unop)⟩, stdSimplex.objEquiv.symm (𝟙 d.unop)⟩ =
      (evP.app x).app d ⟨v, ⟨k, c⟩⟩
    rw [presheafTensorHom_unit_app]
    dsimp only [mInv]
    rw [mappingHomEquiv_app_app]
    dsimp only [invP]
    change (evP.app x).app d
      (((α_ (F.presheaf.value x) K C).hom.app d)
        ⟨⟨v, K.map (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (𝟙 d.unop))).op k⟩, C.map _ c⟩) = _
    rw [sset_associator_hom_app]
    simp

theorem presheaf_isIso_cotensor (F G : SimplicialPresheafDiagram B) (K : SSet.{u}) :
    IsIso (MonoidalClosed.curry ((β_ K (F ⟶[SSet.{u}] ((cotensorBifunctor B).obj (op K)).obj G)).hom ≫
      ((F ⟶[SSet.{u}] ((cotensorBifunctor B).obj (op K)).obj G) ◁
        (presheafTensorHom B).homEquiv (((presheafTensorCotensor B).adj K).counit.app G)) ≫
      eComp SSet.{u} F (((cotensorBifunctor B).obj (op K)).obj G) G)) := by
  let A : SSet.{u} := SimplicialPresheaf.enrichedMapping F.presheaf (cotensorObject K G).presheaf
  let C : SSet.{u} := (ihom K).obj (SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf)
  let cMap : K ⟶ (cotensorObject K G ⟶[SSet.{u}] G) :=
    (presheafTensorHom B).homEquiv (((presheafTensorCotensor B).adj K).counit.app G)
  let m : A ⟶ C := MonoidalClosed.curry ((β_ K A).hom ≫
    (A ◁ cMap) ≫ eComp SSet.{u} F (cotensorObject K G) G)
  change IsIso m
  let evP : SimplicialPresheaf.ParameterizedTransformation F.presheaf G.presheaf (K ⊗ C) :=
    mappingHomEquiv.symm ((ihom.ev K).app (SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf))
  let invApp (x : B) : F.presheaf.value x ⊗ C ⟶ (ihom K).obj (G.presheaf.value x) :=
    MonoidalClosed.curry
      ((α_ K (F.presheaf.value x) C).inv ≫
        ((β_ K (F.presheaf.value x)).hom ▷ C) ≫
        (α_ (F.presheaf.value x) K C).hom ≫ evP.app x)
  have hInvEv (x : B) (d : SimplexCategoryᵒᵖ) (k : K.obj d)
      (v : (F.presheaf.value x).obj d) (c : C.obj d) :
      ((ihom.ev K).app (G.presheaf.value x)).app d ⟨k, (invApp x).app d ⟨v, c⟩⟩ =
        (evP.app x).app d ⟨v, ⟨k, c⟩⟩ := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (MonoidalClosed.uncurry_curry
        ((α_ K (F.presheaf.value x) C).inv ≫ ((β_ K (F.presheaf.value x)).hom ▷ C) ≫
          (α_ (F.presheaf.value x) K C).hom ≫ evP.app x)) d) ⟨k, ⟨v, c⟩⟩
    rw [MonoidalClosed.uncurry_eq, sset_comp_app, sset_whiskerLeft_app,
      sset_comp_app, sset_associator_inv_app, sset_comp_app, sset_whiskerRight_app,
      sset_braiding_hom_app, sset_comp_app, sset_associator_hom_app] at h
    exact h
  let invP : SimplicialPresheaf.ParameterizedTransformation F.presheaf
      (cotensorObject K G).presheaf C :=
    { app := invApp
      naturality := fun x y ↦ by
        rw [SimplicialPresheafDiagram.cotensorObject_action]
        apply MonoidalClosed.uncurry_injective
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨k, h, v, c⟩
        rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
        change ((ihom.ev K).app (G.presheaf.value x)).app d
            ⟨k, (invApp x).app d ⟨(F.presheaf.action x y).app d ⟨h, v⟩, c⟩⟩ =
          ((ihom.ev K).app (G.presheaf.value x)).app d
            ⟨k, (SimplicialPresheafDiagram.powerAction K G x y).app d ⟨h, (invApp y).app d ⟨v, c⟩⟩⟩
        rw [hInvEv, SimplicialPresheafDiagram.powerAction_eval, hInvEv]
        exact evP.naturality_app x y d h v ⟨k, c⟩ }
  let mInv : C ⟶ A := mappingHomEquiv invP
  have hm_ev : MonoidalClosed.uncurry m =
      ((β_ K A).hom ≫ (A ◁ cMap) ≫ eComp SSet.{u} F (cotensorObject K G) G) :=
    MonoidalClosed.uncurry_curry _
  refine ⟨⟨mInv, ?_, ?_⟩⟩
  · apply mappingHomEquiv.symm.injective
    apply SimplicialPresheaf.ParameterizedTransformation.ext; funext x
    apply MonoidalClosed.uncurry_injective
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨k, v, a⟩
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
    change ((ihom.ev K).app (G.presheaf.value x)).app d
        ⟨k, (((mInv.app d (m.app d a)).app x).app d) ⟨v, stdSimplex.objEquiv.symm (𝟙 d.unop)⟩⟩ =
      ((ihom.ev K).app (G.presheaf.value x)).app d
        ⟨k, ((a.app x).app d) ⟨v, stdSimplex.objEquiv.symm (𝟙 d.unop)⟩⟩
    have h1 : ((ihom.ev K).app (G.presheaf.value x)).app d
        ⟨k, (((mInv.app d (m.app d a)).app x).app d)
          ⟨v, stdSimplex.objEquiv.symm (𝟙 d.unop)⟩⟩ =
        (evP.app x).app d ⟨v, ⟨k, m.app d a⟩⟩ := by
      dsimp only [mInv]
      rw [mappingHomEquiv_app_app]
      dsimp only [invP]
      refine (hInvEv x d k v _).trans ?_
      simp
    have h2 : (evP.app x).app d ⟨v, ⟨k, m.app d a⟩⟩ =
        (((MonoidalClosed.uncurry m).app d ⟨k, a⟩).app x).app d
          ⟨v, stdSimplex.objEquiv.symm (𝟙 d.unop)⟩ := by
      dsimp only [evP]
      rw [mappingHomEquiv_symm_app, MonoidalClosed.uncurry_eq, sset_comp_app, sset_whiskerLeft_app]
    rw [h1, h2, hm_ev, sset_comp_app, sset_braiding_hom_app, sset_comp_app, sset_whiskerLeft_app]
    change (((cMap.app d k).app x).app d)
      ⟨(a.app x).app d ⟨v, stdSimplex.objEquiv.symm (𝟙 d.unop)⟩,
        stdSimplex.objEquiv.symm (𝟙 d.unop)⟩ = _
    dsimp only [cMap]
    refine (presheafTensorHom_counit_app B G K d k x d _ _).trans ?_
    simp
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, hm_ev]
    apply mappingHomEquiv.symm.injective
    apply SimplicialPresheaf.ParameterizedTransformation.ext; funext x
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨v, ⟨k, c⟩⟩
    rw [mappingHomEquiv_symm_app, mappingHomEquiv_symm_app, sset_comp_app, sset_whiskerLeft_app,
      sset_comp_app, sset_braiding_hom_app, sset_comp_app, sset_whiskerLeft_app]
    change (((cMap.app d k).app x).app d)
      ⟨(((mInv.app d c).app x).app d) ⟨v, stdSimplex.objEquiv.symm (𝟙 d.unop)⟩,
        stdSimplex.objEquiv.symm (𝟙 d.unop)⟩ =
      (evP.app x).app d ⟨v, ⟨k, c⟩⟩
    dsimp only [cMap, mInv]
    refine (presheafTensorHom_counit_app B G K d k x d _ _).trans ?_
    erw [mappingHomEquiv_app_app]
    dsimp only [invP]
    refine (hInvEv x d _ v _).trans ?_
    simp

/-- Explicit `SimplicialTensorCotensor` structure on `SimplicialPresheafDiagram B`. -/
def simplicialPresheafTensorCotensor :
    SimplicialTensorCotensor (C := SimplicialPresheafDiagram B) where
  tensor := presheafTensor B
  cotensor := cotensorBifunctor B
  tensorHom := presheafTensorHom B
  tensorCotensor := presheafTensorCotensor B
  isIso_tensor := presheaf_isIso_tensor B
  isIso_cotensor := presheaf_isIso_cotensor B

/-- The cofibrations of `projectiveModelCategory B` are the projective cofibrations. -/
theorem projectiveModelCategory_cofibrations :
    letI := projectiveModelCategory B
    cofibrations (SimplicialPresheafDiagram B) = SimplicialPresheafDiagram.projectiveCofibrations B :=
  by ext; exact Iff.rfl

/-- The weak equivalences of `projectiveModelCategory B` are pointwise. -/
theorem projectiveModelCategory_weakEquivalences :
    letI := projectiveModelCategory B
    weakEquivalences (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveWeakEquivalences B :=
  by ext; exact Iff.rfl

/-- The fibrations of `projectiveModelCategory B` are pointwise. -/
theorem projectiveModelCategory_fibrations :
    letI := projectiveModelCategory B
    fibrations (SimplicialPresheafDiagram B) = SimplicialPresheafDiagram.projectiveFibrations B :=
  by ext; exact Iff.rfl

private theorem projective_fibrations_iff {F G : SimplicialPresheafDiagram B} (a : F ⟶ G) :
    letI := projectiveModelCategory B
    fibrations (SimplicialPresheafDiagram B) a ↔
      ∀ x : B, SSet.modelCategoryQuillen.J.rlp (component a x) := Iff.rfl

private theorem projective_weakEquivalences_iff {F G : SimplicialPresheafDiagram B} (a : F ⟶ G) :
    letI := projectiveModelCategory B
    weakEquivalences (SimplicialPresheafDiagram B) a ↔
      ∀ x : B, simplicialGeometricWeakEquivalences (component a x) := Iff.rfl

private theorem rlp_monomorphisms_pullbackObjObjπ_of_mono_of_rlp {K L E D : SSet.{u}}
    {j : K ⟶ L} {p : E ⟶ D} [Mono j] (hp : (monomorphisms SSet.{u}).rlp p)
    (sq : MonoidalClosed.internalHom.PullbackObjObj j p) :
    (monomorphisms SSet.{u}).rlp sq.π := by
  intro A M u hu
  have : Mono u := hu
  let sq_prod := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) j u
  rw [← MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff sq_prod sq]
  have hmono : Mono sq_prod.ι :=
    (SSet.modelCategoryQuillen.cofibration_iff _).1
      (kanQuillen_cartesian_pushoutProduct sq_prod
        ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)
        ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)).1
  exact hp sq_prod.ι hmono

private theorem rlp_monomorphisms_pullbackObjObjπ_of_anodyne_of_fibration {K L E D : SSet.{u}}
    {j : K ⟶ L} {p : E ⟶ D} (hj : anodyneExtensions j) (hp : Fibration p)
    (sq : MonoidalClosed.internalHom.PullbackObjObj j p) :
    (monomorphisms SSet.{u}).rlp sq.π := by
  intro A M u hu
  have : Mono u := hu
  let sq_prod := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) j u
  rw [← MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff sq_prod sq]
  exact SSet.anodyneExtensions_pushoutObjObjι' sq_prod hj p
    ((SSet.modelCategoryQuillen.fibration_iff p).1 hp)

/-- The projective model structure on `SimplicialPresheafDiagram B` satisfies the
simplicial pushout-product axiom. -/
theorem simplicialPresheaf_isModelCompatible :
    letI := projectiveModelCategory B
    (simplicialPresheafTensorCotensor B).IsModelCompatible := by
  let := projectiveModelCategory B
  have hmap (T : SSet.{u}) {X Y : SimplicialPresheafDiagram B} (f : X ⟶ Y) (x : B) :
      component (((cotensorBifunctor B).obj (op T)).map f) x = (ihom T).map (component f x) :=
    SimplicialPresheafDiagram.cotensorMap_id_parameter T f x
  have happ {K L : SSet.{u}} (k : K ⟶ L) (Z : SimplicialPresheafDiagram B) (x : B) :
      component (((cotensorBifunctor B).map k.op).app Z) x =
        (internalHom.map k.op).app (Z.presheaf.value x) :=
    SimplicialPresheafDiagram.cotensorMap_id_diagram k Z x
  let mkSq {K L : SSet.{u}} {E D : SimplicialPresheafDiagram B} (j : K ⟶ L) (p : E ⟶ D)
      (x : B) : MonoidalClosed.internalHom.PullbackObjObj j (component p x) :=
    let sq := Functor.PullbackObjObj.ofHasPullback (cotensorBifunctor B) j p
    { pt := sq.pt.presheaf.value x
      fst := component sq.fst x
      snd := component sq.snd x
      isPullback := by
        let : PreservesLimitsOfShape WalkingCospan (SimplicialPresheafDiagram.valueFunctor x) :=
          SimplicialPresheafDiagram.preservesLimitsOfShape_valueFunctor x
        have h := sq.isPullback.map (SimplicialPresheafDiagram.valueFunctor x)
        change IsPullback (component sq.fst x) (component sq.snd x)
          (component (((cotensorBifunctor B).obj (op K)).map p) x)
          (component (((cotensorBifunctor B).map j.op).app D) x) at h
        rw [hmap, happ] at h
        exact h
      π := component sq.π x
      π_fst := by rw [← component_comp, sq.π_fst, happ]
      π_snd := by rw [← component_comp, sq.π_snd, hmap]; rfl }
  refine ⟨?_, ?_⟩
  · intro P Q K L i j hi hj
    rw [cofibration_iff, ← trivialFibrations_llp]
    intro E D p hp
    rw [(simplicialPresheafTensorCotensor B).hasLiftingProperty_cotensorComparison]
    have hi' : cofibrations (SimplicialPresheafDiagram B) i := (cofibration_iff i).1 hi
    rw [← trivialFibrations_llp] at hi'
    apply hi'
    have hp_fib := (projective_fibrations_iff B p).1 hp.1
    have hp_we := (projective_weakEquivalences_iff B p).1 hp.2
    have hV : ∀ x : B, (monomorphisms SSet.{u}).rlp
        (SimplicialPresheafDiagram.component
          ((simplicialPresheafTensorCotensor B).cotensorComparison j p) x) := by
      intro x
      have hpV_fib : Fibration (SimplicialPresheafDiagram.component p x) :=
        (SSet.modelCategoryQuillen.fibration_iff _).2 (hp_fib x)
      have hpV_rlp : (monomorphisms SSet.{u}).rlp (SimplicialPresheafDiagram.component p x) :=
        (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2 (hp_we x)
      exact rlp_monomorphisms_pullbackObjObjπ_of_mono_of_rlp hpV_rlp (mkSq j p x)
    refine ⟨(projective_fibrations_iff B _).2 (fun x ↦
        antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (hV x)),
      (projective_weakEquivalences_iff B _).2 (fun x ↦ ?_)⟩
    have : Fibration (SimplicialPresheafDiagram.component
        ((simplicialPresheafTensorCotensor B).cotensorComparison j p) x) :=
      (SSet.modelCategoryQuillen.fibration_iff _).2
        (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (hV x))
    exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 (hV x)
  · intro P Q K L i j hi hj htriv
    rw [← fibrations_llp]
    intro E D p hp
    rw [(simplicialPresheafTensorCotensor B).hasLiftingProperty_cotensorComparison]
    have hp_fib := (projective_fibrations_iff B p).1 hp
    rcases htriv with hi_we | hj_anod
    · have hi' : trivialCofibrations (SimplicialPresheafDiagram B) i :=
        ⟨(cofibration_iff i).1 hi, (weakEquivalence_iff i).1 hi_we⟩
      rw [← fibrations_llp] at hi'
      apply hi'
      rw [projective_fibrations_iff]
      intro x
      have : Fibration (SimplicialPresheafDiagram.component p x) :=
        (SSet.modelCategoryQuillen.fibration_iff _).2 (hp_fib x)
      exact (SSet.modelCategoryQuillen.fibration_iff _).1 (SSet.fibration_pullbackObjObjπ (mkSq j p x))
    · have hi' : cofibrations (SimplicialPresheafDiagram B) i := (cofibration_iff i).1 hi
      rw [← trivialFibrations_llp] at hi'
      apply hi'
      have hV : ∀ x : B, (monomorphisms SSet.{u}).rlp
          (SimplicialPresheafDiagram.component
            ((simplicialPresheafTensorCotensor B).cotensorComparison j p) x) := by
        intro x
        have hpV : Fibration (SimplicialPresheafDiagram.component p x) :=
          (SSet.modelCategoryQuillen.fibration_iff _).2 (hp_fib x)
        exact rlp_monomorphisms_pullbackObjObjπ_of_anodyne_of_fibration hj_anod hpV (mkSq j p x)
      refine ⟨(projective_fibrations_iff B _).2 (fun x ↦
          antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (hV x)),
        (projective_weakEquivalences_iff B _).2 (fun x ↦ ?_)⟩
      have : Fibration (SimplicialPresheafDiagram.component
          ((simplicialPresheafTensorCotensor B).cotensorComparison j p) x) :=
        (SSet.modelCategoryQuillen.fibration_iff _).2
          (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (hV x))
      exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 (hV x)

/-- `SimplicialPresheafDiagram B` with its projective model structure is a
simplicial model category. -/
theorem isSimplicialModelCategory_simplicialPresheafDiagram :
    letI := projectiveModelCategory B
    IsSimplicialModelCategory.{u} (SimplicialPresheafDiagram B) :=
  ⟨simplicialPresheafTensorCotensor B, simplicialPresheaf_isModelCompatible B⟩

/-- The coherent nerve of the fibrant-cofibrant simplicial presheaves on `B`, the
model `P''` of HTT §5.1.1, is an ∞-category. -/
theorem bifibrantNerve_simplicialPresheafDiagram_quasicategory :
    letI := projectiveModelCategory B
    (simplicialNerveFunctor.obj
      (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (SimplicialPresheafDiagram B))).Quasicategory :=
  letI := projectiveModelCategory B
  bifibrantNerve_quasicategory.{u, u + 1, u, u + 1} (SimplicialPresheafDiagram B)
    (isSimplicialModelCategory_simplicialPresheafDiagram B)

end SimplicialModel

end
end HigherToposTheory.PresheafModels
