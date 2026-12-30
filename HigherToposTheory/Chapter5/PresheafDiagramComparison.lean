module

public import HigherToposTheory.Chapter5.PresheafStrictificationModel
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter2.CoherentDiagramMapping
import all HigherToposTheory.Chapter1.EnrichedDiagramTensors

/-!
# The two models of `P''(φ)` in HTT Proposition 5.1.1.1

[HTT Proposition 5.1.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=334)
uses one simplicial category `(Set_Δ^{Bᵒᵖ})°` as the common source of the maps
`f : P''(φ) ⟶ P(S)` and `g : P''(φ) ⟶ P'(S)`. In the Book the map `f` is built on strict
enriched diagrams `Bᵒᵖ ⟶ SSet` (`EnrichedFunctorCategory`, with the end enrichment
`diagramEnrichedHom`) and the map `g` on `SimplicialPresheafDiagram B`
(with the mapping spaces `SimplicialPresheaf.enrichedMapping`).

This file identifies the two. For diagrams `F` and `G`, both mapping spaces represent the
`K`-parametrized enriched transformations, so they are isomorphic
(`homToDiagram`, `diagramToHom`), compatibly with identities and composition. The
projective model structures have the same fibrations and weak equivalences, so they have
the same fibrant-cofibrant objects. The coherent nerves of the two fibrant-cofibrant
simplicial categories are therefore isomorphic (`presheafModelNerveIso`).
-/

@[expose] public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open HigherToposTheory.EnrichedFunctorCategory (diagramEnrichedHom diagramEnrichedHomProjection
  diagramEnrichedHomEquiv diagramEnrichedHomEquiv_app diagramEnrichedHom_ext
  diagramEnrichedHomEquiv_symm_projection)
open HigherToposTheory.SimplicialPresheaf.ParameterizedTransformation (mappingHomEquiv)
open HigherToposTheory.NativeCoherentOpposite HigherToposTheory.StrictSimplicialDiagrams
open scoped Simplicial SimplicialSelfEnrichment

universe u

namespace HigherToposTheory.PresheafModels

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Mapping spaces -/

section HomComparison

variable {B : SmallSimplicialCategory.{u}}

/-- A simplicial presheaf diagram on `B` as a strict enriched diagram `Bᵒᵖ ⟶ SSet`. -/
abbrev strictDiagram (F : SimplicialPresheafDiagram B) :
    EnrichedFunctorCategory SSet.{u} (O B) SSet.{u} :=
  EnrichedFunctorCategory.of F.presheaf

private theorem ev_app_eq_uncurry {A K X : SSet.{u}} (f : K ⟶ (ihom A).obj X)
    (d : SimplexCategoryᵒᵖ) (v : A.obj d) (k : K.obj d) :
    ((ihom.ev A).app X).app d ⟨v, f.app d k⟩ = (uncurry f).app d ⟨v, k⟩ := by
  rw [uncurry_eq]
  rfl

private theorem ev_curry_app {A K X : SSet.{u}} (f : A ⊗ K ⟶ X)
    (d : SimplexCategoryᵒᵖ) (v : A.obj d) (k : K.obj d) :
    ((ihom.ev A).app X).app d ⟨v, (curry f).app d k⟩ = f.app d ⟨v, k⟩ := by
  rw [ev_app_eq_uncurry, uncurry_curry]

private theorem uncurry_comp_app {A K H X Y : SSet.{u}} (f : K ⟶ (ihom A).obj X)
    (g : H ⟶ (ihom X).obj Y) (d : SimplexCategoryᵒᵖ) (v : A.obj d) (k : K.obj d) (h : H.obj d) :
    (uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp A X Y)).app d ⟨v, ⟨k, h⟩⟩ =
      (uncurry g).app d ⟨(uncurry f).app d ⟨v, k⟩, h⟩ := by
  rw [← ev_app_eq_uncurry, ← ev_app_eq_uncurry]
  change ((ihom.ev A).app Y).app d ⟨v, (curry (compTranspose A X Y)).app d _⟩ = _
  rw [ev_curry_app]
  rfl

private theorem presheaf_action_app (F : SimplicialPresheafDiagram B) (x y : B)
    (d : SimplexCategoryᵒᵖ) (h : (x ⟶[SSet.{u}] y).obj d) (v : (F.presheaf.value y).obj d) :
    (F.presheaf.action x y).app d ⟨h, v⟩ = (uncurry (F.presheaf.map (op y) (op x))).app d ⟨v, h⟩ :=
  rfl

/-- An enriched naturality square in the self-enrichment of `SSet`, read on simplices. -/
theorem sset_enrichedSquare_iff {K H FX FY GX GY : SSet.{u}} (Fm : H ⟶ (ihom FY).obj FX)
    (Gm : H ⟶ (ihom GY).obj GX) (cX : K ⟶ (ihom FX).obj GX) (cY : K ⟶ (ihom FY).obj GY) :
    (β_ K H).hom ≫ (Fm ⊗ₘ cX) ≫ MonoidalClosed.comp FY FX GX =
        (cY ⊗ₘ Gm) ≫ MonoidalClosed.comp FY GY GX ↔
      ∀ (d : SimplexCategoryᵒᵖ) (h : H.obj d) (v : FY.obj d) (k : K.obj d),
        (uncurry cX).app d ⟨(uncurry Fm).app d ⟨v, h⟩, k⟩ =
          (uncurry Gm).app d ⟨(uncurry cY).app d ⟨v, k⟩, h⟩ := by
  have hL (d : SimplexCategoryᵒᵖ) (v : FY.obj d) (k : K.obj d) (h : H.obj d) :
      (uncurry ((β_ K H).hom ≫ (Fm ⊗ₘ cX) ≫ MonoidalClosed.comp FY FX GX)).app d ⟨v, ⟨k, h⟩⟩ =
        (uncurry cX).app d ⟨(uncurry Fm).app d ⟨v, h⟩, k⟩ := by
    rw [uncurry_natural_left]
    exact uncurry_comp_app Fm cX d v h k
  have hR (d : SimplexCategoryᵒᵖ) (v : FY.obj d) (k : K.obj d) (h : H.obj d) :
      (uncurry ((cY ⊗ₘ Gm) ≫ MonoidalClosed.comp FY GY GX)).app d ⟨v, ⟨k, h⟩⟩ =
        (uncurry Gm).app d ⟨(uncurry cY).app d ⟨v, k⟩, h⟩ :=
    uncurry_comp_app cY Gm d v k h
  constructor
  · intro hc d h v k
    rw [← hL, ← hR, hc]
  · intro hc
    apply uncurry_injective
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨v, k, h⟩
    exact (hL d v k h).trans ((hc d h v k).trans (hR d v k h).symm)

variable {F G H : SimplicialPresheafDiagram B} {K : SSet.{u}}

/-- A parametrized transformation as a graded transformation of strict diagrams. -/
def gradedOfParam (a : SimplicialPresheaf.ParameterizedTransformation F.presheaf G.presheaf K) :
    GradedNatTrans ((Center.ofBraided SSet.{u}).obj K) (strictDiagram F).toEnrichedFunctor
      (strictDiagram G).toEnrichedFunctor where
  app X := curry (a.app X.unop)
  naturality X Y := (sset_enrichedSquare_iff (F.presheaf.map X Y) (G.presheaf.map X Y)
    (curry (a.app Y.unop)) (curry (a.app X.unop))).2 (fun d h v k ↦ by
      simp only [uncurry_curry]
      exact a.naturality_app Y.unop X.unop d h v k)

/-- A graded transformation of strict diagrams as a parametrized transformation. -/
def paramOfGraded (p : GradedNatTrans ((Center.ofBraided SSet.{u}).obj K) (strictDiagram F).toEnrichedFunctor
      (strictDiagram G).toEnrichedFunctor) :
    SimplicialPresheaf.ParameterizedTransformation F.presheaf G.presheaf K where
  app x := uncurry (p.app (op x))
  naturality x y := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨h, v, k⟩
    exact (sset_enrichedSquare_iff (F.presheaf.map (op y) (op x)) (G.presheaf.map (op y) (op x))
      (p.app (op x)) (p.app (op y))).1 (p.naturality (op y) (op x)) d h v k

theorem paramOfGraded_gradedOfParam
    (a : SimplicialPresheaf.ParameterizedTransformation F.presheaf G.presheaf K) :
    paramOfGraded (gradedOfParam a) = a := by
  apply SimplicialPresheaf.ParameterizedTransformation.ext
  funext x
  exact uncurry_curry _


theorem gradedOfParam_app (a : SimplicialPresheaf.ParameterizedTransformation F.presheaf G.presheaf K)
    (x : B) : (gradedOfParam a).app (op x) = curry (a.app x) := rfl

theorem paramOfGraded_app (p : GradedNatTrans ((Center.ofBraided SSet.{u}).obj K) (strictDiagram F).toEnrichedFunctor
      (strictDiagram G).toEnrichedFunctor) (x : B) :
    (paramOfGraded p).app x = uncurry (p.app (op x)) := rfl

variable (F G H)

/-- The evaluation family of the mapping space of simplicial presheaf diagrams. -/
abbrev mappingEval : SimplicialPresheaf.ParameterizedTransformation F.presheaf G.presheaf
    (SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf) :=
  mappingHomEquiv.symm (𝟙 _)

/-- The comparison from the mapping space of simplicial presheaf diagrams to the end
enrichment of the corresponding strict diagrams. -/
def homToDiagram :
    SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf ⟶
      diagramEnrichedHom (strictDiagram F).toEnrichedFunctor
        (strictDiagram G).toEnrichedFunctor :=
  (diagramEnrichedHomEquiv _ _ _).symm (gradedOfParam (mappingEval F G))

/-- The graded transformation given by the projections of the enriched hom. -/
def projectionGraded (F G : SimplicialPresheafDiagram B) :
    GradedNatTrans ((Center.ofBraided SSet.{u}).obj
        (diagramEnrichedHom (strictDiagram F).toEnrichedFunctor
          (strictDiagram G).toEnrichedFunctor))
      (strictDiagram F).toEnrichedFunctor (strictDiagram G).toEnrichedFunctor where
  app x := diagramEnrichedHomProjection (strictDiagram F).toEnrichedFunctor
    (strictDiagram G).toEnrichedFunctor x
  naturality x y := by
    simpa only [diagramEnrichedHomEquiv_app, Category.id_comp] using
      (diagramEnrichedHomEquiv (strictDiagram F).toEnrichedFunctor
        (strictDiagram G).toEnrichedFunctor _ (𝟙 _)).naturality x y

/-- The comparison from the end enrichment of strict diagrams to the mapping space of
simplicial presheaf diagrams. -/
def diagramToHom :
    diagramEnrichedHom (strictDiagram F).toEnrichedFunctor
        (strictDiagram G).toEnrichedFunctor ⟶
      SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf :=
  mappingHomEquiv (paramOfGraded (projectionGraded F G))

theorem homToDiagram_π (x : B) :
    homToDiagram F G ≫ diagramEnrichedHomProjection (strictDiagram F).toEnrichedFunctor
      (strictDiagram G).toEnrichedFunctor (op x) =
      curry ((mappingEval F G).app x) :=
  diagramEnrichedHomEquiv_symm_projection _ (op x)

private theorem mappingHomEquiv_symm_comp {L : SSet.{u}} (f : K ⟶ L)
    (a : SimplicialPresheaf.ParameterizedTransformation F.presheaf G.presheaf L) :
    mappingHomEquiv.symm (f ≫ mappingHomEquiv a) = a.reparameterize f := by
  rw [← SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv_reparameterize,
    Equiv.symm_apply_apply]

theorem homToDiagram_diagramToHom : homToDiagram F G ≫ diagramToHom F G = 𝟙 _ := by
  apply mappingHomEquiv.symm.injective
  rw [diagramToHom, mappingHomEquiv_symm_comp]
  apply SimplicialPresheaf.ParameterizedTransformation.ext
  funext x
  change F.presheaf.value x ◁ homToDiagram F G ≫
    uncurry (diagramEnrichedHomProjection (strictDiagram F).toEnrichedFunctor
      (strictDiagram G).toEnrichedFunctor (op x)) = _
  rw [← uncurry_natural_left, homToDiagram_π, uncurry_curry]

theorem diagramToHom_homToDiagram : diagramToHom F G ≫ homToDiagram F G = 𝟙 _ := by
  apply diagramEnrichedHom_ext
  rintro ⟨x⟩
  rw [Category.assoc, homToDiagram_π, ← curry_natural_left, Category.id_comp]
  have h : (mappingEval F G).reparameterize (diagramToHom F G) =
      paramOfGraded (projectionGraded F G) := by
    rw [← mappingHomEquiv_symm_comp, Equiv.apply_symm_apply, Category.comp_id, diagramToHom,
      Equiv.symm_apply_apply]
  change curry (((mappingEval F G).reparameterize (diagramToHom F G)).app x) = _
  rw [h, paramOfGraded_app, curry_uncurry]
  rfl

/-- The mapping spaces of the two models of simplicial presheaves are isomorphic. -/
def homDiagramIso :
    SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf ≅
      diagramEnrichedHom (strictDiagram F).toEnrichedFunctor
        (strictDiagram G).toEnrichedFunctor where
  hom := homToDiagram F G
  inv := diagramToHom F G
  hom_inv_id := homToDiagram_diagramToHom F G
  inv_hom_id := diagramToHom_homToDiagram F G

theorem homToDiagram_id :
    (SimplicialPresheafDiagram.simplicialEnrichment B).id F ≫ homToDiagram F F =
      eId SSet.{u} (strictDiagram F) := by
  apply diagramEnrichedHom_ext
  rintro ⟨x⟩
  rw [Category.assoc, homToDiagram_π, EnrichedFunctorCategory.diagram_eId_π]
  change _ = MonoidalClosed.id (F.presheaf.value x)
  rw [MonoidalClosed.id_eq, ← curry_natural_left]
  congr 1

theorem homToDiagram_comp :
    (SimplicialPresheafDiagram.simplicialEnrichment B).comp F G H ≫ homToDiagram F H =
      (homToDiagram F G ⊗ₘ homToDiagram G H) ≫
        eComp SSet.{u} (strictDiagram F) (strictDiagram G) (strictDiagram H) := by
  apply diagramEnrichedHom_ext
  rintro ⟨x⟩
  rw [Category.assoc, homToDiagram_π, Category.assoc, EnrichedFunctorCategory.diagram_eComp_π,
    ← Category.assoc, tensorHom_comp_tensorHom, homToDiagram_π, homToDiagram_π]
  apply uncurry_injective
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨v, a, b⟩
  refine Eq.trans ?_ (uncurry_comp_app (curry ((mappingEval F G).app x))
    (curry ((mappingEval G H).app x)) d v a b).symm
  rw [uncurry_curry, uncurry_curry, uncurry_natural_left, uncurry_curry]
  rfl

theorem diagramToHom_id :
    eId SSet.{u} (strictDiagram F) ≫ diagramToHom F F =
      (SimplicialPresheafDiagram.simplicialEnrichment B).id F := by
  rw [← homToDiagram_id, Category.assoc, homToDiagram_diagramToHom]
  exact Category.comp_id _

theorem diagramToHom_comp :
    eComp SSet.{u} (strictDiagram F) (strictDiagram G) (strictDiagram H) ≫ diagramToHom F H =
      (diagramToHom F G ⊗ₘ diagramToHom G H) ≫
        (SimplicialPresheafDiagram.simplicialEnrichment B).comp F G H := by
  have h1 : (diagramToHom F G ⊗ₘ diagramToHom G H) ≫ (homToDiagram F G ⊗ₘ homToDiagram G H) =
      𝟙 _ := by
    rw [tensorHom_comp_tensorHom, diagramToHom_homToDiagram, diagramToHom_homToDiagram]
    exact tensorHom_id _ _
  calc _ = ((diagramToHom F G ⊗ₘ diagramToHom G H) ≫ (homToDiagram F G ⊗ₘ homToDiagram G H)) ≫
        eComp SSet.{u} (strictDiagram F) (strictDiagram G) (strictDiagram H) ≫
          diagramToHom F H := by rw [h1]; exact (Category.id_comp _).symm
    _ = (diagramToHom F G ⊗ₘ diagramToHom G H) ≫
        ((SimplicialPresheafDiagram.simplicialEnrichment B).comp F G H ≫ homToDiagram F H) ≫
          diagramToHom F H := by rw [homToDiagram_comp]; simp only [Category.assoc]
    _ = _ := congrArg (fun t ↦ (diagramToHom F G ⊗ₘ diagramToHom G H) ≫ t)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (homToDiagram_diagramToHom F H)).trans
        (Category.comp_id _)))

end HomComparison

/-! ### Model structures and fibrant-cofibrant objects -/

section ModelTransfer

open Functor in
/-- An equivalence of model categories that preserves and reflects trivial fibrations
preserves and reflects cofibrant objects. -/
theorem isCofibrant_iff_of_equivalence {C D : Type*} [Category* C] [Category* D]
    [ModelCategory C] [ModelCategory D] (e : C ≌ D)
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), trivialFibrations C f ↔ trivialFibrations D (e.functor.map f))
    (X : C) : IsCofibrant X ↔ IsCofibrant (e.functor.obj X) := by
  rw [isCofibrant_iff_of_isInitial (initial.to X) initialIsInitial,
    isCofibrant_iff_of_isInitial (e.functor.map (initial.to X))
      (initialIsInitial.isInitialObj e.functor _), cofibration_iff, cofibration_iff,
    ← trivialFibrations_llp, ← trivialFibrations_llp]
  constructor
  · intro hi A B q hq
    let a : Arrow.mk (e.functor.map (e.inverse.map q)) ≅ Arrow.mk q :=
      Arrow.isoMk (e.counitIso.app A) (e.counitIso.app B) (e.counit.naturality q).symm
    have hq' : trivialFibrations C (e.inverse.map q) :=
      (h _).2 (((trivialFibrations D).arrow_mk_iso_iff a).2 hq)
    have h1 := hi _ hq'
    rw [← e.functor.hasLiftingProperty_iff_of_isEquivalence] at h1
    exact (HasLiftingProperty.iff_of_arrow_iso_right _ a).1 h1
  · intro hi A B p hp
    exact (e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).1 (hi _ ((h p).1 hp))

/-- An equivalence of model categories that preserves and reflects fibrations
preserves and reflects fibrant objects. -/
theorem isFibrant_iff_of_equivalence {C D : Type*} [Category* C] [Category* D]
    [ModelCategory C] [ModelCategory D] (e : C ≌ D)
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), fibrations C f ↔ fibrations D (e.functor.map f))
    (X : C) : IsFibrant X ↔ IsFibrant (e.functor.obj X) := by
  rw [isFibrant_iff_of_isTerminal (terminal.from X) terminalIsTerminal,
    isFibrant_iff_of_isTerminal (e.functor.map (terminal.from X))
      (terminalIsTerminal.isTerminalObj e.functor _), fibration_iff, fibration_iff, h]

variable (B : SmallSimplicialCategory.{u})

attribute [local instance] kanQuillenModelCategory

/-- The ordinary equivalence between simplicial presheaf diagrams and strict diagrams. -/
abbrev strictDiagramEquiv :
    SimplicialPresheafDiagram B ≌ EnrichedFunctorCategory SSet.{u} (O B) SSet.{u} :=
  simplicialPresheafDiagramEquiv B

theorem strictDiagramEquiv_fibrations {F G : SimplicialPresheafDiagram B} (a : F ⟶ G) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory B
    letI := (strictPresheafModel B).model
    fibrations _ a ↔ fibrations _ ((strictDiagramEquiv B).functor.map a) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory B
  let := (strictPresheafModel B).model
  rw [(strictPresheafModel B).fibrations_eq, projectiveModelCategory_fibrations]
  refine ⟨fun h X ↦ ?_, fun h x ↦ ?_⟩
  · change fibrations SSet.{u} (EnrichedFunctorCategory.component
      ((simplicialPresheafDiagramEquiv B).functor.map a) (op X.unop))
    rw [simplicialPresheafDiagramEquiv_functor_map_component, ← kanQuillen_J_rlp]
    exact h X.unop
  · have hx := h (op x)
    rw [simplicialPresheafDiagramEquiv_functor_map_component, ← kanQuillen_J_rlp] at hx
    exact hx

theorem strictDiagramEquiv_weakEquivalences {F G : SimplicialPresheafDiagram B} (a : F ⟶ G) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory B
    letI := (strictPresheafModel B).model
    weakEquivalences _ a ↔ weakEquivalences _ ((strictDiagramEquiv B).functor.map a) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory B
  let := (strictPresheafModel B).model
  rw [(strictPresheafModel B).weakEquivalences_eq, projectiveModelCategory_weakEquivalences]
  refine ⟨fun h X ↦ ?_, fun h x ↦ ?_⟩
  · change weakEquivalences SSet.{u} (EnrichedFunctorCategory.component
      ((simplicialPresheafDiagramEquiv B).functor.map a) (op X.unop))
    rw [simplicialPresheafDiagramEquiv_functor_map_component]
    exact h X.unop
  · have hx := h (op x)
    rw [simplicialPresheafDiagramEquiv_functor_map_component] at hx
    exact hx

/-- A simplicial presheaf diagram is projectively cofibrant exactly when the corresponding
strict diagram is projectively cofibrant. -/
theorem isCofibrant_strictDiagram_iff (F : SimplicialPresheafDiagram B) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory B
    letI := (strictPresheafModel B).model
    IsCofibrant F ↔ IsCofibrant (strictDiagram F) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory B
  let := (strictPresheafModel B).model
  refine isCofibrant_iff_of_equivalence (strictDiagramEquiv B) (fun X Y f ↦ ?_) F
  exact and_congr (strictDiagramEquiv_fibrations B f) (strictDiagramEquiv_weakEquivalences B f)

/-- A simplicial presheaf diagram is projectively fibrant exactly when the corresponding
strict diagram is projectively fibrant. -/
theorem isFibrant_strictDiagram_iff (F : SimplicialPresheafDiagram B) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory B
    letI := (strictPresheafModel B).model
    IsFibrant F ↔ IsFibrant (strictDiagram F) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory B
  let := (strictPresheafModel B).model
  exact isFibrant_iff_of_equivalence (strictDiagramEquiv B)
    (fun X Y f ↦ strictDiagramEquiv_fibrations B f) F

end ModelTransfer


end

end HigherToposTheory.PresheafModels

end

/-! ### The fibrant-cofibrant simplicial categories and their coherent nerves -/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra MonoidalCategory Opposite SSet
open HigherToposTheory.NativeCoherentOpposite HigherToposTheory.StrictSimplicialDiagrams
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.PresheafModels

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Bifibrant

variable (B : SmallSimplicialCategory.{u})

attribute [local instance] kanQuillenModelCategory simplicialPresheafEnrichedOrdinaryCategory

local instance presheafProjectiveModel : ModelCategory (SimplicialPresheafDiagram B) :=
  SimplicialPresheafDiagram.projectiveModelCategory B

local instance strictProjectiveModel :
    ModelCategory (EnrichedFunctorCategory SSet.{u} (O B) SSet.{u}) :=
  (strictPresheafModel B).model

local instance presheafBifibrantEnrichment :
    EnrichedCategory SSet.{u} (ULift.{u + 1} (BifibrantObject (SimplicialPresheafDiagram B))) :=
  uliftEnrichment (BifibrantObject (SimplicialPresheafDiagram B))

/-- The fibrant-cofibrant simplicial presheaf diagrams, as fibrant-cofibrant strict diagrams. -/
def presheafToStrictBifibrant :
    EnrichedFunctor SSet.{u} (ULift.{u + 1} (BifibrantObject (SimplicialPresheafDiagram B)))
      (bifibrantDiagrams (O B) (⊤ : ObjectProperty SSet.{u})).FullSubcategory where
  obj X := ⟨strictDiagram X.down.obj, fun _ ↦ trivial,
    (isCofibrant_strictDiagram_iff B X.down.obj).1 X.down.property.1,
    (isFibrant_strictDiagram_iff B X.down.obj).1 X.down.property.2⟩
  map X Y := homToDiagram X.down.obj Y.down.obj
  map_id X := homToDiagram_id X.down.obj
  map_comp X Y Z := homToDiagram_comp X.down.obj Y.down.obj Z.down.obj

/-- The fibrant-cofibrant strict diagrams, as fibrant-cofibrant simplicial presheaf diagrams. -/
def strictToPresheafBifibrant :
    EnrichedFunctor SSet.{u} (bifibrantDiagrams (O B) (⊤ : ObjectProperty SSet.{u})).FullSubcategory
      (ULift.{u + 1} (BifibrantObject (SimplicialPresheafDiagram B))) where
  obj X := ULift.up ⟨⟨X.obj.toEnrichedFunctor⟩,
    (isCofibrant_strictDiagram_iff B ⟨X.obj.toEnrichedFunctor⟩).2 X.property.2.1,
    (isFibrant_strictDiagram_iff B ⟨X.obj.toEnrichedFunctor⟩).2 X.property.2.2⟩
  map X Y := diagramToHom ⟨X.obj.toEnrichedFunctor⟩ ⟨Y.obj.toEnrichedFunctor⟩
  map_id X := diagramToHom_id (⟨X.obj.toEnrichedFunctor⟩ : SimplicialPresheafDiagram B)
  map_comp X Y Z := diagramToHom_comp (⟨X.obj.toEnrichedFunctor⟩ : SimplicialPresheafDiagram B)
    ⟨Y.obj.toEnrichedFunctor⟩ ⟨Z.obj.toEnrichedFunctor⟩

/-- The coherent nerves of the two fibrant-cofibrant simplicial categories of simplicial
presheaves on `B` are isomorphic. -/
def presheafBifibrantNerveIso :
    enrichedNerve (ULift.{u + 1} (BifibrantObject (SimplicialPresheafDiagram B))) ≅
      enrichedNerve (bifibrantDiagrams (O B) (⊤ : ObjectProperty SSet.{u})).FullSubcategory where
  hom := simplicialNerveMapOfEnrichedFunctor.{u, u + 1} _ (presheafToStrictBifibrant B)
  inv := simplicialNerveMapOfEnrichedFunctor.{u, u + 1} _ (strictToPresheafBifibrant B)
  hom_inv_id := by
    ext n σ
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
    simp only [eqToHom_refl, Category.comp_id]
    exact (Category.assoc _ _ _).trans ((congrArg (σ.map i j ≫ ·)
      (homToDiagram_diagramToHom _ _)).trans (Category.comp_id _))
  inv_hom_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro σ
    refine EnrichedFunctor.ext SSet.{u} (fun X ↦ ?_) fun i j ↦ ?_
    · rfl
    · simp only [eqToHom_refl, Category.comp_id]
      have h := diagramToHom_homToDiagram
        (⟨(σ.obj i).obj.toEnrichedFunctor⟩ : SimplicialPresheafDiagram B)
        ⟨(σ.obj j).obj.toEnrichedFunctor⟩
      exact (Category.assoc _ _ _).trans ((congrArg (σ.map i j ≫ ·) h).trans (Category.comp_id _))

/-- **The common source `P''(φ)` of HTT Proposition 5.1.1.1.** The coherent nerve of the
fibrant-cofibrant simplicial presheaf diagrams on `B` (the source of `g`) is isomorphic
to the coherent nerve of the fibrant-cofibrant strict diagrams `Bᵒᵖ ⟶ SSet` (the source
of `f`). -/
def presheafModelNerveIso :
    simplicialNerveFunctor.obj
        (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (SimplicialPresheafDiagram B)) ≅
      enrichedNerve (bifibrantDiagrams (O B) (⊤ : ObjectProperty SSet.{u})).FullSubcategory :=
  simplicialNerveEnrichmentULiftIso.{u, u + 1}
      (ForgetEnrichment SSet.{u} (ULift.{u + 1} (BifibrantObject (SimplicialPresheafDiagram B)))) ≪≫
    presheafBifibrantNerveIso B

end Bifibrant


/-! ### HTT Proposition 5.1.1.1 -/

section Proposition

attribute [local instance] simplicialPresheafEnrichedOrdinaryCategory

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)

/-- **The map `f : P''(φ) ⟶ P(S)` of HTT Proposition 5.1.1.1, on the source of `g`.** It is
the restriction map `presheafStrictificationMap φ` (HTT Proposition 4.2.4.4) precomposed
with the identification `presheafModelNerveIso` of the two models of `P''(φ)`. -/
def presheafModelRestrictionMap :
    letI := SimplicialPresheafDiagram.projectiveModelCategory B
    simplicialNerveFunctor.obj
        (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (SimplicialPresheafDiagram B)) ⟶
      presheaves S :=
  (presheafModelNerveIso B).hom ≫ presheafStrictificationMap φ

/-- **HTT Proposition 5.1.1.1, the map `f`, on the common source.** -/
theorem presheafModelRestrictionMap_isCategoricalEquivalence
    (hφ : SimplicialFunctor.IsGeometricEquivalence φ) :
    SimplicialMap.IsCategoricalEquivalence (presheafModelRestrictionMap φ) :=
  (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp
    (presheafStrictificationMap_isCategoricalEquivalence φ hφ)

/-- **HTT Proposition 5.1.1.1.** Let `φ : C[S] ⟶ B` be an equivalence of simplicial
categories. Let `P''(φ)` be the coherent nerve of the fibrant-cofibrant simplicial
presheaves on `B` for the projective model structure. Then the maps
`f : P''(φ) ⟶ P(S) = Fun(Sᵒᵖ, 𝒮)` (restriction, HTT Proposition 4.2.4.4) and
`g : P''(φ) ⟶ P'(S)` (unstraightening, into the coherent nerve of the right fibrations
over `S`) are categorical equivalences.

HTT states the result for `φ : C[S]ᵒᵖ ⟶ C` and simplicial functors `C ⟶ Set_Δ`; this is the
same statement for `C = Bᵒᵖ`. -/
theorem presheafModels_isCategoricalEquivalence (hφ : SimplicialFunctor.IsGeometricEquivalence φ) :
    SimplicialMap.IsCategoricalEquivalence (presheafModelRestrictionMap φ) ∧
      SimplicialMap.IsCategoricalEquivalence (presheafToRightFibrationNerveMap φ) :=
  ⟨presheafModelRestrictionMap_isCategoricalEquivalence φ hφ,
    presheafToRightFibrationNerveMap_isCategoricalEquivalence φ hφ⟩

end Proposition

end

end HigherToposTheory.PresheafModels
