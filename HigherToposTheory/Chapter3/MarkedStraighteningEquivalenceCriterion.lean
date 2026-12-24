module

public import HigherToposTheory.Chapter3.MarkedDiagramSimplicialModel
public import HigherToposTheory.Chapter3.SharpSliceSimplicialModel
public import HigherToposTheory.Chapter3.MarkedStraighteningQuillen
public import HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
public import HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
public import HigherToposTheory.Chapter1.SimplicialModelMappingComponents
import HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
import HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter3.MarkedDiagramSimplicialModel
import all HigherToposTheory.Chapter3.SharpSliceSimplicialModel

/-!
# Equivalence criterion for marked straightening and unstraightening

[HTT Lemma 3.2.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=210)
(April 9, 2017, printed pp. 192–193). For any simplicial set `S`, small simplicial
category `B`, and simplicial functor `φ : C[S] ⟶ B`:

1. We construct the sharp simplicial enrichment of marked coherent unstraightening
   `coherentMarkedUnstraighteningEnriched φ : EnrichedFunctor SSet.{u}
     (MarkedSimplicialPresheafDiagram B) (MarkedSSetOver S)`
   from the oplax tensor comparison `St⁺_φ(K♯ ⊗ X) ⟶ K♯ ⊗ St⁺_φ(X)` built out of
   `straighteningToAmbient φ` and the second projection `K♯ ⊗ X ⟶ X`.
2. Combining `sharpSliceEnrichedModelTensors`, `sharpDiagramEnrichedModelTensors`,
   `isQuillenAdjunction_coherentMarkedStraightening`, `enrichedTensorMate_weakEquivalence`,
   and `quillenEquivalence_iff_bifibrantEnrichedWeakEquivalence` (HTT Proposition A.3.1.10),
   we prove **HTT Lemma 3.2.4.1**: the Quillen adjunction `(St⁺_φ, Un⁺_φ)` is a
   Quillen equivalence if and only if the restricted simplicial functor `(Un⁺_φ)°`
   on bifibrant objects is an equivalence of simplicial categories (equivalently,
   an enriched weak equivalence on bifibrant objects, or a categorical equivalence
   on coherent nerves).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalClosed CategoryTheory.CartesianMonoidalCategory
  CategoryTheory.MorphismProperty HomotopicalAlgebra Opposite SSet
  LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [-instance] SimplicialObject.instEnrichedCategorySSet
attribute [-instance] Enriched.Functor.instEnrichedCategoryFunctorType
attribute [-instance] MarkedSSet.sharpSliceEnrichment

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}

private theorem comp_hom_eq {F G H : MarkedSimplicialPresheafDiagram B} (a : F ⟶ G) (b : G ⟶ H) :
    MarkedSimplicialPresheafDiagram.Hom.hom (a ≫ b) = a.hom ≫ b.hom := rfl

private theorem id_hom_eq (F : MarkedSimplicialPresheafDiagram B) :
    MarkedSimplicialPresheafDiagram.Hom.hom (𝟙 F) = 𝟙 F.diagram := rfl

private theorem sharpDiagramTensor_action_eq (K : SSet.{u})
    (F : MarkedSimplicialPresheafDiagram B) (x y : B) :
    (MarkedSimplicialPresheafDiagram.sharpDiagramTensor K F).diagram.presheaf.action x y =
      lift
        (snd (x ⟶[SSet.{u}] y) (K ⊗ (F.value y).obj) ≫ fst K (F.value y).obj)
        (lift (fst (x ⟶[SSet.{u}] y) (K ⊗ (F.value y).obj))
          (snd (x ⟶[SSet.{u}] y) (K ⊗ (F.value y).obj) ≫ snd K (F.value y).obj) ≫
            F.diagram.presheaf.action x y) := by
  change (β_ _ _).hom ≫ uncurry (curry _) = _
  rw [uncurry_curry]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨m, ⟨k, v⟩⟩
  rfl

/-! ### Constant marked diagrams and projection to the ambient marked simplicial set -/

private abbrev B₀ := coherentRealization.obj (straighteningBasePoint : SSet.{u})
private abbrev b₀ : B₀.{u} := straighteningPointObject.{u}

/-- The unique simplicial functor from any small simplicial category `B` to the
coherent realization of the point `Δ[0]`. -/
def toPointSimplicialFunctor (B : SmallSimplicialCategory.{u}) :
    B ⟶ coherentRealization.obj (straighteningBasePoint : SSet.{u}) where
  obj _ := b₀
  map x y := isTerminalTensorUnit.from (x ⟶[SSet.{u}] y) ≫ eId SSet.{u} b₀
  map_id x := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    exact (pointHom_subsingleton b₀ b₀ d).elim _ _
  map_comp x y z := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    exact (pointHom_subsingleton b₀ b₀ d).elim _ _

private theorem toPointSimplicialFunctor_unique {A : SmallSimplicialCategory.{u}}
    (f g : A ⟶ coherentRealization.obj (straighteningBasePoint : SSet.{u})) : f = g := by
  refine EnrichedFunctor.ext _ (fun x ↦ (pointObject_unique (f.obj x)).trans (pointObject_unique (g.obj x)).symm)
    (fun x y ↦ ?_)
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
  exact (pointHom_subsingleton _ _ d).elim _ _

/-- Constant marked diagram functor `MarkedSSet.{u} ⥤ MarkedSimplicialPresheafDiagram B`,
assigning to `M` the constant diagram at `M` with projection action. -/
def constDiagramFunctor (B : SmallSimplicialCategory.{u}) :
    MarkedSSet.{u} ⥤ MarkedSimplicialPresheafDiagram B where
  obj M :=
    { diagram := ⟨SimplicialPresheaf.const B M.obj⟩
      marked _ := M.marked
      const_mem _ := M.const_mem
      action_mem {x y} g {e} he := by
        rw [SimplicialPresheaf.translateSimplex_eq, SimplicialPresheaf.const_action]
        change lift g e ≫ snd (x ⟶[SSet.{u}] y) M.obj ∈ M.marked
        rw [lift_snd]
        exact he }
  map {M N} f :=
    { hom := SimplicialPresheaf.Transformation.ofAction (fun _ ↦ f.hom) (fun _ _ ↦ by
        rw [SimplicialPresheaf.const_action, SimplicialPresheaf.const_action]
        exact (whiskerLeft_snd _ _).symm)
      map_mem := fun x e he ↦ by
        show e ≫ SimplicialPresheaf.Transformation.mapValue
          (F := SimplicialPresheaf.const B M.obj) (G := SimplicialPresheaf.const B N.obj)
          (SimplicialPresheaf.Transformation.ofAction _ _) x ∈ N.marked
        rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
        exact f.map_mem he }
  map_id M := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext; intro x
    change SimplicialPresheaf.Transformation.mapValue
        (F := SimplicialPresheaf.const B M.obj) (G := SimplicialPresheaf.const B M.obj)
        (SimplicialPresheaf.Transformation.ofAction _ _) x =
      SimplicialPresheafDiagram.component (𝟙 _) x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, SimplicialPresheafDiagram.component_id]
    rfl
  map_comp {M N P} f g := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext; intro x
    rw [comp_hom_eq, SimplicialPresheafDiagram.component_comp]
    change SimplicialPresheaf.Transformation.mapValue
        (F := SimplicialPresheaf.const B M.obj) (G := SimplicialPresheaf.const B P.obj)
        (SimplicialPresheaf.Transformation.ofAction _ _) x =
      SimplicialPresheaf.Transformation.mapValue
        (F := SimplicialPresheaf.const B M.obj) (G := SimplicialPresheaf.const B N.obj)
        (SimplicialPresheaf.Transformation.ofAction _ _) x ≫
      SimplicialPresheaf.Transformation.mapValue
        (F := SimplicialPresheaf.const B N.obj) (G := SimplicialPresheaf.const B P.obj)
        (SimplicialPresheaf.Transformation.ofAction _ _) x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheaf.Transformation.mapValue_ofAction]
    rfl

private theorem constDiagramFunctor_value (B : SmallSimplicialCategory.{u}) (M : MarkedSSet.{u})
    (x : B) : ((constDiagramFunctor B).obj M).value x = M := rfl

private theorem constDiagramFunctor_action (B : SmallSimplicialCategory.{u}) (M : MarkedSSet.{u})
    (x y : B) : ((constDiagramFunctor B).obj M).diagram.presheaf.action x y =
      snd (x ⟶[SSet.{u}] y) M.obj :=
  SimplicialPresheaf.const_action B M.obj x y

private theorem constDiagramFunctor_map_component (B : SmallSimplicialCategory.{u})
    {M N : MarkedSSet.{u}} (f : M ⟶ N) (x : B) :
    MarkedSimplicialPresheafDiagram.component ((constDiagramFunctor B).map f) x = f := by
  apply MarkedSSet.hom_ext
  rw [MarkedSimplicialPresheafDiagram.component_hom]
  dsimp only [constDiagramFunctor, SimplicialPresheafDiagram.component]
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

private theorem restrict_diagram_eq (B : SmallSimplicialCategory.{u})
    (F : MarkedSimplicialPresheafDiagram B₀.{u}) :
    ((MarkedSimplicialPresheafDiagram.restrict (toPointSimplicialFunctor B)).obj F).diagram =
      (SimplicialPresheafDiagram.restrict (toPointSimplicialFunctor B)).obj F.diagram := rfl

private def restrictConstToConst (B : SmallSimplicialCategory.{u}) (M : MarkedSSet.{u}) :
    (MarkedSimplicialPresheafDiagram.restrict (toPointSimplicialFunctor B)).obj
      ((constDiagramFunctor B₀.{u}).obj M) ⟶ (constDiagramFunctor B).obj M where
  hom :=
    let i := toPointSimplicialFunctor B
    SimplicialPresheaf.Transformation.ofAction
      (P := ((SimplicialPresheafDiagram.restrict i).obj ((constDiagramFunctor B₀.{u}).obj M).diagram).presheaf)
      (Q := SimplicialPresheaf.const B M.obj)
      (fun _ ↦ 𝟙 M.obj)
      (fun x y ↦ by
        rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction,
          constDiagramFunctor_action, SimplicialPresheaf.const_action]
        exact (Category.comp_id _).trans
          ((whiskerRight_snd (i.map x y) M.obj).trans
            ((Category.id_comp _).symm.trans
              (congrArg (· ≫ snd (x ⟶[SSet.{u}] y) M.obj) (whiskerLeft_id (x ⟶[SSet.{u}] y) M.obj).symm))))
  map_mem := fun x e he ↦ by
    let i := toPointSimplicialFunctor B
    show e ≫ SimplicialPresheaf.Transformation.mapValue
        (F := ((SimplicialPresheafDiagram.restrict i).obj ((constDiagramFunctor B₀.{u}).obj M).diagram).presheaf)
        (G := SimplicialPresheaf.const B M.obj)
        (SimplicialPresheaf.Transformation.ofAction _ _) x ∈ M.marked
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    have heq : (e : (Δ[1] : SSet.{u}) ⟶ M.obj) ≫ 𝟙 M.obj = e := Category.comp_id _
    rw [heq]
    exact he

private theorem restrictConstToConst_natural (B : SmallSimplicialCategory.{u})
    {M N : MarkedSSet.{u}} (f : M ⟶ N) :
    (MarkedSimplicialPresheafDiagram.restrict (toPointSimplicialFunctor B)).map
        ((constDiagramFunctor B₀.{u}).map f) ≫ restrictConstToConst B N =
      restrictConstToConst B M ≫ (constDiagramFunctor B).map f := by
  let i := toPointSimplicialFunctor B
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext; intro x
  rw [comp_hom_eq, comp_hom_eq, SimplicialPresheafDiagram.component_comp,
    SimplicialPresheafDiagram.component_comp]
  have hcomp_to (P : MarkedSSet.{u}) :
      SimplicialPresheafDiagram.component (restrictConstToConst B P).hom x = 𝟙 P.obj := by
    dsimp only [restrictConstToConst, SimplicialPresheafDiagram.component]
    exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
  rw [hcomp_to M, hcomp_to N]
  change SimplicialPresheafDiagram.component
      ((SimplicialPresheafDiagram.restrict i).map ((constDiagramFunctor B₀.{u}).map f).hom) x ≫
      𝟙 N.obj =
    𝟙 M.obj ≫ SimplicialPresheafDiagram.component ((constDiagramFunctor B).map f).hom x
  rw [SimplicialPresheafDiagram.restrict_component, ← MarkedSimplicialPresheafDiagram.component_hom,
    ← MarkedSimplicialPresheafDiagram.component_hom, constDiagramFunctor_map_component,
    constDiagramFunctor_map_component]
  exact (Category.comp_id f.hom).trans (Category.id_comp f.hom).symm

private theorem pointAction_eq_snd' (P : SimplicialPresheaf B₀.{u}) :
    P.action b₀ b₀ = snd _ _ := by
  let i := (λ_ (P.value b₀)).inv ≫ eId SSet.{u} b₀ ▷ P.value b₀
  have hi : snd _ _ ≫ i = 𝟙 ((b₀ ⟶[SSet.{u}] b₀) ⊗ P.value b₀) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
      exact (pointHom_subsingleton b₀ b₀ d).elim _ _
    · simp [i]
  rw [← Category.id_comp (P.action b₀ b₀), ← hi, Category.assoc]
  exact (congrArg (snd _ _ ≫ ·) (P.action_id b₀)).trans (Category.comp_id _)

private def pointDiagramToConst (F : MarkedSimplicialPresheafDiagram B₀.{u}) (M : MarkedSSet.{u})
    (f : F.value b₀ ⟶ M) : F ⟶ (constDiagramFunctor B₀.{u}).obj M where
  hom := SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ (eqToHom (congrArg F.value (pointObject_unique x)) ≫ f).hom)
    (fun x y ↦ by
      have hx := pointObject_unique x; subst hx
      have hy := pointObject_unique y; subst hy
      change F.diagram.presheaf.action b₀ b₀ ≫ _ =
        (b₀ ⟶[SSet.{u}] b₀) ◁ _ ≫ (SimplicialPresheaf.const B₀.{u} M.obj).action b₀ b₀
      rw [pointAction_eq_snd', SimplicialPresheaf.const_action, whiskerLeft_snd])
  map_mem := fun x e he ↦ by
    show e ≫ SimplicialPresheaf.Transformation.mapValue
      (F := F.diagram.presheaf) (G := SimplicialPresheaf.const B₀.{u} M.obj)
      (SimplicialPresheaf.Transformation.ofAction _ _) x ∈ M.marked
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    exact (eqToHom (congrArg F.value (pointObject_unique x)) ≫ f).map_mem he

private theorem pointDiagramToConst_natural {F G : MarkedSimplicialPresheafDiagram B₀.{u}}
    {M N : MarkedSSet.{u}} (a : F ⟶ G) (f : F.value b₀ ⟶ M) (g : G.value b₀ ⟶ N) (k : M ⟶ N)
    (h : MarkedSimplicialPresheafDiagram.component a b₀ ≫ g = f ≫ k) :
    a ≫ pointDiagramToConst G N g = pointDiagramToConst F M f ≫ (constDiagramFunctor B₀.{u}).map k := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext; intro x
  have hx := pointObject_unique x; subst hx
  rw [comp_hom_eq, comp_hom_eq,
    SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp,
    ← MarkedSimplicialPresheafDiagram.component_hom ((constDiagramFunctor B₀.{u}).map k),
    constDiagramFunctor_map_component]
  have hp1 : SimplicialPresheafDiagram.component (pointDiagramToConst G N g).hom b₀ = g.hom := by
    dsimp only [pointDiagramToConst, SimplicialPresheafDiagram.component]
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    simp only [eqToHom_refl, Category.id_comp]
  have hp2 : SimplicialPresheafDiagram.component (pointDiagramToConst F M f).hom b₀ = f.hom := by
    dsimp only [pointDiagramToConst, SimplicialPresheafDiagram.component]
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    simp only [eqToHom_refl, Category.id_comp]
  rw [hp1, hp2, ← MarkedSimplicialPresheafDiagram.component_hom]
  exact congrArg MarkedSSet.Hom.hom h

private def straighteningToPointIso (φ : coherentRealization.obj S ⟶ B) :
    coherentMarkedStraighteningFunctor φ ⋙
        MarkedSimplicialPresheafDiagram.extend (toPointSimplicialFunctor B) ≅
      Over.forget (MarkedSSet.sharp.obj S) ⋙ MarkedSSet.overPointFunctor.{u} ⋙
        coherentMarkedStraighteningFunctor straighteningPointIdentity :=
  let p₀ : S ⟶ (straighteningBasePoint : SSet.{u}) := straighteningToPoint S
  let i := toPointSimplicialFunctor B
  have hφ : φ ≫ i = coherentRealization.map p₀ ≫ straighteningPointIdentity :=
    toPointSimplicialFunctor_unique _ _
  let overPtIso : Over.map (MarkedSSet.sharp.map p₀) ≅
      Over.forget (MarkedSSet.sharp.obj S) ⋙ MarkedSSet.overPointFunctor.{u} :=
    NatIso.ofComponents
      (fun X ↦ Over.isoMk (Iso.refl X.left) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _))
      (fun _ ↦ Over.OverMorphism.ext rfl)
  (coherentMarkedStraighteningTargetChange φ i).symm ≪≫
    eqToIso (congrArg coherentMarkedStraighteningFunctor hφ) ≪≫
    (coherentMarkedStraighteningSourceChange p₀ straighteningPointIdentity).symm ≪≫
    Functor.isoWhiskerRight overPtIso
      (coherentMarkedStraighteningFunctor straighteningPointIdentity)

private def straighteningToAmbientAdj (φ : coherentRealization.obj S ⟶ B) (X : MarkedSSetOver S) :
    (MarkedSimplicialPresheafDiagram.extend (toPointSimplicialFunctor B)).obj
        ((coherentMarkedStraighteningFunctor φ).obj X) ⟶
      (constDiagramFunctor B₀.{u}).obj X.left :=
  (straighteningToPointIso φ).hom.app X ≫
    pointDiagramToConst _ X.left (markedPointStraighteningComparisonNat.app X.left)

private theorem extendAdjunction_homEquiv_naturality
    {B : SmallSimplicialCategory.{u}} {F₁ F₂ : MarkedSimplicialPresheafDiagram B}
    {G₁ G₂ : MarkedSimplicialPresheafDiagram B₀.{u}}
    (a : F₁ ⟶ F₂) (b : G₁ ⟶ G₂)
    (u : (MarkedSimplicialPresheafDiagram.extend (toPointSimplicialFunctor B)).obj F₁ ⟶ G₁)
    (v : (MarkedSimplicialPresheafDiagram.extend (toPointSimplicialFunctor B)).obj F₂ ⟶ G₂)
    (h : (MarkedSimplicialPresheafDiagram.extend (toPointSimplicialFunctor B)).map a ≫ v = u ≫ b) :
    a ≫ (MarkedSimplicialPresheafDiagram.extendAdjunction (toPointSimplicialFunctor B)).homEquiv F₂ G₂ v =
      (MarkedSimplicialPresheafDiagram.extendAdjunction (toPointSimplicialFunctor B)).homEquiv F₁ G₁ u ≫
        (MarkedSimplicialPresheafDiagram.restrict (toPointSimplicialFunctor B)).map b := by
  apply ((MarkedSimplicialPresheafDiagram.extendAdjunction (toPointSimplicialFunctor B)).homEquiv F₁ G₂).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact h

private theorem component_coherentMarkedStraightening_overPoint
    {M N : MarkedSSet.{u}} (f : M ⟶ N) :
    MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor straighteningPointIdentity).map
          (MarkedSSet.overPointFunctor.map f)) b₀ =
      markedPointStraighteningFunctor.map f := by
  apply MarkedSSet.hom_ext
  rw [MarkedSimplicialPresheafDiagram.component_hom]
  have hf := Functor.congr_hom (coherentMarkedStraighteningFunctor_forget straighteningPointIdentity)
    (MarkedSSet.overPointFunctor.map f)
  simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] at hf
  exact congrArg (fun a ↦ SimplicialPresheafDiagram.component a b₀) hf

/-- The natural transformation from marked straightening `St⁺_φ(X)` to the constant
diagram at the ambient marked simplicial set `X.left`, obtained by functoriality
of marked straightening to the point together with `markedPointStraighteningComparisonNat`. -/
def straighteningToAmbient (φ : coherentRealization.obj S ⟶ B) :
    coherentMarkedStraighteningFunctor φ ⟶
      Over.forget (MarkedSSet.sharp.obj S) ⋙ constDiagramFunctor B where
  app X :=
    (MarkedSimplicialPresheafDiagram.extendAdjunction (toPointSimplicialFunctor B)).homEquiv
      ((coherentMarkedStraighteningFunctor φ).obj X) ((constDiagramFunctor B₀.{u}).obj X.left)
      (straighteningToAmbientAdj φ X) ≫ restrictConstToConst B X.left
  naturality {X Y} f := by
    dsimp only [Over.forget_map, Functor.comp_map]
    rw [← Category.assoc]
    have hrest := extendAdjunction_homEquiv_naturality
      (a := (coherentMarkedStraighteningFunctor φ).map f)
      (b := (constDiagramFunctor B₀.{u}).map f.left)
      (u := straighteningToAmbientAdj φ X)
      (v := straighteningToAmbientAdj φ Y)
      (by
        dsimp only [straighteningToAmbientAdj]
        have hn := (straighteningToPointIso φ).hom.naturality f
        change (MarkedSimplicialPresheafDiagram.extend (toPointSimplicialFunctor B)).map
            ((coherentMarkedStraighteningFunctor φ).map f) ≫
            (straighteningToPointIso φ).hom.app Y =
          (straighteningToPointIso φ).hom.app X ≫
            (coherentMarkedStraighteningFunctor straighteningPointIdentity).map
              (MarkedSSet.overPointFunctor.map f.left) at hn
        rw [← Category.assoc, hn, Category.assoc, Category.assoc]
        exact congrArg ((straighteningToPointIso φ).hom.app X ≫ ·)
          (pointDiagramToConst_natural _ _ _ f.left
            (by
              rw [component_coherentMarkedStraightening_overPoint]
              exact markedPointStraighteningComparisonNat.naturality f.left)))
    rw [hrest, Category.assoc, restrictConstToConst_natural, ← Category.assoc]

/-! ### Pairing into a sharp diagram tensor and oplax tensor comparison -/

/-- Assemble a morphism `F ⟶ sharpDiagramTensor K G` from a map to the constant
diagram `K♯` and a map to `G`. -/
def pairToSharpDiagramTensor {K : SSet.{u}} {F G : MarkedSimplicialPresheafDiagram B}
    (a₁ : F ⟶ (constDiagramFunctor B).obj (MarkedSSet.sharp.obj K)) (a₂ : F ⟶ G) :
    F ⟶ MarkedSimplicialPresheafDiagram.sharpDiagramTensor K G where
  hom := SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ lift (MarkedSimplicialPresheafDiagram.component a₁ x).hom
      (MarkedSimplicialPresheafDiagram.component a₂ x).hom)
    (fun x y ↦ by
      rw [sharpDiagramTensor_action_eq]
      have h1 := SimplicialPresheaf.Transformation.action_naturality
        (F := F.diagram.presheaf) (G := ((constDiagramFunctor B).obj (MarkedSSet.sharp.obj K)).diagram.presheaf)
        a₁.hom x y
      rw [constDiagramFunctor_action] at h1
      have h2 := SimplicialPresheaf.Transformation.action_naturality
        (F := F.diagram.presheaf) (G := G.diagram.presheaf) a₂.hom x y
      simp only [MarkedSimplicialPresheafDiagram.component_hom]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst]
        calc F.diagram.presheaf.action x y ≫ SimplicialPresheafDiagram.component a₁.hom x
            = (x ⟶[SSet.{u}] y) ◁ SimplicialPresheafDiagram.component a₁.hom y ≫
                snd (x ⟶[SSet.{u}] y) K := h1
          _ = snd (x ⟶[SSet.{u}] y) (F.value y).obj ≫
                SimplicialPresheafDiagram.component a₁.hom y := whiskerLeft_snd _ _
          _ = (x ⟶[SSet.{u}] y) ◁ lift (SimplicialPresheafDiagram.component a₁.hom y)
                (SimplicialPresheafDiagram.component a₂.hom y) ≫
                snd (x ⟶[SSet.{u}] y) (K ⊗ (G.value y).obj) ≫ fst K (G.value y).obj := by
              apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨m, v⟩; rfl
      · simp only [Category.assoc, lift_snd]
        calc F.diagram.presheaf.action x y ≫ SimplicialPresheafDiagram.component a₂.hom x
            = (x ⟶[SSet.{u}] y) ◁ SimplicialPresheafDiagram.component a₂.hom y ≫
                G.diagram.presheaf.action x y := h2
          _ = ((x ⟶[SSet.{u}] y) ◁ lift (SimplicialPresheafDiagram.component a₁.hom y)
                (SimplicialPresheafDiagram.component a₂.hom y) ≫
                lift (fst (x ⟶[SSet.{u}] y) (K ⊗ (G.value y).obj))
                  (snd (x ⟶[SSet.{u}] y) (K ⊗ (G.value y).obj) ≫ snd K (G.value y).obj)) ≫
                G.diagram.presheaf.action x y := by
              refine congrArg (· ≫ G.diagram.presheaf.action x y) ?_
              apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨m, v⟩; rfl
          _ = _ := by simp only [Category.assoc])
  map_mem := fun x e he ↦ by
    show (e ≫ SimplicialPresheaf.Transformation.mapValue
        (F := F.diagram.presheaf)
        (G := (MarkedSimplicialPresheafDiagram.sharpDiagramTensor K G).diagram.presheaf)
        (SimplicialPresheaf.Transformation.ofAction _ _) x) ≫ snd K (G.value x).obj ∈ G.marked x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, Category.assoc, lift_snd,
      MarkedSimplicialPresheafDiagram.component_hom]
    exact a₂.map_mem x he

private theorem pairToSharpDiagramTensor_component {K : SSet.{u}}
    {F G : MarkedSimplicialPresheafDiagram B}
    (a₁ : F ⟶ (constDiagramFunctor B).obj (MarkedSSet.sharp.obj K)) (a₂ : F ⟶ G) (x : B) :
    (MarkedSimplicialPresheafDiagram.component (pairToSharpDiagramTensor a₁ a₂) x).hom =
      lift (MarkedSimplicialPresheafDiagram.component a₁ x).hom
        (MarkedSimplicialPresheafDiagram.component a₂ x).hom := by
  rw [MarkedSimplicialPresheafDiagram.component_hom]
  dsimp only [pairToSharpDiagramTensor, SimplicialPresheafDiagram.component]
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

private theorem comp_pairToSharpDiagramTensor {K : SSet.{u}}
    {E F G : MarkedSimplicialPresheafDiagram B} (f : E ⟶ F)
    (a₁ : F ⟶ (constDiagramFunctor B).obj (MarkedSSet.sharp.obj K)) (a₂ : F ⟶ G) :
    f ≫ pairToSharpDiagramTensor a₁ a₂ = pairToSharpDiagramTensor (f ≫ a₁) (f ≫ a₂) := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext; intro x
  rw [comp_hom_eq, SimplicialPresheafDiagram.component_comp,
    ← MarkedSimplicialPresheafDiagram.component_hom (pairToSharpDiagramTensor a₁ a₂),
    ← MarkedSimplicialPresheafDiagram.component_hom (pairToSharpDiagramTensor (f ≫ a₁) (f ≫ a₂)),
    pairToSharpDiagramTensor_component, pairToSharpDiagramTensor_component]
  have h1 : (MarkedSimplicialPresheafDiagram.component (f ≫ a₁) x).hom =
      SimplicialPresheafDiagram.component f.hom x ≫ (MarkedSimplicialPresheafDiagram.component a₁ x).hom := by
    rw [MarkedSimplicialPresheafDiagram.component_hom, comp_hom_eq,
      SimplicialPresheafDiagram.component_comp, MarkedSimplicialPresheafDiagram.component_hom]
  have h2 : (MarkedSimplicialPresheafDiagram.component (f ≫ a₂) x).hom =
      SimplicialPresheafDiagram.component f.hom x ≫ (MarkedSimplicialPresheafDiagram.component a₂ x).hom := by
    rw [MarkedSimplicialPresheafDiagram.component_hom, comp_hom_eq,
      SimplicialPresheafDiagram.component_comp, MarkedSimplicialPresheafDiagram.component_hom]
  rw [h1, h2]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t; rfl

private theorem pairToSharpDiagramTensor_comp_map {K L : SSet.{u}} (k : K ⟶ L)
    {F G H : MarkedSimplicialPresheafDiagram B}
    (a₁ : F ⟶ (constDiagramFunctor B).obj (MarkedSSet.sharp.obj K)) (a₂ : F ⟶ G) (g : G ⟶ H) :
    pairToSharpDiagramTensor a₁ a₂ ≫ MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap k g =
      pairToSharpDiagramTensor (a₁ ≫ (constDiagramFunctor B).map (MarkedSSet.sharp.map k)) (a₂ ≫ g) := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext; intro x
  rw [comp_hom_eq, SimplicialPresheafDiagram.component_comp,
    ← MarkedSimplicialPresheafDiagram.component_hom (pairToSharpDiagramTensor a₁ a₂),
    ← MarkedSimplicialPresheafDiagram.component_hom (MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap k g),
    ← MarkedSimplicialPresheafDiagram.component_hom (pairToSharpDiagramTensor _ _),
    pairToSharpDiagramTensor_component, pairToSharpDiagramTensor_component,
    MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap_component]
  have h1 : (MarkedSimplicialPresheafDiagram.component
      (a₁ ≫ (constDiagramFunctor B).map (MarkedSSet.sharp.map k)) x).hom =
      (MarkedSimplicialPresheafDiagram.component a₁ x).hom ≫ k := by
    rw [MarkedSimplicialPresheafDiagram.component_hom, comp_hom_eq,
      SimplicialPresheafDiagram.component_comp, ← MarkedSimplicialPresheafDiagram.component_hom,
      ← MarkedSimplicialPresheafDiagram.component_hom, constDiagramFunctor_map_component]
  have h2 : (MarkedSimplicialPresheafDiagram.component (a₂ ≫ g) x).hom =
      (MarkedSimplicialPresheafDiagram.component a₂ x).hom ≫
        (MarkedSimplicialPresheafDiagram.component g x).hom := by
    rw [MarkedSimplicialPresheafDiagram.component_hom, comp_hom_eq,
      SimplicialPresheafDiagram.component_comp, MarkedSimplicialPresheafDiagram.component_hom,
      MarkedSimplicialPresheafDiagram.component_hom]
  rw [h1, h2]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t; rfl

/-- The projection `K♯ ⊗ X ⟶ X` over `S`. -/
def sharpTensorSnd (S K : SSet.{u}) (X : MarkedSSetOver S) :
    MarkedSSet.sharpTensor K X ⟶ X :=
  Over.homMk (snd (MarkedSSet.sharp.obj K) X.left) (MarkedSSet.hom_ext (by
    rw [MarkedSSet.comp_hom, MarkedSSet.sharpTensor_obj_hom]
    rfl))

/-- The diagonal duplication `K♯ ⊗ X ⟶ K♯ ⊗ (K♯ ⊗ X)` over `S`. -/
def sharpTensorDiag (S K : SSet.{u}) (X : MarkedSSetOver S) :
    MarkedSSet.sharpTensor K X ⟶ MarkedSSet.sharpTensor K (MarkedSSet.sharpTensor K X) :=
  Over.homMk (lift (fst (MarkedSSet.sharp.obj K) X.left) (𝟙 (MarkedSSet.sharp.obj K ⊗ X.left)))
    (MarkedSSet.hom_ext (by
      rw [MarkedSSet.comp_hom, MarkedSSet.sharpTensor_obj_hom, MarkedSSet.sharpTensor_obj_hom]
      change lift (fst K X.left.obj) (𝟙 (K ⊗ X.left.obj)) ≫ snd K (K ⊗ X.left.obj) ≫
          snd K X.left.obj ≫ X.hom.hom = snd K X.left.obj ≫ X.hom.hom
      simp))

/-- The oplax `SSet`-tensor comparison map
`St⁺_φ(K♯ ⊗ X) ⟶ K♯ ⊗ St⁺_φ(X)` for marked coherent straightening. -/
def markedSharpTensorComparison (φ : coherentRealization.obj S ⟶ B)
    (X : MarkedSSetOver S) (K : SSet.{u}) :
    (coherentMarkedStraighteningFunctor φ).obj (MarkedSSet.sharpTensor K X) ⟶
      MarkedSimplicialPresheafDiagram.sharpDiagramTensor K
        ((coherentMarkedStraighteningFunctor φ).obj X) :=
  pairToSharpDiagramTensor
    ((straighteningToAmbient φ).app (MarkedSSet.sharpTensor K X) ≫
      (constDiagramFunctor B).map (fst (MarkedSSet.sharp.obj K) X.left))
    ((coherentMarkedStraighteningFunctor φ).map (sharpTensorSnd S K X))

private theorem sharpTensor_map_obj_left (K : SSet.{u}) {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    (((MarkedSSet.sharpTensorBifunctor S).obj K).map f).left =
      MarkedSSet.sharp.obj K ◁ f.left := by
  change 𝟙 (MarkedSSet.sharp.obj K) ⊗ₘ f.left = _
  exact id_tensorHom _ _

private theorem sharpTensor_map_param_left {K L : SSet.{u}} (k : K ⟶ L) (X : MarkedSSetOver S) :
    (((MarkedSSet.sharpTensorBifunctor S).map k).app X).left =
      MarkedSSet.sharp.map k ▷ X.left := by
  change MarkedSSet.sharp.map k ⊗ₘ 𝟙 X.left = _
  exact tensorHom_id _ _

private theorem markedSharpTensorComparison_natural_obj
    (φ : coherentRealization.obj S ⟶ B) {X Y : MarkedSSetOver S} (f : X ⟶ Y) (K : SSet.{u}) :
    (coherentMarkedStraighteningFunctor φ).map (((MarkedSSet.sharpTensorBifunctor S).obj K).map f) ≫
        markedSharpTensorComparison φ Y K =
      markedSharpTensorComparison φ X K ≫
        MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
          ((coherentMarkedStraighteningFunctor φ).map f) := by
  unfold markedSharpTensorComparison
  rw [comp_pairToSharpDiagramTensor, pairToSharpDiagramTensor_comp_map]
  congr 1
  · rw [← Category.assoc, (straighteningToAmbient φ).naturality, Category.assoc, Category.assoc]
    refine congrArg ((straighteningToAmbient φ).app (MarkedSSet.sharpTensor K X) ≫ ·) ?_
    change (constDiagramFunctor B).map (((MarkedSSet.sharpTensorBifunctor S).obj K).map f).left ≫ _ = _
    rw [← (constDiagramFunctor B).map_comp, ← (constDiagramFunctor B).map_comp,
      sharpTensor_map_obj_left]
    refine congrArg (constDiagramFunctor B).map ?_
    rw [whiskerLeft_fst, CategoryTheory.Functor.map_id, Category.comp_id]
  · rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (coherentMarkedStraighteningFunctor φ).map ?_
    apply Over.OverMorphism.ext
    change (((MarkedSSet.sharpTensorBifunctor S).obj K).map f).left ≫
        snd (MarkedSSet.sharp.obj K) Y.left =
      snd (MarkedSSet.sharp.obj K) X.left ≫ f.left
    rw [sharpTensor_map_obj_left, whiskerLeft_snd]

private theorem markedSharpTensorComparison_natural_param
    (φ : coherentRealization.obj S ⟶ B) (X : MarkedSSetOver S) {K L : SSet.{u}} (k : K ⟶ L) :
    (coherentMarkedStraighteningFunctor φ).map (((MarkedSSet.sharpTensorBifunctor S).map k).app X) ≫
        markedSharpTensorComparison φ X L =
      markedSharpTensorComparison φ X K ≫
        MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap k (𝟙 _) := by
  unfold markedSharpTensorComparison
  rw [comp_pairToSharpDiagramTensor, pairToSharpDiagramTensor_comp_map, Category.comp_id]
  congr 1
  · rw [← Category.assoc, (straighteningToAmbient φ).naturality, Category.assoc, Category.assoc]
    refine congrArg ((straighteningToAmbient φ).app (MarkedSSet.sharpTensor K X) ≫ ·) ?_
    change (constDiagramFunctor B).map (((MarkedSSet.sharpTensorBifunctor S).map k).app X).left ≫ _ = _
    rw [← (constDiagramFunctor B).map_comp, ← (constDiagramFunctor B).map_comp,
      sharpTensor_map_param_left]
    refine congrArg (constDiagramFunctor B).map ?_
    exact whiskerRight_fst _ _
  · rw [← Functor.map_comp]
    refine congrArg (coherentMarkedStraighteningFunctor φ).map ?_
    apply Over.OverMorphism.ext
    change (((MarkedSSet.sharpTensorBifunctor S).map k).app X).left ≫
        snd (MarkedSSet.sharp.obj L) X.left =
      snd (MarkedSSet.sharp.obj K) X.left
    rw [sharpTensor_map_param_left, whiskerRight_snd]

private theorem markedSharpTensorComparison_unit
    (φ : coherentRealization.obj S ⟶ B) (X : MarkedSSetOver S) :
    markedSharpTensorComparison φ X (𝟙_ SSet.{u}) ≫
        (MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B).hom.app
          ((coherentMarkedStraighteningFunctor φ).obj X) =
      (coherentMarkedStraighteningFunctor φ).map (sharpTensorSnd S (𝟙_ SSet.{u}) X) := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext; intro x
  rw [comp_hom_eq, SimplicialPresheafDiagram.component_comp,
    ← MarkedSimplicialPresheafDiagram.component_hom]
  unfold markedSharpTensorComparison
  rw [pairToSharpDiagramTensor_component]
  have hunit : SimplicialPresheafDiagram.component
      ((MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B).hom.app
        ((coherentMarkedStraighteningFunctor φ).obj X)).hom x =
      snd (𝟙_ SSet.{u}) (((coherentMarkedStraighteningFunctor φ).obj X).value x).obj := by
    simp only [MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso,
      SimplicialPresheafDiagram.component]
    exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
  rw [hunit]
  exact (lift_snd _ _).trans (MarkedSimplicialPresheafDiagram.component_hom _ _)

private theorem sset_diag_action {M K X Y : SSet.{u}} (act : M ⊗ Y ⟶ X) :
    lift (snd M (K ⊗ Y) ≫ fst K Y) (lift (fst M (K ⊗ Y)) (snd M (K ⊗ Y) ≫ snd K Y) ≫ act) ≫
        lift (fst K X) (𝟙 (K ⊗ X)) =
      M ◁ lift (fst K Y) (𝟙 (K ⊗ Y)) ≫
        lift (snd M (K ⊗ K ⊗ Y) ≫ fst K (K ⊗ Y))
          (lift (fst M (K ⊗ K ⊗ Y)) (snd M (K ⊗ K ⊗ Y) ≫ snd K (K ⊗ Y)) ≫
            lift (snd M (K ⊗ Y) ≫ fst K Y)
              (lift (fst M (K ⊗ Y)) (snd M (K ⊗ Y) ≫ snd K Y) ≫ act)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, lift_snd, Category.id_comp]
      refine congrArg (· ≫ act) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem sset_diag_natural {K X Y : SSet.{u}} (f : X ⟶ Y) :
    lift (fst K X) (𝟙 (K ⊗ X)) ≫ (𝟙 K ⊗ₘ (𝟙 K ⊗ₘ f)) =
      (𝟙 K ⊗ₘ f) ≫ lift (fst K Y) (𝟙 (K ⊗ Y)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Diagonal duplication `K♯ ⊗ F ⟶ K♯ ⊗ (K♯ ⊗ F)` on marked diagrams. -/
private def sharpDiagramTensorDiag (K : SSet.{u}) (F : MarkedSimplicialPresheafDiagram B) :
    MarkedSimplicialPresheafDiagram.sharpDiagramTensor K F ⟶
      MarkedSimplicialPresheafDiagram.sharpDiagramTensor K
        (MarkedSimplicialPresheafDiagram.sharpDiagramTensor K F) where
  hom := SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ lift (fst K (F.value x).obj) (𝟙 (K ⊗ (F.value x).obj)))
    (fun x y ↦ by
      rw [sharpDiagramTensor_action_eq, sharpDiagramTensor_action_eq,
        sharpDiagramTensor_action_eq]
      exact sset_diag_action (F.diagram.presheaf.action x y))
  map_mem := fun x e he ↦ by
    show ((e ≫ SimplicialPresheaf.Transformation.mapValue
        (F := (MarkedSimplicialPresheafDiagram.sharpDiagramTensor K F).diagram.presheaf)
        (G := (MarkedSimplicialPresheafDiagram.sharpDiagramTensor K
          (MarkedSimplicialPresheafDiagram.sharpDiagramTensor K F)).diagram.presheaf)
        (SimplicialPresheaf.Transformation.ofAction _ _) x) ≫
        snd K (K ⊗ (F.value x).obj)) ≫ snd K (F.value x).obj ∈ F.marked x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, Category.assoc e, lift_snd]
    have heq : (e : (Δ[1] : SSet.{u}) ⟶ K ⊗ (F.value x).obj) ≫ 𝟙 (K ⊗ (F.value x).obj) = e :=
      Category.comp_id _
    rw [heq]
    exact he

private theorem sharpDiagramTensorDiag_natural (K : SSet.{u})
    {F G : MarkedSimplicialPresheafDiagram B} (a : F ⟶ G) :
    sharpDiagramTensorDiag K F ≫
        MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
          (MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K) a) =
      MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K) a ≫
        sharpDiagramTensorDiag K G := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext; intro x
  rw [comp_hom_eq, comp_hom_eq,
    SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp]
  have h1 : SimplicialPresheafDiagram.component (sharpDiagramTensorDiag K F).hom x =
      lift (fst K (F.value x).obj) (𝟙 (K ⊗ (F.value x).obj)) :=
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
  have h2 : SimplicialPresheafDiagram.component (sharpDiagramTensorDiag K G).hom x =
      lift (fst K (G.value x).obj) (𝟙 (K ⊗ (G.value x).obj)) :=
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
  rw [h1, h2, ← MarkedSimplicialPresheafDiagram.component_hom,
    ← MarkedSimplicialPresheafDiagram.component_hom,
    MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap_component,
    MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap_component]
  exact sset_diag_natural (MarkedSimplicialPresheafDiagram.component a x).hom

private theorem sset_lift_comp_diag {A K X : SSet.{u}} (u : A ⟶ K) (v : A ⟶ X) :
    lift u (lift u v) = lift u v ≫ lift (fst K X) (𝟙 (K ⊗ X)) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem markedSharpTensorComparison_diag (φ : coherentRealization.obj S ⟶ B)
    (X : MarkedSSetOver S) (K : SSet.{u}) :
    (coherentMarkedStraighteningFunctor φ).map (sharpTensorDiag S K X) ≫
        markedSharpTensorComparison φ (MarkedSSet.sharpTensor K X) K ≫
        MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
          (markedSharpTensorComparison φ X K) =
      markedSharpTensorComparison φ X K ≫
        sharpDiagramTensorDiag K ((coherentMarkedStraighteningFunctor φ).obj X) := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext; intro x
  have hL : (coherentMarkedStraighteningFunctor φ).map (sharpTensorDiag S K X) ≫
        markedSharpTensorComparison φ (MarkedSSet.sharpTensor K X) K ≫
        MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
          (markedSharpTensorComparison φ X K) =
      pairToSharpDiagramTensor
        ((straighteningToAmbient φ).app (MarkedSSet.sharpTensor K X) ≫
          (constDiagramFunctor B).map (fst (MarkedSSet.sharp.obj K) X.left))
        (markedSharpTensorComparison φ X K) := by
    rw [← Category.assoc, markedSharpTensorComparison, comp_pairToSharpDiagramTensor,
      pairToSharpDiagramTensor_comp_map]
    congr 1
    · rw [Category.assoc, Category.assoc, ← (constDiagramFunctor B).map_comp,
        ← Category.assoc, (straighteningToAmbient φ).naturality, Category.assoc]
      refine congrArg ((straighteningToAmbient φ).app (MarkedSSet.sharpTensor K X) ≫ ·) ?_
      change (constDiagramFunctor B).map (sharpTensorDiag S K X).left ≫ _ = _
      rw [← (constDiagramFunctor B).map_comp]
      refine congrArg (constDiagramFunctor B).map ?_
      change lift (fst (MarkedSSet.sharp.obj K) X.left) (𝟙 _) ≫
          fst (MarkedSSet.sharp.obj K) (MarkedSSet.sharp.obj K ⊗ X.left) ≫ 𝟙 _ = _
      rw [Category.comp_id, lift_fst]
    · rw [← Functor.map_comp]
      have hid : sharpTensorDiag S K X ≫ sharpTensorSnd S K (MarkedSSet.sharpTensor K X) = 𝟙 _ := by
        apply Over.OverMorphism.ext; apply MarkedSSet.hom_ext; apply SSet.hom_ext; intro d
        apply ConcreteCategory.hom_ext; rintro ⟨k0, v⟩; rfl
      rw [hid, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hL, ← MarkedSimplicialPresheafDiagram.component_hom, pairToSharpDiagramTensor_component,
    comp_hom_eq, SimplicialPresheafDiagram.component_comp,
    ← MarkedSimplicialPresheafDiagram.component_hom]
  have hdiag : SimplicialPresheafDiagram.component
      (sharpDiagramTensorDiag K ((coherentMarkedStraighteningFunctor φ).obj X)).hom x =
      lift (fst K (((coherentMarkedStraighteningFunctor φ).obj X).value x).obj)
        (𝟙 (K ⊗ (((coherentMarkedStraighteningFunctor φ).obj X).value x).obj)) :=
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
  rw [hdiag]
  unfold markedSharpTensorComparison
  rw [pairToSharpDiagramTensor_component]
  exact sset_lift_comp_diag _ _

/-! ### Simplicial enrichment of marked coherent unstraightening -/

section EnrichedUnstraightening

attribute [local instance] MarkedSSet.sharpSliceOrdinaryEnrichment
attribute [local instance] MarkedSimplicialPresheafDiagram.sharpDiagramOrdinaryEnrichment

private def unstraighteningEnrichedMap (φ : coherentRealization.obj S ⟶ B)
    (F G : MarkedSimplicialPresheafDiagram B) :
    MarkedSimplicialPresheafDiagram.diagramSharpMap F G ⟶
      (MarkedSSet.sharpMapOver ((coherentMarkedUnstraighteningFunctor φ).obj F)
        ((coherentMarkedUnstraighteningFunctor φ).obj G) : SSet.{u}) :=
  (MarkedSSet.sharpTensorHomEquiv (MarkedSimplicialPresheafDiagram.diagramSharpMap F G)
      ((coherentMarkedUnstraighteningFunctor φ).obj F)
      ((coherentMarkedUnstraighteningFunctor φ).obj G)).symm
    (((coherentMarkedStraighteningAdjunction φ).homEquiv _ G)
      (markedSharpTensorComparison φ ((coherentMarkedUnstraighteningFunctor φ).obj F)
          (MarkedSimplicialPresheafDiagram.diagramSharpMap F G) ≫
        MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 _)
          ((coherentMarkedStraighteningAdjunction φ).counit.app F) ≫
        MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F G
          (MarkedSimplicialPresheafDiagram.diagramSharpMap F G) (𝟙 _)))

private theorem unstraighteningEnrichedMap_precomp (φ : coherentRealization.obj S ⟶ B)
    (F G : MarkedSimplicialPresheafDiagram B) {K : SSet.{u}}
    (f : K ⟶ MarkedSimplicialPresheafDiagram.diagramSharpMap F G) :
    ((coherentMarkedStraighteningAdjunction φ).homEquiv _ G).symm
        (MarkedSSet.sharpTensorHomEquiv K
          ((coherentMarkedUnstraighteningFunctor φ).obj F)
          ((coherentMarkedUnstraighteningFunctor φ).obj G)
          (f ≫ unstraighteningEnrichedMap φ F G)) =
      markedSharpTensorComparison φ ((coherentMarkedUnstraighteningFunctor φ).obj F) K ≫
        MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
          ((coherentMarkedStraighteningAdjunction φ).counit.app F) ≫
        MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F G K f := by
  rw [MarkedSSet.sharpTensorHomEquiv_comp_parameter, unstraighteningEnrichedMap,
    Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
    ← Category.assoc, ← Category.assoc, markedSharpTensorComparison_natural_param,
    Category.assoc, Category.assoc]
  congr 1
  have hnat : MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap f
        (𝟙 ((coherentMarkedStraighteningFunctor φ).obj
          ((coherentMarkedUnstraighteningFunctor φ).obj F))) ≫
      MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 _)
        ((coherentMarkedStraighteningAdjunction φ).counit.app F) =
      MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
        ((coherentMarkedStraighteningAdjunction φ).counit.app F) ≫
      MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap f (𝟙 F) := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext; intro x
    rw [comp_hom_eq, comp_hom_eq,
      SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp,
      ← MarkedSimplicialPresheafDiagram.component_hom,
      ← MarkedSimplicialPresheafDiagram.component_hom,
      ← MarkedSimplicialPresheafDiagram.component_hom,
      ← MarkedSimplicialPresheafDiagram.component_hom,
      MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap_component,
      MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap_component,
      MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap_component,
      MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap_component,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [MarkedSimplicialPresheafDiagram.component_hom,
      id_hom_eq, SimplicialPresheafDiagram.component_id]
    have h1 : 𝟙 (((coherentMarkedStraighteningFunctor φ).obj
          ((coherentMarkedUnstraighteningFunctor φ).obj F)).diagram.presheaf.value x) ≫
        SimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningAdjunction φ).counit.app F).hom x =
        SimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningAdjunction φ).counit.app F).hom x :=
      Category.id_comp _
    have h2 : SimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningAdjunction φ).counit.app F).hom x ≫
        𝟙 (F.diagram.presheaf.value x) =
        SimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningAdjunction φ).counit.app F).hom x :=
      Category.comp_id _
    rw [Category.comp_id, Category.id_comp, h1, h2]
  have hev : MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap f (𝟙 F) ≫
      MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F G
        (MarkedSimplicialPresheafDiagram.diagramSharpMap F G) (𝟙 _) =
      MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F G K f := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext; intro x
    rw [comp_hom_eq, SimplicialPresheafDiagram.component_comp,
      ← MarkedSimplicialPresheafDiagram.component_hom
        (MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap f (𝟙 F)),
      ← MarkedSimplicialPresheafDiagram.component_hom
        (MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F G _ (𝟙 _)),
      ← MarkedSimplicialPresheafDiagram.component_hom
        (MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F G K f),
      MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap_component,
      MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv_component,
      MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv_component,
      MarkedSSet.sharpMapHomEquiv_hom, MarkedSSet.sharpMapHomEquiv_hom,
      MarkedSimplicialPresheafDiagram.component_hom, id_hom_eq,
      SimplicialPresheafDiagram.component_id, Category.id_comp, Category.assoc,
      uncurry_natural_left]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨k0, v⟩; rfl
  rw [← Category.assoc, hnat, Category.assoc, hev]

private theorem sharpTensorHomEquiv_id {S : SSet.{u}} (X : MarkedSSetOver S) :
    MarkedSSet.sharpTensorHomEquiv (𝟙_ SSet.{u}) X X (MarkedSSet.sharpMapOverId X) =
      sharpTensorSnd S (𝟙_ SSet.{u}) X := by
  let Z := MarkedSSet.sharpTensor (𝟙_ SSet.{u}) X
  let a : 𝟙_ SSet.{u} ⟶ (MarkedSSet.sharpMapOver X X : SSet.{u}) := MarkedSSet.sharpMapOverId X
  let b : 𝟙_ SSet.{u} ⟶ (MarkedSSet.sharpMapOver X Z : SSet.{u}) :=
    MarkedSSet.sharpTensorUniversal (𝟙_ SSet.{u}) X
  have hab : lift a b ≫ MarkedSSet.sharpMapOverComp X X Z = b := by
    have h1 : lift a b = b ≫ (λ_ (MarkedSSet.sharpMapOver X Z : SSet.{u})).inv ≫
        a ▷ (MarkedSSet.sharpMapOver X Z : SSet.{u}) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [lift_fst, Category.assoc, whiskerRight_fst]
        have ht : 𝟙 (𝟙_ SSet.{u}) = b ≫ (λ_ (MarkedSSet.sharpMapOver X Z : SSet.{u})).inv ≫
            fst (𝟙_ SSet.{u}) (MarkedSSet.sharpMapOver X Z : SSet.{u}) :=
          isTerminalTensorUnit.hom_ext _ _
        calc a = 𝟙 (𝟙_ SSet.{u}) ≫ a := (Category.id_comp a).symm
          _ = (b ≫ (λ_ (MarkedSSet.sharpMapOver X Z : SSet.{u})).inv ≫
                fst (𝟙_ SSet.{u}) (MarkedSSet.sharpMapOver X Z : SSet.{u})) ≫ a :=
              congrArg (· ≫ a) ht
          _ = _ := by simp only [Category.assoc]
      · simp
    rw [h1, Category.assoc, Category.assoc]
    have hid : (λ_ (MarkedSSet.sharpMapOver X Z : SSet.{u})).inv ≫
        a ▷ (MarkedSSet.sharpMapOver X Z : SSet.{u}) ≫
          MarkedSSet.sharpMapOverComp X X Z = 𝟙 _ :=
      e_id_comp SSet.{u} X Z
    rw [hid, Category.comp_id]
  have hfam := MarkedSSet.sharpMapOverEquiv_comp_families X X Z a b
  rw [hab, MarkedSSet.sharpTensorUniversal_family, Category.comp_id] at hfam
  apply Over.OverMorphism.ext
  rw [MarkedSSet.sharpTensorHomEquiv_left]
  change (MarkedSSet.sharpMapOverEquiv (𝟙_ SSet.{u}) X X a).1 = snd (MarkedSSet.sharp.obj (𝟙_ SSet.{u})) X.left
  have hsnd := congrArg (· ≫ snd (MarkedSSet.sharp.obj (𝟙_ SSet.{u})) X.left) hfam.symm
  rw [lift_snd, Category.id_comp] at hsnd
  exact hsnd

private theorem sharpTensorHomEquiv_unitEquiv {S : SSet.{u}} {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    MarkedSSet.sharpTensorHomEquiv (𝟙_ SSet.{u}) X Y (MarkedSSet.sharpMapOverUnitEquiv X Y f) =
      sharpTensorSnd S (𝟙_ SSet.{u}) X ≫ f := by
  have hpost : MarkedSSet.sharpMapOverUnitEquiv X Y f =
      MarkedSSet.sharpMapOverId X ≫ MarkedSSet.sharpMapOverPostcomp X f := by
    rw [← MarkedSSet.sharpSliceEnrichment_whiskerLeft X f]
    have h1 := MarkedSSet.sharpMapOverUnitEquiv_comp (𝟙 X) f
    rw [Category.id_comp, MarkedSSet.sharpMapOverUnitEquiv_id] at h1
    nth_rw 1 [h1]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ MarkedSSet.sharpMapOverComp X X Y) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, tensorHom_snd, leftUnitor_inv_snd_assoc, whiskerLeft_snd,
        rightUnitor_inv_snd_assoc]
      have ht : 𝟙 (𝟙_ SSet.{u}) = MarkedSSet.sharpMapOverId X ≫
          toUnit (MarkedSSet.sharpMapOver X X : SSet.{u}) :=
        isTerminalTensorUnit.hom_ext _ _
      calc MarkedSSet.sharpMapOverUnitEquiv X Y f
          = 𝟙 (𝟙_ SSet.{u}) ≫ MarkedSSet.sharpMapOverUnitEquiv X Y f :=
            (Category.id_comp _).symm
        _ = (MarkedSSet.sharpMapOverId X ≫
              toUnit (MarkedSSet.sharpMapOver X X : SSet.{u})) ≫
              MarkedSSet.sharpMapOverUnitEquiv X Y f :=
            congrArg (· ≫ MarkedSSet.sharpMapOverUnitEquiv X Y f) ht
        _ = _ := by simp only [Category.assoc]
  apply Over.OverMorphism.ext
  rw [hpost, MarkedSSet.sharpTensorHomEquiv_left, MarkedSSet.sharpMapOverEquiv_comp_postcomp,
    ← MarkedSSet.sharpTensorHomEquiv_left, sharpTensorHomEquiv_id]
  rfl

private theorem comp_uncurry_helper {A B X Y Z : SSet.{u}}
    (u : A ⟶ (ihom X).obj Y) (v : B ⟶ (ihom Y).obj Z) :
    (β_ (A ⊗ B) X).hom ≫ uncurry ((u ⊗ₘ v) ≫ MonoidalClosed.comp X Y Z) =
      lift (fst (A ⊗ B) X) (𝟙 ((A ⊗ B) ⊗ X)) ≫
        (𝟙 (A ⊗ B) ⊗ₘ ((β_ (A ⊗ B) X).hom ≫ uncurry (fst A B ≫ u))) ≫
        (β_ (A ⊗ B) Y).hom ≫ uncurry (snd A B ≫ v) := by
  simp only [MonoidalClosed.comp_eq, uncurry_natural_left, uncurry_curry]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨a, b⟩, t⟩
  rfl

private theorem diagramSharpMapHomEquiv_comp (F G H : MarkedSimplicialPresheafDiagram B) :
    MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F H
        (MarkedSimplicialPresheafDiagram.diagramSharpMap F G ⊗
          MarkedSimplicialPresheafDiagram.diagramSharpMap G H)
        (MarkedSimplicialPresheafDiagram.diagramSharpMapComp F G H) =
      sharpDiagramTensorDiag
          (MarkedSimplicialPresheafDiagram.diagramSharpMap F G ⊗
            MarkedSimplicialPresheafDiagram.diagramSharpMap G H) F ≫
        MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 _)
          (MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F G _ (fst _ _)) ≫
        MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv G H _ (snd _ _) := by
  let K := MarkedSimplicialPresheafDiagram.diagramSharpMap F G ⊗
    MarkedSimplicialPresheafDiagram.diagramSharpMap G H
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext; intro x
  rw [← MarkedSimplicialPresheafDiagram.component_hom,
    MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv_component,
    comp_hom_eq, comp_hom_eq,
    SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp]
  have hdiag : SimplicialPresheafDiagram.component (sharpDiagramTensorDiag K F).hom x =
      lift (fst K (F.value x).obj) (𝟙 (K ⊗ (F.value x).obj)) :=
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
  rw [hdiag, ← MarkedSimplicialPresheafDiagram.component_hom,
    ← MarkedSimplicialPresheafDiagram.component_hom,
    MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap_component,
    MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv_component,
    MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv_component]
  let := MarkedSSet.sharpOrdinaryEnrichment.{u}
  have hproj : MarkedSimplicialPresheafDiagram.diagramSharpMapComp F G H ≫
        MarkedSimplicialPresheafDiagram.diagramSharpMapProj F H x =
      (MarkedSimplicialPresheafDiagram.diagramSharpMapProj F G x ⊗ₘ
        MarkedSimplicialPresheafDiagram.diagramSharpMapProj G H x) ≫
        eComp SSet.{u} (F.value x) (G.value x) (H.value x) :=
    MarkedSimplicialPresheafDiagram.diagramSharpMapComp_proj F G H x
  rw [hproj, MarkedSSet.sharpMapHomEquiv_hom, MarkedSSet.sharpMapHomEquiv_hom,
    MarkedSSet.sharpMapHomEquiv_hom, Category.assoc, MarkedSSet.sharpMap_eComp_incl,
    tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc]
  exact comp_uncurry_helper
    (MarkedSimplicialPresheafDiagram.diagramSharpMapProj F G x ≫
      MarkedSSet.sharpMapIncl (F.value x) (G.value x))
    (MarkedSimplicialPresheafDiagram.diagramSharpMapProj G H x ≫
      MarkedSSet.sharpMapIncl (G.value x) (H.value x))

/-- The sharp simplicial enrichment of marked coherent unstraightening
`Un⁺_φ : MarkedSimplicialPresheafDiagram B ⥤ MarkedSSetOver S`. -/
def coherentMarkedUnstraighteningEnriched (φ : coherentRealization.obj S ⟶ B) :
    EnrichedFunctor SSet.{u} (MarkedSimplicialPresheafDiagram B) (MarkedSSetOver S) where
  obj := (coherentMarkedUnstraighteningFunctor φ).obj
  map := unstraighteningEnrichedMap φ
  map_id F := by
    apply (MarkedSSet.sharpTensorHomEquiv (𝟙_ SSet.{u})
      ((coherentMarkedUnstraighteningFunctor φ).obj F)
      ((coherentMarkedUnstraighteningFunctor φ).obj F)).injective
    apply ((coherentMarkedStraighteningAdjunction φ).homEquiv _ F).symm.injective
    rw [unstraighteningEnrichedMap_precomp]
    have hid_diag : MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F F (𝟙_ SSet.{u})
        (eId SSet.{u} F) =
        (MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B).hom.app F := by
      have h1 : eId SSet.{u} F = eHomEquiv SSet.{u} (𝟙 F) := (eHomEquiv_id SSet.{u} F).symm
      rw [h1]
      change MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F F (𝟙_ SSet.{u})
        ((MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F F (𝟙_ SSet.{u})).symm
          ((MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B).hom.app F ≫ 𝟙 F)) = _
      rw [Equiv.apply_symm_apply]
      exact Category.comp_id _
    rw [hid_diag]
    have hnat := (MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B).hom.naturality
      ((coherentMarkedStraighteningAdjunction φ).counit.app F)
    change MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 (𝟙_ SSet.{u}))
        ((coherentMarkedStraighteningAdjunction φ).counit.app F) ≫
      (MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B).hom.app F =
      (MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B).hom.app _ ≫
        (coherentMarkedStraighteningAdjunction φ).counit.app F at hnat
    rw [hnat, ← Category.assoc, markedSharpTensorComparison_unit]
    have hR : MarkedSSet.sharpTensorHomEquiv (𝟙_ SSet.{u})
        ((coherentMarkedUnstraighteningFunctor φ).obj F)
        ((coherentMarkedUnstraighteningFunctor φ).obj F)
        (eId SSet.{u} ((coherentMarkedUnstraighteningFunctor φ).obj F)) =
        sharpTensorSnd S (𝟙_ SSet.{u}) ((coherentMarkedUnstraighteningFunctor φ).obj F) :=
      sharpTensorHomEquiv_id _
    rw [hR, Adjunction.homEquiv_counit]
  map_comp F G H := by
    let K := MarkedSimplicialPresheafDiagram.diagramSharpMap F G ⊗
      MarkedSimplicialPresheafDiagram.diagramSharpMap G H
    let p₁ : K ⟶ MarkedSimplicialPresheafDiagram.diagramSharpMap F G := fst _ _
    let p₂ : K ⟶ MarkedSimplicialPresheafDiagram.diagramSharpMap G H := snd _ _
    let a : K ⟶ (MarkedSSet.sharpMapOver ((coherentMarkedUnstraighteningFunctor φ).obj F)
        ((coherentMarkedUnstraighteningFunctor φ).obj G) : SSet.{u}) :=
      p₁ ≫ unstraighteningEnrichedMap φ F G
    let b : K ⟶ (MarkedSSet.sharpMapOver ((coherentMarkedUnstraighteningFunctor φ).obj G)
        ((coherentMarkedUnstraighteningFunctor φ).obj H) : SSet.{u}) :=
      p₂ ≫ unstraighteningEnrichedMap φ G H
    have hpair : unstraighteningEnrichedMap φ F G ⊗ₘ unstraighteningEnrichedMap φ G H = lift a b := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [a, b, p₁, p₂]
    rw [hpair]
    apply (MarkedSSet.sharpTensorHomEquiv K
      ((coherentMarkedUnstraighteningFunctor φ).obj F)
      ((coherentMarkedUnstraighteningFunctor φ).obj H)).injective
    apply ((coherentMarkedStraighteningAdjunction φ).homEquiv _ H).symm.injective
    have hL : MarkedSSet.sharpTensorHomEquiv K
        ((coherentMarkedUnstraighteningFunctor φ).obj F)
        ((coherentMarkedUnstraighteningFunctor φ).obj H)
        (lift a b ≫ eComp SSet.{u} ((coherentMarkedUnstraighteningFunctor φ).obj F)
          ((coherentMarkedUnstraighteningFunctor φ).obj G)
          ((coherentMarkedUnstraighteningFunctor φ).obj H)) =
        sharpTensorDiag S K ((coherentMarkedUnstraighteningFunctor φ).obj F) ≫
          ((MarkedSSet.sharpTensorBifunctor S).obj K).map
            (MarkedSSet.sharpTensorHomEquiv K _ _ a) ≫
          MarkedSSet.sharpTensorHomEquiv K _ _ b := by
      apply Over.OverMorphism.ext
      rw [MarkedSSet.sharpTensorHomEquiv_left]
      change (MarkedSSet.sharpMapOverEquiv K _ _ (lift a b ≫ MarkedSSet.sharpMapOverComp _ _ _)).1 = _
      rw [MarkedSSet.sharpMapOverEquiv_comp_families]
      simp only [Over.comp_left, MarkedSSet.sharpTensorHomEquiv_left]
      rw [← Category.assoc]
      refine congrArg (· ≫ (MarkedSSet.sharpMapOverEquiv K _ _ b).1) ?_
      rw [sharpTensor_map_obj_left, MarkedSSet.sharpTensorHomEquiv_left]
      change lift (fst (MarkedSSet.sharp.obj K) _)
          (MarkedSSet.sharpMapOverEquiv K _ _ a).1 =
        lift (fst (MarkedSSet.sharp.obj K) _) (𝟙 _) ≫
          MarkedSSet.sharp.obj K ◁ (MarkedSSet.sharpMapOverEquiv K _ _ a).1
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hL, Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm,
      unstraighteningEnrichedMap_precomp, unstraighteningEnrichedMap_precomp]
    change markedSharpTensorComparison φ _ K ≫
      MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
        ((coherentMarkedStraighteningAdjunction φ).counit.app F) ≫
      MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F H K
        (MarkedSimplicialPresheafDiagram.diagramSharpMapComp F G H) = _
    rw [diagramSharpMapHomEquiv_comp]
    apply Eq.symm
    rw [← Category.assoc ((coherentMarkedStraighteningFunctor φ).map
        (((MarkedSSet.sharpTensorBifunctor S).obj K).map _))
        (markedSharpTensorComparison _ _ _),
      markedSharpTensorComparison_natural_obj]
    have hcounit : (coherentMarkedStraighteningFunctor φ).map
        (MarkedSSet.sharpTensorHomEquiv K _ _ a) ≫
        (coherentMarkedStraighteningAdjunction φ).counit.app G =
      markedSharpTensorComparison φ ((coherentMarkedUnstraighteningFunctor φ).obj F) K ≫
        MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
          ((coherentMarkedStraighteningAdjunction φ).counit.app F) ≫
        MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F G K p₁ :=
      (Adjunction.homEquiv_counit (coherentMarkedStraighteningAdjunction φ) _ _ _).symm.trans
        (unstraighteningEnrichedMap_precomp φ F G p₁)
    have hst_comp : ∀ {D₁ D₂ D₃ : MarkedSimplicialPresheafDiagram B} (u : D₁ ⟶ D₂) (v : D₂ ⟶ D₃),
        MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K) (u ≫ v) =
          MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K) u ≫
            MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K) v := by
      intro D₁ D₂ D₃ u v
      apply MarkedSimplicialPresheafDiagram.Hom.ext
      apply SimplicialPresheafDiagram.hom_ext; intro x
      rw [comp_hom_eq, SimplicialPresheafDiagram.component_comp,
        ← MarkedSimplicialPresheafDiagram.component_hom,
        ← MarkedSimplicialPresheafDiagram.component_hom,
        ← MarkedSimplicialPresheafDiagram.component_hom,
        MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap_component,
        MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap_component,
        MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap_component,
        MarkedSimplicialPresheafDiagram.component_hom,
        comp_hom_eq, SimplicialPresheafDiagram.component_comp,
        ← MarkedSimplicialPresheafDiagram.component_hom,
        ← MarkedSimplicialPresheafDiagram.component_hom,
        tensorHom_comp_tensorHom, Category.comp_id]
    have hmap_comp : MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
        ((coherentMarkedStraighteningFunctor φ).map (MarkedSSet.sharpTensorHomEquiv K _ _ a)) ≫
        MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
          ((coherentMarkedStraighteningAdjunction φ).counit.app G) =
      MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
        (markedSharpTensorComparison φ ((coherentMarkedUnstraighteningFunctor φ).obj F) K) ≫
      MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
        (MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
          ((coherentMarkedStraighteningAdjunction φ).counit.app F)) ≫
      MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
        (MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F G K p₁) := by
      rw [← hst_comp, hcounit, hst_comp, hst_comp]
    calc _ = ((coherentMarkedStraighteningFunctor φ).map (sharpTensorDiag S K _) ≫
            markedSharpTensorComparison φ _ K ≫
            MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
              (markedSharpTensorComparison φ _ K)) ≫
            MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
              (MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
                ((coherentMarkedStraighteningAdjunction φ).counit.app F)) ≫
            MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
              (MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F G K p₁) ≫
            MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv G H K p₂ := by
          simp only [Category.assoc]
          congr 1; congr 1
          rw [← Category.assoc (MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K) _),
            hmap_comp, Category.assoc, Category.assoc]
      _ = markedSharpTensorComparison φ _ K ≫
            (sharpDiagramTensorDiag K _ ≫
              MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
                (MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
                  ((coherentMarkedStraighteningAdjunction φ).counit.app F))) ≫
            MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 K)
              (MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F G K p₁) ≫
            MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv G H K p₂ := by
          rw [markedSharpTensorComparison_diag, Category.assoc, Category.assoc]
      _ = _ := by
          rw [sharpDiagramTensorDiag_natural, Category.assoc]
          rfl

/-- The underlying ordinary functor of `coherentMarkedUnstraighteningEnriched φ`
is naturally isomorphic (with identity components) to `coherentMarkedUnstraighteningFunctor φ`. -/
def coherentMarkedUnstraighteningEnriched_underlyingIso (φ : coherentRealization.obj S ⟶ B) :
    enrichedUnderlying (coherentMarkedUnstraighteningEnriched φ) ≅
      coherentMarkedUnstraighteningFunctor φ :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {F G} a ↦ by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    apply (eHomEquiv SSet.{u}).injective
    apply (MarkedSSet.sharpTensorHomEquiv (𝟙_ SSet.{u})
      ((coherentMarkedUnstraighteningFunctor φ).obj F)
      ((coherentMarkedUnstraighteningFunctor φ).obj G)).injective
    apply ((coherentMarkedStraighteningAdjunction φ).homEquiv _ G).symm.injective
    rw [Equiv.apply_symm_apply]
    change ((coherentMarkedStraighteningAdjunction φ).homEquiv _ G).symm
      (MarkedSSet.sharpTensorHomEquiv (𝟙_ SSet.{u}) _ _
        (MarkedSimplicialPresheafDiagram.diagramSharpMapUnitEquiv F G a ≫
          unstraighteningEnrichedMap φ F G)) = _
    rw [unstraighteningEnrichedMap_precomp]
    have hdiag : MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv F G (𝟙_ SSet.{u})
        (MarkedSimplicialPresheafDiagram.diagramSharpMapUnitEquiv F G a) =
        (MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B).hom.app F ≫ a := by
      exact Equiv.apply_symm_apply _ _
    rw [hdiag, ← Category.assoc]
    have hnat := (MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B).hom.naturality
      ((coherentMarkedStraighteningAdjunction φ).counit.app F)
    change MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 (𝟙_ SSet.{u}))
        ((coherentMarkedStraighteningAdjunction φ).counit.app F) ≫
      (MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B).hom.app F =
      (MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B).hom.app _ ≫
        (coherentMarkedStraighteningAdjunction φ).counit.app F at hnat
    rw [Category.assoc,
      ← Category.assoc (MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap (𝟙 (𝟙_ SSet.{u}))
        ((coherentMarkedStraighteningAdjunction φ).counit.app F)),
      hnat, Category.assoc, ← Category.assoc (markedSharpTensorComparison _ _ _),
      markedSharpTensorComparison_unit]
    have hc : (coherentMarkedStraighteningAdjunction φ).counit.app F ≫ a =
        (coherentMarkedStraighteningFunctor φ).map
          ((coherentMarkedUnstraighteningFunctor φ).map a) ≫
          (coherentMarkedStraighteningAdjunction φ).counit.app G :=
      ((coherentMarkedStraighteningAdjunction φ).counit.naturality a).symm
    rw [hc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← Adjunction.homEquiv_counit]
    congr 1
    exact (sharpTensorHomEquiv_unitEquiv ((coherentMarkedUnstraighteningFunctor φ).map a)).symm)

/-- The marked straightening adjunction targeted at `enrichedUnderlying` of
`coherentMarkedUnstraighteningEnriched φ`. -/
def coherentMarkedStraighteningEnrichedAdjunction (φ : coherentRealization.obj S ⟶ B) :
    coherentMarkedStraighteningFunctor φ ⊣
      enrichedUnderlying (coherentMarkedUnstraighteningEnriched φ) :=
  (coherentMarkedStraighteningAdjunction φ).ofNatIsoRight
    (coherentMarkedUnstraighteningEnriched_underlyingIso φ).symm

/-! ### HTT Lemma 3.2.4.1 -/

section Lemma3241

attribute [local instance] kanQuillenModelCategory

private theorem sset_cofibrant_unit : IsCofibrant (𝟙_ SSet.{u}) := by
  rw [isCofibrant_iff, SSet.modelCategoryQuillen.cofibration_iff]
  infer_instance

theorem isQuillenAdjunction_enriched (φ : coherentRealization.obj S ⟶ B)
    [ModelCategory (MarkedSSetOver S)]
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    (hCS : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = MarkedSSet.cofibrationsOver S)
    (hWS : weakEquivalences (MarkedSSetOver S) = MarkedSSet.cartesianEquivalences S)
    (hCB : HomotopicalAlgebra.cofibrations (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.projectiveCofibrations B)
    (hWB : weakEquivalences (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences B) :
    IsQuillenAdjunction (coherentMarkedStraighteningEnrichedAdjunction φ) :=
  let q := isQuillenAdjunction_coherentMarkedStraightening φ hCS hWS hCB hWB
  { map_cofibration := q.map_cofibration
    map_trivialCofibration := q.map_trivialCofibration }

/-- **HTT Lemma 3.2.4.1 (enriched weak-equivalence form).**
The Quillen adjunction `(St⁺_φ, Un⁺_φ)` is a Quillen equivalence if and only if
the enriched right adjoint `Un⁺_φ` induces an enriched weak equivalence on the
full simplicial subcategories of bifibrant objects. -/
theorem markedStraightening_quillenEquivalence_iff_bifibrantEnrichedWeakEquivalence
    (φ : coherentRealization.obj S ⟶ B)
    [ModelCategory (MarkedSSetOver S)]
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    (hCS : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = MarkedSSet.cofibrationsOver S)
    (hWS : weakEquivalences (MarkedSSetOver S) = MarkedSSet.cartesianEquivalences S)
    (hCB : HomotopicalAlgebra.cofibrations (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.projectiveCofibrations B)
    (hWB : weakEquivalences (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences B)
    (hFB : fibrations (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.projectiveFibrations B) :
    (isQuillenAdjunction_enriched φ hCS hWS hCB hWB).WeakEquivalenceCriterion ↔
      IsBifibrantEnrichedWeakEquivalence (V := SSet.{u})
        (G := coherentMarkedUnstraighteningEnriched φ) := by
  let M := MarkedSSet.sharpSliceEnrichedModelTensors S hCS hWS
  let N := MarkedSimplicialPresheafDiagram.sharpDiagramEnrichedModelTensors hCB hWB hFB
  let q := isQuillenAdjunction_enriched φ hCS hWS hCB hWB
  exact quillenEquivalence_iff_bifibrantEnrichedWeakEquivalence M
    (coherentMarkedStraighteningEnrichedAdjunction φ) N q
    sset_cofibrant_unit (MarkedSSet.isCofibrant_markedSSetOver S hCS)
    (fun X K _ _ ↦ enrichedTensorMate_weakEquivalence M N q X K)

/-- **HTT Lemma 3.2.4.1 (simplicial-category equivalence form).**
The Quillen adjunction `(St⁺_φ, Un⁺_φ)` is a Quillen equivalence if and only if
the restricted simplicial functor `(Un⁺_φ)°` on bifibrant objects is an equivalence
of simplicial categories (`SimplicialFunctor.IsGeometricEquivalence`). -/
theorem markedStraightening_quillenEquivalence_iff_bifibrantSimplicialEquivalence
    (φ : coherentRealization.obj S ⟶ B)
    [ModelCategory (MarkedSSetOver S)]
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    (hCS : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = MarkedSSet.cofibrationsOver S)
    (hWS : weakEquivalences (MarkedSSetOver S) = MarkedSSet.cartesianEquivalences S)
    (hCB : HomotopicalAlgebra.cofibrations (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.projectiveCofibrations B)
    (hWB : weakEquivalences (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences B)
    (hFB : fibrations (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.projectiveFibrations B) :
    (isQuillenAdjunction_enriched φ hCS hWS hCB hWB).WeakEquivalenceCriterion ↔
      SimplicialFunctor.IsGeometricEquivalence
        (bifibrantRightSimplicialFunctor (isQuillenAdjunction_enriched φ hCS hWS hCB hWB)
          (MarkedSSet.isCofibrant_markedSSetOver S hCS)) := by
  let M := MarkedSSet.sharpSliceEnrichedModelTensors S hCS hWS
  let N := MarkedSimplicialPresheafDiagram.sharpDiagramEnrichedModelTensors hCB hWB hFB
  let q := isQuillenAdjunction_enriched φ hCS hWS hCB hWB
  let allCof := MarkedSSet.isCofibrant_markedSSetOver S hCS
  let TC := MarkedSSet.sharpSliceTensorCotensor S
  have hTC : TC.IsModelCompatible := MarkedSSet.sharpSliceTensorCotensor_isModelCompatible S hCS hWS
  let pt {A B' : MarkedSSetOver S} (m : A ⟶ B') :
      (A ⟶[SSet.{u}] B') _⦋0⦌ := (eHomEquiv SSet.{u} m).app _ PUnit.unit
  have hvert : ∀ {A B' : MarkedSSetOver S} (r : A ⟶ B'), TC.mappingVertexEquiv A B' (pt r) = r := by
    intro A B' r
    have h1 : ((TC.tensorHom.adj A).homEquiv Δ[0] B')
        ((TC.tensorPointIso A).hom ≫ r) = SSet.yonedaEquiv.symm (pt r) := by
      have h2 : (TC.pointHomEquiv A B').symm r = (TC.tensorPointIso A).hom ≫ r := by
        unfold SimplicialTensorCotensor.tensorPointIso
        change (TC.pointHomEquiv A B').symm r =
          (TC.pointHomEquiv A A).symm (𝟙 A) ≫ r
        apply (TC.pointHomEquiv A B').injective
        rw [Equiv.apply_symm_apply]
        apply (eHomEquiv SSet.{u}).injective
        have hn : ∀ {X₁ Y₁ Z₁ : MarkedSSetOver S}
            (g₁ : (TC.tensor.obj X₁).obj Δ[0] ⟶ Y₁) (f₁ : Y₁ ⟶ Z₁),
            eHomEquiv SSet.{u} (TC.pointHomEquiv X₁ Z₁ (g₁ ≫ f₁)) =
              eHomEquiv SSet.{u} (TC.pointHomEquiv X₁ Y₁ g₁ ≫ f₁) := by
          intro X₁ Y₁ Z₁ g₁ f₁
          unfold SimplicialTensorCotensor.pointHomEquiv
          simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
            Equiv.apply_symm_apply, eHomEquiv_comp]
          have hnat : TC.tensorHom.homEquiv (g₁ ≫ f₁) =
              TC.tensorHom.homEquiv g₁ ≫ eHomWhiskerLeft SSet.{u} X₁ f₁ :=
            (TC.tensorHom.adj X₁).homEquiv_naturality_right g₁ f₁
          refine (congrArg ((stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).inv ≫ ·) hnat).trans ?_
          dsimp only [eHomWhiskerLeft]
          have he : (λ_ (𝟙_ SSet.{u})).inv = (ρ_ (𝟙_ SSet.{u})).inv :=
            congrArg Iso.inv (Iso.ext unitors_equal)
          let a₁ : 𝟙_ SSet.{u} ⟶ (X₁ ⟶[SSet.{u}] Y₁) :=
            (stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).inv ≫
              TC.tensorHom.homEquiv g₁
          change a₁ ≫ (ρ_ (X₁ ⟶[SSet.{u}] Y₁)).inv ≫ (X₁ ⟶[SSet.{u}] Y₁) ◁ eHomEquiv SSet.{u} f₁ ≫
              eComp SSet.{u} X₁ Y₁ Z₁ =
            (λ_ (𝟙_ SSet.{u})).inv ≫ (a₁ ⊗ₘ eHomEquiv SSet.{u} f₁) ≫ eComp SSet.{u} X₁ Y₁ Z₁
          rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc,
            tensorHom_def, Category.assoc, he]
        rw [hn, Equiv.apply_symm_apply, Category.id_comp]
      rw [← h2]
      unfold SimplicialTensorCotensor.pointHomEquiv
      simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Iso.homCongr_symm,
        Iso.homCongr_apply, Iso.refl_symm, Iso.refl_hom, Category.comp_id]
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv
          (TC.tensorHom.homEquiv (TC.tensorHom.homEquiv.symm
            ((stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).symm.inv ≫
              eHomEquiv SSet.{u} r))) =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm (pt r))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    have h3 := TC.homEquiv_tensorPoint_of_mappingVertex A B' (pt r)
    rw [← h1] at h3
    have h4 := ((TC.tensorHom.adj A).homEquiv Δ[0] B').injective h3
    exact (cancel_epi (TC.tensorPointIso A).hom).1 h4
  let C_S := bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (MarkedSSetOver S)
  constructor
  · intro hc
    have hwe := (markedStraightening_quillenEquivalence_iff_bifibrantEnrichedWeakEquivalence
      φ hCS hWS hCB hWB hFB).1 hc
    apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
    constructor
    · intro X Y
      apply Localization.inverts _ simplicialGeometricWeakEquivalences
      change simplicialGeometricWeakEquivalences
        ((SSet.uliftFunctor.{u + 1, u}).map
          ((coherentMarkedUnstraighteningEnriched φ).map X.down.obj Y.down.obj))
      exact (simplicialGeometricWeakEquivalences_ulift_iff _).2
        ((weakEquivalence_iff _).1 (hwe.1 X.down Y.down))
    · constructor
      intro X
      obtain ⟨Y, ⟨e⟩⟩ := hwe.2 X.down
      have : IsFibrant ((coherentMarkedUnstraighteningEnriched φ).obj Y.obj) := q.isFibrant_obj Y.obj
      let Q := (weakEquivalences (MarkedSSetOver S)).Q
      obtain ⟨f, hf⟩ := map_surjective_of_isLocalization Q
        ((coherentMarkedUnstraighteningEnriched φ).obj Y.obj) X.down.obj e.hom
      obtain ⟨g, hg⟩ := map_surjective_of_isLocalization Q
        X.down.obj ((coherentMarkedUnstraighteningEnriched φ).obj Y.obj) e.inv
      let Y' : bifibrantSimplicialCategory.{u, u + 1, u, u + 1}
          (MarkedSimplicialPresheafDiagram B) := ULift.up Y
      refine ⟨SimplicialComponents.of Y', ⟨?_⟩⟩
      have hcomp_pt : ∀ {A B' C' : BifibrantObject (MarkedSSetOver S)}
          (m : A.obj ⟶ B'.obj) (n : B'.obj ⟶ C'.obj),
          SimplicialComponents.homMk (C := C_S)
              (x := (ULift.up A : C_S)) (y := (ULift.up B' : C_S)) (ULift.up (pt m)) ≫
            SimplicialComponents.homMk (C := C_S)
              (x := (ULift.up B' : C_S)) (y := (ULift.up C' : C_S)) (ULift.up (pt n)) =
          SimplicialComponents.homMk (C := C_S)
              (x := (ULift.up A : C_S)) (y := (ULift.up C' : C_S)) (ULift.up (pt (m ≫ n))) := by
        intro A B' C' m n
        rw [SimplicialComponents.homMk_comp]
        congr 1
        let L := SSet.uliftFunctor.{u + 1, u}
        have hμ := CategoryTheory.congr_fun
          (NatTrans.congr_app (Functor.Monoidal.lift_μ L (eHomEquiv SSet.{u} m) (eHomEquiv SSet.{u} n))
            (op ⦋0⦌))
          (show (L.obj (𝟙_ SSet.{u})) _⦋0⦌ from ULift.up PUnit.unit)
        change (L.map (eComp SSet.{u} A.obj B'.obj C'.obj)).app _
            ((Functor.LaxMonoidal.μ L _ _).app _ (ULift.up (pt m), ULift.up (pt n))) =
          ULift.up (pt (m ≫ n))
        change (Functor.LaxMonoidal.μ L _ _).app (op ⦋0⦌)
            (ULift.up (pt m), ULift.up (pt n)) = ULift.up (pt m, pt n) at hμ
        rw [hμ]
        unfold pt
        rw [eHomEquiv_comp]
        rfl
      have hid_pt (A : BifibrantObject (MarkedSSetOver S)) :
          SimplicialComponents.homMk (C := C_S)
              (x := (ULift.up A : C_S)) (y := (ULift.up A : C_S)) (ULift.up (pt (𝟙 A.obj))) =
            𝟙 (SimplicialComponents.of (C := C_S) (ULift.up A : C_S)) := by
        rw [← SimplicialComponents.homMk_id]
        congr 1
        unfold pt
        rw [eHomEquiv_id]
        rfl
      have hpi (A B' : BifibrantObject (MarkedSSetOver S)) (m n : A.obj ⟶ B'.obj)
          (hmn : Q.map m = Q.map n) :
          SimplicialComponents.homMk (C := C_S)
              (x := (ULift.up A : C_S)) (y := (ULift.up B' : C_S)) (ULift.up (pt m)) =
            SimplicialComponents.homMk (C := C_S)
              (x := (ULift.up A : C_S)) (y := (ULift.up B' : C_S)) (ULift.up (pt n)) := by
        have hsound : π₀.mk (pt m) = π₀.mk (pt n) := by
          apply (TC.mappingComponentsEquivHom hTC A.obj B'.obj Q).injective
          rw [SimplicialTensorCotensor.mappingComponentsEquivHom_mk,
            SimplicialTensorCotensor.mappingComponentsEquivHom_mk, hvert m, hvert n, hmn]
        have hlift : ∀ {K : SSet.{u}} {x y : K _⦋0⦌}, π₀.mk x = π₀.mk y →
            π₀.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj K) (ULift.up x) =
              π₀.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj K) (ULift.up y) := fun {K} _ _ hxy ↦
          congrArg (π₀.lift (X := K)
            (fun z ↦ π₀.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj K) (ULift.up z))
            fun a b ed ↦ π₀.sound
              (SSet.Edge.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj K)
                (x₀ := ULift.up a) (x₁ := ULift.up b) (ULift.up ed.edge)
                (congrArg ULift.up ed.src_eq) (congrArg ULift.up ed.tgt_eq))) hxy
        exact hlift hsound
      let R_Y : BifibrantObject (MarkedSSetOver S) :=
        ⟨(coherentMarkedUnstraighteningEnriched φ).obj Y.obj, allCof _, q.isFibrant_obj Y.obj⟩
      exact
        { hom := SimplicialComponents.homMk (C := C_S) (x := (ULift.up R_Y : C_S))
            (y := (ULift.up X.down : C_S)) (ULift.up (pt f))
          inv := SimplicialComponents.homMk (C := C_S) (x := (ULift.up X.down : C_S))
            (y := (ULift.up R_Y : C_S)) (ULift.up (pt g))
          hom_inv_id := (hcomp_pt (A := R_Y) (B' := X.down) (C' := R_Y) f g).trans
            ((hpi R_Y R_Y (f ≫ g) (𝟙 _) (by rw [Q.map_comp, hf, hg, e.hom_inv_id, Q.map_id])).trans
              (hid_pt R_Y))
          inv_hom_id := (hcomp_pt (A := X.down) (B' := R_Y) (C' := X.down) g f).trans
            ((hpi X.down X.down (g ≫ f) (𝟙 _) (by rw [Q.map_comp, hg, hf, e.inv_hom_id, Q.map_id])).trans
              (hid_pt X.down)) }
  · intro hgeom
    rw [markedStraightening_quillenEquivalence_iff_bifibrantEnrichedWeakEquivalence
      φ hCS hWS hCB hWB hFB]
    obtain ⟨hff, hes⟩ := (SimplicialFunctor.isGeometricEquivalence_iff _).1 hgeom
    constructor
    · intro X Y
      have hiso := hff (ULift.up X) (ULift.up Y)
      have hwe_ulift : simplicialGeometricWeakEquivalences
          ((SSet.uliftFunctor.{u + 1, u}).map
            ((coherentMarkedUnstraighteningEnriched φ).map X.obj Y.obj)) :=
        (weakEquivalence_iff _).1 ((weakEquivalence_iff_localization_isIso _).2 hiso)
      exact (weakEquivalence_iff _).2
        ((simplicialGeometricWeakEquivalences_ulift_iff _).1 hwe_ulift)
    · intro X
      obtain ⟨Y, ⟨e⟩⟩ := hes.mem_essImage (SimplicialComponents.of (ULift.up X))
      let Q := (weakEquivalences (MarkedSSetOver S)).Q
      obtain ⟨u, hu⟩ := SimplicialComponents.homMk_surjective
        (C := C_S) ((bifibrantRightSimplicialFunctor q allCof).obj Y) (ULift.up X) e.hom
      obtain ⟨v, hv⟩ := SimplicialComponents.homMk_surjective
        (C := C_S) (ULift.up X) ((bifibrantRightSimplicialFunctor q allCof).obj Y) e.inv
      refine ⟨Y.down, ⟨?_⟩⟩
      let f : (coherentMarkedUnstraighteningEnriched φ).obj Y.down.obj ⟶ X.obj :=
        TC.mappingVertexEquiv _ _ u.down
      let g : X.obj ⟶ (coherentMarkedUnstraighteningEnriched φ).obj Y.down.obj :=
        TC.mappingVertexEquiv _ _ v.down
      have hdown : ∀ {K : SSet.{u}} {x y : ((SSet.uliftFunctor.{u + 1, u}).obj K) _⦋0⦌},
          π₀.mk x = π₀.mk y → π₀.mk x.down = π₀.mk y.down := fun {K} _ _ hxy ↦
        congrArg (π₀.lift (X := (SSet.uliftFunctor.{u + 1, u}).obj K)
          (fun z ↦ π₀.mk z.down) fun _ _ ed ↦
          π₀.sound (SSet.Edge.mk ed.edge.down
            (congrArg ULift.down ed.src_eq) (congrArg ULift.down ed.tgt_eq))) hxy
      have hpt_surj : ∀ {A B' : MarkedSSetOver S} (x : (A ⟶[SSet.{u}] B') _⦋0⦌),
          pt (TC.mappingVertexEquiv A B' x) = x := by
        intro A B' x
        apply (TC.mappingVertexEquiv A B').injective
        exact hvert (TC.mappingVertexEquiv A B' x)
      have hcomp_v : ∀ {A B' C' : MarkedSSetOver S}
          (x : (A ⟶[SSet.{u}] B') _⦋0⦌) (y : (B' ⟶[SSet.{u}] C') _⦋0⦌),
          TC.mappingVertexEquiv A C' ((eComp SSet.{u} A B' C').app _ (x, y)) =
            TC.mappingVertexEquiv A B' x ≫ TC.mappingVertexEquiv B' C' y := by
        intro A B' C' x y
        rw [← hpt_surj x, ← hpt_surj y]
        have hc : (eComp SSet.{u} A B' C').app _
            (pt (TC.mappingVertexEquiv A B' x), pt (TC.mappingVertexEquiv B' C' y)) =
            pt (TC.mappingVertexEquiv A B' x ≫ TC.mappingVertexEquiv B' C' y) := by
          unfold pt
          rw [eHomEquiv_comp]
          rfl
        rw [hc, hvert, hpt_surj x, hpt_surj y]
      have hid_v : ∀ (A : MarkedSSetOver S),
          TC.mappingVertexEquiv A A ((eId SSet.{u} A).app _ PUnit.unit) = 𝟙 A := by
        intro A
        have hi : (eId SSet.{u} A).app _ PUnit.unit = pt (𝟙 A) := by
          unfold pt
          rw [eHomEquiv_id]
        rw [hi, hvert]
      have hcomp_ulift : ∀ {A B' C' : C_S}
          (a : (A ⟶[SSet.{u + 1}] B') _⦋0⦌) (b : (B' ⟶[SSet.{u + 1}] C') _⦋0⦌),
          ((eComp SSet.{u + 1} A B' C').app (op ⦋0⦌) (a, b)).down =
            (eComp SSet.{u} A.down.obj B'.down.obj C'.down.obj).app (op ⦋0⦌) (a.down, b.down) := by
        intro A B' C' a b
        rcases a with ⟨a⟩; rcases b with ⟨b⟩
        let L := SSet.uliftFunctor.{u + 1, u}
        let fa := eHomEquiv SSet.{u} (TC.mappingVertexEquiv A.down.obj B'.down.obj a)
        let fb := eHomEquiv SSet.{u} (TC.mappingVertexEquiv B'.down.obj C'.down.obj b)
        have hμ := CategoryTheory.congr_fun
          (NatTrans.congr_app (Functor.Monoidal.lift_μ L fa fb) (op ⦋0⦌))
          (show (L.obj (𝟙_ SSet.{u})) _⦋0⦌ from ULift.up PUnit.unit)
        change (Functor.LaxMonoidal.μ L _ _).app (op ⦋0⦌)
            (ULift.up (pt (TC.mappingVertexEquiv A.down.obj B'.down.obj a)),
              ULift.up (pt (TC.mappingVertexEquiv B'.down.obj C'.down.obj b))) =
          ULift.up (pt (TC.mappingVertexEquiv A.down.obj B'.down.obj a),
            pt (TC.mappingVertexEquiv B'.down.obj C'.down.obj b)) at hμ
        rw [hpt_surj a, hpt_surj b] at hμ
        change ((L.map (eComp SSet.{u} A.down.obj B'.down.obj C'.down.obj)).app (op ⦋0⦌)
          ((Functor.LaxMonoidal.μ L _ _).app (op ⦋0⦌) (ULift.up a, ULift.up b))).down = _
        rw [hμ]
        rfl
      have hid_ulift : ∀ (A : C_S),
          ((eId SSet.{u + 1} A).app (op ⦋0⦌) PUnit.unit).down =
            (eId SSet.{u} A.down.obj).app (op ⦋0⦌) PUnit.unit := by
        intro A
        let L := SSet.uliftFunctor.{u + 1, u}
        have hε : (Functor.LaxMonoidal.ε L).app (op ⦋0⦌) PUnit.unit = ULift.up PUnit.unit := rfl
        change ((L.map (eId SSet.{u} A.down.obj)).app (op ⦋0⦌)
          ((Functor.LaxMonoidal.ε L).app (op ⦋0⦌) PUnit.unit)).down = _
        rw [hε]
        rfl
      refine ⟨Q.map f, Q.map g, ?_, ?_⟩
      · have h1 := (congrArg₂ (· ≫ ·) hu hv).trans (e.hom_inv_id.trans
          (SimplicialComponents.homMk_id (C := C_S)
            ((bifibrantRightSimplicialFunctor q allCof).obj Y)).symm)
        rw [SimplicialComponents.homMk_comp] at h1
        have h2 := congrArg (TC.mappingComponentsToHom hTC _ _ Q) (hdown h1)
        rw [SimplicialTensorCotensor.mappingComponentsToHom_mk,
          SimplicialTensorCotensor.mappingComponentsToHom_mk,
          hcomp_ulift, hid_ulift, hcomp_v, hid_v, Q.map_comp, Q.map_id] at h2
        exact h2
      · have h1 := (congrArg₂ (· ≫ ·) hv hu).trans (e.inv_hom_id.trans
          (SimplicialComponents.homMk_id (C := C_S) (ULift.up X)).symm)
        rw [SimplicialComponents.homMk_comp] at h1
        have h2 := congrArg (TC.mappingComponentsToHom hTC _ _ Q) (hdown h1)
        rw [SimplicialTensorCotensor.mappingComponentsToHom_mk,
          SimplicialTensorCotensor.mappingComponentsToHom_mk,
          hcomp_ulift, hid_ulift, hcomp_v, hid_v, Q.map_comp, Q.map_id] at h2
        exact h2

/-- **HTT Lemma 3.2.4.1 (coherent nerve form).**
The Quillen adjunction `(St⁺_φ, Un⁺_φ)` is a Quillen equivalence if and only if
the induced map on coherent nerves of bifibrant objects is a categorical equivalence
of quasicategories. -/
theorem markedStraightening_quillenEquivalence_iff_bifibrantNerveEquivalence
    (φ : coherentRealization.obj S ⟶ B)
    [ModelCategory (MarkedSSetOver S)]
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    (hCS : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = MarkedSSet.cofibrationsOver S)
    (hWS : weakEquivalences (MarkedSSetOver S) = MarkedSSet.cartesianEquivalences S)
    (hCB : HomotopicalAlgebra.cofibrations (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.projectiveCofibrations B)
    (hWB : weakEquivalences (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences B)
    (hFB : fibrations (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.projectiveFibrations B) :
    (isQuillenAdjunction_enriched φ hCS hWS hCB hWB).WeakEquivalenceCriterion ↔
      SimplicialMap.IsCategoricalEquivalence
        (bifibrantRightNerveMap (isQuillenAdjunction_enriched φ hCS hWS hCB hWB)
          (MarkedSSet.isCofibrant_markedSSetOver S hCS)) := by
  let M := MarkedSSet.sharpSliceEnrichedModelTensors S hCS hWS
  let N := MarkedSimplicialPresheafDiagram.sharpDiagramEnrichedModelTensors hCB hWB hFB
  have : ∀ X Y : bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (MarkedSSetOver S),
      (X ⟶[SSet.{u + 1}] Y).KanComplex := fun X Y ↦ by
    have h : (X.down.obj ⟶[SSet.{u}] Y.down.obj).KanComplex :=
      (isFibrant_iff _).1 (M.hom_isFibrant (X := X.down.obj) (Y := Y.down.obj))
    change ((SSet.uliftFunctor.{u + 1, u}).obj (X.down.obj ⟶[SSet.{u}] Y.down.obj)).KanComplex
    infer_instance
  have : ∀ X Y : bifibrantSimplicialCategory.{u, u + 1, u, u + 1}
      (MarkedSimplicialPresheafDiagram B), (X ⟶[SSet.{u + 1}] Y).KanComplex := fun X Y ↦ by
    have h : (X.down.obj ⟶[SSet.{u}] Y.down.obj).KanComplex :=
      (isFibrant_iff _).1 (N.hom_isFibrant (X := X.down.obj) (Y := Y.down.obj))
    change ((SSet.uliftFunctor.{u + 1, u}).obj (X.down.obj ⟶[SSet.{u}] Y.down.obj)).KanComplex
    infer_instance
  rw [markedStraightening_quillenEquivalence_iff_bifibrantSimplicialEquivalence
    φ hCS hWS hCB hWB hFB]
  exact SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve
    (bifibrantRightSimplicialFunctor (isQuillenAdjunction_enriched φ hCS hWS hCB hWB)
      (MarkedSSet.isCofibrant_markedSSetOver S hCS))

end Lemma3241

end EnrichedUnstraightening

end

end HigherToposTheory
