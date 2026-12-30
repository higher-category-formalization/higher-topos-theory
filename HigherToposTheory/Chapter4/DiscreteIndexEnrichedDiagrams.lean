module

public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter1.EnrichedDiagramMorphismClasses
public import HigherToposTheory.Chapter1.DiagramModelMorphismClasses
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Ordinary diagrams on a discretely enriched index

An ordinary diagram extends to the discrete enrichment by viewing its maps as
unit-shaped enriched points. Restriction recovers the diagram and every
transformation component.
-/

public section

open CategoryTheory EnrichedOrdinaryCategory EnrichedCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.DiscreteIndex

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w

variable {I : Type u} [SmallCategory I] {A : Type v} [Category.{w} A]
  [EnrichedOrdinaryCategory SSet.{u} A]

local notation "D" => discreteSimplicialCategory (Cat.of I)

theorem restrict {x y : D} {d e : SimplexCategoryᵒᵖ} (α : d ⟶ e) (f : (x ⟶[SSet.{u}] y).obj d) :
    (x ⟶[SSet.{u}] y).map α f = f :=
  discreteSimplicialHom_restrict α f

/-- An original arrow as a point of its constant simplicial Hom. -/
@[expose] def point {x y : D} (f : (show I from x) ⟶ (show I from y)) :
    𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y) where
  app _ := ↾fun _ ↦ f
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun _ ↦ (restrict α f).symm

private theorem point_ext {x y : D} {Z : SSet.{u}} {g h : (x ⟶[SSet.{u}] y) ⟶ Z}
    (eq : ∀ f : (show I from x) ⟶ (show I from y), point f ≫ g = point f ≫ h) : g = h := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro f
  exact ConcreteCategory.congr_hom (congr_app (eq f) d) PUnit.unit

private theorem point_id (x : D) : point (𝟙 (show I from x)) = eId SSet.{u} x := rfl

private theorem point_comp {x y z : D} (f : (show I from x) ⟶ (show I from y))
    (g : (show I from y) ⟶ (show I from z)) :
    point (f ≫ g) = (λ_ (𝟙_ SSet.{u})).inv ≫ (point f ⊗ₘ point g) ≫ eComp SSet.{u} x y z := rfl

/-- The enrichment of an ordinary diagram on the original index. -/
@[expose] def enrich (F : I ⥤ A) : EnrichedFunctor SSet.{u} D A :=
  ordinaryFunctorEnriched (F ⋙ ForgetEnrichment.equivInverse SSet.{u} A)

@[reassoc (attr := simp)] theorem point_enrich (F : I ⥤ A) {x y : D}
    (f : (show I from x) ⟶ (show I from y)) :
    point f ≫ (enrich F).map x y = eHomEquiv SSet.{u} (F.map f) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rfl

/-- Restriction along the original arrows as enriched points. -/
abbrev forget (G : EnrichedFunctor SSet.{u} D A) : I ⥤ A where
  obj := G.obj
  map f := (eHomEquiv SSet.{u}).symm (point f ≫ G.map _ _)
  map_id x := by
    apply (eHomEquiv SSet.{u}).injective
    rw [Equiv.apply_symm_apply, point_id, G.map_id, eHomEquiv_id]
  map_comp {x y z} f g := by
    apply (eHomEquiv SSet.{u}).injective
    rw [Equiv.apply_symm_apply, point_comp f g, Category.assoc, Category.assoc, G.map_comp x y z,
      ← Category.assoc _ (G.map x y ⊗ₘ G.map y z),
      tensorHom_comp_tensorHom, eHomEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]

@[simp] theorem forget_enrich (F : I ⥤ A) : forget (enrich F) = F := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [point_enrich]
  exact (eHomEquiv SSet.{u}).symm_apply_apply _

@[simp] theorem enrich_forget (G : EnrichedFunctor SSet.{u} D A) : enrich (forget G) = G := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  simp only [eqToHom_refl, Category.comp_id]
  apply point_ext
  intro f
  rw [point_enrich]
  exact (eHomEquiv SSet.{u}).apply_symm_apply _

/-- The enriched diagram sends the original ordinary chain to the same
coherent simplex as the ordinary-to-coherent nerve comparison. -/
theorem enrich_chain (F : I ⥤ A) {n : ℕ} (c : ComposableArrows I n) :
    (discreteNerveChain c).comp SSet.{u} (enrich F) =
      ordinaryChainSimplex (c ⋙ (F ⋙ ForgetEnrichment.equivInverse SSet.{u} A)) :=
  discreteNerveChain_comp_enriched (F ⋙ ForgetEnrichment.equivInverse SSet.{u} A) c

/-- The original ordinary cocone legs satisfy the enriched compatibility
equations after extending the diagram over the discrete simplicial index. -/
theorem enrich_cocone_compatibility {F : I ⥤ A} (c : Cocone F) (x y : D) :
    ((enrich F).map x y ⊗ₘ eHomEquiv SSet.{u} (c.ι.app y)) ≫
      eComp SSet.{u} (F.obj x) (F.obj y) c.pt =
      CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u} (c.ι.app x) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, ⟨⟩⟩
  have hn : F.map f ≫ c.ι.app y = c.ι.app x :=
    (c.ι.naturality f).trans (Category.comp_id (c.ι.app x))
  have h := congrArg (eHomEquiv SSet.{u}) hn
  rw [eHomEquiv_comp] at h
  exact ConcreteCategory.congr_hom (congr_app h d) PUnit.unit

/-- The original ordinary cone legs satisfy the enriched compatibility
equations after extending the diagram over the discrete simplicial index. -/
theorem enrich_cone_compatibility {F : I ⥤ A} (c : Cone F) (x y : D) :
    (eHomEquiv SSet.{u} (c.π.app x) ⊗ₘ (enrich F).map x y) ≫
      eComp SSet.{u} c.pt (F.obj x) (F.obj y) =
      CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u} (c.π.app y) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨_, f⟩
  have h := congrArg (eHomEquiv SSet.{u}) (c.π.naturality f).symm
  change eHomEquiv SSet.{u} (c.π.app x ≫ F.map f) =
    eHomEquiv SSet.{u} (𝟙 c.pt ≫ c.π.app y) at h
  simp only [Category.id_comp, eHomEquiv_comp] at h
  exact ConcreteCategory.congr_hom (congr_app h d) PUnit.unit

open EnrichedFunctorCategory (component component_id component_comp component_naturality
  homOfOrdinaryComponents component_homOfOrdinaryComponents ordinaryComponent_ext)

local notation "E" => EnrichedFunctorCategory SSet D A

private theorem point_whiskerLeft {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet.{u} f ≫ eHomWhiskerLeft SSet.{u} X g = eHomEquiv SSet.{u} (f ≫ g) := by
  rw [eHomEquiv_comp]
  rfl

private theorem point_whiskerRight {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet.{u} g ≫ eHomWhiskerRight SSet.{u} f Z = eHomEquiv SSet.{u} (f ≫ g) := by
  rw [eHomEquiv_comp]
  rfl

private theorem point_forget (F : E) {x y : I} (f : x ⟶ y) :
    point f ≫ F.toEnrichedFunctor.map x y = eHomEquiv SSet.{u} ((forget F.toEnrichedFunctor).map f) :=
  ((eHomEquiv SSet.{u}).apply_symm_apply _).symm

/-- The enriched transformation induced by the original ordinary natural
transformation, using its components at the original objects. -/
def enrichTransformation {F G : I ⥤ A} (α : F ⟶ G) :
    EnrichedFunctorCategory.of (enrich F) ⟶ EnrichedFunctorCategory.of (enrich G) :=
  homOfOrdinaryComponents (fun x : D ↦ α.app x) (fun x y ↦ by
    change (enrich F).map x y ≫ eHomWhiskerLeft SSet.{u} (F.obj x) (α.app y) =
      (enrich G).map x y ≫ eHomWhiskerRight SSet.{u} (α.app x) (G.obj y)
    apply point_ext
    intro f
    rw [← Category.assoc, ← Category.assoc, point_enrich, point_enrich,
      point_whiskerLeft, point_whiskerRight]
    exact congrArg (eHomEquiv SSet.{u}) (α.naturality f))

@[simp]
theorem enrichTransformation_component {F G : I ⥤ A} (α : F ⟶ G) (x : D) :
    component (enrichTransformation α) x = α.app x :=
  component_homOfOrdinaryComponents _ _ x

/-- The restriction functor preserves every transformation component. -/
abbrev restrictDiagrams : E ⥤ (I ⥤ A) where
  obj F := forget F.toEnrichedFunctor
  map {F G} t :=
    { app := fun x : I ↦ component t (show D from x)
      naturality := by
        intro x y f
        apply (eHomEquiv SSet.{u}).injective
        have h := congrArg (point f ≫ ·) (component_naturality t (show D from x) (show D from y))
        rw [← Category.assoc, ← Category.assoc, point_forget, point_forget,
          point_whiskerLeft, point_whiskerRight] at h
        exact h }
  map_id F := NatTrans.ext (funext (component_id F))
  map_comp s t := NatTrans.ext (funext (component_comp s t))

@[simp] theorem restrictDiagrams_map_app {F G : E} (t : F ⟶ G) (x : I) :
    (restrictDiagrams.map t).app x = component t (show D from x) := rfl

/-- The ordinary components of a transformation uniquely determine its
enriched naturality on a discrete index. -/
def restrictDiagramsFullyFaithful : (restrictDiagrams (I := I) (A := A)).FullyFaithful where
  preimage {F G} t := homOfOrdinaryComponents (fun x : D ↦ t.app (show I from x)) (fun x y ↦ by
    apply point_ext
    intro f
    rw [← Category.assoc, ← Category.assoc, point_forget, point_forget,
      point_whiskerLeft, point_whiskerRight]
    exact congrArg (eHomEquiv SSet.{u}) (t.naturality f))
  map_preimage t := by
    apply NatTrans.ext
    funext x
    rw [restrictDiagrams_map_app, component_homOfOrdinaryComponents]
  preimage_map t := by
    apply ordinaryComponent_ext
    intro x
    rw [component_homOfOrdinaryComponents, restrictDiagrams_map_app]

private instance restrictDiagramsIsEquivalence :
    (restrictDiagrams (I := I) (A := A)).IsEquivalence := by
  let ff := restrictDiagramsFullyFaithful (I := I) (A := A)
  let := ff.full
  let := ff.faithful
  let : (restrictDiagrams (I := I) (A := A)).EssSurj :=
    ⟨fun F ↦ ⟨EnrichedFunctorCategory.of (enrich F), ⟨eqToIso (forget_enrich F)⟩⟩⟩
  exact ⟨ff.faithful, ff.full, inferInstance⟩

/-- Ordinary diagrams and native enriched diagrams on the discrete index
are equivalent by restriction. Its forward functor retains the original
objects, arrow values and transformation components. -/
def diagramEquivalence : E ≌ (I ⥤ A) := restrictDiagrams.asEquivalence

open HomotopicalAlgebra MorphismProperty

variable [ModelCategory A]

private def restrictArrowIso {X Y : I ⥤ A} (f : X ⟶ Y) :
    Arrow.mk (diagramEquivalence.functor.map (diagramEquivalence.inverse.map f)) ≅ Arrow.mk f :=
  Arrow.isoMk (diagramEquivalence.counitIso.app X) (diagramEquivalence.counitIso.app Y)
    (diagramEquivalence.counitIso.hom.naturality f).symm

/-- The injective lifting test on a native enriched transformation over a
discrete index is the injective lifting test on that same ordinary
transformation. -/
theorem injectiveFibrations_iff_restrict {F G : E} (p : F ⟶ G) :
    EnrichedFunctorCategory.injectiveFibrations p ↔
      HigherToposTheory.injectiveFibrations I A (restrictDiagrams.map p) := by
  let e : E ≌ (I ⥤ A) := diagramEquivalence
  let W := HigherToposTheory.injectiveCofibrations I A ⊓ HigherToposTheory.diagramWeakEquivalences I A
  have hW : ∀ {P Q : E} (f : P ⟶ Q),
      (EnrichedFunctorCategory.injectiveCofibrations ⊓ EnrichedFunctorCategory.diagramWeakEquivalences) f ↔
        W (e.functor.map f) := fun f ↦ Iff.rfl
  constructor
  · intro hp X Y i hi
    let u := e.inverse.map i
    let j : Arrow.mk (e.functor.map u) ≅ Arrow.mk i := restrictArrowIso i
    have iso (x : I) : Arrow.mk ((e.functor.map u).app x) ≅ Arrow.mk (i.app x) :=
      (((CategoryTheory.evaluation I A).obj x).mapArrow).mapIso j
    have hj : W (e.functor.map u) := ⟨
      fun x ↦ ((cofibrations A).arrow_mk_iso_iff (iso x)).2 (hi.1 x),
      fun x ↦ ((weakEquivalences A).arrow_mk_iso_iff (iso x)).2 (hi.2 x)⟩
    have hl : HasLiftingProperty u p := hp _ ((hW u).2 hj)
    have hm := (e.functor.hasLiftingProperty_iff_of_isEquivalence u p).2 hl
    exact (llp_ofHoms_iff_hasLiftingProperty Unit _ _).1
      (((MorphismProperty.ofHoms (fun _ : Unit ↦ e.functor.map p)).llp.arrow_mk_iso_iff j).1
        ((llp_ofHoms_iff_hasLiftingProperty Unit _ _).2 hm))
  · intro hp X Y i hi
    exact (e.functor.hasLiftingProperty_iff_of_isEquivalence i p).1 (hp _ ((hW i).1 hi))

/-- The projective lifting test on a native diagram over the discrete index
is the projective lifting test on its ordinary restriction. -/
theorem projectiveCofibrations_iff_restrict {F G : E} (i : F ⟶ G) :
    EnrichedFunctorCategory.projectiveCofibrations i ↔
      HigherToposTheory.projectiveCofibrations I A (restrictDiagrams.map i) := by
  let e : E ≌ (I ⥤ A) := diagramEquivalence
  let W := HigherToposTheory.projectiveFibrations I A ⊓ HigherToposTheory.diagramWeakEquivalences I A
  have hW : ∀ {P Q : E} (f : P ⟶ Q),
      (EnrichedFunctorCategory.projectiveFibrations ⊓ EnrichedFunctorCategory.diagramWeakEquivalences) f ↔
        W (e.functor.map f) := fun f ↦ Iff.rfl
  constructor
  · intro hi X Y p hp
    let u := e.inverse.map p
    let j : Arrow.mk (e.functor.map u) ≅ Arrow.mk p := restrictArrowIso p
    have iso (x : I) : Arrow.mk ((e.functor.map u).app x) ≅ Arrow.mk (p.app x) :=
      (((CategoryTheory.evaluation I A).obj x).mapArrow).mapIso j
    have hj : W (e.functor.map u) := ⟨
      fun x ↦ ((fibrations A).arrow_mk_iso_iff (iso x)).2 (hp.1 x),
      fun x ↦ ((weakEquivalences A).arrow_mk_iso_iff (iso x)).2 (hp.2 x)⟩
    have hl : HasLiftingProperty i u := hi _ ((hW u).2 hj)
    have hm := (e.functor.hasLiftingProperty_iff_of_isEquivalence i u).2 hl
    exact (rlp_ofHoms_iff_hasLiftingProperty Unit _ _).1
      (((MorphismProperty.ofHoms (fun _ : Unit ↦ e.functor.map i)).rlp.arrow_mk_iso_iff j).1
        ((rlp_ofHoms_iff_hasLiftingProperty Unit _ _).2 hm))
  · intro hi X Y p hp
    exact (e.functor.hasLiftingProperty_iff_of_isEquivalence i p).1 (hi _ ((hW p).1 hp))

end

end HigherToposTheory.DiscreteIndex
