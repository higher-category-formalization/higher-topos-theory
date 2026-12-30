module

import HigherToposTheory.Chapter1.EnrichedDiagramFree
public import HigherToposTheory.Chapter1.DiagramModelMorphismClasses
public import HigherToposTheory.Chapter1.EnrichedDiagramMorphismClasses
public import HigherToposTheory.Chapter3.EnrichedModel.UnitCopower

/-!
# Ordinary diagrams through enrichment by unit copowers

[HTT Remark A.3.3.11, printed p. 876](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=894).
-/

public section

universe v u c a

open CategoryTheory Limits MonoidalCategory Opposite
open Functor.LaxMonoidal

namespace HigherToposTheory
namespace UnitCopower

noncomputable section

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [HasCoproducts.{v} V]
  [BraidedCategory V] [MonoidalClosed V]

local instance (C : Type c) [Category.{v} C] : EnrichedCategory (Type v) C :=
  enrichedCategoryTypeOfCategory C

/-- The indexing category enriched by actual copies of the tensor unit, one
for each original morphism. -/
@[expose] def Index (C : Type c) [Category.{v} C] := TransportEnrichment (functor V) C

instance (C : Type c) [Category.{v} C] : EnrichedCategory V (Index V C) :=
  inferInstanceAs (EnrichedCategory V (TransportEnrichment (functor V) C))

variable {C : Type c} [Category.{v} C]
  {A : Type a} [Category A] [EnrichedOrdinaryCategory V A]

/-- Interpret an original object in the copower-enriched indexing category. -/
abbrev indexObj (x : C) : Index V C := x

/-- The inclusion of the summand determined by the given original morphism. -/
abbrev indexHom {x y : C} (f : x ⟶ y) :
    𝟙_ V ⟶ (indexObj V x ⟶[V] indexObj V y) :=
  ι V (x ⟶ y) f

@[simp]
theorem indexHom_id (x : C) : indexHom V (𝟙 x) = eId V (indexObj V x) := by
  change indexHom V (𝟙 x) = ε (functor V) ≫ (functor V).map (eId (Type v) x)
  rw [ε_eq, ι_map]
  rfl

@[reassoc (attr := simp)]
theorem indexHom_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    (indexHom V f ⊗ₘ indexHom V g) ≫ eComp V (indexObj V x) (indexObj V y) (indexObj V z) =
      (λ_ (𝟙_ V)).hom ≫ indexHom V (f ≫ g) := by
  change (indexHom V f ⊗ₘ indexHom V g) ≫ μ (functor V) (x ⟶ y) (y ⟶ z) ≫
      (functor V).map (eComp (Type v) x y z) = _
  erw [tensorHom_μ_assoc V (x ⟶ y) (y ⟶ z) f g, ι_map]
  rfl

private theorem enriched_hom_ext {x y : C} {Z : V}
    {f g : (indexObj V x ⟶[V] indexObj V y) ⟶ Z}
    (h : ∀ t : x ⟶ y, indexHom V t ≫ f = indexHom V t ≫ g) : f = g :=
  Sigma.hom_ext f g h

/-- Regard a diagram as enriched, with the original arrow action on each
summand of the enriching hom object. -/
@[expose] def enrichDiagram (F : C ⥤ A) : EnrichedFunctorCategory V (Index V C) A :=
  EnrichedFunctorCategory.of {
    obj := fun x ↦ F.obj (show C from x)
    map := fun x y ↦ Sigma.desc (fun f : (show C from x) ⟶ (show C from y) ↦ eHomEquiv V (F.map f))
    map_id := fun x ↦ by
      let x₀ : C := x
      change eId V (indexObj V x₀) ≫ Sigma.desc _ = eId V (F.obj x₀)
      rw [← indexHom_id]
      change ι V _ (𝟙 x₀) ≫ Sigma.desc _ = _
      rw [Sigma.ι_comp_desc, F.map_id, eHomEquiv_id]
    map_comp := fun x y z ↦ by
      let x₀ : C := x
      let y₀ : C := y
      let z₀ : C := z
      apply copowerTensor_hom_ext V (x₀ ⟶ y₀) (y₀ ⟶ z₀)
      intro f g
      change (indexHom V f ⊗ₘ indexHom V g) ≫
          (eComp V (indexObj V x₀) (indexObj V y₀) (indexObj V z₀) ≫ Sigma.desc _) =
        (indexHom V f ⊗ₘ indexHom V g) ≫
          (Sigma.desc _ ⊗ₘ Sigma.desc _) ≫ eComp V (F.obj x₀) (F.obj y₀) (F.obj z₀)
      erw [indexHom_comp_assoc V f g, ← Category.assoc (indexHom V f ⊗ₘ indexHom V g),
        tensorHom_comp_tensorHom]
      have h (a b : C) (t : a ⟶ b) :
          ι V (a ⟶ b) t ≫ Sigma.desc (fun w : a ⟶ b ↦ eHomEquiv V (F.map w)) =
            eHomEquiv V (F.map t) := Sigma.ι_comp_desc _ _
      erw [h x₀ z₀ (f ≫ g), h x₀ y₀ f, h y₀ z₀ g, F.map_comp, eHomEquiv_comp,
        Iso.hom_inv_id_assoc] }

@[reassoc (attr := simp)]
theorem indexHom_enrichDiagram_map (F : C ⥤ A) {x y : C} (f : x ⟶ y) :
    indexHom V f ≫ (enrichDiagram V F).toEnrichedFunctor.map (indexObj V x) (indexObj V y) =
      eHomEquiv V (F.map f) := Sigma.ι_comp_desc _ _

/-- The ordinary diagram is recovered on each original arrow by its
designated summand. -/
@[expose] def ordinaryDiagram (F : EnrichedFunctorCategory V (Index V C) A) : C ⥤ A where
  obj x := F.toEnrichedFunctor.obj (indexObj V x)
  map {x y} f := (eHomEquiv V).symm
    (indexHom V f ≫ F.toEnrichedFunctor.map (indexObj V x) (indexObj V y))
  map_id x := by
    apply (eHomEquiv V).injective
    rw [Equiv.apply_symm_apply, indexHom_id, F.toEnrichedFunctor.map_id, eHomEquiv_id]
  map_comp {x y z} f g := by
    apply (eHomEquiv V).injective
    simp only [eHomEquiv_comp, Equiv.apply_symm_apply]
    rw [← tensorHom_comp_tensorHom, Category.assoc (indexHom V f ⊗ₘ indexHom V g),
      ← F.toEnrichedFunctor.map_comp]
    erw [indexHom_comp_assoc V f g, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)]
theorem eHomEquiv_ordinaryDiagram_map (F : EnrichedFunctorCategory V (Index V C) A)
    {x y : C} (f : x ⟶ y) :
    eHomEquiv V ((ordinaryDiagram V F).map f) =
      indexHom V f ≫ F.toEnrichedFunctor.map (indexObj V x) (indexObj V y) :=
  Equiv.apply_symm_apply _ _

@[simp]
theorem ordinaryDiagram_enrichDiagram (F : C ⥤ A) :
    ordinaryDiagram V (enrichDiagram V F) = F := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x y f ↦ ?_)
  change (ordinaryDiagram V (enrichDiagram V F)).map f = 𝟙 _ ≫ F.map f ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  apply (eHomEquiv V).injective
  exact (eHomEquiv_ordinaryDiagram_map V (enrichDiagram V F) f).trans
    (indexHom_enrichDiagram_map V F f)

@[simp]
theorem enrichDiagram_ordinaryDiagram (F : EnrichedFunctorCategory V (Index V C) A) :
    enrichDiagram V (ordinaryDiagram V F) = F := by
  change (enrichDiagram V (ordinaryDiagram V F)).toEnrichedFunctor = F.toEnrichedFunctor
  refine CategoryTheory.EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ ?_
  change (enrichDiagram V (ordinaryDiagram V F)).toEnrichedFunctor.map x y ≫ 𝟙 _ = _
  rw [Category.comp_id]
  let x₀ : C := x
  let y₀ : C := y
  apply enriched_hom_ext V (x := x₀) (y := y₀)
  intro f
  exact (indexHom_enrichDiagram_map V (ordinaryDiagram V F) f).trans
    (eHomEquiv_ordinaryDiagram_map V F f)

/-- Enrich an ordinary natural transformation using its original components. -/
def enrichNatTrans {F G : C ⥤ A} (α : F ⟶ G) : enrichDiagram V F ⟶ enrichDiagram V G :=
  EnrichedFunctorCategory.homOfOrdinaryComponents (fun x ↦ α.app (show C from x))
    (fun x y ↦ by
      let x₀ : C := x
      let y₀ : C := y
      apply enriched_hom_ext V (x := x₀) (y := y₀)
      intro f
      erw [indexHom_enrichDiagram_map_assoc V F f, indexHom_enrichDiagram_map_assoc V G f,
        ← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight,
        α.naturality]
      rfl)

@[simp]
theorem component_enrichNatTrans {F G : C ⥤ A} (α : F ⟶ G) (x : C) :
    EnrichedFunctorCategory.component (enrichNatTrans V α) (indexObj V x) = α.app x :=
  EnrichedFunctorCategory.component_homOfOrdinaryComponents _ _ _

/-- Forget the enrichment of a natural transformation on its original
components. -/
@[expose] def ordinaryNatTrans {F G : EnrichedFunctorCategory V (Index V C) A} (α : F ⟶ G) :
    ordinaryDiagram V F ⟶ ordinaryDiagram V G where
  app x := EnrichedFunctorCategory.component α (indexObj V x)
  naturality x y f := by
    apply (eHomEquiv V).injective
    erw [eHomEquiv_comp_eHomWhiskerLeft ((ordinaryDiagram V F).map f),
      eHomEquiv_comp_eHomWhiskerRight _ ((ordinaryDiagram V G).map f),
      eHomEquiv_ordinaryDiagram_map V F f, eHomEquiv_ordinaryDiagram_map V G f]
    erw [Category.assoc, Category.assoc]
    exact congrArg (indexHom V f ≫ ·) (EnrichedFunctorCategory.component_naturality α
        (indexObj V x) (indexObj V y))

/-- The ordinary diagram category maps to the enriched diagram category. -/
@[expose] def enrichDiagrams : (C ⥤ A) ⥤ EnrichedFunctorCategory V (Index V C) A where
  obj := enrichDiagram V
  map := enrichNatTrans V
  map_id F := by
    apply EnrichedFunctorCategory.ordinaryComponent_ext
    intro x
    let x₀ : C := x
    change EnrichedFunctorCategory.component (enrichNatTrans V (𝟙 F)) (indexObj V x₀) =
      EnrichedFunctorCategory.component (𝟙 (enrichDiagram V F)) (indexObj V x₀)
    exact (component_enrichNatTrans V (𝟙 F) x₀).trans
      (EnrichedFunctorCategory.component_id (enrichDiagram V F) (indexObj V x₀)).symm
  map_comp α β := by
    apply EnrichedFunctorCategory.ordinaryComponent_ext
    intro x
    let x₀ : C := x
    change EnrichedFunctorCategory.component (enrichNatTrans V (α ≫ β)) (indexObj V x₀) =
      EnrichedFunctorCategory.component (enrichNatTrans V α ≫ enrichNatTrans V β) (indexObj V x₀)
    rw [EnrichedFunctorCategory.component_comp]
    erw [component_enrichNatTrans V (α ≫ β) x₀, component_enrichNatTrans V α x₀,
      component_enrichNatTrans V β x₀]
    rfl

/-- The original ordinary diagram and transformation are recovered by
evaluation on the given summands. -/
@[expose] def ordinaryDiagrams : EnrichedFunctorCategory V (Index V C) A ⥤ (C ⥤ A) where
  obj := ordinaryDiagram V
  map := ordinaryNatTrans V
  map_id F := NatTrans.ext (funext fun x ↦ EnrichedFunctorCategory.component_id F (indexObj V x))
  map_comp α β := NatTrans.ext
    (funext fun x ↦ EnrichedFunctorCategory.component_comp α β (indexObj V x))

private theorem component_eqToHom {F G : EnrichedFunctorCategory V (Index V C) A}
    (h : F = G) (x : Index V C) :
    EnrichedFunctorCategory.component (eqToHom h) x =
      eqToHom (congrArg (fun F ↦ F.toEnrichedFunctor.obj x) h) := by
  subst G
  simp

/-- Ordinary diagrams and diagrams enriched through tensor-unit copowers are
equivalent on their original objects and natural transformations. -/
def diagramEquivalence : (C ⥤ A) ≌ EnrichedFunctorCategory V (Index V C) A where
  functor := enrichDiagrams V
  inverse := ordinaryDiagrams V
  unitIso := NatIso.ofComponents
    (fun F ↦ eqToIso (ordinaryDiagram_enrichDiagram V F).symm) (fun {F G} α ↦ by
      ext x
      change α.app x ≫ (eqToHom (ordinaryDiagram_enrichDiagram V G).symm).app x =
        (eqToHom (ordinaryDiagram_enrichDiagram V F).symm).app x ≫
          (ordinaryNatTrans V (enrichNatTrans V α)).app x
      rw [eqToHom_app, eqToHom_app]
      change α.app x ≫ 𝟙 _ = 𝟙 _ ≫
        EnrichedFunctorCategory.component (enrichNatTrans V α) (indexObj V x)
      rw [Category.comp_id, Category.id_comp]
      exact (component_enrichNatTrans V α x).symm)
  counitIso := NatIso.ofComponents
    (fun F ↦ eqToIso (enrichDiagram_ordinaryDiagram V F)) (fun {F G} α ↦ by
      apply EnrichedFunctorCategory.ordinaryComponent_ext
      intro x
      rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_comp]
      let x₀ : C := x
      change EnrichedFunctorCategory.component (enrichNatTrans V (ordinaryNatTrans V α))
          (indexObj V x₀) ≫
        EnrichedFunctorCategory.component (eqToHom (enrichDiagram_ordinaryDiagram V G))
          (indexObj V x₀) =
        EnrichedFunctorCategory.component (eqToHom (enrichDiagram_ordinaryDiagram V F))
          (indexObj V x₀) ≫ EnrichedFunctorCategory.component α (indexObj V x₀)
      erw [component_enrichNatTrans V (ordinaryNatTrans V α) x₀,
        component_eqToHom V, component_eqToHom V]
      change EnrichedFunctorCategory.component α (indexObj V x₀) ≫ 𝟙 _ =
        𝟙 _ ≫ EnrichedFunctorCategory.component α (indexObj V x₀)
      rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp F := by
    apply EnrichedFunctorCategory.ordinaryComponent_ext
    intro x
    rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_id]
    let x₀ : C := x
    change EnrichedFunctorCategory.component
        (enrichNatTrans V (eqToHom (ordinaryDiagram_enrichDiagram V F).symm)) (indexObj V x₀) ≫
      EnrichedFunctorCategory.component
        (eqToHom (enrichDiagram_ordinaryDiagram V (enrichDiagram V F))) (indexObj V x₀) =
      𝟙 _
    erw [component_enrichNatTrans V _ x₀, component_eqToHom V, eqToHom_app]
    exact Category.id_comp _

/-- All componentwise properties agree on the literal components of the
original diagram maps. -/
theorem componentwise_eq_inverseImage (P : MorphismProperty A) :
    EnrichedFunctorCategory.componentwise (V := V) (C := Index V C) P =
      (P.functorCategory C).inverseImage (ordinaryDiagrams V) := rfl

private def counitArrowIso {D E : Type*} [Category* D] [Category* E]
    (e : D ≌ E) {X Y : E} (f : X ⟶ Y) :
    Arrow.mk (e.functor.map (e.inverse.map f)) ≅ Arrow.mk f :=
  Arrow.isoMk (e.counitIso.app X) (e.counitIso.app Y) (e.counitIso.hom.naturality f).symm

/-- Lifting problems against the inverse image of `P` under an equivalence of categories. -/
theorem inverseImage_rlp_iff {D E : Type*} [Category* D] [Category* E]
    (e : D ≌ E) (P : MorphismProperty E) [P.RespectsIso] {X Y : D} (f : X ⟶ Y) :
    (P.inverseImage e.functor).rlp f ↔ P.rlp (e.functor.map f) := by
  constructor
  · intro hf S T g hg
    have hp : P (e.functor.map (e.inverse.map g)) :=
      (MorphismProperty.arrow_mk_iso_iff P (counitArrowIso e g)).2 hg
    exact (HasLiftingProperty.iff_of_arrow_iso_left (counitArrowIso e g) _).1
      ((e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).2 (hf _ hp))
  · intro hf S T g hg
    exact (e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).1 (hf _ hg)

/-- The dual of `inverseImage_rlp_iff`. -/
theorem inverseImage_llp_iff {D E : Type*} [Category* D] [Category* E]
    (e : D ≌ E) (P : MorphismProperty E) [P.RespectsIso] {X Y : D} (f : X ⟶ Y) :
    (P.inverseImage e.functor).llp f ↔ P.llp (e.functor.map f) := by
  constructor
  · intro hf S T g hg
    have hp : P (e.functor.map (e.inverse.map g)) :=
      (MorphismProperty.arrow_mk_iso_iff P (counitArrowIso e g)).2 hg
    exact (HasLiftingProperty.iff_of_arrow_iso_right (e.functor.map f) (counitArrowIso e g)).1
      ((e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).2 (hf _ hp))
  · intro hf S T g hg
    exact (e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).1 (hf _ hg)

private theorem functorCategory_respectsIso {J X : Type*} [Category* J] [Category* X]
    (P : MorphismProperty X) [P.RespectsIso] : (P.functorCategory J).RespectsIso where
  precomp i hi f hf x := by
    let : IsIso i := hi
    exact MorphismProperty.RespectsIso.precomp P (i.app x) (f.app x) (hf x)
  postcomp i hi f hf x := by
    let : IsIso i := hi
    exact MorphismProperty.RespectsIso.postcomp P (i.app x) (f.app x) (hf x)

section ModelClasses

open HomotopicalAlgebra

variable [ModelCategory A] {F G : EnrichedFunctorCategory V (Index V C) A}

/-- The injective fibrations agree under the ordinary diagram comparison.
The injective trivial cofibrations agree componentwise. -/
theorem injectiveFibrations_ordinaryNatTrans_iff (α : F ⟶ G) :
    HigherToposTheory.injectiveFibrations C A (ordinaryNatTrans V α) ↔
      EnrichedFunctorCategory.injectiveFibrations α := by
  let P := (cofibrations A).functorCategory C ⊓ (weakEquivalences A).functorCategory C
  let := functorCategory_respectsIso (J := C) (cofibrations A)
  let := functorCategory_respectsIso (J := C) (weakEquivalences A)
  let : P.RespectsIso := MorphismProperty.RespectsIso.inf _ _
  change P.rlp ((ordinaryDiagrams V).map α) ↔ (P.inverseImage (ordinaryDiagrams V)).rlp α
  exact (inverseImage_rlp_iff (diagramEquivalence V).symm P α).symm

/-- The projective cofibrations agree under the ordinary diagram comparison.
The projective trivial fibrations agree componentwise. -/
theorem projectiveCofibrations_ordinaryNatTrans_iff (α : F ⟶ G) :
    HigherToposTheory.projectiveCofibrations C A (ordinaryNatTrans V α) ↔
      EnrichedFunctorCategory.projectiveCofibrations α := by
  let P := (fibrations A).functorCategory C ⊓ (weakEquivalences A).functorCategory C
  let := functorCategory_respectsIso (J := C) (fibrations A)
  let := functorCategory_respectsIso (J := C) (weakEquivalences A)
  let : P.RespectsIso := MorphismProperty.RespectsIso.inf _ _
  change P.llp ((ordinaryDiagrams V).map α) ↔ (P.inverseImage (ordinaryDiagrams V)).llp α
  exact (inverseImage_llp_iff (diagramEquivalence V).symm P α).symm

end ModelClasses

section Reindex

variable {D : Type*} [Category.{v} D]

/-- The enriched index change sends the summand of an original arrow to
the summand of its image under the given ordinary functor. -/
@[expose] def enrichIndexFunctor (K : C ⥤ D) :
    CategoryTheory.EnrichedFunctor V (Index V C) (Index V D) where
  obj x := indexObj V (K.obj (show C from x))
  map x y := (functor V).map (↾fun f : (show C from x) ⟶ (show C from y) ↦ K.map f)
  map_id x := by
    let x₀ : C := x
    change eId V (indexObj V x₀) ≫ (functor V).map (↾fun f : x₀ ⟶ x₀ ↦ K.map f) =
      eId V (indexObj V (K.obj x₀))
    rw [← indexHom_id V x₀, ← indexHom_id V (K.obj x₀)]
    erw [ι_map V]
    exact congrArg (indexHom V) (K.map_id x₀)
  map_comp x y z := by
    let x₀ : C := x
    let y₀ : C := y
    let z₀ : C := z
    apply copowerTensor_hom_ext V (x₀ ⟶ y₀) (y₀ ⟶ z₀)
    intro f g
    change (indexHom V f ⊗ₘ indexHom V g) ≫
        (eComp V (indexObj V x₀) (indexObj V y₀) (indexObj V z₀) ≫
          (functor V).map (↾fun f : x₀ ⟶ z₀ ↦ K.map f)) =
      (indexHom V f ⊗ₘ indexHom V g) ≫
        ((functor V).map (↾fun f : x₀ ⟶ y₀ ↦ K.map f) ⊗ₘ
          (functor V).map (↾fun f : y₀ ⟶ z₀ ↦ K.map f)) ≫
        eComp V (indexObj V (K.obj x₀)) (indexObj V (K.obj y₀)) (indexObj V (K.obj z₀))
    erw [indexHom_comp_assoc V f g, ← Category.assoc (indexHom V f ⊗ₘ indexHom V g),
      tensorHom_comp_tensorHom, ι_map, ι_map, ι_map]
    change (λ_ (𝟙_ V)).hom ≫ indexHom V (K.map (f ≫ g)) =
      (indexHom V (K.map f) ⊗ₘ indexHom V (K.map g)) ≫
        eComp V (indexObj V (K.obj x₀)) (indexObj V (K.obj y₀)) (indexObj V (K.obj z₀))
    rw [K.map_comp, indexHom_comp V (K.map f) (K.map g)]

@[reassoc (attr := simp)]
theorem indexHom_enrichIndexFunctor_map (K : C ⥤ D) {x y : C} (f : x ⟶ y) :
    indexHom V f ≫ (enrichIndexFunctor V K).map (indexObj V x) (indexObj V y) =
      indexHom V (K.map f) :=
  ι_map V (↾fun f : x ⟶ y ↦ K.map f) f

/-- Restrict diagrams along the actual enriched index change. -/
@[expose] def restrictDiagrams (K : C ⥤ D) :
    EnrichedFunctorCategory V (Index V D) A ⥤ EnrichedFunctorCategory V (Index V C) A where
  obj F := EnrichedFunctorCategory.of ((enrichIndexFunctor V K).comp V F.toEnrichedFunctor)
  map α := EnrichedFunctorCategory.homOfOrdinaryComponents
    (fun x ↦ EnrichedFunctorCategory.component α (indexObj V (K.obj (show C from x)))) (by
      intro x y
      let L := enrichIndexFunctor V K
      change (L.map x y ≫ _) ≫ _ = (L.map x y ≫ _) ≫ _
      erw [Category.assoc, Category.assoc]
      exact congrArg (L.map x y ≫ ·) (EnrichedFunctorCategory.component_naturality α _ _))
  map_id F := by
    apply EnrichedFunctorCategory.ordinaryComponent_ext
    intro x
    erw [EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      EnrichedFunctorCategory.component_id, EnrichedFunctorCategory.component_id]
    rfl
  map_comp α β := by
    apply EnrichedFunctorCategory.ordinaryComponent_ext
    intro x
    erw [EnrichedFunctorCategory.component_comp,
      EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      EnrichedFunctorCategory.component_comp]
    rfl

@[simp]
theorem component_restrictDiagrams_map (K : C ⥤ D)
    {F G : EnrichedFunctorCategory V (Index V D) A} (α : F ⟶ G) (x : C) :
    EnrichedFunctorCategory.component ((restrictDiagrams V K).map α) (indexObj V x) =
      EnrichedFunctorCategory.component α (indexObj V (K.obj x)) := by
  dsimp only [restrictDiagrams]
  exact EnrichedFunctorCategory.component_homOfOrdinaryComponents _ _ _

/-- The ordinary diagram of a restriction is the original precomposition. -/
theorem ordinaryDiagram_restrictDiagrams (K : C ⥤ D)
    (F : EnrichedFunctorCategory V (Index V D) A) :
    ordinaryDiagram V ((restrictDiagrams V K).obj F) = K ⋙ ordinaryDiagram V F := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x y f ↦ ?_)
  change (ordinaryDiagram V ((restrictDiagrams V K).obj F)).map f =
    𝟙 _ ≫ (ordinaryDiagram V F).map (K.map f) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  apply (eHomEquiv V).injective
  erw [eHomEquiv_ordinaryDiagram_map V ((restrictDiagrams V K).obj F) f,
    eHomEquiv_ordinaryDiagram_map V F (K.map f)]
  change indexHom V f ≫ (enrichIndexFunctor V K).map (indexObj V x) (indexObj V y) ≫
    F.toEnrichedFunctor.map (indexObj V (K.obj x)) (indexObj V (K.obj y)) = _
  exact indexHom_enrichIndexFunctor_map_assoc V K f _

/-- Restriction commutes with the ordinary diagram comparison on the actual
index change. Its comparison has identity object components. -/
def restrictionIso (K : C ⥤ D) :
    restrictDiagrams V K ⋙ ordinaryDiagrams V ≅
      ordinaryDiagrams V ⋙ (Functor.whiskeringLeft C D A).obj K :=
  NatIso.ofComponents (fun F ↦ eqToIso (ordinaryDiagram_restrictDiagrams V K F)) (fun {F G} α ↦ by
    ext x
    change EnrichedFunctorCategory.component ((restrictDiagrams V K).map α) (indexObj V x) ≫
        (eqToHom (ordinaryDiagram_restrictDiagrams V K G)).app x =
      (eqToHom (ordinaryDiagram_restrictDiagrams V K F)).app x ≫
        EnrichedFunctorCategory.component α (indexObj V (K.obj x))
    rw [eqToHom_app, eqToHom_app]
    change EnrichedFunctorCategory.component ((restrictDiagrams V K).map α) (indexObj V x) ≫ 𝟙 _ =
      𝟙 _ ≫ EnrichedFunctorCategory.component α (indexObj V (K.obj x))
    rw [Category.comp_id, Category.id_comp, component_restrictDiagrams_map])

/-- Right Kan extension is transported along the diagram equivalence and
the comparison for the original restriction functor. -/
def restrictDiagramsRightAdjunction (K : C ⥤ D) {R : (C ⥤ A) ⥤ D ⥤ A}
    (adj : (Functor.whiskeringLeft C D A).obj K ⊣ R) :
    restrictDiagrams V K ⊣ ordinaryDiagrams V ⋙ (R ⋙ enrichDiagrams V) := by
  let E₁ : (C ⥤ A) ≌ EnrichedFunctorCategory V (Index V C) A := diagramEquivalence V
  let E₂ : (D ⥤ A) ≌ EnrichedFunctorCategory V (Index V D) A := diagramEquivalence V
  refine ((E₂.symm.toAdjunction.comp adj).comp E₁.toAdjunction).ofNatIsoLeft ?_
  exact Functor.isoWhiskerRight (restrictionIso V K).symm (enrichDiagrams V) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ E₁.counitIso ≪≫ Functor.rightUnitor _

end Reindex

section Coefficients

variable {B : Type*} [Category B] [EnrichedOrdinaryCategory V B]

/-- An enriched change of coefficients induces the underlying ordinary
functor on the given underlying categories. -/
@[expose] def ordinaryCoefficients (H : CategoryTheory.EnrichedFunctor V A B) : A ⥤ B :=
  ForgetEnrichment.equivInverse V A ⋙ H.forget ⋙ ForgetEnrichment.equivFunctor V B

omit [HasCoproducts V] [BraidedCategory V] [MonoidalClosed V] in
@[reassoc (attr := simp)]
theorem eHomEquiv_ordinaryCoefficients_map (H : CategoryTheory.EnrichedFunctor V A B)
    {x y : A} (f : x ⟶ y) :
    eHomEquiv V ((ordinaryCoefficients V H).map f) = eHomEquiv V f ≫ H.map x y :=
  Equiv.apply_symm_apply _ _

/-- The original maps of a diagram commute with postcomposition in the
coefficient category. -/
theorem ordinaryDiagram_postcomp (H : CategoryTheory.EnrichedFunctor V A B)
    (F : EnrichedFunctorCategory V (Index V C) A) :
    ordinaryDiagram V (EnrichedFunctorCategory.of (F.toEnrichedFunctor.comp V H)) =
      ordinaryDiagram V F ⋙ ordinaryCoefficients V H := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x y f ↦ ?_)
  change (ordinaryDiagram V (EnrichedFunctorCategory.of (F.toEnrichedFunctor.comp V H))).map f =
    𝟙 _ ≫ (ordinaryCoefficients V H).map ((ordinaryDiagram V F).map f) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  apply (eHomEquiv V).injective
  erw [eHomEquiv_ordinaryDiagram_map,
    eHomEquiv_ordinaryCoefficients_map V H, eHomEquiv_ordinaryDiagram_map]
  exact (Category.assoc _ _ _).symm

/-- Postcomposition with a change of enriched coefficients as a functor of
diagram categories. Its values and components are the literal enriched
composition and the image of the original components. -/
@[expose] def postcomposeDiagrams (H : CategoryTheory.EnrichedFunctor V A B) :
    EnrichedFunctorCategory V (Index V C) A ⥤ EnrichedFunctorCategory V (Index V C) B :=
  (ordinaryDiagrams V ⋙ (Functor.whiskeringRight C A B).obj (ordinaryCoefficients V H)) ⋙
    enrichDiagrams V

@[simp]
theorem postcomposeDiagrams_obj (H : CategoryTheory.EnrichedFunctor V A B)
    (F : EnrichedFunctorCategory V (Index V C) A) :
    (postcomposeDiagrams V H).obj F = EnrichedFunctorCategory.of (F.toEnrichedFunctor.comp V H) := by
  change enrichDiagram V (ordinaryDiagram V F ⋙ ordinaryCoefficients V H) = _
  rw [← ordinaryDiagram_postcomp V H F, enrichDiagram_ordinaryDiagram]

@[simp]
theorem component_postcomposeDiagrams_map (H : CategoryTheory.EnrichedFunctor V A B)
    {F G : EnrichedFunctorCategory V (Index V C) A} (α : F ⟶ G) (x : C) :
    EnrichedFunctorCategory.component ((postcomposeDiagrams V H).map α) (indexObj V x) =
      (ordinaryCoefficients V H).map (EnrichedFunctorCategory.component α (indexObj V x)) :=
  component_enrichNatTrans V (Functor.whiskerRight (ordinaryNatTrans V α)
    (ordinaryCoefficients V H)) x

/-- The comparison is natural under postcomposition in the coefficient
category. -/
def coefficientIso (H : CategoryTheory.EnrichedFunctor V A B) :
    postcomposeDiagrams V H ⋙ ordinaryDiagrams V ≅
      ordinaryDiagrams V ⋙ (Functor.whiskeringRight C A B).obj (ordinaryCoefficients V H) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (diagramEquivalence V).unitIso.symm ≪≫
    Functor.rightUnitor _

end Coefficients

end

end UnitCopower
end HigherToposTheory
