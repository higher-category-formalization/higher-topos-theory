module

public import HigherToposTheory.Chapter7.BoundedSplitHypercover
public import HigherToposTheory.Chapter7.RelativeNerveMappingSections
public import LeanFormalizations.Quasicategories.EnrichedOver
public import HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import all HigherToposTheory.Chapter7.CoveringNerveSheafCriterion

/-!
# Simplicially enriched hypercovers over a representable

The base is the original degreewise discrete representable. The objects and ordinary maps
are those of a full subcategory of its strict overcategory. The enriched-overcategory
construction supplies composition on the same augmentation fibers.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.HypercoverIndex

open HypercoverFiniteRefinement LocalModelStructure
open LeanFormalizations.Quasicategories.EnrichedOver

universe u

noncomputable section

variable {C : Type u} [SmallCategory C]

local instance diagramEnrichment :
    EnrichedOrdinaryCategory SSet.{u} (Cᵒᵖ ⥤ SSet.{u}) :=
  diagramSimplicialEnrichment Cᵒᵖ

/-- A class of DHI hypercovers over the given representable containing every split
hypercover. The strict and completed indices use the same mapping fibers for all such
classes. -/
structure ObjectClass (J : GrothendieckTopology C) (X : C) where
  property : ObjectProperty (Over (representableSSet X))
  isHypercover : ∀ a, property a → IsHypercover J a.hom
  ofSplit : ∀ a, IsSplitHypercover J a.hom → property a

/-- All DHI hypercovers over the original representable. -/
def ObjectClass.all (J : GrothendieckTopology C) (X : C) : ObjectClass J X where
  property a := IsHypercover J a.hom
  isHypercover _ h := h
  ofSplit _ h := h.1

/-- The full subcategory on split hypercover augmentations. -/
def ObjectClass.split (J : GrothendieckTopology C) (X : C) : ObjectClass J X where
  property a := IsSplitHypercover J a.hom
  isHypercover _ h := h.1
  ofSplit _ h := h

variable {J : GrothendieckTopology C} {X : C}

/-- The original augmentations and strict refinements over the representable. -/
abbrev Index (A : ObjectClass J X) := A.property.FullSubcategory

/-- The existing fixed-base hom pullbacks in simplicial sets. -/
abbrev fibers (X : C) : Fibers SSet.{u} (representableSSet X) :=
  Fibers.ofHasPullbacks _ _

local instance sliceEnrichment (X : C) :
    EnrichedOrdinaryCategory SSet.{u} (Over (representableSSet X)) :=
  (fibers X).enrichment

/-- Restrict the original slice enrichment to the DHI hypercover objects. -/
instance (A : ObjectClass J X) : EnrichedOrdinaryCategory SSet.{u} (Index A) :=
  inferInstanceAs (EnrichedOrdinaryCategory SSet.{u} (A.property.FullSubcategory))

variable {A : ObjectClass J X}

/-- The actual presheaf family underlying a fiber simplex. -/
abbrev inclusion (a b : Index A) :
    (a ⟶[SSet.{u}] b) ⟶ simplicialPresheafMappingSpace a.obj.left b.obj.left :=
  (fibers X).ι a.obj b.obj

private theorem whiskerLeft_eq_postcomp (P : Cᵒᵖ ⥤ SSet.{u}) {F G : Cᵒᵖ ⥤ SSet.{u}}
    (f : F ⟶ G) :
    eHomWhiskerLeft SSet.{u} P f = simplicialPresheafMappingPostcomp P f := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  apply NatTrans.ext
  funext V
  ext m x
  rfl

/-- This is the strict fiber of postcomposition over the point given by the original
augmentation of the source. -/
theorem isPullback_hom (a b : Index A) :
    IsPullback (inclusion a b) (toUnit _)
      (simplicialPresheafMappingPostcomp a.obj.left b.obj.hom)
      (eHomEquiv SSet.{u} a.obj.hom) := by
  rw [← whiskerLeft_eq_postcomp]
  exact (fibers X).isPullback a.obj b.obj

/-- The fiber projection takes enriched composition to the Book's original composition. -/
theorem comp_inclusion (a b c : Index A) :
    eComp SSet.{u} a b c ≫ inclusion a c =
      (inclusion a b ⊗ₘ inclusion b c) ≫
        eComp SSet.{u} a.obj.left b.obj.left c.obj.left :=
  (fibers X).comp_ι a.obj b.obj c.obj

/-- The fiber identity projects to the original enriched identity. -/
theorem id_inclusion (a : Index A) :
    eId SSet.{u} a ≫ inclusion a a = eId SSet.{u} a.obj.left := by
  change (fibers X).point (𝟙 a.obj) ≫ inclusion a a = _
  rw [Fibers.point_ι, Over.id_left, eHomEquiv_id]

/-- Ordinary strict maps are exactly the vertices of the chosen augmentation fiber. -/
def vertexEquiv (a b : Index A) :
    (a ⟶ b) ≃ (a ⟶[SSet.{u}] b) _⦋0⦌ :=
  (eHomEquiv SSet.{u}).trans <|
    (Iso.homCongr (stdSimplex.isTerminalObj₀.uniqueUpToIso
      isTerminalTensorUnit).symm (Iso.refl _)).trans SSet.yonedaEquiv

/-- At vertices the fiber projection is the ordinary map with the point factor discarded. -/
theorem vertexEquiv_inclusion {a b : Index A} (f : a ⟶ b) :
    (inclusion a b).app (op ⦋0⦌) (vertexEquiv a b f) =
      simplicialPresheafMappingVertexEquiv a.obj.left b.obj.left f.hom.left := by
  change (inclusion a b).app (op ⦋0⦌)
    (SSet.yonedaEquiv ((stdSimplex.isTerminalObj₀.uniqueUpToIso
      isTerminalTensorUnit).hom ≫ (fibers X).point f.hom)) = _
  rw [← SSet.yonedaEquiv_comp, Category.assoc, Fibers.point_ι,
    simplicialPresheafMappingVertexEquiv_apply]
  rfl


private theorem tensorHomEquiv_postcomp {P F G : Cᵒᵖ ⥤ SSet.{u}} {K : SSet.{u}}
    (g : K ⟶ simplicialPresheafMappingSpace P F) (f : F ⟶ G) :
    simplicialPresheafMappingHomEquiv P G K (g ≫ simplicialPresheafMappingPostcomp P f) =
      simplicialPresheafMappingHomEquiv P F K g ≫ f := by
  apply NatTrans.ext
  funext V
  ext n x
  rfl

private theorem tensorHomEquiv_constant {P G : Cᵒᵖ ⥤ SSet.{u}} (K : SSet.{u}) (f : P ⟶ G) :
    simplicialPresheafMappingHomEquiv P G K (toUnit K ≫ eHomEquiv SSet.{u} f) =
      presheafTensorFst P K ≫ f := by
  apply NatTrans.ext
  funext V
  ext n x
  rfl

/-- Families in the Hom fiber are exactly tensor maps over the fixed augmentation. -/
def familyEquiv (a b : Index A) (K : SSet.{u}) :
    (K ⟶ (a ⟶[SSet.{u}] b)) ≃
      {f : presheafTensor a.obj.left K ⟶ b.obj.left //
        f ≫ b.obj.hom = presheafTensorFst a.obj.left K ≫ a.obj.hom} where
  toFun g := ⟨simplicialPresheafMappingHomEquiv _ _ _ (g ≫ inclusion a b), by
    rw [← tensorHomEquiv_postcomp, Category.assoc, (isPullback_hom a b).w,
      CartesianMonoidalCategory.comp_toUnit_assoc, tensorHomEquiv_constant]⟩
  invFun f := (isPullback_hom a b).lift ((simplicialPresheafMappingHomEquiv _ _ _).symm f.val) (toUnit K) (by
    apply (simplicialPresheafMappingHomEquiv a.obj.left (representableSSet X) K).injective
    rw [tensorHomEquiv_postcomp, Equiv.apply_symm_apply, tensorHomEquiv_constant]
    exact f.property)
  left_inv g := by
    apply (fibers X).hom_ext
    rw [show (fibers X).ι a.obj b.obj = inclusion a b from rfl, IsPullback.lift_fst,
      Equiv.symm_apply_apply]
  right_inv f := by
    apply Subtype.ext
    change simplicialPresheafMappingHomEquiv _ _ _ (_ ≫ inclusion a b) = _
    rw [IsPullback.lift_fst, Equiv.apply_symm_apply]

/-- Restricting a family in its parameter is tensoring the parameter map. -/
theorem familyEquiv_parameter (a b : Index A) {K L : SSet.{u}}
    (i : K ⟶ L) (g : L ⟶ (a ⟶[SSet.{u}] b)) :
    (familyEquiv a b K (i ≫ g)).val =
      presheafTensorMapRight a.obj.left i ≫ (familyEquiv a b L g).val := by
  change simplicialPresheafMappingHomEquiv _ _ _ ((i ≫ g) ≫ inclusion a b) =
    presheafTensorMapRight a.obj.left i ≫ simplicialPresheafMappingHomEquiv _ _ _ (g ≫ inclusion a b)
  rw [Category.assoc]
  exact simplicialPresheafMappingHomEquiv_parameter i _

private theorem whiskerRight_eq_precomp {P Q F : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    eHomWhiskerRight SSet.{u} f F = simplicialPresheafMappingPrecomp F f := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  apply NatTrans.ext
  funext V
  ext m x
  rfl

/-- Enriched precomposition by a strict refinement projects to the original map on families. -/
theorem precomp_inclusion {a b : Index A} (f : a ⟶ b) (c : Index A) :
    eHomWhiskerRight SSet.{u} f c ≫ inclusion a c =
      inclusion b c ≫ simplicialPresheafMappingPrecomp c.obj.left f.hom.left := by
  rw [← whiskerRight_eq_precomp]
  simp only [eHomWhiskerRight, Category.assoc, comp_inclusion, whiskerRight_comp_tensorHom_assoc]
  change _ ≫ (((fibers X).point f.hom ≫ inclusion a b) ⊗ₘ inclusion b c) ≫ _ = _
  rw [Fibers.point_ι, tensorHom_def']
  simp only [Category.assoc]
  rw [← leftUnitor_inv_naturality_assoc (inclusion b c)]
  rfl

/-- Precomposing a family with an ordinary refinement tensors that exact refinement. -/
theorem familyEquiv_precomp {a b : Index A} (f : a ⟶ b) (c : Index A)
    {K : SSet.{u}} (g : K ⟶ (b ⟶[SSet.{u}] c)) :
    (familyEquiv a c K (g ≫ eHomWhiskerRight SSet.{u} f c)).val =
      presheafTensorMapLeft f.hom.left K ≫ (familyEquiv b c K g).val := by
  change simplicialPresheafMappingHomEquiv _ _ _ ((g ≫ _) ≫ inclusion a c) =
    presheafTensorMapLeft f.hom.left K ≫ simplicialPresheafMappingHomEquiv _ _ _ (g ≫ inclusion b c)
  rw [Category.assoc, precomp_inclusion, ← Category.assoc]
  exact simplicialPresheafMappingHomEquiv_precomp _ _

/-- Forget the augmentation on objects and project the original mapping fibers. -/
def forgetAugmentation : EnrichedFunctor SSet.{u} (Index A) (Cᵒᵖ ⥤ SSet.{u}) where
  obj a := a.obj.left
  map := inclusion
  map_id := id_inclusion
  map_comp := comp_inclusion

/-- Regard an augmentation in the chosen class as an object of the index. -/
def ofAugmentation (A : ObjectClass J X) {W : Cᵒᵖ ⥤ SSet.{u}}
    (q : W ⟶ representableSSet X) (hq : A.property (Over.mk q)) : Index A :=
  ⟨Over.mk q, hq⟩

/-- Decode the original augmentation of a bounded split hypercover. -/
abbrev decode (A : ObjectClass J X) (j : BoundedSplitHypercover.Index J X) : Index A :=
  ofAugmentation A j.val.aug (A.ofSplit _ j.property)

/-- A refinement in the fixed site-universe family, over the original base. -/
theorem exists_bounded_refinement (a : Index A) :
    ∃ j : BoundedSplitHypercover.Index J X, Nonempty (decode A j ⟶ a) := by
  obtain ⟨j, r, hr⟩ := BoundedSplitHypercover.exists_representative_refinement J X
    a.obj.hom (A.isHypercover _ a.property).1
  exact ⟨j, ⟨ObjectProperty.homMk (Over.homMk r hr)⟩⟩

/-- Extend the original family after precomposition by an actual bounded split refinement. -/
theorem exists_bounded_extension (a b : Index A) {K L : SSet.{u}}
    (i : K ⟶ L) [Mono i] [L.Finite] (g : K ⟶ (a ⟶[SSet.{u}] b)) :
    ∃ (j : BoundedSplitHypercover.Index J X) (r : decode A j ⟶ a)
      (h : L ⟶ (decode A j ⟶[SSet.{u}] b)),
      i ≫ h = g ≫ eHomWhiskerRight SSet.{u} r b := by
  let top := familyEquiv a b K g
  let bot := presheafTensorFst a.obj.left L ≫ a.obj.hom
  have square : top.val ≫ b.obj.hom = presheafTensorMapRight a.obj.left i ≫ bot := by
    rw [top.property]
    rfl
  obtain ⟨j, r, lift, hr, hleft, hright⟩ :=
    BoundedSplitHypercover.exists_representative_lift J
      a.obj.hom (A.isHypercover _ a.property).1 b.obj.hom (A.isHypercover _ b.property).1
      i top.val bot square
  let refinement : decode A j ⟶ a := ObjectProperty.homMk (Over.homMk r hr)
  have hover : lift ≫ b.obj.hom = presheafTensorFst (decode A j).obj.left L ≫ j.val.aug := by
    rw [hright, ← hr]
    rfl
  let h := (familyEquiv (decode A j) b L).symm ⟨lift, hover⟩
  refine ⟨j, refinement, h, ?_⟩
  apply (familyEquiv (decode A j) b K).injective
  apply Subtype.ext
  rw [familyEquiv_parameter, familyEquiv_precomp, Equiv.apply_symm_apply]
  exact hleft

end

end HigherToposTheory.HypercoverIndex
