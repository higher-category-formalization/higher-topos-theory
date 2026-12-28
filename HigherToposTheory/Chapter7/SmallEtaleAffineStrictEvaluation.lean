module

public import HigherToposTheory.Chapter7.SmallEtaleAffineStrictReindex
public import HigherToposTheory.Chapter7.SmallEtaleAffineSheafRestriction

/-! Coherent evaluation of objectwise Kan strict diagrams along the actual affine inclusion. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.EnrichedModel.DiagramCurrying
open scoped Simplicial SimplicialSelfEnrichment
attribute [local instance] HigherToposTheory.kanQuillenModelCategory

namespace HigherToposTheory.SmallEtaleLimitSite

universe u
variable (X : Scheme.{u})

/-- Literal enriched reindexing on the full subcategory of objectwise Kan diagrams. -/
def reindexAffineStrictKan : EnrichedFunctor SSet.{u}
    (objectwiseKan (Site X)).FullSubcategory (objectwiseKan (AffineSite X)).FullSubcategory :=
  EnrichedModel.DiagramCurrying.restrictFull (enrichedRestriction SSet.{u} (affinePresheafIndexMap X))
    (fun _ h c ↦ h ((affinePresheafIndexMap X).obj c))

set_option backward.isDefEq.respectTransparency false in
private theorem evaluate_affine_reindex {B : Type u} [EnrichedCategory SSet.{u} B]
    (α : EnrichedFunctor SSet.{u} B (objectwiseKan (Site X)).FullSubcategory)
    (β : EnrichedFunctor SSet.{u} B (presheafIndex (AffineSite X))) :
    evaluate (presheafIndex (AffineSite X)) (objectwiseKan (AffineSite X)) (bifibrantObjects ⊤) (fun F c ↦ F.property c)
      (α.comp SSet.{u} (reindexAffineStrictKan X)) β =
    evaluate (presheafIndex (Site X)) (objectwiseKan (Site X)) (bifibrantObjects ⊤) (fun F c ↦ F.property c)
      α (β.comp SSet.{u} (affinePresheafIndexMap X)) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  rw [eqToHom_refl, Category.comp_id]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro f
  erw [evaluate_map_app, evaluate_map_app]
  let F := (α.obj x).obj
  let G := (α.obj y).obj
  let j := affinePresheafIndexMap X
  let J := enrichedRestriction SSet.{u} j
  have h := ConcreteCategory.congr_hom
    (congr_app (enrichedRestriction_map_projection j F G (β.obj x)) n) ((α.map x y).app n f)
  change compAt ((diagramEnrichedHomProjection (J.obj F).toEnrichedFunctor (J.obj G).toEnrichedFunctor
    (β.obj x)).app n ((J.map F G).app n ((α.map x y).app n f))) _ = _
  exact congrArg (fun a ↦ compAt a _) h

set_option backward.isDefEq.respectTransparency false in
/-- The actual coherent evaluation of strict objectwise Kan diagrams commutes with
ordinary reindexing along the original affine inclusion. -/
theorem objectwiseRestriction_affine_reindex :
    ModelStructureChange.enrichedNerveMap (reindexAffineStrictKan X) ≫
      objectwiseRestriction (AffineSite X) =
    objectwiseRestriction (Site X) ≫
      (pre ((SSet.uliftFunctor.{u + 1, u}).map (nerveMap (smallAffineInclusion X).op))).app
        (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) := by
  apply uncurry_injective
  unfold objectwiseRestriction
  rw [uncurry_natural_left, uncurry_pre_app, uncurry_restriction, uncurry_restriction]
  have hA : coherentRealizationAdjunction.homEquiv _ _
      (coherentRealizationOrdinaryAugmentation (AffineSite X)ᵒᵖ) =
      nerveToDiscreteSimplicialNerve (AffineSite X)ᵒᵖ := Equiv.apply_symm_apply _ _
  have hH : coherentRealizationAdjunction.homEquiv _ _
      (coherentRealizationOrdinaryAugmentation (Site X)ᵒᵖ) =
      nerveToDiscreteSimplicialNerve (Site X)ᵒᵖ := Equiv.apply_symm_apply _ _
  rw [hA, hH]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨β, α⟩
  have h := ConcreteCategory.congr_hom (congr_app
    (nerveToDiscreteSimplicialNerve_naturality (smallAffineInclusion X).op) n) β.down
  change (nerveToDiscreteSimplicialNerve (Site X)ᵒᵖ).app n
    ((nerveMap (smallAffineInclusion X).op).app n β.down) =
      ((nerveToDiscreteSimplicialNerve (AffineSite X)ᵒᵖ).app n β.down).comp SSet.{u}
        (affinePresheafIndexMap X) at h
  change evaluate (presheafIndex (AffineSite X)) (objectwiseKan (AffineSite X)) (bifibrantObjects ⊤)
      (fun F c ↦ F.property c) (α.comp SSet.{u} (reindexAffineStrictKan X))
        ((nerveToDiscreteSimplicialNerve (AffineSite X)ᵒᵖ).app n β.down) =
    evaluate (presheafIndex (Site X)) (objectwiseKan (Site X)) (bifibrantObjects ⊤)
      (fun F c ↦ F.property c) α
        ((nerveToDiscreteSimplicialNerve (Site X)ᵒᵖ).app n
          ((nerveMap (smallAffineInclusion X).op).app n β.down))
  rw [h]
  exact evaluate_affine_reindex X _ _

set_option backward.isDefEq.respectTransparency false in
/-- The two original target identifications convert strict coherent restriction into
literal restriction of native space-valued presheaves. -/
theorem projectivePresheafTargetIso_affine_reindex :
    (pre ((SSet.uliftFunctor.{u + 1, u}).map (nerveMap (smallAffineInclusion X).op))).app
      (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) ≫
      (projectivePresheafTargetIso (AffineSite X)).hom =
    (projectivePresheafTargetIso (Site X)).hom ≫ restrictAffineSpaces X := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let j := smallAffineInclusion X
  let a := L.map (nerveOpIso (AffineSite X)).inv
  let b := L.map (nerveOpIso (Site X)).inv
  let f := L.map (nerveMap j.op)
  let g := presheaves.oppositeLift (nerveMap j)
  let S := enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory
  let e : S ⟶ spaces.{u} := kanBifibrantNerveIso.hom
  change (pre f).app S ≫ (pre a).app S ≫ (ihom _).map e =
    ((pre b).app S ≫ (ihom _).map e) ≫ (pre g).app spaces.{u}
  have h : a ≫ f = g ≫ b := by
    change L.map (nerveOpIso (AffineSite X)).inv ≫ L.map (nerveMap j.op) =
      L.map (SSet.opFunctor.map (nerveMap j)) ≫ L.map (nerveOpIso (Site X)).inv
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg L.map
    rw [← cancel_epi (nerveOpIso (AffineSite X)).hom, Iso.hom_inv_id_assoc,
      ← Category.assoc, ← nerveMap_op_comp_nerveOpIso_hom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, ← pre_comm_ihom_map g e, ← Category.assoc, ← Category.assoc,
    ← NatTrans.comp_app, ← pre_map, ← NatTrans.comp_app, ← pre_map, h]

/-- Reindexing the coherent nerve of an objectwise Kan diagram restricts the associated
native presheaf in every degree. -/
theorem nativeObjectwiseRestriction_affine_reindex :
    ModelStructureChange.enrichedNerveMap (reindexAffineStrictKan X) ≫
      objectwiseRestriction (AffineSite X) ≫ (projectivePresheafTargetIso (AffineSite X)).hom =
    objectwiseRestriction (Site X) ≫ (projectivePresheafTargetIso (Site X)).hom ≫
      restrictAffineSpaces X := by
  rw [← Category.assoc, objectwiseRestriction_affine_reindex]
  exact (Category.assoc _ _ _).trans
    (congrArg (objectwiseRestriction (Site X) ≫ ·) (projectivePresheafTargetIso_affine_reindex X))

end HigherToposTheory.SmallEtaleLimitSite
