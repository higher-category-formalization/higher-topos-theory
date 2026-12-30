module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.CechInduction
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Realization
public import HigherToposTheory.Chapter5.SiftedSimplexCategory

import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.CechInduction
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Index
import all HigherToposTheory.Chapter6.OrdinarySimplicialObjects
import HigherToposTheory.Chapter4.CofinalComposition

/-!
# The original Čech diagonal in the successor step

The fixed augmented family and its unaugmented restriction compute the same
colimit. The diagonal of the unaugmented square is the cofinal diagonal of
the simplex index.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

open PointwiseKanExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev K := (simplexCategoryNerve.{u}).op
private abbrev J := SemiSimplexCoskeletal.SimplexIndex.{u}
private abbrev P := rightConeBaseObjects K.{u}
private abbrev A := simplicialJoin K.{u} (Δ[0] : SSet.{u})

private def unpairCech : (AsSmall.{u} CechIndex)ᵒᵖ ⥤ AugOp.{u} × SimplexOp.{u} where
  obj a := (op ⟨(AsSmall.down.obj a.unop).1⟩, op ⟨(AsSmall.down.obj a.unop).2⟩)
  map f := ((AsSmall.up.map (AsSmall.down.map f.unop).1).op,
    (AsSmall.up.map (AsSmall.down.map f.unop).2).op)
  map_id _ := rfl
  map_comp _ _ := rfl

private instance : IsIso (nerveMap pairCech.{u}) := by
  refine ⟨nerveMap unpairCech.{u}, ?_, ?_⟩
  · rfl
  · rfl

/-- The product of the cone-shaped first index and the second simplex index
is the literal nerve of the original augmented bisimplicial index. -/
private def cechFamilyIndexIso : (A.{u} ⊗ J.{u}) ≅ CechNerveIndex.{u} :=
  asIso ((simplicialObjectAugmentationIso.hom ▷ J.{u}) ≫
    nerveProdComparison AugOp.{u} SimplexOp.{u} ≫ nerveMap pairCech.{u})

private def unaugmentedSquareIso :
    (J.{u} ⊗ J.{u}) ≅ (fullSubcategory (A.{u} ⊗ J.{u}) (productFullProperty P.{u} J.{u}) : SSet.{u}) :=
  tensorIso ((nerveOpIso (AsSmall.{u} SimplexCategory)) ≪≫ rightConeBaseIso K.{u}) (Iso.refl J.{u}) ≪≫
    productFullSubcategoryIso P.{u} J.{u}

private theorem unaugmentedSquareIso_ι :
    unaugmentedSquareIso.{u}.hom ≫ (fullSubcategory _ (productFullProperty P.{u} J.{u})).ι =
      ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ simplicialJoinInl K.{u} Δ[0]) ⊗ₘ 𝟙 J.{u} := by
  rw [unaugmentedSquareIso, Iso.trans_hom, Category.assoc, productFullSubcategoryIso_hom_ι]
  simp only [tensorIso_hom, Iso.trans_hom, Iso.refl_hom]
  rw [tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]
  exact congrArg (fun t ↦ ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ t) ⊗ₘ 𝟙 J.{u})
    (rightConeBaseIso_hom_ι K.{u})

/-- In the family presentation, restricting the diagonal of the unaugmented
square gives the original diagonal functor of the Čech indexing category. -/
private theorem cechFamilyIndexIso_diagonal :
    lift (𝟙 J.{u}) (𝟙 J.{u}) ≫ unaugmentedSquareIso.{u}.hom ≫
      (fullSubcategory _ (productFullProperty P.{u} J.{u})).ι ≫ cechFamilyIndexIso.{u}.hom =
      nerveMap (liftedOp.{u} diagonal) := by
  rw [← Category.assoc unaugmentedSquareIso.hom, unaugmentedSquareIso_ι, cechFamilyIndexIso,
    asIso_hom, ← Category.assoc (tensorHom _ _)]
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [Category.assoc, simplicialObjectAugmentationIso_inl, simplicialObjectAugmentationInclusion_eq,
    Iso.hom_inv_id_assoc]
  rw [lift_map_assoc, Category.id_comp, Category.id_comp]
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveMap_app]
  let F := (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op
  change ((nerveProdComparison AugOp.{u} SimplexOp.{u}).app (op ⦋m⦌)
    ((lift (nerveMap F) (𝟙 J.{u})).app (op ⦋m⦌) x)) ⋙ pairCech.{u} =
      x ⋙ liftedOp.{u} diagonal
  rw [nerveProdComparison_app]
  change ((x ⋙ F).prod' x) ⋙ pairCech.{u} = x ⋙ liftedOp.{u} diagonal
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

private theorem isCofinal_diagonalToUnaugmentedSquare :
    IsCofinal (lift (𝟙 J.{u}) (𝟙 J.{u}) ≫ unaugmentedSquareIso.{u}.hom) := by
  have h : IsCofinal (lift (𝟙 J.{u}) (𝟙 J.{u})) :=
    IsSifted.isCofinal_diag isSifted_nerve_op_asSmall_simplexCategory
  exact h.comp (isCofinal_of_isIso _)

/-- The original augmented Čech cone is colimiting exactly when the same
cone restricted to its original diagonal is colimiting, provided that its
columns are Čech nerves of effective epimorphisms. -/
theorem isColimitDiagram_iff_cechDiagonal {X : SSet.{u}} [X.Quasicategory]
    (W : CechNerveIndex.{u} ⟶ X)
    (hW : ∀ m : SimplexCategory, ∃ (a b : X _⦋0⦌) (f : X.Edge a b),
      IsCechNerveOf (cechColumn W m) f ∧ IsEffectiveEpimorphism f)
    (c : simplicialJoin CechNerveIndex.{u} (Δ[0] : SSet.{u}) ⟶ X)
    (hc : simplicialJoinInl _ _ ≫ c = W) :
    IsColimitDiagram c ↔ IsColimitDiagram
      (simplicialJoinBifunctor.map (nerveMap (liftedOp.{u} diagonal) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c) := by
  let e := cechFamilyIndexIso.{u}
  let c' := simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c
  have hc' : simplicialJoinInl _ _ ≫ c' = cechConeFamily W := by
    dsimp only [c']
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hc]
    rfl
  refine (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c).trans
    ((isColimitDiagram_iff_restrict_cechConeFamily W hW c' hc').trans ?_)
  refine (isColimitDiagram_restrict_iff isCofinal_diagonalToUnaugmentedSquare _).trans ?_
  simp only [c', ← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
  rw [Category.assoc, Category.assoc, cechFamilyIndexIso_diagonal]

/-- For the actual successor cone, the augmentation row and the diagonal
are colimiting together. The diagonal restriction keeps the very same apex. -/
theorem cechDiagonal_realization {X : SSet.{u}} [X.Quasicategory]
    (W : CechNerveIndex.{u} ⟶ X)
    (hW : ∀ m : SimplexCategory, ∃ (a b : X _⦋0⦌) (f : X.Edge a b),
      IsCechNerveOf (cechColumn W m) f ∧ IsEffectiveEpimorphism f)
    (c : simplicialJoin CechNerveIndex.{u} (Δ[0] : SSet.{u}) ⟶ X)
    (hc : simplicialJoinInl _ _ ≫ c = W)
    (hRow : IsColimitDiagram
      (simplicialJoinBifunctor.map (emptyRowInclusion.{u} ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c)) :
    ∃ d : simplicialJoin SemiSimplexCoskeletal.SimplexIndex.{u} (Δ[0] : SSet.{u}) ⟶ X,
      simplicialJoinInl _ _ ≫ d = nerveMap (liftedOp.{u} diagonal) ≫ W ∧
      IsColimitDiagram d ∧ simplicialJoinInr _ _ ≫ d = simplicialJoinInr _ _ ≫ c := by
  let v := nerveMap (liftedOp.{u} diagonal)
  refine ⟨simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c, ?_, ?_, ?_⟩
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hc]
  · exact (isColimitDiagram_iff_cechDiagonal W hW c hc).1 ((isColimitDiagram_iff_emptyRow c).2 hRow)
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
