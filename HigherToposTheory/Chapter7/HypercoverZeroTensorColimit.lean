module

public import HigherToposTheory.Chapter7.HypercoverIndex
public import HigherToposTheory.Chapter7.HypercoverZeroTensorLocalization
public import LeanFormalizations.Quasicategories.SimplicialComponentCategory
import Mathlib.CategoryTheory.Limits.Types.Colimits
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import all HigherToposTheory.Chapter7.HypercoverZeroTensorLocalization

/-!
# The unpointed zero-tensor colimit map

The ordinary diagram for [DHI Theorem 8.6(b)](https://doi.org/10.1017/S0305004103007175)
uses the opposite of the component category of the literal augmented mapping fibers.
Its legs into the localized Hom are the stage maps for the original augmentations.
Every colimit class has a representative on the bounded family of split hypercovers,
so this colimit of types belongs to the universe of the original site.
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HypercoverZeroTensor

open LocalModelStructure HypercoverIndex

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {H : ObjectClass J X}

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false

/-- The component of an actual refinement of the original augmentations. -/
def componentRefinement {a b : Index H} (r : a ⟶ b) : of.{u} a ⟶ of.{u} b :=
  homMk (vertexEquiv a b r)

private theorem componentRefinement_surjective (a b : Index H) :
    Function.Surjective (componentRefinement (a := a) (b := b)) :=
  (homMk_surjective a b).comp (vertexEquiv a b).surjective

/-- The zero-tensor diagram on original hypercovers and components of their strict
augmentation fibers. For the original split comparison, take `H = ObjectClass.split J X`. -/
@[expose] def zeroDiagram (H : ObjectClass J X) (F : Cᵒᵖ ⥤ SSet.{u}) :
    (ComponentCategory.{u} (Index H))ᵒᵖ ⥤ Type u :=
  (componentFunctor (forgetAugmentation (A := H))).op ⋙ yoneda.obj (of.{u} (zeroCotensor F))

/-- The transition of a class along an actual refinement is its strict restriction. -/
theorem zeroDiagram_map_refinement (F : Cᵒᵖ ⥤ SSet.{u}) {a b : Index H} (r : a ⟶ b)
    (c : ZeroClasses b.obj.left F) :
    (zeroDiagram H F).map (componentRefinement r).op c = restrict r.hom.left F c := by
  obtain ⟨v, rfl⟩ := π₀.mk_surjective c
  change (componentFunctor (forgetAugmentation (A := H))).map (componentRefinement r) ≫
    homMk (x := b.obj.left) (y := zeroCotensor F) v = _
  rw [componentRefinement, componentFunctor_map_homMk]
  change homMk (x := a.obj.left) (y := b.obj.left) ((inclusion a b).app _ (vertexEquiv a b r)) ≫
    homMk (x := b.obj.left) (y := zeroCotensor F) v = _
  rw [vertexEquiv_inclusion, homMk_comp, restrict, mapπ₀_mk]
  apply congrArg (π₀.mk (X := simplicialPresheafMappingSpace a.obj.left (zeroCotensor F)))
  rw [simplicialPresheafMappingVertexEquiv_apply]
  apply NatTrans.ext
  funext T
  ext n ⟨x, k⟩
  rfl

instance hasColimit_zeroDiagram (H : ObjectClass J X) (F : Cᵒᵖ ⥤ SSet.{u}) :
    HasColimit (zeroDiagram H F) := by
  let D := zeroDiagram H F
  let leg (j : BoundedSplitHypercover.Index J X) := op (of.{u} (decode H j))
  let g : (Σ j, D.obj (leg j)) → D.ColimitType := fun z => D.ιColimitType (leg z.1) z.2
  apply (Types.hasColimit_iff_small_colimitType D).2
  apply small_of_surjective (f := g)
  intro z
  obtain ⟨a, c, rfl⟩ := D.ιColimitType_jointly_surjective z
  let A : Index H := a.unop
  obtain ⟨j, ⟨r⟩⟩ := exists_bounded_refinement A
  let f : op (of.{u} A) ⟶ leg j := (componentRefinement r).op
  exact ⟨⟨j, D.map f c⟩, D.ιColimitType_map f c⟩

/-- The source of the unpointed DHI map on the original zero tensors. -/
abbrev OriginalZeroSource (H : ObjectClass J X) (K : SSet.{u}) :=
  colimit (zeroDiagram H (originalCoefficient K))

variable (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : let := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : let := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : let := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}))
    (fibrations (Cᵒᵖ ⥤ SSet.{u}))) (F : Cᵒᵖ ⥤ SSet.{u})

private def zeroCocone (H : ObjectClass J X) : Cocone (zeroDiagram H F) where
  pt := ZeroClasses (HypercoverFiniteRefinement.representableSSet X) (coefficientReplacement M dM F)
  ι :=
    { app a := TypeCat.ofHom ((coefficientTargetChart M hMcof hMw dM F _).symm ∘
        coefficientZeroStage M hMcof hMw dM F (H.isHypercover _ (show Index H from a.unop).property))
      naturality a b k := by
        let A : Index H := a.unop
        let B : Index H := b.unop
        obtain ⟨r, hr⟩ := componentRefinement_surjective B A k.unop
        have hk : (componentRefinement r).op = k := Quiver.Hom.unop_inj hr
        subst k
        apply ConcreteCategory.hom_ext
        intro c
        apply congrArg ((coefficientTargetChart M hMcof hMw dM F
          (HypercoverFiniteRefinement.representableSSet X)).symm)
        change coefficientZeroStage M hMcof hMw dM F (H.isHypercover _ B.property)
          ((zeroDiagram H F).map (componentRefinement r).op c) = _
        rw [zeroDiagram_map_refinement]
        exact coefficientZeroStage_refinement M hMcof hMw dM F (H.isHypercover _ A.property)
          (H.isHypercover _ B.property) r.hom.left (Over.w r.hom) c }

/-- The unpointed DHI map into the local Hom from the actual zero tensor of the representable. -/
def coefficientZeroComparison (H : ObjectClass J X) :
    colimit (zeroDiagram H F) → CoefficientZeroTarget M F (HypercoverFiniteRefinement.representableSSet X) :=
  fun c => coefficientTargetChart M hMcof hMw dM F _ (colimit.desc _ (zeroCocone M hMcof hMw dM F H) c)

/-- The colimit map restricts to the stage map of the original augmentation. -/
theorem coefficientZeroComparison_stage (a : Index H) (c : ZeroClasses a.obj.left F) :
    coefficientZeroComparison M hMcof hMw dM F H
      (colimit.ι (zeroDiagram H F) (op (of.{u} a)) c) =
      coefficientZeroStage M hMcof hMw dM F (H.isHypercover _ a.property) c := by
  let D := zeroDiagram H F
  let s := zeroCocone M hMcof hMw dM F H
  let E := coefficientTargetChart M hMcof hMw dM F (HypercoverFiniteRefinement.representableSSet X)
  change E ((colimit.ι D (op (of.{u} a)) ≫ colimit.desc D s) c) = _
  rw [colimit.ι_desc]
  exact E.apply_symm_apply _

/-- The colimit map is read back along the original augmentation by postcomposing the
actual tensor map with the same original fibrant replacement unit. -/
theorem coefficientZeroComparison_readback (a : Index H)
    (f : presheafTensor a.obj.left Δ[0] ⟶ F) :
    restrict a.obj.hom (coefficientReplacement M dM F)
      ((coefficientTargetChart M hMcof hMw dM F (HypercoverFiniteRefinement.representableSSet X)).symm
        (coefficientZeroComparison M hMcof hMw dM F H
          (colimit.ι (zeroDiagram H F) (op (of.{u} a)) (zeroTensorClass f)))) =
      zeroTensorClass (f ≫ coefficientUnit M dM F) := by
  rw [coefficientZeroComparison_stage]
  exact coefficientZeroStage_readback M hMcof hMw dM F (H.isHypercover _ a.property) f

/-- In the local Hom, the comparison on a strict tensor map is characterized by
composition with its original tensor augmentation. -/
theorem coefficientZeroComparison_localized_map (a : Index H)
    (f : presheafTensor a.obj.left Δ[0] ⟶ F) :
    let := M
    let Q := (weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q
    Q.map (presheafTensorMapLeft a.obj.hom Δ[0]) ≫
      coefficientZeroComparison M hMcof hMw dM F H
        (colimit.ι (zeroDiagram H F) (op (of.{u} a)) (zeroTensorClass f)) =
      Q.map f := by
  dsimp only
  rw [coefficientZeroComparison_stage]
  exact coefficientZeroStage_localized_map M hMcof hMw dM F (H.isHypercover _ a.property) f

variable (K : SSet.{u})

/-- The unpointed colimit comparison for the original constant coefficient. -/
def originalZeroComparison (H : ObjectClass J X) :
    OriginalZeroSource H K → OriginalZeroTarget M K (HypercoverFiniteRefinement.representableSSet X) :=
  coefficientZeroComparison M hMcof hMw dM (originalCoefficient K) H

/-- The colimit map restricts to the stage map of the original augmentation. -/
theorem originalZeroComparison_stage (a : Index H) (c : ZeroClasses a.obj.left (originalCoefficient K)) :
    originalZeroComparison M hMcof hMw dM K H
      (colimit.ι (zeroDiagram H (originalCoefficient K)) (op (of.{u} a)) c) =
      originalZeroStage M hMcof hMw dM K (H.isHypercover _ a.property) c :=
  coefficientZeroComparison_stage M hMcof hMw dM (originalCoefficient K) a c

/-- The original colimit comparison reads back the chosen replacement on the original tensor. -/
theorem originalZeroComparison_readback (a : Index H)
    (f : presheafTensor a.obj.left Δ[0] ⟶ originalCoefficient K) :
    restrict a.obj.hom (originalReplacement M dM K)
      ((targetChart M hMcof hMw dM K (HypercoverFiniteRefinement.representableSSet X)).symm
        (originalZeroComparison M hMcof hMw dM K H
          (colimit.ι (zeroDiagram H (originalCoefficient K)) (op (of.{u} a)) (zeroTensorClass f)))) =
      zeroTensorClass (f ≫ originalUnit M dM K) :=
  coefficientZeroComparison_readback M hMcof hMw dM (originalCoefficient K) a f

/-- The map on the colimit leg localizes the original strict tensor map after restriction. -/
theorem originalZeroComparison_localized_map (a : Index H)
    (f : presheafTensor a.obj.left Δ[0] ⟶ originalCoefficient K) :
    let := M
    let Q := (weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q
    Q.map (presheafTensorMapLeft a.obj.hom Δ[0]) ≫
      originalZeroComparison M hMcof hMw dM K H
        (colimit.ι (zeroDiagram H (originalCoefficient K)) (op (of.{u} a)) (zeroTensorClass f)) =
      Q.map f :=
  coefficientZeroComparison_localized_map M hMcof hMw dM (originalCoefficient K) a f

end

end HigherToposTheory.HypercoverZeroTensor
