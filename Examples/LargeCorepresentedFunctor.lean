module

import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.OrdinaryNerveRightMapping
import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter5.PrintedYonedaMapping

/-!
# Large-universe corepresented functor witnesses (HTT Remark 5.1.6.1)

[HTT Remark 5.1.6.1, printed p. 328](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=346)
observes that the corepresented functor `j_s = ev_s ∘ j` makes sense even when
the simplicial set `S` is not small in the reference universe `u`, provided we
replace `spaces.{u}` by the larger ∞-category `spaces.{u + 1}` of Kan complexes.

We record three witnesses:
1. A two-object full subcategory of `Type (u + 1)` on a singleton `PUnit.{u + 2}`
   and `Type u`. Its nerve lies in `SSet.{u + 1}` with only two vertices
   (`u`-small in degree 0), yet its right mapping space from the singleton to
   `Type u` is discrete on `Type u` and not even essentially `u`-small; its
   corepresented functor `j ≫ ev_s` is defined into `spaces.{u + 1}`.
2. Directly in the full ordinary category `Type (u + 1)`, the right mapping
   space from `PUnit.{u + 2}` to `Type u` is discrete on `Type u` and not
   essentially `u`-small, while its corepresented functor takes values in
   `spaces.{u + 2}`.
3. The inner horn `Λ[2, 1] : SSet.{u + 1}` is not a quasicategory, yet its
   corepresented functor `j ≫ ev_s` into `spaces.{u + 1}` is still defined and
   identified by `printedYonedaEmbedding_evaluation`.
-/

open CategoryTheory EnrichedCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u v

namespace LargeCorepresentedFunctorExamples

noncomputable section

private def discretePiZeroRetract {α : Type v} :
    π₀ ((Functor.const SimplexCategoryᵒᵖ).obj α) → α :=
  π₀.lift id fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq

private theorem discretePiZeroRetract_mk {α : Type v} (a : α) :
    discretePiZeroRetract (π₀.mk (X := (Functor.const SimplexCategoryᵒᵖ).obj α) a) = a :=
  rfl

private theorem not_isEssentiallySmallSpace_of_iso_const {X : SSet.{v}} {α : Type v}
    (e : X ≅ (Functor.const SimplexCategoryᵒᵖ).obj α) (hα : ¬ Small.{u} α) :
    ¬ IsEssentiallySmallSpace.{u} X := by
  rintro ⟨K, hSmall, _, f, hf⟩
  have hfe : simplicialGeometricWeakEquivalences (f ≫ e.hom) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ hf (MorphismProperty.of_isIso _ e.hom)
  have hIso : IsIso (π₀Functor.map (f ≫ e.hom)) :=
    simplicialGeometricWeakEquivalences_invertedBy_components (f ≫ e.hom) hfe
  have hBij : Function.Bijective (mapπ₀ (f ≫ e.hom)) := (isIso_iff_bijective _).1 hIso
  let g : K _⦋0⦌ → α := fun k ↦ discretePiZeroRetract (mapπ₀ (f ≫ e.hom) (π₀.mk k))
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨c, hc⟩ := hBij.2 (π₀.mk a)
    obtain ⟨k, rfl⟩ := π₀.mk_surjective c
    exact ⟨k, by dsimp only [g]; rw [hc, discretePiZeroRetract_mk]⟩
  have : Small.{u} (K _⦋0⦌) := hSmall (op ⦋0⦌)
  exact hα (small_of_surjective hg)

private structure TwoTypes : Type u where
  val : ULift.{u} Bool

private def twoObjectFamily (x : TwoTypes.{u}) : Type (u + 1) :=
  Bool.rec PUnit.{u + 2} (Type u) x.val.down

private local instance : Category.{u + 1} TwoTypes.{u} where
  Hom x y := twoObjectFamily.{u} x → twoObjectFamily.{u} y
  id _ := id
  comp f g := g ∘ f

private abbrev ptObj : TwoTypes.{u} := ⟨ULift.up false⟩
private abbrev univObj : TwoTypes.{u} := ⟨ULift.up true⟩

private def twoTypesHomEquiv :
    ULift.{u} (ptObj.{u} ⟶ univObj.{u}) ≃ Type u where
  toFun f := f.down PUnit.unit
  invFun T := ULift.up (fun _ ↦ T)
  left_inv f := by
    apply ULift.ext
    funext ⟨⟩
    rfl
  right_inv _ := rfl

private theorem not_small_twoTypesHom :
    ¬ Small.{u} (ULift.{u} (ptObj.{u} ⟶ univObj.{u})) := by
  rintro ⟨α, ⟨e⟩⟩
  exact not_small_type.{u, u} (Small.mk' (twoTypesHomEquiv.{u}.symm.trans e))

private theorem small_twoTypes_vertices :
    Small.{u} ((nerve TwoTypes.{u}) _⦋0⦌) :=
  small_of_injective (nerveEquiv (C := TwoTypes.{u})).injective

/-- Witness 1: `nerve TwoTypes.{u} : SSet.{u + 1}` has only two vertices (`u`-small),
yet its right mapping space from the singleton to `Type u` is discrete on `Type u`
and not even essentially `u`-small; its corepresented functor `j ≫ ev_s` into
`spaces.{u + 1}` is defined and identified with the fixed-source enriched Hom nerve. -/
example :
    Small.{u} ((nerve TwoTypes.{u}) _⦋0⦌) ∧
    ¬ IsEssentiallySmallSpace.{u}
        (ordinaryNerveRightMappingSpace (C := TwoTypes.{u}) ptObj univObj) ∧
    ((printedYonedaEmbedding.{u + 1} (nerve TwoTypes.{u}) ≫
          evalAtVertex (printedYonedaEvaluationVertex (nerveEquiv.symm ptObj.{u})) spaces.{u + 1} :
        SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve TwoTypes.{u}) ⟶ spaces.{u + 1}) =
      SSet.uliftFunctor.{u + 2, u + 1}.map
          (topologicalCoherentRealizationAdjunction.unit.app (nerve TwoTypes.{u})) ≫
        liftedSimplicialNerveMap (printedYonedaEvaluationLabel (nerveEquiv.symm ptObj.{u})) ∧
      ((printedYonedaEvaluationLabel (A := nerve TwoTypes.{u}) (nerveEquiv.symm ptObj.{u})).obj
          (printedYonedaObject (nerveEquiv.symm univObj.{u}))).obj =
        (printedYonedaObject (A := nerve TwoTypes.{u}) (nerveEquiv.symm ptObj.{u}) ⟶[SSet.{u + 1}]
          printedYonedaObject (nerveEquiv.symm univObj.{u}))) :=
  ⟨small_twoTypes_vertices.{u},
    not_isEssentiallySmallSpace_of_iso_const
      (ordinaryNerveRightMappingIso (C := TwoTypes.{u}) ptObj univObj)
      not_small_twoTypesHom.{u},
    ⟨printedYonedaEmbedding_evaluation.{u + 1} (A := nerve TwoTypes.{u}) (nerveEquiv.symm ptObj.{u}),
      printedYonedaEvaluationLabel_obj.{u + 1} (A := nerve TwoTypes.{u}) (nerveEquiv.symm ptObj.{u})
        (printedYonedaObject (nerveEquiv.symm univObj.{u}))⟩⟩

private def typeCategoryHomEquiv :
    ULift.{u + 2} ((PUnit.{u + 2} : Type (u + 1)) ⟶ (Type u : Type (u + 1))) ≃ Type u where
  toFun f := f.down PUnit.unit
  invFun T := ULift.up (↾fun _ ↦ T)
  left_inv f := by
    apply ULift.ext
    ext ⟨⟩
    rfl
  right_inv _ := rfl

private theorem not_small_typeCategoryHom :
    ¬ Small.{u} (ULift.{u + 2} ((PUnit.{u + 2} : Type (u + 1)) ⟶ (Type u : Type (u + 1)))) := by
  intro h
  exact not_small_type.{u, u} (small_of_injective typeCategoryHomEquiv.symm.injective)

/-- Witness 2: directly in the ordinary category `Type (u + 1)`, the right mapping
space from `PUnit.{u + 2}` to `Type u` is discrete on `Type u` and not essentially
`u`-small, while its corepresented functor takes values in `spaces.{u + 2}`. -/
example :
    ¬ IsEssentiallySmallSpace.{u}
        (ordinaryNerveRightMappingSpace (C := Type (u + 1)) PUnit.{u + 2} (Type u)) ∧
    (printedYonedaEmbedding.{u + 2} (nerve (Type (u + 1))) ≫
          evalAtVertex (printedYonedaEvaluationVertex (nerveEquiv.symm PUnit.{u + 2}))
            spaces.{u + 2} :
        SSet.uliftFunctor.{u + 3, u + 2}.obj (nerve (Type (u + 1))) ⟶ spaces.{u + 2}) =
      SSet.uliftFunctor.{u + 3, u + 2}.map
          (topologicalCoherentRealizationAdjunction.unit.app (nerve (Type (u + 1)))) ≫
        liftedSimplicialNerveMap
          (printedYonedaEvaluationLabel (nerveEquiv.symm PUnit.{u + 2})) :=
  ⟨not_isEssentiallySmallSpace_of_iso_const
      (ordinaryNerveRightMappingIso (C := Type (u + 1)) PUnit.{u + 2} (Type u))
      not_small_typeCategoryHom.{u},
    printedYonedaEmbedding_evaluation.{u + 2} (A := nerve (Type (u + 1)))
      (nerveEquiv.symm PUnit.{u + 2})⟩

/-- Witness 3: `printedYonedaEmbedding_evaluation` at `A : SSet.{u + 1}` requires
no quasicategory hypothesis on `A`, illustrated on the inner horn `Λ[2, 1]`. -/
example :
    ¬ (Λ[2, 1] : SSet.{u + 1}).Quasicategory ∧
    ∀ x : (Λ[2, 1] : SSet.{u + 1}) _⦋0⦌,
      (printedYonedaEmbedding.{u + 1} (Λ[2, 1] : SSet.{u + 1}) ≫
          evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u + 1} :
        SSet.uliftFunctor.{u + 2, u + 1}.obj (Λ[2, 1] : SSet.{u + 1}) ⟶ spaces.{u + 1}) =
      SSet.uliftFunctor.{u + 2, u + 1}.map
          (topologicalCoherentRealizationAdjunction.unit.app (Λ[2, 1] : SSet.{u + 1})) ≫
        liftedSimplicialNerveMap (printedYonedaEvaluationLabel x) :=
  ⟨not_quasicategory_horn_two_one.{u + 1}, fun x ↦ printedYonedaEmbedding_evaluation.{u + 1} x⟩

end

end LargeCorepresentedFunctorExamples
