module

import HigherToposTheory.Chapter6.EtaleParallelPairCommaIndex
import Mathlib.CategoryTheory.Limits.Types.Colimits

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.PointwiseKanExtension (linkProjection)
open scoped Simplicial

namespace HigherToposTheory.AugmentedParallelPair

private abbrev cut011 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 1
private abbrev cut001 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0

-- The two moving cuts are exactly the two degree-one summands of the cofinal family.
example :
    (commaFamily.{0} 2).obj ⟨⟨some 0⟩⟩ = commaOne cut011 ∧
    (commaFamily.{0} 2).obj ⟨⟨some 1⟩⟩ = commaOne cut001 := by
  exact ⟨congrArg commaOne (show cut 0 = cut011 by decide),
    congrArg commaOne (show cut 1 = cut001 by decide)⟩

-- The outer faces preserve one cut and collapse the other to different endpoints.
example :
    (commaTransition.{0} (SimplexCategory.δ 2)).obj (commaOne cut011) =
      commaOne (𝟙 ⦋1⦌) := by
  rw [commaTransition_one]
  exact congrArg commaOne (show SimplexCategory.δ 2 ≫ cut011 = 𝟙 _ by decide)

example :
    (commaTransition.{0} (SimplexCategory.δ 2)).obj (commaOne cut001) ⟶ commaZero 1 :=
  commaTransition_collapse _ _ 0 (by decide)

example :
    (commaTransition.{0} (SimplexCategory.δ 0)).obj (commaOne cut001) =
      commaOne (𝟙 ⦋1⦌) := by
  rw [commaTransition_one]
  exact congrArg commaOne (show SimplexCategory.δ 0 ≫ cut001 = 𝟙 _ by decide)

example :
    (commaTransition.{0} (SimplexCategory.δ 0)).obj (commaOne cut011) ⟶ commaZero 1 :=
  commaTransition_collapse _ _ 1 (by decide)

private theorem endpoints_ne : endpoint.{0} 0 ≠ endpoint 1 := by
  intro h
  have h' := congrArg (fun f : one.{0} ⟶ zero.{0} =>
    (WithInitial.down f.hom.unop.down.val).toOrderHom 0) h
  exact (by decide : (0 : Fin 2) ≠ 1) h'

example :
    (commaTransition_collapse.{0} (SimplexCategory.δ 2) cut001 0 (by decide)).left ≠
      (commaTransition_collapse.{0} (SimplexCategory.δ 0) cut011 1 (by decide)).left := by
  simp only [commaTransition_collapse_left]
  exact endpoints_ne

-- The same collapses project to distinct edges in the simplicial index.
example :
    ((commaLinkCollapse.{0} (SimplexCategory.δ 2) cut001 0 (by decide)).map
        (linkProjection (nerveMap positiveToSimplex.{0}) (nervePoint (endpointDegree.{0} 1)))).edge ≠
      ((commaLinkCollapse.{0} (SimplexCategory.δ 0) cut011 1 (by decide)).map
        (linkProjection (nerveMap positiveToSimplex.{0}) (nervePoint (endpointDegree.{0} 1)))).edge := by
  rw [commaLinkCollapse_projection, commaLinkCollapse_projection]
  intro h
  exact endpoints_ne (eq_of_heq (CategoryTheory.Functor.hcongr_hom h
    (homOfLE (by decide : (0 : Fin 2) ≤ 1))))

private abbrev ordinarySimplexDiagram :
    SimplicialObjectIn (nerve (AsSmall.{0} SimplexCategory)ᵒᵖ) :=
  (nerveOpIso (AsSmall.{0} SimplexCategory)).inv

-- Evaluation on the printed index keeps the two outer-face endpoint edges distinct.
example :
    ((positiveIndexCollapse.{0} (SimplexCategory.δ 2) cut001 0 (by decide)).map
        (colimitConeDiagram (positiveIndexCocone ordinarySimplexDiagram 1))).edge ≠
      ((positiveIndexCollapse.{0} (SimplexCategory.δ 0) cut011 1 (by decide)).map
        (colimitConeDiagram (positiveIndexCocone ordinarySimplexDiagram 1))).edge := by
  rw [positiveIndexCollapse_evaluation, positiveIndexCollapse_evaluation]
  have hmap : positiveIndexMap.{0} ≫ ordinarySimplexDiagram = nerveMap positiveToSimplex.{0} := by
    simp only [ordinarySimplexDiagram, positiveIndexMap_eq]
    exact (Category.assoc _ _ _).trans
      ((congrArg (nerveMap positiveToSimplex.{0} ≫ ·)
        (nerveOpIso (AsSmall.{0} SimplexCategory)).hom_inv_id).trans (Category.comp_id _))
  rw [hmap, nerveMap_app_mk₁, nerveMap_app_mk₁]
  intro h
  have he : positiveToSimplex.map (endpoint 0) = positiveToSimplex.map (endpoint 1) :=
    eq_of_heq (CategoryTheory.Functor.hcongr_hom h (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  have hv := congrArg (fun f => f.unop.down.toOrderHom 0) he
  exact (by decide : (0 : Fin 2) ≠ 1) hv

-- The inner face preserves both cuts, and the degeneracy sends the identity to 001.
example :
    (commaTransition.{0} (SimplexCategory.δ 1)).obj (commaOne cut011) =
      commaOne (𝟙 ⦋1⦌) ∧
    (commaTransition.{0} (SimplexCategory.δ 1)).obj (commaOne cut001) =
      commaOne (𝟙 ⦋1⦌) := by
  constructor <;> rw [commaTransition_one] <;> congr 1 <;> decide

example :
    (commaTransition.{0} (SimplexCategory.σ 0)).obj (commaOne (𝟙 ⦋1⦌)) =
      commaOne cut001 := by
  rw [commaTransition_one, Category.comp_id]

-- The Type-valued graph has one edge (the identity) and the two original vertices.
private noncomputable abbrev graph : PositiveIndex.{0} ⥤ Type := coyoneda.obj (op one)

private noncomputable abbrev graphExtension :
    CategoryTheory.Functor.LeftExtension positiveToSimplex graph :=
  CategoryTheory.Functor.LeftExtension.mk _
    (CategoryTheory.Functor.pointwiseLeftKanExtensionUnit positiveToSimplex graph)

private noncomputable def separator :
    Cocone (commaFamily.{0} 1 ⋙
      CostructuredArrow.proj positiveToSimplex (endpointDegree 1) ⋙ graph) :=
  Cocone.mk Bool (Discrete.natTrans fun ⟨⟨a⟩⟩ => match a with
    | none => TypeCat.ofHom fun f : one ⟶ zero =>
        decide ((WithInitial.down f.hom.unop.down.val).toOrderHom 0 = 1)
    | some _ => TypeCat.ofHom fun _ => false)

-- The two actual face transitions send the unique edge to different original vertices.
example :
    (commaOneLeg graphExtension cut001 ≫ extensionTransition graphExtension (SimplexCategory.δ 2))
        (𝟙 one) ≠
      (commaOneLeg graphExtension cut011 ≫ extensionTransition graphExtension (SimplexCategory.δ 0))
        (𝟙 one) := by
  rw [commaOneLeg_transition_const _ _ _ 0 (by decide),
    commaOneLeg_transition_const _ _ _ 1 (by decide)]
  let hc := isColimit_commaCoproductCocone graphExtension 1
    (CategoryTheory.Functor.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension
      positiveToSimplex graph (endpointDegree 1))
  have hfac := hc.fac separator (⟨⟨none⟩⟩ : Discrete (ULift (Option (Fin 1))))
  intro h
  have hl := congrArg (fun k => k (endpoint 0)) hfac
  have hr := congrArg (fun k => k (endpoint 1)) hfac
  change hc.desc separator (commaZeroLeg graphExtension 1 (endpoint 0)) = false at hl
  change hc.desc separator (commaZeroLeg graphExtension 1 (endpoint 1)) = true at hr
  change commaZeroLeg graphExtension 1 (endpoint 0) =
    commaZeroLeg graphExtension 1 (endpoint 1) at h
  rw [h, hr] at hl
  contradiction

-- Both inner-face composites are the same specified cut leg.
example :
    commaOneLeg graphExtension cut011 ≫ extensionTransition graphExtension (SimplexCategory.δ 1) =
      commaOneLeg graphExtension (𝟙 ⦋1⦌) ∧
    commaOneLeg graphExtension cut001 ≫ extensionTransition graphExtension (SimplexCategory.δ 1) =
      commaOneLeg graphExtension (𝟙 ⦋1⦌) := by
  constructor
  · rw [commaOneLeg_transition, show SimplexCategory.δ 1 ≫ cut011 = 𝟙 _ by decide]
  · rw [commaOneLeg_transition, show SimplexCategory.δ 1 ≫ cut001 = 𝟙 _ by decide]

example :
    commaOneLeg graphExtension (𝟙 ⦋1⦌) ≫
        extensionTransition graphExtension (SimplexCategory.σ 0) =
      commaOneLeg graphExtension cut001 := by
  rw [commaOneLeg_transition, Category.comp_id]

end HigherToposTheory.AugmentedParallelPair
