module

import HigherToposTheory.Chapter5.FiniteCoproductCocompletion
import all Examples.SiftedCocompletion

/-!
An example for HTT Remark 5.5.8.16 (3).

The ∞-category `P_Σ(Δ⁰)` adjoins all small colimits to the point, subject to the relations given by
finite coproducts. These relations cannot be dropped. The functor `Δ⁰ ⟶ 𝒮` with value the one-point
space carries the initial object of `Δ⁰` to an object which is not initial. So it does not extend to
a functor on `P_Σ(Δ⁰)` which preserves small colimits.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace FiniteCoproductCocompletionExamples

noncomputable section

/-- `P_Σ(Δ⁰)` does not freely adjoin the small colimits without relations. -/
theorem not_isFreeCocompletion_without_relations :
    ¬ IsFreeCocompletion smallShapes.{u, u + 1} ∅
      (productPreservingYoneda (Δ[0] : SSet.{u})) := by
  intro h
  let U := (SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u})
  let g₀ : U ⟶ spaces.{u} := SSet.const (spaces.ofKan onePointSpace)
  let : (productPreservingPresheaves (Δ[0] : SSet.{u}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hC := KappaSmallColimitsExamples.admitsKappaSmallCoproducts_deltaZero Cardinal.aleph0.{u}
  obtain ⟨g, hg, hgg⟩ := h.exists_extension (D := spaces.{u})
    (fun K hK d ↦ let : FunctorToTypes.Small.{u} K := hK
      exists_colimitDiagram_spaces d) (g := g₀) (fun _ _ h ↦ h.elim)
  have hU : Limits.IsTerminal U := stdSimplex.isTerminalObj₀.isTerminalObj SSet.uliftFunctor
  let q : simplicialJoin (nerve (Discrete PEmpty.{u + 2})) (Δ[0] : SSet.{u + 1}) ⟶ U := hU.from _
  have hq : IsColimitDiagram q :=
    (isColimitDiagram_iff_isInitial_of_isInitial isInitialNerveDiscretePEmpty _).2
      (SiftedCocompletionExamples.isInitial_of_isTerminal hU _)
  have h₁ : IsColimitDiagram (q ≫ productPreservingYoneda _ ≫ g) :=
    (preservesSmallColimits_iff_preservesFiniteCoproducts hC
      fun K hK ↦ @hg K (filteredOrRealizationShapes_le K hK).1).1 hg _ q hq
  have h₂ := (isColimitDiagram_comp_iff_of_areHomotopic hgg q).1 h₁
  have h₃ := (isColimitDiagram_iff_isInitial_of_isInitial isInitialNerveDiscretePEmpty _).1 h₂
  have h₄ : SSet.yonedaEquiv ((simplicialJoinInr (nerve (Discrete PEmpty.{u + 2})) Δ[0] ≫ q) ≫
      (SSet.const (spaces.ofKan onePointSpace) : U ⟶ spaces.{u})) = spaces.ofKan onePointSpace := by
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  exact SiftedCocompletionExamples.not_isInitial_onePointSpace (h₄ ▸ h₃)

/-- With the relations, the Yoneda embedding of the point has the universal property. -/
theorem isFreeCocompletion_point :
    IsFreeCocompletion smallShapes.{u, u + 1}
      (colimitDiagramsIndexedBy finiteDiscreteShapes ((SSet.uliftFunctor.{u + 1, u}).obj Δ[0]))
      (productPreservingYoneda (Δ[0] : SSet.{u})) :=
  isFreeCocompletion_productPreservingYoneda_finiteDiscreteShapes
    (KappaSmallColimitsExamples.admitsKappaSmallCoproducts_deltaZero Cardinal.aleph0.{u})

end

end FiniteCoproductCocompletionExamples
