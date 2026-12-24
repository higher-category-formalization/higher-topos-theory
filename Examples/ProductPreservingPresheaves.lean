module

import HigherToposTheory.Chapter1.OppositeTerminal
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.ProductPreservingLocalization
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import all Examples.KappaSmallColimits

/-!
Examples for HTT Definition 5.5.8.8 and Proposition 5.5.8.10.

1. A presheaf in `P_Σ(C)` carries an initial object of `C` to a contractible space. This is the
   case of the empty product.
2. So the constant presheaf at the empty space is not in `P_Σ(C)`, if `C` has an initial object.
3. The point `Δ[0]` has finite coproducts. The localization of Proposition 5.5.8.10 (1) exists for
   it, and `P_Σ(Δ⁰)` is a proper full subcategory of the presheaves.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace ProductPreservingPresheavesExamples

noncomputable section

/-- A constant cone over the empty diagram is a limit cone exactly when its value is final. -/
theorem isLimitDiagram_const_iff {K X : SSet.{u}} (hK : Limits.IsInitial K) (x : X _⦋0⦌) :
    IsLimitDiagram (SSet.const x : simplicialLeftCone K ⟶ X) ↔ IsFinal X x := by
  have hop : Limits.IsInitial K.op := hK.isInitialObj opEquivalence.functor
  refine (isLimitDiagram_iff_isColimitDiagram_opposite _).trans
    ((isColimitDiagram_iff_isInitial_of_isInitial hop _).trans ?_)
  have hx : SSet.yonedaEquiv (HigherToposTheory.simplicialJoinInr K.op Δ[0] ≫
      oppositeLimitConeDiagram (SSet.const x : simplicialLeftCone K ⟶ X)) =
        opObjEquiv.symm x := by
    have h : opFunctor.map (SSet.const x : simplicialLeftCone K ⟶ X) =
        SSet.const (opObjEquiv.symm x) := by
      ext n z
      change opObjEquiv.symm ((SSet.const x : simplicialLeftCone K ⟶ X).app n (opObjEquiv z)) = _
      simp only [SSet.const_app]
      rfl
    rw [oppositeLimitConeDiagram, h, SSet.comp_const]
    exact (congrArg SSet.yonedaEquiv (SSet.comp_const
      (HigherToposTheory.simplicialJoinInr K.op Δ[0]) (opObjEquiv.symm x))).trans
        (SSet.yonedaEquiv_const _)
  rw [hx]
  exact (isFinal_iff_isInitial_op x).symm

/-- A presheaf which preserves finite products carries an initial object of `C`, which is a final
object of `Cᵒᵖ`, to a final object of the ∞-category of spaces. -/
theorem isFinal_app_of_isFinal {X : SSet.{u + 1}} {F : X ⟶ spaces.{u}}
    (hF : PreservesFiniteProductCones F) {c : X _⦋0⦌} (hc : IsFinal X c) :
    IsFinal spaces.{u} (F.app (op ⦋0⦌) c) := by
  have h := hF PEmpty (SSet.const c)
    ((isLimitDiagram_const_iff isInitialNerveDiscretePEmpty _).2 hc)
  rw [SSet.const_comp] at h
  exact (isLimitDiagram_const_iff isInitialNerveDiscretePEmpty _).1 h

/-- Every vertex of the terminal simplicial set is final. -/
theorem isFinal_of_isTerminal {X : SSet.{u}} (hX : Limits.IsTerminal X) (x : X _⦋0⦌) :
    IsFinal X x := fun _ _ _ ↦ ⟨hX.from _, hX.hom_ext _ _⟩

/-- The constant presheaf at the empty space does not preserve the empty product. -/
theorem not_preservesFiniteProductCones_const_empty {X : SSet.{u + 1}} {c : X _⦋0⦌}
    (hc : IsFinal X c) : ¬ PreservesFiniteProductCones
      (SSet.const (spaces.ofKan (discreteKan PEmpty.{u + 1})) : X ⟶ spaces.{u}) := fun h ↦ by
  obtain ⟨x⟩ := nonempty_vertex_of_isFinal_spaces (isFinal_app_of_isFinal h hc)
  exact x.elim

/-- For the point, the inclusion of `P_Σ(Δ⁰)` has an accessible left adjoint, but `P_Σ(Δ⁰)` does
not contain every presheaf. -/
example : (∃ L : printedPresheaves (Δ[0] : SSet.{u}) ⟶
      (productPreservingPresheaves Δ[0] : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (productPreservingPresheaves Δ[0]).ι ∧
        IsKappaContinuousOfSize (L ≫ (productPreservingPresheaves Δ[0]).ι) Cardinal.aleph0.{u}) ∧
    productPreservingPresheaves (Δ[0] : SSet.{u}) ≠ ⊤ := by
  refine ⟨exists_accessibleLocalization_productPreservingPresheaves
    (KappaSmallColimitsExamples.admitsKappaSmallCoproducts_deltaZero _), fun h ↦ ?_⟩
  let F : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}).op ⟶ spaces.{u} :=
    SSet.const (spaces.ofKan (discreteKan PEmpty.{u + 1}))
  have hF := (mem_fullSubcategory_obj_zero (productPreservingPresheafObjects (Δ[0] : SSet.{u}))
    (functionSpaceVertexEquiv _ _ F)).1 (by rw [← productPreservingPresheaves, h]; trivial)
  have hT : Limits.IsTerminal ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}).op) :=
    (isTerminalOpOfIsTerminal stdSimplex.isTerminalObj₀).isTerminalObj SSet.uliftFunctor
  exact not_preservesFiniteProductCones_const_empty
    (isFinal_of_isTerminal hT ((hT.from Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    ((productPreservingPresheafObjects_mk F).1 hF)

end

end ProductPreservingPresheavesExamples
