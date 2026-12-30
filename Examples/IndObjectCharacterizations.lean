module

import HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter5.IndObjectCharacterizations

/-!
Concrete witnesses exercising HTT Corollary 5.3.5.4 (`isIndObject_iff_exists_filteredYonedaColimit`,
`isIndObject_iff_exists_filteredYonedaColimit_small`, `isIndObject_iff_preservesKappaSmallLimits`):

1. Non-discrete witness on `Δ[1]` at both `κ = ℵ₀` and `κ = ℵ₁`: distinct representables
   `printedYonedaVertex v₀` and `printedYonedaVertex v₁` (`v₀ ≠ v₁`) arise as `κ`-filtered
   colimits of representables in `P(Δ[1])`.
2. Limit-preservation characterization `(2) ↔ (3)` on the `ℵ₀`-closed quasicategory `Δ[0]`.
-/

open CategoryTheory Limits Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.IndObjectCharacterizations

noncomputable section

private def vZero : (Δ[1] : SSet.{0}) _⦋0⦌ :=
  (SSet.stdSimplex.obj₀Equiv.{0}).symm (0 : Fin 2)

private def vOne : (Δ[1] : SSet.{0}) _⦋0⦌ :=
  (SSet.stdSimplex.obj₀Equiv.{0}).symm (1 : Fin 2)

/-- Non-discrete witness on `Δ[1]` at `κ = ℵ₁`: distinct representables `j(0)` and `j(1)` both
arise as `ℵ₁`-filtered colimits of representables in `P(Δ[1])`. -/
example :
    vZero ≠ vOne ∧
      (∃ (I : SSet.{0}) (p : I ⟶ (Δ[1] : SSet.{0}))
          (c : simplicialRightCone ((SSet.uliftFunctor.{1, 0}).obj I) ⟶
            printedPresheaves (Δ[1] : SSet.{0})),
        IsKappaFiltered I (Cardinal.aleph.{0} 1) ∧
        simplicialRightConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj I) ≫ c =
          (SSet.uliftFunctor.{1, 0}).map p ≫ printedYonedaEmbedding (Δ[1] : SSet.{0}) ∧
        IsColimitDiagram c ∧
        SSet.yonedaEquiv
          (simplicialRightConePoint.app ((SSet.uliftFunctor.{1, 0}).obj I) ≫ c) =
          printedYonedaVertex vZero) ∧
      (∃ (I : SSet.{0}) (p : I ⟶ (Δ[1] : SSet.{0}))
          (c : simplicialRightCone ((SSet.uliftFunctor.{1, 0}).obj I) ⟶
            printedPresheaves (Δ[1] : SSet.{0})),
        IsKappaFiltered I (Cardinal.aleph.{0} 1) ∧
        simplicialRightConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj I) ≫ c =
          (SSet.uliftFunctor.{1, 0}).map p ≫ printedYonedaEmbedding (Δ[1] : SSet.{0}) ∧
        IsColimitDiagram c ∧
        SSet.yonedaEquiv
          (simplicialRightConePoint.app ((SSet.uliftFunctor.{1, 0}).obj I) ≫ c) =
          printedYonedaVertex vOne) := by
  have hReg : (Cardinal.aleph.{0} 1).IsRegular := Cardinal.isRegular_aleph_one
  refine ⟨fun h ↦ by
      have h' := congrArg (SSet.stdSimplex.obj₀Equiv.{0}) h
      rw [vZero, vOne, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
      exact absurd h' (by decide),
    (isIndObject_iff_exists_filteredYonedaColimit hReg (printedYonedaVertex vZero)).1
      (isIndObject_printedYonedaVertex hReg vZero),
    (isIndObject_iff_exists_filteredYonedaColimit hReg (printedYonedaVertex vOne)).1
      (isIndObject_printedYonedaVertex hReg vOne)⟩

private def ptVertex : (Δ[0] : SSet.{0}) _⦋0⦌ :=
  (SSet.stdSimplex.obj₀Equiv.{0}).symm (0 : Fin 1)

private theorem isKappaClosed_point (κ : Cardinal.{0}) (hκ : κ.IsRegular) :
    IsKappaClosed (Δ[0] : SSet.{0}) κ where
  quasicategory := inferInstance
  isRegular := hκ
  exists_colimit {K} _ p := by
    let f : simplicialRightCone K ⟶ (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀.from _
    have hf : simplicialRightConeDiagram.app K ≫ f = p := stdSimplex.isTerminalObj₀.hom_ext _ _
    let v : (simplicialUndercategory p) _⦋0⦌ := (simplicialUndercategoryVertexEquiv p).symm ⟨f, hf⟩
    have hTerm : IsTerminal (simplicialUndercategory p) := by
      refine IsTerminal.ofUniqueHom (fun Z ↦
          (simplicialUndercategoryHomEquiv p Z).symm
            ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
        (fun Z g ↦ ?_)
      apply (simplicialUndercategoryHomEquiv p Z).injective
      apply Subtype.ext
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hInit : IsInitial (simplicialUndercategory p) v := by
      let : SSet.opFunctor.{0}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
      have hTermOp : IsTerminal (simplicialUndercategory p).op :=
        hTerm.isTerminalObj SSet.opFunctor
      intro n σ _
      exact ⟨hTermOp.from _, hTermOp.hom_ext _ _⟩
    exact ⟨v, hInit⟩

/-- HTT Corollary 5.3.5.4 `(2) ↔ (3)` on `Δ[0]`: the representable presheaf on `Δ[0]` preserves
all finite limits in `spaces.{0}`. -/
example :
    ∀ ⦃K : SSet.{1}⦄, HasCardinalLT K.N Cardinal.aleph0.{0} →
      ∀ ⦃q : simplicialLeftCone K ⟶ (SSet.uliftFunctor.{1, 0}).obj (Δ[0] : SSet.{0}).op⦄,
        IsLimitDiagram q →
          IsLimitDiagram (q ≫ printedPresheafMap (Δ[0] : SSet.{0}) (printedYonedaVertex ptVertex)) :=
  (isIndObject_iff_preservesKappaSmallLimits
    (isKappaClosed_point Cardinal.aleph0.{0} Cardinal.isRegular_aleph0)
    (printedYonedaVertex ptVertex)).1
    (isIndObject_printedYonedaVertex Cardinal.isRegular_aleph0 ptVertex)

end

end HigherToposTheory.Examples.IndObjectCharacterizations
