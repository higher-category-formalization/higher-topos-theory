module

import all Examples.ColimitTransformations
import all Examples.QuasicategoryAdjunction
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import LeanFormalizations.Quasicategories.KappaLeftExactFinalVertices

/-! Witnesses for HTT Remarks 6.2.3.6 and 6.2.3.8.

- In any quasicategory with the hypotheses of Remark 6.2.3.8, the square `(i, j) ↦ g(j)` over an
  arbitrary edge `g : s → t` exhibits the identity of `s` as the base change of the identity of
  `t` along `g`, and the theorem applies to it.
- The terminal quasicategory meets those hypotheses: it has universal colimits of every shape,
  and every diagram in it has a colimit.
- The identity functor of `Δ¹` (in `SSet.{2}`) has itself as a right adjoint. It is left exact
  (`IsLeftExact`, as an isomorphism) and left exact at every object, so both forms of Remark
  6.2.3.6 apply to it. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples

noncomputable section

/-- The square `(i, j) ↦ g(j)` over an edge `g` of a quasicategory is a pullback square: its
transpose is the degenerate edge of `Fun(Δ¹, C)` at `g`. -/
private theorem isPullbackSquare_snd_comp {C : SSet.{u}} [C.Quasicategory]
    (g : (Δ[1] : SSet.{u}) ⟶ C) : IsPullbackSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ g) := by
  have : SSet.InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  rw [← uncurry_curry (snd _ _ ≫ g), ← isCartesianEdge_arrowTarget_iff_isPullbackSquare,
    ← isCartesianEdge_arrowTranspose_iff, arrowTranspose, uncurry_curry, braiding_hom_snd_assoc]
  have hc : curry (fst (Δ[1] : SSet.{u}) Δ[1] ≫ g) =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
        curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ g) := by
    rw [← curry_natural_left, whiskerLeft_fst_assoc]
  rw [hc, ← SSet.yonedaEquiv.symm_apply_apply (curry (fst _ _ ≫ g)), SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]
  exact isPCartesianEdge_const _ _

/-- **Base change of an identity along an arbitrary edge.** Let `g : s → t` be any edge of a
quasicategory `C` with the hypotheses of HTT Remark 6.2.3.8. In the pullback square
`(i, j) ↦ g(j)` the side `Δ¹ × {1}` is the identity of `t`, an effective epimorphism, and its base
change, the side `Δ¹ × {0}`, is the identity of `s`. -/
example {C : SSet.{0}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{0}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{0}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    (g : (Δ[1] : SSet.{0}) ⟶ C) :
    IsEffectiveEpimorphism (SSet.Edge.id (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
  have hside (i : Fin 2) :
      lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ snd _ _ ≫ g =
        SSet.yonedaEquiv.symm
          (SSet.Edge.id (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).edge := by
    rw [lift_snd_assoc, SSet.const_comp, yonedaEquiv_symm_id_edge]
  exact (isEffectiveEpimorphism_id _).baseChange_of_isPullbackSquare hU hColim
    (isPullbackSquare_snd_comp g) (hside 1) (hside 0)

/-- **The terminal quasicategory meets the hypotheses of HTT Remark 6.2.3.8.** Every pullback
square in `Δ⁰` exhibits its side `Δ¹ × {0}` as a base change of an effective epimorphism. -/
example (σ : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[0]) :
    IsEffectiveEpimorphism (SSet.Edge.id (σ.app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0))) := by
  have : (Δ[0] : SSet.{0}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
      ⟨innerFibrations.of_isIso _⟩
  have hσ : σ = snd _ _ ≫ (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hside (i : Fin 2) :
      lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ σ =
        SSet.yonedaEquiv.symm
          (SSet.Edge.id (σ.app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0))).edge :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  exact (isEffectiveEpimorphism_id _).baseChange_of_isPullbackSquare
    (hasUniversalColimitsOfShape_point _) exists_isInfinityColimit_point
    (hσ ▸ isPullbackSquare_snd_comp _) (hside 1) (hside 0)

/-- **HTT Remark 6.2.3.6 for the identity of `Δ¹`.** The identity functor of `Δ¹` is its own
right adjoint (`intervalIdentityAdjunction` of `Examples/QuasicategoryAdjunction`) and is left
exact at every object, so it carries the effective epimorphism `id₀` to an effective
epimorphism. -/
example : IsEffectiveEpimorphism
    ((SSet.Edge.id (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{2}) _⦋0⦌)).map (𝟙 _)) := by
  have hAdj := QuasicategoryAdjunctionExamples.intervalIdentityAdjunction
  obtain ⟨M, -, -⟩ := QuasicategoryAdjunctionExamples.intervalIdentityAdjunction
  have : (Δ[1] : SSet.{2}).Quasicategory := M.sourceQuasicategory
  have hlex (z : (Δ[1] : SSet.{2}) _⦋0⦌) : IsLeftExactAt (𝟙 (Δ[1] : SSet.{2})) z :=
    fun q hq _ ↦ by rwa [Category.comp_id]
  exact hAdj.isEffectiveEpimorphism_map_of_isLeftExactAt (hlex _) (hlex _)
    (isEffectiveEpimorphism_id _)

/-- **HTT Remark 6.2.3.6, `IsLeftExact` form, for the identity of `Δ¹`.** The identity functor is
an isomorphism, hence left exact (`isKappaLeftExact_of_isIso` of the shared library, through
`isKappaLeftExact_iff_shared`), and it is its own right adjoint. -/
example : IsEffectiveEpimorphism
    ((SSet.Edge.id (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{2}) _⦋0⦌)).map (𝟙 _)) := by
  have hAdj := QuasicategoryAdjunctionExamples.intervalIdentityAdjunction
  obtain ⟨M, -, -⟩ := QuasicategoryAdjunctionExamples.intervalIdentityAdjunction
  have : (Δ[1] : SSet.{2}).Quasicategory := M.sourceQuasicategory
  have hF : IsLeftExact (𝟙 (Δ[1] : SSet.{2})) :=
    (isKappaLeftExact_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isKappaLeftExact_of_isIso Cardinal.isRegular_aleph0 _)
  exact hAdj.isEffectiveEpimorphism_map hF (isEffectiveEpimorphism_id _)

end

end HigherToposTheory.Examples
