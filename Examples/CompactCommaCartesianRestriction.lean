module

public import Examples.CompactArrowPointComma
import HigherToposTheory.Chapter7.CompactCommaCartesianRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Moving restriction of a compact comma coproduct

Restrict the Cartesian sections in the compact comma over the slice at the
point to the vertex given by the empty space. The original coproduct of the
two sections remains a coproduct after this restriction.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.Examples.CompactArrowPointComma (Y U V F Pair)
open HigherToposTheory.SliceClassification (sliceOver sliceOne sliceProj)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactCommaCartesianRestriction

noncomputable section

/-- The nonterminal slice probe at the empty space over the point. -/
def movingProbe : (Δ[0] : SSet.{1}) ⟶ sliceOver U :=
  SSet.const (overcategoryVertex (spacesEdgeOfHom
    (discreteKanFunctor.map (TypeCat.ofHom (PEmpty.elim : PEmpty → Fin 1)))) : (sliceOver U) _⦋0⦌)

private theorem movingProbe_ne_final : movingProbe ≠ SSet.const (sliceOne U) := by
  intro h
  have h' := congrArg (fun i ↦ SSet.yonedaEquiv (i ≫ sliceProj U)) h
  have hVU : V = U := by
    unfold movingProbe sliceOne at h'
    simp only [SSet.const_comp, simplicialOvercategoryProjection_overcategoryVertex,
      SSet.yonedaEquiv_const] at h'
    exact h'
  have hT := congrArg (fun x : Y _⦋0⦌ ↦ (spaces.vertexEquiv x).obj _⦋0⦌) hVU
  change PEmpty = Fin 1 at hT
  exact (cast hT.symm (0 : Fin 1)).elim

private theorem isFinal_point : IsFinal (Δ[0] : SSet.{1}) (SSet.yonedaEquiv (𝟙 _)) := by
  intro n f _
  exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- The actual coproduct of the two Cartesian sections with different maps to `F`
is preserved by restriction at the empty-space vertex over `U`. -/
theorem moving_cartesian_section_binary_coproduct_restriction :
    let p := compactArrowPointCommaBase Y F
    let q := pullback.snd p (sliceProj U)
    let hq := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p (sliceProj U))
      (isCartesianFibration_compactArrowPointCommaBase isInfinityTopos_spaces F)
    let r := cartesianSectionsRestriction q hq movingProbe
    ∃ c : simplicialRightCone Pair ⟶ (cartesianSections q : SSet.{1}),
      movingProbe ≠ SSet.const (sliceOne U) ∧ IsColimitDiagram c ∧ IsColimitDiagram (c ≫ r) := by
  obtain ⟨_, _, c, _, _, _, _, hc⟩ :=
    CompactArrowPointComma.moving_cartesian_section_binary_coproduct
  let : Pair.Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct (ULift.{1} Bool)).symm
  exact ⟨c, movingProbe_ne_final, hc,
    preservesFiniteColimits_compactCommaCartesianSliceRestriction isInfinityTopos_spaces U F
      movingProbe _ isFinal_point Pair c hc⟩

end

end HigherToposTheory.Examples.CompactCommaCartesianRestriction
