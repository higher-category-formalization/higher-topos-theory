module

public import HigherToposTheory.Chapter7.HypercoverMappingFunctor
import all HigherToposTheory.Chapter7.HypercoverMappingFunctor
public import HigherToposTheory.Chapter7.ToposShape.RepresentableProSpaces
public import HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.LocallySmallYoneda
public import HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
public import HigherToposTheory.Chapter5.SmallProjectiveObjects
import HigherToposTheory.Chapter5.GeneratedLocalSmallness
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PrintedYonedaMapping
import HigherToposTheory.Chapter7.TensoringCorepresentedAdjunction
import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter6.GeometricMorphismsNotSmall
import HigherToposTheory.Chapter6.FilteredToposCartesianSections.ToposExactness
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.ToposShape.Accessibility
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# The pro-space presented by the bounded split hypercovers

The opposite of the original restriction indexes the locally small Yoneda
diagram. Its pointwise colimit is accessible and left exact, and hence defines a
pro-space in the sense of HTT Definition 7.1.6.1.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_op)
open HigherToposTheory.HypercoverIndex HigherToposTheory.CoherentHypercoverIndex
open HigherToposTheory.DerivedHypercoverColimit
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

/-- The apex of a small filtered colimit of functors representing pro-spaces still
represents a pro-space. The small set of stages admits a common regular accessibility rank. -/
public theorem isProSpace_colimitApex {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (hI : IsKappaFiltered I Cardinal.aleph0.{u})
    (q : simplicialRightCone I ⟶ (ihom spaces.{u}).obj spaces.{u})
    (hq : IsColimitDiagram q)
    (hStage : ∀ i : I _⦋0⦌, IsProSpace ((functionSpaceVertexEquiv _ _).symm
      ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) i))) :
    IsProSpace ((functionSpaceVertexEquiv _ _).symm (colimitConeApex q)) := by
  have hEval := (isColimitDiagram_functorSpaces_iff q).1 hq
  have hFin := admitsFiniteColimits_op_spaces
  refine ⟨(isLeftExact_iff_preservesFiniteLimitDiagrams hFin _).2 ?_, ?_⟩
  · intro K _ c hc
    exact hI.isLimitDiagram_comp_of_pointwise_colimitDiagram
      (hasCardinalLT_of_finite _ _ le_rfl) c q (fun x ↦ hEval (c.app (op ⦋0⦌) x))
      (fun i ↦ (isLeftExact_iff_preservesFiniteLimitDiagrams hFin _).1
        (hStage i).isLeftExact K c hc)
  · let : Small.{u} (I _⦋0⦌) := ‹FunctorToTypes.Small.{u} I› (op ⦋0⦌)
    let rank (i : I _⦋0⦌) := (hStage i).isAccessible.choose
    let μ := max Cardinal.aleph0.{u} (⨆ i : Shrink.{u} (I _⦋0⦌), rank ((equivShrink _).symm i))
    let κ := Order.succ μ
    have hκ : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
    have hle (i : I _⦋0⦌) : rank i ≤ κ := by
      have hi := le_ciSup (f := fun j : Shrink.{u} (I _⦋0⦌) ↦ rank ((equivShrink _).symm j))
        Cardinal.bddAbove_of_small (equivShrink.{u} (I _⦋0⦌) i)
      rw [Equiv.symm_apply_apply] at hi
      exact hi.trans ((le_max_right _ _).trans (Order.le_succ _))
    refine ⟨κ, inferInstance, inferInstance, hκ, fun _ d ↦ admitsSmallColimits_spaces d, ?_⟩
    intro K _ hK c hc
    exact isColimitDiagram_comp_of_pointwise c q (fun x ↦ hEval (c.app (op ⦋0⦌) x))
      (fun i ↦ (FilteredToposCartesianSections.isKappaContinuousOfSize_of_le
        (hStage i).isAccessible.choose_spec hκ (hle i)).preserves_colimit hK c hc)

end
end HigherToposTheory.ToposShape

namespace HigherToposTheory.HypercoverInitiality

noncomputable section

open ToposShape

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

/-- The mapping functor presented by the actual bounded split hypercover diagram is
accessible and left exact. -/
public theorem isProSpace_boundedMappingFunctor : IsProSpace (boundedMappingFunctor J X) := by
  have hIdx : IsKappaFiltered (BoundedMappingIndex J X) Cardinal.aleph0.{u} := by
    exact (isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff _ _).2
        ((isKappaFiltered_iff_shared _ _).1 (smallBoundedIndex_op_filtered (ObjectClass.split J X))))
  refine isProSpace_colimitApex hIdx _ (isColimitDiagram_boundedMappingCone J X) (fun i ↦ ?_)
  rw [boundedMappingCone_base]
  exact isProSpace_of_corepresentedInSmallSpaces (boundedCorepresentables_corepresented J X i)

/-- The Book pro-space given by the small cofiltered diagram of bounded split hypercovers. -/
public def boundedProVertex : proSpaces.{u} _⦋0⦌ :=
  proVertex (boundedMappingFunctor J X) (isProSpace_boundedMappingFunctor J X)

/-- The actual pro-space vertex has the original mapping colimit as its underlying functor. -/
public theorem boundedProVertex_functor :
    (opObjEquiv (boundedProVertex J X)).val = colimitConeApex (boundedMappingCone J X) := by
  unfold boundedProVertex proVertex
  rw [Equiv.apply_symm_apply, proSpaceFunctorVertex_val, boundedMappingFunctor,
    Equiv.apply_symm_apply]

end
end HigherToposTheory.HypercoverInitiality
