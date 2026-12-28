module

import HigherToposTheory.Chapter7.BoundedConnectedAffineHypercoverInitiality
import all HigherToposTheory.Chapter7.EtaleRealizedMatchingCovers
import all Examples.ConnectedAffineEtaleBasis

/-! A jointly selected strict refinement over `Spec ℤ`, tested on the proper open `D(2)`. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.BoundedConnectedAffineHypercoverInitiality

open ConnectedAffineEtaleBasis SmallEtaleLimitSite EtaleSchemeComponents
open HypercoverIndex HypercoverFiniteRefinement SplitHypercoverResolution.ChartRestricted
open StrictLocalLifting

noncomputable section

local instance : IsLocallyNoetherian base :=
  inferInstanceAs (IsLocallyNoetherian (Spec (.of ℤ)))

private def original : SplitEtaleIndex base :=
  let B := representableSSet (⊤_ (Site base))
  ofAugmentation (etaleSplitClass base) (toBase (connectedAffine base) B ≫ 𝟙 B)
    (isSplitHypercover_toBase (connectedAffine base) (topology base) _ StrictLocalAcyclic.id)

set_option backward.isDefEq.respectTransparency false in
/-- The actual decoded stage both computes geometric components and has a local
vertex whose augmentation, read through the original strict refinement,
lies over a chart hitting the generic point and missing the prime `(2)`. -/
theorem properOpenRefinement :
    ∃ (j : BoundedSplitHypercover.Index (topology base) (⊤_ (Site base)))
      (r : decode (etaleSplitClass base) j ⟶ original)
      (b : Site base)
      (x : (decode (etaleSplitClass base) j).obj.left.obj (op b) _⦋0⦌),
      IsIso ((splitComponentsToPresheaf base).app (decode (etaleSplitClass base) j)) ∧
        let g : b ⟶ ⊤_ (Site base) :=
          (original.obj.hom.app (op b)).app (op ⦋0⦌) ((r.hom.left.app (op b)).app (op ⦋0⦌) x)
        genericPrime ∈ Set.range (((inclusion base).map g ≫ (terminalIso base).hom).left) ∧
          primeTwo ∉ Set.range (((inclusion base).map g ≫ (terminalIso base).hom).left) := by
  obtain ⟨j, r, hj⟩ := exists_bounded_connectedAffine_refinement base original
  let a := decode (etaleSplitClass base) j
  obtain ⟨A, f, _, ⟨y, hy⟩, htwo⟩ := exists_movingConnectedChart
  let T := (affineInclusion base).obj A
  let initialBoundary : IsInitial (∂Δ[0] : SSet.{0}) :=
    SSet.boundary_zero.{0} ▸ SSet.Subcomplex.isInitialBot
  obtain ⟨S, hS, hl⟩ := original_boundary_lifts base a T 0 (initialBoundary.to _)
  obtain ⟨b, s, hs, z, hz⟩ := coveringSieve_hits_point base hS y
  obtain ⟨l, _⟩ := hl s hs
  let x := SSet.yonedaEquiv l
  refine ⟨j, r, b, x,
    isIso_splitComponentsToPresheaf_of_connectedAffine base a hj, ?_⟩
  let g : b ⟶ ⊤_ (Site base) :=
    (original.obj.hom.app (op b)).app (op ⦋0⦌) ((r.hom.left.app (op b)).app (op ⦋0⦌) x)
  have hmap : ((inclusion base).map g ≫ (terminalIso base).hom).left =
      ((inclusion base).map s).left ≫ f.left ≫ twoOpen.ι :=
    congrArg (·.left)
      ((MorphismProperty.Over.mkIdTerminal @AlgebraicGeometry.Etale.{0} base).hom_ext
        _ ((inclusion base).map s ≫ f ≫ MorphismProperty.Over.homMk twoOpen.ι (Category.comp_id _)))
  change genericPrime ∈ Set.range (((inclusion base).map g ≫ (terminalIso base).hom).left) ∧
    primeTwo ∉ Set.range (((inclusion base).map g ≫ (terminalIso base).hom).left)
  rw [hmap]
  refine ⟨⟨z, ?_⟩, fun ⟨w, hw⟩ ↦ htwo ⟨((inclusion base).map s).left w, hw⟩⟩
  change twoOpen.ι (f.left (((inclusion base).map s).left z)) = genericPrime
  rw [hz]
  exact hy

end

end HigherToposTheory.Examples.BoundedConnectedAffineHypercoverInitiality
