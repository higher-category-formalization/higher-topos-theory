module

import HigherToposTheory.Chapter7.EtaleSchemeComponents
import HigherToposTheory.Chapter7.EtaleConnectedCovers

/-! The fold of two identity étale charts over `Spec ℤ` on actual connected components. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherToposTheory.EtaleSchemeComponents
open scoped Topology

namespace HigherToposTheory.Examples.EtaleSchemeComponents

noncomputable section

private abbrev base : Scheme := Spec (.of ℤ)

private abbrev charts (_ : Bool) : base.Etale := Scheme.Etale.mk (𝟙 base)

private def fold : ∐ charts ⟶ Scheme.Etale.mk (𝟙 base) :=
  Sigma.desc fun _ ↦ 𝟙 _

private def pointComponent : ConnectedComponents base :=
  ConnectedComponents.mk (Classical.choice (inferInstanceAs (Nonempty (PrimeSpectrum ℤ))))

/-- The two copies of the component of the generic point are distinct. -/
theorem components_distinct :
    coproductEquiv charts ⟨false, pointComponent⟩ ≠ coproductEquiv charts ⟨true, pointComponent⟩ :=
  fun h ↦ Bool.noConfusion (congrArg Sigma.fst ((coproductEquiv charts).injective h))

set_option backward.isDefEq.respectTransparency false in
/-- The actual fold sends both copies to the same component by the original inclusions. -/
theorem fold_components (b : Bool) :
    (components base).map fold (coproductEquiv charts ⟨b, pointComponent⟩) = pointComponent := by
  rw [coproductEquiv_apply]
  have h := ((components base).map_comp (Sigma.ι charts b) fold).symm.trans
    (((components base).congr_map (Sigma.ι_comp_desc (fun _ ↦ 𝟙 _) b)).trans
      ((components base).map_id _))
  exact ConcreteCategory.congr_hom h pointComponent

set_option backward.isDefEq.respectTransparency false in
/-- The actual identity étale object over `Spec ℤ` has a connected cover obtained
from its open connected components. -/
theorem identity_hasConnectedCover : HasConnectedCover (Scheme.Etale.mk (𝟙 base)) := by
  let : PreirreducibleSpace base := inferInstanceAs (PreirreducibleSpace (PrimeSpectrum ℤ))
  have h : LocallyConnectedSpace base := locallyConnectedSpace_iff_subsets_isOpen_isConnected.2
    (fun x _V hV ↦ by
      obtain ⟨W, hWV, hW, hx⟩ := mem_nhds_iff.1 hV
      exact ⟨W, hWV, hW, hx,
        IsIrreducible.isConnected ⟨⟨x, hx⟩,
          (PreirreducibleSpace.isPreirreducible_univ (X := ↥base)).open_subset hW (Set.subset_univ _)⟩⟩)
  exact @hasConnectedCover_of_locallyConnected _ (Scheme.Etale.mk (𝟙 base)) h

end

end HigherToposTheory.Examples.EtaleSchemeComponents
