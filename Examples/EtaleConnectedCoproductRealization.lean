module

import HigherToposTheory.Chapter7.EtaleConnectedCoproductRealization
import all Examples.ConnectedAffineEtaleBasis

/-! Read back the actual fold from two copies of a proper connected chart over `Spec ℤ`. -/

open AlgebraicGeometry CategoryTheory Limits

namespace HigherToposTheory.Examples.EtaleConnectedCoproductRealization

open HigherToposTheory.EtaleSchemeComponents HigherToposTheory.SmallEtaleLimitSite
open HigherToposTheory.Examples.ConnectedAffineEtaleBasis

noncomputable section

private def chartPair (U : Site base) : FormalCoproduct (Site base) := ⟨Bool, fun _ ↦ U⟩
private abbrev terminalChart := (FormalCoproduct.incl (Site base)).obj (⊤_ (Site base))

private def actualFold (U : Site base) :
    (realize base).obj (chartPair U) ⟶ (realize base).obj terminalChart :=
  Sigma.desc fun _ ↦ (inclusion base).map (terminal.from U) ≫
    Sigma.ι (fun _ : PUnit ↦ (inclusion base).obj (⊤_ (Site base))) PUnit.unit

private def fold (U : Site base) : chartPair U ⟶ terminalChart :=
  ⟨fun _ ↦ PUnit.unit, fun _ ↦ terminal.from U⟩

set_option backward.isDefEq.respectTransparency false in
private theorem readbackFold (U : Site base) (h : connectedAffine base U) :
    (realizeHomEquiv (B := terminalChart) base (A := chartPair U)
      (fun _ ↦ h.2)).symm (actualFold U) = fold U := by
  apply (realizeHomEquiv base (fun _ ↦ h.2)).injective
  rw [Equiv.apply_symm_apply, realizeHomEquiv_apply]
  apply Sigma.hom_ext
  intro i
  rw [actualFold, Sigma.ι_comp_desc, realize_map_chart]
  rfl

/-- The proper chart meeting the generic point and missing `(2)` admits an actual fold.
The recovered formal map sends both labeled summands to the sole target chart
and restricts to the original structure arrow on each. -/
theorem movingFold :
    ∃ (A : base.AffineEtale)
      (f : (inclusion base).obj ((affineInclusion base).obj A) ⟶ openObject)
      (h : connectedAffine base ((affineInclusion base).obj A)),
      genericPrime ∈ Set.range (f.left ≫ twoOpen.ι) ∧
      primeTwo ∉ Set.range (f.left ≫ twoOpen.ι) ∧
        (realizeHomEquiv (B := terminalChart) base
          (A := chartPair ((affineInclusion base).obj A)) (fun _ ↦ h.2)).symm
          (actualFold ((affineInclusion base).obj A)) = fold ((affineInclusion base).obj A) := by
  obtain ⟨A, f, h, hgen, htwo⟩ := exists_movingConnectedChart
  exact ⟨A, f, h, hgen, htwo, readbackFold _ h⟩

end

end HigherToposTheory.Examples.EtaleConnectedCoproductRealization
