module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.LiftedStrictTransformationPrism
import all HigherToposTheory.Chapter7.HypercoverPointedSource.NativeTetrahedronEvaluation
import all HigherToposTheory.Chapter4.IdempotentCoherence

/-! Read the same strict side as a constant path directly in the enlarged
coherent nerve where the refinement tetrahedron squares are calculated. -/

open CategoryTheory EnrichedCategory Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem ordinaryCoherentTrianglePath_constant {D : SmallSimplicialCategory.{u}}
    (c : ComposableArrows (ForgetEnrichment SSet.{u} D) 2) :
    ∃ x, coherentNerveTrianglePath (D := D) (SSet.yonedaEquiv.symm (ordinaryChainSimplex c)) =
      SSet.const x := by
  let i : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨⟨0⟩⟩
  let j : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨⟨2⟩⟩
  let F := ordinaryChainSimplex c
  unfold coherentNerveTrianglePath
  change ∃ x, trianglePath ≫ F.map i j = SSet.const x
  have h : F.map i j = toUnit _ ≫ eHomEquiv SSet.{u} (c.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))) :=
    ordinaryChainSimplex_map c i j (by decide)
  rw [h, ← Category.assoc]
  have ht : trianglePath.{u} ≫ toUnit (i ⟶[SSet.{u}] j) =
      (SSet.const PUnit.unit : (Δ[1] : SSet.{u}) ⟶ 𝟙_ SSet.{u}) := by
    apply toUnit_unique
  rw [ht, SSet.const_comp]
  exact ⟨_, rfl⟩

/-- For a strict native triangle, the lifted-enrichment long-Hom path is
already constant before evaluating the associated tetrahedral square. -/
private theorem nativeNerveChart_trianglePath_constant
    (s : (Δ[2] : SSet.{u + 2}) ⟶ spaces.{u + 1}) (c : ComposableArrows KanCat.{u + 1} 2)
    (h : SSet.yonedaEquiv s = (ordinaryToSimplicialNerve KanCat.{u + 1}).app (op ⦋2⦌) c) :
    ∃ x, coherentNerveTrianglePath (D := liftedKan.{u}) (s ≫ nativeNerveChart.{u}) = SSet.const x := by
  have hs : s ≫ nativeNerveChart.{u} = SSet.yonedaEquiv.symm (ordinaryChainSimplex (c ⋙ G.{u + 1})) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, h, Equiv.apply_symm_apply]
    exact inverseEnrichmentLift_strict c
  rw [hs]
  exact ordinaryCoherentTrianglePath_constant _

end

end HigherToposTheory.HoyoisEquivalenceRecognition
