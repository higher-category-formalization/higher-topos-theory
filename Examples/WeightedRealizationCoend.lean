module

import HigherToposTheory.Chapter1.CoherentRealization
import HigherToposTheory.Chapter2.WeightedRealizationCoend

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev weight := cosimplicialThickening.{2}

local instance : SSet.stdSimplex.{2}.HasPointwiseLeftKanExtension weight :=
  inferInstanceAs ((uliftYoneda.{2} : SimplexCategory ⥤ SSet.{2}).HasPointwiseLeftKanExtension
    cosimplicialThickening.{2})

private abbrev edge : (Δ[1] : SSet.{2}).obj (op ⦋1⦌) := SSet.yonedaEquiv (𝟙 _)

/-- The zero coface of the walking edge is vertex one. The coend relation
identifies its generator with the coface of the edge generator, and the
comparison sends it to the actual coherent Kan generator at that vertex. -/
example :
    weight.map (SimplexCategory.δ 0) ≫ WeightedRealization.ι weight Δ[1] edge ≫
      (WeightedRealization.isoKan weight).hom.app Δ[1] =
    (SSet.stdSimplex.{2}.leftKanExtensionUnit weight).app ⦋0⦌ ≫
      coherentRealization.{2}.map (SSet.stdSimplex.map (SimplexCategory.δ 0)) := by
  rw [WeightedRealization.relation_assoc, WeightedRealization.ι_isoKan_hom]
  rw [show (Δ[1] : SSet.{2}).map (SimplexCategory.δ 0).op edge =
      SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 0)) by
    rw [SSet.yonedaEquiv_naturality, Category.comp_id]]
  rw [Equiv.symm_apply_apply]
  rfl

/-- A simplex of the actual restricted Yoneda adjoint obtained from the
identity on the realized point restricts along the degeneracy by the
corresponding weight map. -/
example :
    let S : SSet.{2} := Δ[0]
    let x : S.obj (op ⦋0⦌) := SSet.yonedaEquiv (𝟙 S)
    let g := (WeightedRealization.adjunction weight).homEquiv S _ (𝟙 _)
    WeightedRealization.singularEquiv weight _ ⦋1⦌
        (g.app (op ⦋1⦌) (S.map (SimplexCategory.σ 0).op x)) =
      weight.map (SimplexCategory.σ 0) ≫ WeightedRealization.ι weight S x := by
  dsimp only
  rw [WeightedRealization.homEquiv_apply, Category.comp_id, WeightedRealization.relation]
