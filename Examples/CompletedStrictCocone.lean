module

import HigherToposTheory.Chapter7.CompletedStrictCocone
import all Examples.CoherentHypercoverIndex
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import LeanFormalizations.Quasicategories.ExInfinityUnitMonomorphism

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverIndex HoyoisTestSpaceNaturality

/-- The completed strict cocone distinguishes the two endpoint refinements of
the actual interval in the augmentation fiber. -/
theorem completedStrictCocone_moves :
    ∃ (r s : source ⟶ target) (j : (Codiscrete Bool)ᵒᵖ),
      exInfinity.map (r.hom.left.app j) ≫ (completedStrictCocone target.obj.left).ι.app j ≠
        exInfinity.map (s.hom.left.app j) ≫ (completedStrictCocone target.obj.left).ι.app j := by
  obtain ⟨h, hh⟩ := moving
  let r := (vertexEquiv source target).symm (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ h))
  let s := (vertexEquiv source target).symm (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ h))
  have hrs : r ≠ s := fun e ↦
    hh (SSet.yonedaEquiv.injective ((vertexEquiv source target).symm.injective e))
  refine ⟨r, s, ?_⟩
  by_contra! he
  apply hrs
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext j
  let tj : IsTerminal j := IsTerminal.ofUniqueHom (fun _ ↦ ⟨()⟩)
    (fun _ _ ↦ Subsingleton.elim _ _)
  let d := colimit.desc target.obj.left (coconeOfDiagramTerminal tj target.obj.left)
  have hd : colimit.ι target.obj.left j ≫ d = 𝟙 _ := by
    rw [colimit.ι_desc]
    change target.obj.left.map (tj.from j) = 𝟙 _
    rw [show tj.from j = 𝟙 _ from Subsingleton.elim _ _, target.obj.left.map_id]
  let _ := mono_exInfinityUnit_app (target.obj.left.obj j)
  apply (cancel_mono (exInfinityUnit.app (target.obj.left.obj j))).1
  have hj := congrArg (· ≫ exInfinity.map d) (he j)
  change (exInfinity.map (r.hom.left.app j) ≫ exInfinity.map (colimit.ι target.obj.left j)) ≫
      exInfinity.map d =
    (exInfinity.map (s.hom.left.app j) ≫ exInfinity.map (colimit.ι target.obj.left j)) ≫
      exInfinity.map d at hj
  have hm : exInfinity.map (r.hom.left.app j) = exInfinity.map (s.hom.left.app j) := by
    simpa only [Category.assoc, ← exInfinity.map_comp, hd, Category.comp_id] using hj
  exact (exInfinityUnit.naturality (r.hom.left.app j)).trans
    ((congrArg (exInfinityUnit.app (source.obj.left.obj j) ≫ ·) hm).trans
      (exInfinityUnit.naturality (s.hom.left.app j)).symm)

end HigherToposTheory.HypercoverIndexExample
