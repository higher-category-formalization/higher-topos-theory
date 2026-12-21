module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.InitialSourceMonomorphisms

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples

private abbrev bottom : (nerve Bool) _⦋0⦌ := nerveEquiv.symm false

private abbrev top : (nerve Bool) _⦋0⦌ := nerveEquiv.symm true

private def initialInclusion : Edge bottom top :=
  nerve.edgeMk (homOfLE (by decide : false ≤ true))

private theorem initialBottom : LeanFormalizations.Quasicategories.IsInitial (nerve Bool) bottom :=
  (isInitial_nerve_iff_nonempty_isInitial false).2
    ⟨Limits.IsInitial.ofUniqueHom (fun y ↦ homOfLE (bot_le (a := y)))
      (fun _ _ ↦ Subsingleton.elim _ _)⟩

private theorem strictBottom {v : (nerve Bool) _⦋0⦌} (f : Edge v bottom) :
    LeanFormalizations.Quasicategories.IsInitial (nerve Bool) v := by
  have hle : nerveEquiv v ≤ false := by
    simpa only [Equiv.apply_symm_apply] using leOfHom (nerve.homEquiv f)
  have hv : v = bottom := nerveEquiv.injective (by simpa using le_antisymm hle bot_le)
  exact hv.symm ▸ initialBottom

private theorem limitDiagonalCone :
    IsInfinityLimit (cospanDiag initialInclusion) (selfPullbackVertex initialInclusion) := by
  let f := initialInclusion
  let v := selfPullbackVertex f
  let π := simplicialOvercategoryProjection (cospanDiag f)
  have hCone : (simplicialOvercategoryVertexEquiv (cospanDiag f) v).val = selfPullbackCone f :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv (cospanDiag f)).apply_symm_apply _)
  have hLeg := simplicialOvercategoryProjection_homEquiv (cospanDiag f) (SSet.yonedaEquiv.symm v)
  rw [← simplicialOvercategoryVertexEquiv_apply_val, hCone, SSet.yonedaEquiv_symm_zero,
    SSet.const_comp, selfPullbackVertex_projection] at hLeg
  have hApex : leftConeApex (selfPullbackCone f) = false := by
    have h := congrArg (fun q : (Δ[0] : SSet.{0}) ⟶ nerve Bool ↦
      nerveEquiv (q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) hLeg
    change nerveEquiv bottom = leftConeApex (selfPullbackCone f) at h
    exact h.symm.trans (Equiv.apply_symm_apply _ _)
  have hBottom : false ∈ Set.range (posetNerveEval (cospanDiag f)) := by
    refine ⟨SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0), ?_⟩
    change nerveEquiv ((SSet.horn₂₂.ι₀₂ ≫ cospanDiag f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      false
    rw [horn₂₂_ι₀₂_comp_cospanDiag]
    rfl
  apply (isInfinityLimit_iff_isLimitDiagram (cospanDiag f) v).2
  rw [hCone]
  apply (isLimitDiagram_nerve_iff (selfPullbackCone f)).2
  have hRange := congrArg (fun q : (Λ[2, 2] : SSet.{0}) ⟶ nerve Bool ↦
    Set.range (posetNerveEval q)) (simplicialJoinInr_selfPullbackCone f)
  have hGLB : IsGLB (Set.range (posetNerveEval (cospanDiag f))) false :=
    ⟨fun _ _ ↦ bot_le, fun _ h ↦ h hBottom⟩
  exact hRange.symm ▸ hApex.symm ▸ hGLB

/-- The literal bottom-to-top edge of the ordered nerve is monic. Its
self-pullback is the diagonal cone, whose original diagonal is invertible. -/
example :
    (nerve Bool).δ 1 initialInclusion.edge = bottom ∧
      (nerve Bool).δ 0 initialInclusion.edge = top ∧ bottom ≠ top ∧
      IsMonomorphism initialInclusion ∧
      IsIso (SSet.HomotopyCategory.homMk
        ((Edge.id (selfPullbackVertex initialInclusion)).map
          (simplicialOvercategoryProjection (cospanDiag initialInclusion)))) := by
  refine ⟨initialInclusion.src_eq, initialInclusion.tgt_eq, ?_, ?_, ?_⟩
  · intro h
    exact Bool.false_ne_true (by simpa only [Equiv.apply_symm_apply] using congrArg nerveEquiv h)
  · exact isMonomorphism_of_strictInitialSource initialInclusion initialBottom strictBottom limitDiagonalCone
  · exact isIso_selfPullbackDiagonal_of_strictInitialSource initialInclusion initialBottom strictBottom _

end HigherToposTheory.Examples
