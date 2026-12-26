module

import all HigherToposTheory.Chapter5.SimplicialCoveringHomology
import Mathlib.Data.ZMod.Defs

/-!
# Normalization of a two-sheeted cover

The standard point has unnormalized chains in degree one, where its normalized chains vanish.
Thus the group-ring-linear normalization homotopy for its two-sheeted cover has a nonzero
component next to degree one.
-/

open CategoryTheory CategoryTheory.Limits HigherToposTheory Simplicial SSet

namespace HigherToposTheory.Examples.CoverNormalizationHomotopy

noncomputable section

private abbrev G := Multiplicative (ZMod 2)

private def α : Δ[0] ⟶ BG G :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (SingleObj.star G))

private theorem exists_oneChain_ne_zero :
    ∃ x : (coverChainComplex α).X 1, x ≠ 0 := by
  let A := AddCommGrpCat.of (ULift.{0} ℤ)
  let E := simplicialCover α
  let s : E _⦋1⦌ := (SSet.stdSimplex.const 0 0 _, 1)
  change ∃ x : (E.chainComplex A).X 1, x ≠ 0
  let ε : (E.chainComplex A).X 1 ⟶ A :=
    Sigma.desc (fun _ : E _⦋1⦌ ↦ 𝟙 A)
  let ι : A ⟶ (E.chainComplex A).X 1 := E.ιChainComplex s
  have hε : ι ≫ ε = 𝟙 A := Sigma.ι_comp_desc _ _
  refine ⟨ι (ULift.up 1), fun hx ↦ ?_⟩
  have h := congrArg (fun f : A ⟶ A ↦ f (ULift.up 1)) hε
  change ε (ι (ULift.up 1)) = ULift.up 1 at h
  rw [hx, map_zero] at h
  exact one_ne_zero (congrArg ULift.down h).symm

example :
    (coverNormalizationHomotopyEquiv α).homotopyHomInvId.hom 0 1 ≠ 0 ∨
    (coverNormalizationHomotopyEquiv α).homotopyHomInvId.hom 1 2 ≠ 0 := by
  let e := coverNormalizationHomotopyEquiv α
  change e.homotopyHomInvId.hom 0 1 ≠ 0 ∨ e.homotopyHomInvId.hom 1 2 ≠ 0
  by_contra! h
  have hproj : e.hom.f 1 = 0 := by
    apply ConcreteCategory.hom_ext
    intro x
    exact @Subsingleton.elim _ (coverNormalizedChainComplex_subsingleton_of_hasDimensionLT α 1 1 le_rfl) _ _
  rcases exists_oneChain_ne_zero with ⟨x, hx⟩
  have hcomm := e.homotopyHomInvId.comm 1
  simp only [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
    HomologicalComplex.comp_f, HomologicalComplex.id_f, h.1, h.2, hproj,
    comp_zero, zero_comp, zero_add] at hcomm
  exact hx (congrArg (fun f ↦ f x) hcomm.symm)

end

end HigherToposTheory.Examples.CoverNormalizationHomotopy
