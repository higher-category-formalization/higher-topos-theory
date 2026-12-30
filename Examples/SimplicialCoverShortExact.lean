module

import HigherToposTheory.Chapter5.SimplicialCoverShortExact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.Data.ZMod.Defs

/-!
# A relative edge in a two-sheeted cover

Include one endpoint in an interval and classify the interval by the
nonidentity arrow of the two-element group. The lifted edge survives in
the actual normalized relative quotient.
-/

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace HigherToposTheory.Examples.SimplicialCoverShortExact

noncomputable section

private abbrev G := Multiplicative (ZMod 2)

private abbrev endpoint : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (1 : Fin 2)

private def α : Δ[1] ⟶ BG G :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (SingleObj.toEnd G (Multiplicative.ofAdd 1)).asHom)

private def edge : (Δ[1] : SSet.{0}).nonDegenerate 1 :=
  ⟨SSet.stdSimplex.objEquiv.symm (𝟙 _), SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1⟩

theorem edge_survives :
    (cokernel.π (coverNormalizedChainComplexMap endpoint α)).f 1
      (coverNormalizedSimplex α (edge.val, (1 : G)) 1) ≠ 0 := by
  let x := coverNormalizedSimplex α (edge.val, (1 : G)) 1
  have hx : x ≠ 0 := by
    intro h
    have he := coverNormalizedChainComplex_degreeEquiv_ι α 1 edge (1 : G) 1
    change coverNormalizedChainComplex_degreeEquiv α 1 x = _ at he
    rw [h, map_zero, ← MonoidAlgebra.one_def] at he
    exact Finsupp.single_ne_zero.mpr one_ne_zero he.symm
  intro h
  let S := ShortComplex.cokernelSequence (coverNormalizedChainComplexMap endpoint α)
  let T := S.map (HomologicalComplex.eval _ _ 1)
  have hT : T.Exact :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).1
      (coverNormalizedChainComplex_shortExact endpoint α) 1).exact
  obtain ⟨y, hy⟩ := (T.moduleCat_exact_iff.1 hT) x h
  have hzero := coverNormalizedChainComplex_subsingleton_of_hasDimensionLT (endpoint ≫ α) 1 1 le_rfl
  have hy0 : y = 0 := @Subsingleton.elim _ hzero _ _
  rw [hy0, map_zero] at hy
  exact hx hy.symm

end

end HigherToposTheory.Examples.SimplicialCoverShortExact
