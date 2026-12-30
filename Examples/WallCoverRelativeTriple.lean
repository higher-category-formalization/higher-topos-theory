module

import HigherToposTheory.Chapter5.WallCoverRelativeTriple
import Mathlib.Algebra.Homology.HomologicalComplexKernels

/-!
# A lifted triangle through successive relative quotients

Take a vertex in an edge in a triangle, with the triangle classified by two nonidentity group
elements. The top generator of the normalized cover passes through the last quotient to a
nonzero relative chain. The edge has no normalized cover chains in that degree.
-/

open CategoryTheory Category Limits HomologicalComplex SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.WallCoverRelativeTriple

noncomputable section

private abbrev G := Multiplicative ℤ
private abbrev R := MonoidAlgebra ℤ G
private abbrev vertex : (Δ[0] : SSet) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
private abbrev edge : (Δ[1] : SSet) ⟶ Δ[2] := stdSimplex.δ (1 : Fin 3)

private def α : (Δ[2] : SSet) ⟶ BG G :=
  let g : SingleObj.star G ⟶ SingleObj.star G := (Multiplicative.ofAdd (1 : ℤ) : G)
  yonedaEquiv.symm (ComposableArrows.mk₂ g g)

private def topSimplex : (Δ[2] : SSet).nonDegenerate 2 :=
  ⟨stdSimplex.objEquiv.symm (𝟙 ⦋2⦌), stdSimplex.objEquiv_symm_id_mem_nonDegenerate 2⟩

private def topChain : (coverNormalizedChainComplex α).X 2 :=
  coverNormalizedSimplex α (topSimplex.val, 1) 1

example : (coverNormalizedTriple vertex edge α).ShortExact ∧
    (coverNormalizedTriple vertex edge α).g.f 2
        ((cokernel.π (coverNormalizedChainComplexMap (vertex ≫ edge) α)).f 2 topChain) =
      (cokernel.π (coverNormalizedChainComplexMap edge α)).f 2 topChain ∧
    (cokernel.π (coverNormalizedChainComplexMap edge α)).f 2 topChain ≠ 0 := by
  let b := coverNormalizedChainComplexMap edge α
  let E := HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) 2
  have : PreservesColimit (parallelPair b 0) E :=
    HomologicalComplex.eval_preservesColimit_of_hasCokernel_f b 2
  have hzero : IsZero ((coverNormalizedChainComplex (edge ≫ α)).X 2) :=
    ModuleCat.isZero_iff_subsingleton.2
      (coverNormalizedChainComplex_subsingleton_of_hasDimensionLT (edge ≫ α) 2 2 le_rfl)
  have hb : E.map b = 0 := hzero.eq_zero_of_src _
  have hπ : Mono (cokernel.π (E.map b)) := mono_of_mono_fac (π_comp_cokernelIsoOfEq_hom hb)
  have hmono : Mono (E.map (cokernel.π b)) :=
    mono_of_mono_fac (PreservesCokernel.π_iso_hom E b)
  refine ⟨coverNormalizedTriple_shortExact vertex edge α, ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (cokernelπ_coverNormalizedTriple_g vertex edge α) 2) topChain, ?_⟩
  intro h
  have ht : topChain = 0 := (ModuleCat.mono_iff_injective (E.map (cokernel.π b))).1 hmono
    (h.trans (map_zero _).symm)
  have hgen := congrArg (coverNormalizedChainComplex_degreeEquiv α 2) ht
  rw [topChain, coverNormalizedChainComplex_degreeEquiv_ι, ← MonoidAlgebra.one_def, map_zero] at hgen
  exact Finsupp.single_ne_zero.2 one_ne_zero hgen

end

end HigherToposTheory.Examples.WallCoverRelativeTriple
