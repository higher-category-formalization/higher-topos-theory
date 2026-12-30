module

public import HigherToposTheory.Chapter5.SimplicialCoveringHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# The short exact sequence of normalized chains of a covered pair

For a simplicial monomorphism over `BG`, its normalized cover map is monic
over `ℤ[G]`. The canonical relative complex is its cokernel.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {G : Type u} [Group G] {A X : SSet.{u}}

/-- A simplicial monomorphism over `BG` induces a monomorphism on normalized
cover chains in each degree. -/
theorem coverNormalizedChainComplexMap_mono_f (i : A ⟶ X) [Mono i]
    (α : X ⟶ BG G) (n : ℕ) : Mono ((coverNormalizedChainComplexMap i α).f n) := by
  let j : A.nonDegenerate n → X.nonDegenerate n := fun x ↦
    ⟨i.app _ x.val, (SSet.nonDegenerate_iff_of_mono i x.val).2 x.property⟩
  have hj : Function.Injective j := by
    have h := (NatTrans.mono_iff_mono_app i).1 inferInstance (op ⦋n⦌)
    intro x y hxy
    exact Subtype.ext ((mono_iff_injective _).1 h (congrArg Subtype.val hxy))
  let R := MonoidAlgebra ℤ G
  let eA := coverNormalizedChainComplex_degreeEquiv (i ≫ α) n
  let eX := coverNormalizedChainComplex_degreeEquiv α n
  let f := (coverNormalizedChainComplexMap i α).f n
  have hmap : eX.toLinearMap.comp (f.hom.comp eA.symm.toLinearMap) =
      Finsupp.lmapDomain R R j := by
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext_ring
    have hx : eA.symm (Finsupp.single x 1) =
        coverNormalizedSimplex (i ≫ α) (x.val, (1 : G)) 1 := by
      apply eA.injective
      rw [LinearEquiv.apply_symm_apply, coverNormalizedChainComplex_degreeEquiv_ι,
        ← MonoidAlgebra.one_def]
    change eX (f (eA.symm (Finsupp.single x 1))) = Finsupp.mapDomain j (Finsupp.single x 1)
    rw [hx, coverNormalizedChainComplexMap_simplex, Finsupp.mapDomain_single]
    change eX (coverNormalizedSimplex α ((j x).val, (1 : G)) 1) = Finsupp.single (j x) 1
    rw [coverNormalizedChainComplex_degreeEquiv_ι, ← MonoidAlgebra.one_def]
  have hconj : Function.Injective (eX.toLinearMap.comp (f.hom.comp eA.symm.toLinearMap)) := by
    rw [hmap]
    exact Finsupp.mapDomain_injective hj
  apply (ModuleCat.mono_iff_injective _).2
  intro x y hxy
  apply eA.injective
  apply hconj
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using
    congrArg eX hxy

/-- The normalized cover inclusion and its canonical relative cokernel
projection form a short exact sequence of chain complexes over `ℤ[G]`. -/
theorem coverNormalizedChainComplex_shortExact (i : A ⟶ X) [Mono i] (α : X ⟶ BG G) :
    (ShortComplex.cokernelSequence (coverNormalizedChainComplexMap i α)).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := HomologicalComplex.mono_of_mono_f _ (coverNormalizedChainComplexMap_mono_f i α)
  epi_g := inferInstance

end HigherToposTheory
