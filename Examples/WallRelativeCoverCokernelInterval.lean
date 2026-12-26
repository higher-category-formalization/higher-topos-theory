module

import HigherToposTheory.Chapter5.WallRelativeCoverCokernelEuler
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Degree-one relative homology of a covered interval

The edge of `Δ[1]` is classified by the generator of the infinite cyclic group.
Each lifted vertex comes from `∂Δ[1]`, so the normalized cover cokernel is
exact in degree zero. The lifted edge survives in degree one. The normalized
chains of the covered interval are finite free and have zero reduced Euler
class, so the degree-one relative homology is stably free with zero class.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.WallRelativeCoverCokernel

noncomputable section

private abbrev G := Multiplicative ℤ
private abbrev R := MonoidAlgebra ℤ G
private abbrev generator : G := Multiplicative.ofAdd (1 : ℤ)

private abbrev endpointInclusion : (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).toSSet ⟶ Δ[1] :=
  (∂Δ[1]).ι

private def classifier : (Δ[1] : SSet.{0}) ⟶ BG G :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) generator)

private def edge : (Δ[1] : SSet.{0}).nonDegenerate 1 :=
  ⟨stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1⟩

private abbrev inclusionOnChains := coverNormalizedChainComplexMap endpointInclusion classifier
private abbrev relativeChains := cokernel inclusionOnChains

private theorem degreeZeroIsZero : IsZero (relativeChains.X 0) := by
  let e := coverNormalizedChainComplex_degreeEquiv classifier 0
  let p := (cokernel.π inclusionOnChains).f 0
  have hp : p.hom.comp e.symm.toLinearMap = 0 := by
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext_ring
    let y : (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).toSSet _⦋0⦌ :=
      ⟨x.val, by rw [boundary_obj_eq_univ 0 1]; exact Set.mem_univ _⟩
    have hx : e.symm (Finsupp.single x 1) = coverNormalizedSimplex classifier (x.val, 1) 1 := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply, coverNormalizedChainComplex_degreeEquiv_ι,
        ← MonoidAlgebra.one_def]
    change p (e.symm (Finsupp.single x 1)) = 0
    rw [hx]
    have h := congrArg (fun f ↦ f.f 0) (cokernel.condition inclusionOnChains)
    calc
      p (coverNormalizedSimplex classifier (x.val, 1) 1) =
          p (inclusionOnChains.f 0
            (coverNormalizedSimplex (endpointInclusion ≫ classifier) (y, 1) 1)) :=
        congrArg (fun z ↦ p z)
          (coverNormalizedChainComplexMap_simplex endpointInclusion classifier y 1 1).symm
      _ = 0 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) _
  have hpzero : p = 0 := by
    ext z
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] using LinearMap.congr_fun hp (e z)
  have hshort := (shortExact_iff_degreewise_shortExact _).1
    (coverNormalizedChainComplex_shortExact endpointInclusion classifier) 0
  let : Epi p := hshort.epi_g
  rw [IsZero.iff_id_eq_zero, ← cancel_epi p, hpzero, zero_comp, zero_comp]

example :
    simplexOriginEdge classifier edge.val (1 : Fin 2) = generator ∧
    generator ≠ 1 ∧
    (cokernel.π inclusionOnChains).f 1 (coverNormalizedSimplex classifier (edge.val, 1) 1) ≠ 0 ∧
    ∃ (hfinite : Module.Finite R (relativeChains.homology 1))
      (hprojective : Module.Projective R (relativeChains.homology 1)),
      letI := hfinite
      letI := hprojective
      ReducedK0.ofModule R (relativeChains.homology 1) = 0 ∧
        Module.IsStablyFree R (relativeChains.homology 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (ComposableArrows.mk₁
      (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) generator).map' 0 1 = generator
    rfl
  · exact Int.one_ne_zero
  · have hshort := (shortExact_iff_degreewise_shortExact _).1
      (coverNormalizedChainComplex_shortExact endpointInclusion classifier) 1
    let := coverNormalizedChainComplex_subsingleton_of_hasDimensionLT
      (endpointInclusion ≫ classifier) 1 1 le_rfl
    have hz : IsZero ((coverNormalizedChainComplex (endpointInclusion ≫ classifier)).X 1) :=
      ModuleCat.isZero_of_subsingleton _
    let p := (cokernel.π inclusionOnChains).f 1
    let : IsIso p := hshort.isIso_g_iff.2 hz
    have hinj : Function.Injective p := (ModuleCat.mono_iff_injective p).1 inferInstance
    intro h
    have he := hinj (h.trans p.hom.map_zero.symm)
    have hcoeff := congrArg
      (fun c ↦ coverNormalizedChainComplex_degreeEquiv classifier 1 c edge) he
    simp only [coverNormalizedChainComplex_degreeEquiv_ι, Finsupp.single_eq_same, map_zero,
      Finsupp.zero_apply, ← MonoidAlgebra.one_def] at hcoeff
    exact one_ne_zero hcoeff
  · have hExact (j : ℕ) (hj : j < 1) : relativeChains.ExactAt j := by
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      exact ExactAt.of_isZero degreeZeroIsZero
    obtain ⟨hfinite, hprojective, hSigned, hStable⟩ :=
      wallEulerChar_eq_signed_coverCokernel_homology endpointInclusion classifier
        (HomotopyEquiv.refl (coverNormalizedChainComplex classifier)) 1
        (coverNormalizedChainComplex_subsingleton_of_hasDimensionLT classifier 2) hExact
    have hTarget : wallEulerChar (coverNormalizedChainComplex classifier) 2 = 0 :=
      wallEulerChar_eq_zero_of_free _ _
    exact ⟨hfinite, hprojective, by simpa [hTarget] using hSigned.symm, hStable.mp hTarget⟩

end

end HigherToposTheory.Examples.WallRelativeCoverCokernel
