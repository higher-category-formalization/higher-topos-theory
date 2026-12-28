module

import HigherToposTheory.Chapter7.EtaleSimplicialCopower
import all Examples.ConnectedAffineEtaleBasis

/-! Distinct copies of the proper chart over the generic point of `Spec ℤ`. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet TopologicalSpace
open scoped Simplicial

namespace HigherToposTheory.Examples.EtaleSimplicialCopower

open HigherToposTheory.Examples.ConnectedAffineEtaleBasis
open HigherToposTheory.SmallEtaleLimitSite HigherToposTheory.EtaleSchemeComponents
open HigherToposTheory.SimplicialCopower

noncomputable section

private abbrev chart (A : base.AffineEtale) :=
  (inclusion base).obj ((affineInclusion base).obj A)

private abbrev U (A : base.AffineEtale) := (Functor.const SimplexCategoryᵒᵖ).obj (chart A)

private abbrev t (i : Fin 2) : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private def properOpens (i : Bool) : base.Opens :=
  if i then PrimeSpectrum.basicOpen (3 : ℤ) else twoOpen

private theorem isCover_properOpens : IsOpenCover properOpens := by
  apply top_unique
  intro x _
  by_cases h₂ : (2 : ℤ) ∈ x.asIdeal
  · have h₃ : (3 : ℤ) ∉ x.asIdeal := by
      intro h₃
      have h := x.asIdeal.sub_mem h₃ h₂
      change (1 : ℤ) ∈ x.asIdeal at h
      exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
    exact Opens.mem_iSup.2 ⟨true, by
      change x ∈ PrimeSpectrum.basicOpen (3 : ℤ)
      exact (PrimeSpectrum.mem_basicOpen _ _).2 h₃⟩
  · exact Opens.mem_iSup.2 ⟨false, by
      change x ∈ PrimeSpectrum.basicOpen (2 : ℤ)
      exact (PrimeSpectrum.mem_basicOpen _ _).2 h₂⟩

/-- The principal opens at two and three form an actual Zariski cover of `Spec ℤ`. -/
abbrev properCover : base.OpenCover := base.openCoverOfIsOpenCover properOpens isCover_properOpens

set_option backward.isDefEq.respectTransparency false in
/-- The two labeled copies of a point of a connected affine chart over the proper open
`D(2)` are distinguished by actual topological components in its étale cylinder. -/
theorem movingProperCylinder :
    ∃ (A : base.AffineEtale) (f : chart A ⟶ openObject) (z : (chart A).left),
      (f.left ≫ properCover.f false) z = genericPrime ∧
      primeTwo ∉ Set.range (f.left ≫ properCover.f false) ∧
      (components base).map (leg (U A) (t 0)) (ConnectedComponents.mk z) ≠
        (components base).map (leg (U A) (t 1)) (ConnectedComponents.mk z) := by
  obtain ⟨A, f, _, ⟨z, hz⟩, htwo⟩ := exists_movingConnectedChart
  refine ⟨A, f, z, hz, htwo, ?_⟩
  let V := fun _ : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ chart A
  change (components base).map (Sigma.ι V (t 0)) (ConnectedComponents.mk z) ≠
    (components base).map (Sigma.ι V (t 1)) (ConnectedComponents.mk z)
  intro h
  have he := (coproductEquiv V).injective
    ((coproductEquiv_apply V (t 0) (ConnectedComponents.mk z)).trans
      (h.trans (coproductEquiv_apply V (t 1) (ConnectedComponents.mk z)).symm))
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective (congrArg Sigma.fst he))

end

end HigherToposTheory.Examples.EtaleSimplicialCopower
