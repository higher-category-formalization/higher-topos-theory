module

public import HigherToposTheory.Chapter5.CompactKanNormalizedCover
public import HigherToposTheory.Chapter5.SimplicialCoverShortExact
public import HigherToposTheory.Chapter5.WallRelativeCoverCone

/-!
# Finite generation for the normalized covering-chain cokernel

The canonical short exact sequence of a covered simplicial pair identifies its relative
homology with the homology of the covering-chain cone. This gives the finite-generation
step for the first relative group in HTT Remark 5.4.1.6.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace HigherToposTheory

variable {G : Type u} [Group G] {K : SSet.{u}} [K.Finite]

/-- If the normalized covering-chain cokernel of a simplicial monomorphism is exact
below `n` and the target chains have a bounded finite projective model, the degree-`n`
homology of the cokernel is finitely generated over `ℤ[G]`. -/
theorem coverNormalizedChainComplexMap_cokernel_homology_finite
    {X : SSet.{u}} (i : K ⟶ X) [Mono i] (α : X ⟶ BG G)
    {P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
    (e : HomotopyEquiv (coverNormalizedChainComplex α) P)
    (N : ℕ) (hfinite : ∀ j, Module.Finite (MonoidAlgebra ℤ G) (P.X j))
    (hprojective : ∀ j, Module.Projective (MonoidAlgebra ℤ G) (P.X j))
    (hbound : ∀ j ≥ N, Subsingleton (P.X j)) (n : ℕ)
    (hexact : ∀ j < n, (cokernel (coverNormalizedChainComplexMap i α)).ExactAt j) :
    Module.Finite (MonoidAlgebra ℤ G)
      ((cokernel (coverNormalizedChainComplexMap i α)).homology n) := by
  let S := ShortComplex.cokernelSequence (coverNormalizedChainComplexMap i α)
  let comparison := wallRelativeConeToCokernel S
  have : QuasiIso comparison :=
    quasiIso_wallRelativeConeToCokernel S (coverNormalizedChainComplex_shortExact i α)
  have hconeExact (j : ℕ) (hj : j < n) :
      (homotopyCofiber (coverNormalizedChainComplexMap i α)).ExactAt j :=
    (exactAt_iff_of_quasiIsoAt comparison j).2 (hexact j hj)
  let : Module.Finite (MonoidAlgebra ℤ G) ((homotopyCofiber S.f).homology n) :=
    coverNormalizedChainComplexMap_cone_homology_finite i α e N hfinite
      hprojective hbound n hconeExact
  exact Module.Finite.equiv (isoOfQuasiIsoAt comparison n).toLinearEquiv

/-- For a compact Kan target, its normalized covering chains supply the bounded
finite projective model used to prove finite generation of the first relative group. -/
theorem coverNormalizedChainComplexMap_cokernel_homology_finite_of_isCompactObject
    (X : KanCat.{u}) (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (i : K ⟶ X.obj) [Mono i] (α : X.obj ⟶ BG G) (n : ℕ)
    (hexact : ∀ j < n, (cokernel (coverNormalizedChainComplexMap i α)).ExactAt j) :
    Module.Finite (MonoidAlgebra ℤ G)
      ((cokernel (coverNormalizedChainComplexMap i α)).homology n) := by
  obtain ⟨P, N, ⟨e⟩, hfinite, hprojective, hbound⟩ :=
    exists_projective_normalizedCover_model_of_isCompactObject X hX α
  exact coverNormalizedChainComplexMap_cokernel_homology_finite i α e.symm N hfinite
    hprojective hbound n hexact

end HigherToposTheory
