module

public import HigherToposTheory.Chapter5.CompactSpacesRelativeIntegralHomology
public import HigherToposTheory.Chapter5.SimplicialCoverShortExact
public import HigherToposTheory.Chapter5.WallNormalizedObstruction
public import HigherToposTheory.Chapter5.WallRelativeCoverConeEuler
public import HigherToposTheory.Chapter5.WallTerminalEuler

import HigherToposTheory.Chapter5.WallMappingCylinderCoverCone
import HigherToposTheory.Chapter5.WallRelativeConeTransport

/-!
# The terminal Wall class of a normalized covering-chain cokernel

For a fixed cover classifier, the terminal calculation identifies vanishing of the
normalized Wall class with stable freeness of the canonical relative homology module.
For an arbitrary stage map, this module is obtained from the mapping-cylinder pair.
This is the chain-level calculation for
[Wall 1965, §3, Theorem F](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/findom1.pdf#page=12),
cited in [HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440).
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherToposTheory

universe u

private theorem wallEulerChar_eq_signed_relative_homology
    {G : Type u} [Group G] {K X : SSet.{u}} [K.Finite]
    (i : K ⟶ X) (α : X ⟶ BG G)
    {P C : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
    (e : HomotopyEquiv (coverNormalizedChainComplex α) P)
    (m : ℕ) [K.HasDimensionLT m]
    [∀ j, Module.Finite (MonoidAlgebra ℤ G) (P.X j)]
    [∀ j, Module.Projective (MonoidAlgebra ℤ G) (P.X j)]
    (hbound : ∀ j ≥ m + 1, Subsingleton (P.X j))
    (comparison : ∀ j, (homotopyCofiber (coverNormalizedChainComplexMap i α)).homology j ≅
      C.homology j)
    (hexact : ∀ j < m, C.ExactAt j) :
    let R := MonoidAlgebra ℤ G
    let H := C.homology m
    ∃ (hfinite : Module.Finite R H) (hprojective : Module.Projective R H),
      letI := hfinite
      letI := hprojective
      wallEulerChar P (m + 1) = (-1 : ℤ) ^ m • ReducedK0.ofModule R H ∧
        (wallEulerChar P (m + 1) = 0 ↔ Module.IsStablyFree R H) := by
  let R := MonoidAlgebra ℤ G
  let f := coverNormalizedChainComplexMap i α
  let Q := homotopyCofiber (f ≫ e.hom)
  have ⟨hQFinite, hQProjective, hQBound⟩ :=
    homotopyCofiber_finiteProjectiveTerms (f ≫ e.hom) m (m + 1)
      (coverNormalizedChainComplex_moduleFinite (i ≫ α))
      (coverNormalizedChainComplex_moduleProjective (i ≫ α))
      (coverNormalizedChainComplex_subsingleton_of_hasDimensionLT (i ≫ α) m)
      (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) hbound
  let : ∀ j, Module.Finite R (Q.X j) := hQFinite
  let : ∀ j, Module.Projective R (Q.X j) := hQProjective
  have hQAbove (j : ℕ) (hj : m < j) : IsZero (Q.X j) := by
    let := hQBound j (by simpa only [max_self] using Nat.succ_le_of_lt hj)
    exact ModuleCat.isZero_of_subsingleton _
  let eCone := wallRelativeConeHomotopyEquiv f e
  let homologyIso (j : ℕ) : Q.homology j ≅ C.homology j :=
    (eCone.toHomologyIso j).symm ≪≫ comparison j
  have hQExact (j : ℕ) (hj : j < m) : Q.ExactAt j := by
    rw [exactAt_iff_isZero_homology]
    exact (hexact j hj).isZero_homology.of_iso (homologyIso j)
  have ⟨hFinite, hProjective⟩ :=
    finite_projective_homology_of_exactAt_below_of_isZero_above Q m hQExact hQAbove
  let eHomology := (homologyIso m).toLinearEquiv
  let : Module.Finite R (C.homology m) := Module.Finite.equiv eHomology
  let : Module.Projective R (C.homology m) := Module.Projective.of_equiv eHomology
  have hEuler : wallEulerChar Q (m + 1) = wallEulerChar P (m + 1) := by
    simpa only [max_self] using wallEulerChar_homotopyCofiber_coverNormalizedChainComplex
      (i ≫ α) m (m + 1) (f ≫ e.hom) hbound
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · rw [← hEuler, wallEulerChar_eq_signed_homology Q m hQExact hQAbove,
      ReducedK0.ofModule_congr eHomology]
  · rw [← hEuler, wallEulerChar_eq_zero_iff_stablyFree_homology Q m hQExact hQAbove]
    exact Module.IsStablyFree.equiv_iff eHomology

/-- For a finite simplicial source of dimension strictly below `m`, a finite
projective target model supported in degrees at most `m`, and exactness of the
normalized cover cokernel below `m`, the degree-`m` homology of that cokernel is
finite projective. Its signed reduced class is the Euler class of the target model,
whose vanishing is equivalent to stable freeness of the same homology module. -/
theorem wallEulerChar_eq_signed_coverCokernel_homology
    {G : Type u} [Group G] {K X : SSet.{u}} [K.Finite]
    (i : K ⟶ X) [Mono i] (α : X ⟶ BG G)
    {P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
    (e : HomotopyEquiv (coverNormalizedChainComplex α) P)
    (m : ℕ) [K.HasDimensionLT m]
    [∀ j, Module.Finite (MonoidAlgebra ℤ G) (P.X j)]
    [∀ j, Module.Projective (MonoidAlgebra ℤ G) (P.X j)]
    (hbound : ∀ j ≥ m + 1, Subsingleton (P.X j))
    (hexact : ∀ j < m, (cokernel (coverNormalizedChainComplexMap i α)).ExactAt j) :
    let R := MonoidAlgebra ℤ G
    let H := (cokernel (coverNormalizedChainComplexMap i α)).homology m
    ∃ (hfinite : Module.Finite R H) (hprojective : Module.Projective R H),
      letI := hfinite
      letI := hprojective
      wallEulerChar P (m + 1) = (-1 : ℤ) ^ m • ReducedK0.ofModule R H ∧
        (wallEulerChar P (m + 1) = 0 ↔ Module.IsStablyFree R H) := by
  let S := ShortComplex.cokernelSequence (coverNormalizedChainComplexMap i α)
  let comparison := wallRelativeConeToCokernel S
  let : QuasiIso comparison :=
    quasiIso_wallRelativeConeToCokernel S (coverNormalizedChainComplex_shortExact i α)
  exact wallEulerChar_eq_signed_relative_homology i α e m hbound
    (fun j ↦ isoOfQuasiIsoAt comparison j) hexact

/-- For the cover classified by `α` on a compact Kan complex, the normalized Wall
obstruction vanishes exactly when the degree-`m` homology of the canonical covering-chain
cokernel is stably free. The source is finite of dimension strictly below `m`, the target
chains have a finite projective model supported in degrees at most `m`, and the cokernel
is exact below `m`. -/
theorem normalizedCoverWallObstruction_eq_zero_iff_stablyFree_coverCokernel_homology
    {G : Type u} [Group G] {K : SSet.{u}} [K.Finite]
    (X : KanCat.{u}) (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (i : K ⟶ X.obj) [Mono i] (α : X.obj ⟶ BG G)
    {P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
    (e : HomotopyEquiv (coverNormalizedChainComplex α) P)
    (m : ℕ) [K.HasDimensionLT m]
    [∀ j, Module.Finite (MonoidAlgebra ℤ G) (P.X j)]
    [∀ j, Module.Projective (MonoidAlgebra ℤ G) (P.X j)]
    (hbound : ∀ j ≥ m + 1, Subsingleton (P.X j))
    (hexact : ∀ j < m, (cokernel (coverNormalizedChainComplexMap i α)).ExactAt j) :
    normalizedCoverWallObstruction X hX α = 0 ↔
      Module.IsStablyFree (MonoidAlgebra ℤ G)
        ((cokernel (coverNormalizedChainComplexMap i α)).homology m) := by
  obtain ⟨_, _, _, hStable⟩ :=
    wallEulerChar_eq_signed_coverCokernel_homology i α e m hbound hexact
  rw [← wallEulerChar_eq_normalizedCoverWallObstruction X hX α (m + 1) hbound
    e.inv e.quasiIso_inv]
  exact hStable

/-- For a finite stage map into a compact Kan complex, the normalized Wall obstruction
vanishes exactly when the degree-`m` homology of the mapping-cylinder pair's normalized
covering-chain cokernel is stably free over `ℤ[G]`. The cylinder uses the pullback of the
fixed classifier `α` along its projection. The source has dimension strictly below `m`,
the original target chains have a finite projective model supported through `m`, and the
cokernel is exact below `m`. -/
theorem normalizedCoverWallObstruction_eq_zero_iff_stablyFree_mappingCylinderCoverCokernel_homology
    {G : Type u} [Group G] {K : SSet.{u}} [K.Finite]
    (X : KanCat.{u}) (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (f : K ⟶ X.obj) (α : X.obj ⟶ BG G)
    {P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
    (e : HomotopyEquiv (coverNormalizedChainComplex α) P)
    (m : ℕ) [K.HasDimensionLT m]
    [∀ j, Module.Finite (MonoidAlgebra ℤ G) (P.X j)]
    [∀ j, Module.Projective (MonoidAlgebra ℤ G) (P.X j)]
    (hbound : ∀ j ≥ m + 1, Subsingleton (P.X j))
    (hexact : ∀ j < m, (cokernel (coverNormalizedChainComplexMap (mappingCylinderPair f).hom
      (cylProj f ≫ α))).ExactAt j) :
    normalizedCoverWallObstruction X hX α = 0 ↔
      Module.IsStablyFree (MonoidAlgebra ℤ G)
        ((cokernel (coverNormalizedChainComplexMap (mappingCylinderPair f).hom
          (cylProj f ≫ α))).homology m) := by
  let : X.obj.KanComplex := X.property
  obtain ⟨_, _, _, hStable⟩ :=
    wallEulerChar_eq_signed_relative_homology f α e m hbound
      (fun j ↦ (mappingCylinderCoverCokernelHomologyIso f α j).symm) hexact
  rw [← wallEulerChar_eq_normalizedCoverWallObstruction X hX α (m + 1) hbound
    e.inv e.quasiIso_inv]
  exact hStable

end HigherToposTheory
