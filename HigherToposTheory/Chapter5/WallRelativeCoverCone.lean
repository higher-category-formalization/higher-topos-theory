module

public import HigherToposTheory.Chapter5.SimplicialCoveringHomology
public import HigherToposTheory.Chapter5.WallLowerCycles
public import HigherToposTheory.Chapter5.WallRelativeConeTransport

import HigherToposTheory.Chapter5.WallRelativeConeTerms
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite projective models of normalized covering-chain cones

A chain homotopy model of the normalized covering chains of the target supplies the
algebraic finite-generation step for the first relative group.
See [Wall's Theorem A, §1, p. 60](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/findom1.pdf#page=6)
and [HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440).
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace HigherToposTheory

variable {G : Type u} [Group G] {K X : SSet.{u}} [K.Finite]

/-- A bounded finite projective model of the normalized target chains gives a bounded
finite projective model of the cone of the actual normalized covering-chain map.
The forward equivalence comes from the strict square with the identity on the source
and the given equivalence on the target. -/
theorem coverNormalizedChainComplexMap_exists_cone_model
    (f : K ⟶ X) (α : X ⟶ BG G)
    {P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
    (e : HomotopyEquiv (coverNormalizedChainComplex α) P)
    (N : ℕ) (hfinite : ∀ i, Module.Finite (MonoidAlgebra ℤ G) (P.X i))
    (hprojective : ∀ i, Module.Projective (MonoidAlgebra ℤ G) (P.X i))
    (hbound : ∀ i ≥ N, Subsingleton (P.X i)) :
    let g := coverNormalizedChainComplexMap f α
    let Q := homotopyCofiber (g ≫ e.hom)
    ∃ eCone : HomotopyEquiv (homotopyCofiber g) Q,
      eCone.hom = wallRelativeConeMap g e.hom ∧
      (∀ i, Module.Finite (MonoidAlgebra ℤ G) (Q.X i)) ∧
      (∀ i, Module.Projective (MonoidAlgebra ℤ G) (Q.X i)) ∧
      (∃ M, ∀ i ≥ M, Subsingleton (Q.X i)) := by
  obtain ⟨d, hd⟩ := SSet.hasDimensionLT_of_finite (X := K)
  let : K.HasDimensionLT d := hd
  let g := coverNormalizedChainComplexMap f α
  obtain ⟨hconeFin, hconeProj, hconeBound⟩ :=
    homotopyCofiber_finiteProjectiveTerms (g ≫ e.hom) d N
      (coverNormalizedChainComplex_moduleFinite (f ≫ α))
      (coverNormalizedChainComplex_moduleProjective (f ≫ α))
      (coverNormalizedChainComplex_subsingleton_of_hasDimensionLT (f ≫ α) d)
      hfinite hprojective hbound
  exact ⟨wallRelativeConeHomotopyEquiv g e, wallRelativeConeHomotopyEquiv_hom g e,
    hconeFin, hconeProj, ⟨max (d + 1) N, hconeBound⟩⟩

/-- If the actual normalized covering-chain cone is exact strictly below degree `n`,
its degree-`n` homology is a finitely generated `ℤ[G]`-module. -/
theorem coverNormalizedChainComplexMap_cone_homology_finite
    (f : K ⟶ X) (α : X ⟶ BG G)
    {P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
    (e : HomotopyEquiv (coverNormalizedChainComplex α) P)
    (N : ℕ) (hfinite : ∀ i, Module.Finite (MonoidAlgebra ℤ G) (P.X i))
    (hprojective : ∀ i, Module.Projective (MonoidAlgebra ℤ G) (P.X i))
    (hbound : ∀ i ≥ N, Subsingleton (P.X i)) (n : ℕ)
    (hexact : ∀ i < n, (homotopyCofiber (coverNormalizedChainComplexMap f α)).ExactAt i) :
    Module.Finite (MonoidAlgebra ℤ G) ((homotopyCofiber (coverNormalizedChainComplexMap f α)).homology n) := by
  obtain ⟨eCone, _, hconeFin, hconeProj, _⟩ :=
    coverNormalizedChainComplexMap_exists_cone_model f α e N hfinite hprojective hbound
  let Q := homotopyCofiber (coverNormalizedChainComplexMap f α ≫ e.hom)
  have hQExact (i : ℕ) (hi : i < n) : Q.ExactAt i := by
    rw [exactAt_iff_isZero_homology]
    exact (hexact i hi).isZero_homology.of_iso (eCone.toHomologyIso i).symm
  let := finite_homology_of_exactAt_below Q n hconeFin hconeProj hQExact
  exact Module.Finite.equiv (eCone.toHomologyIso n).symm.toLinearEquiv

end HigherToposTheory
