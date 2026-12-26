module

public import HigherToposTheory.Chapter5.SimplicialCoveringHomology
public import HigherToposTheory.Chapter5.WallRelativeConeEuler

/-!
# The reduced Euler class of a cone from finite normalized covering chains
-/

public section

open CategoryTheory HomologicalComplex

universe u

namespace HigherToposTheory

/-- A finite normalized covering-chain source contributes zero to the reduced Euler
class of its mapping cone. The source dimension bound and the target support bound
are exclusive. -/
theorem wallEulerChar_homotopyCofiber_coverNormalizedChainComplex
    {G : Type u} [Group G] {K : SSet.{u}} [K.Finite]
    (β : K ⟶ BG G) (d N : ℕ) [K.HasDimensionLT d]
    {P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
    (f : coverNormalizedChainComplex β ⟶ P)
    [∀ n, Module.Finite (MonoidAlgebra ℤ G) (P.X n)]
    [∀ n, Module.Projective (MonoidAlgebra ℤ G) (P.X n)]
    [∀ n, Module.Finite (MonoidAlgebra ℤ G) ((homotopyCofiber f).X n)]
    [∀ n, Module.Projective (MonoidAlgebra ℤ G) ((homotopyCofiber f).X n)]
    (hP : ∀ n ≥ N, Subsingleton (P.X n)) :
    wallEulerChar (homotopyCofiber f) (max (d + 1) N) = wallEulerChar P N := by
  rw [wallEulerChar_homotopyCofiber f d N
    (coverNormalizedChainComplex_subsingleton_of_hasDimensionLT β d) hP,
    wallEulerChar_eq_zero_of_free (coverNormalizedChainComplex β) d, sub_zero]

end HigherToposTheory
