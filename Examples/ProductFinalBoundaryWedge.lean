module

import HigherToposTheory.Chapter7.ProductFinalBoundaryWedge
import all Examples.ProductFiniteLimits
import all Examples.ConnectivityInvariance

/-!
A moving instance of the wedge inclusion from the proof of **HTT Lemma 7.3.3.5**.

Take `C` to be the walking isomorphism, in which both objects `x₀` and `x₁` are final, and
`D = Δ[1]` with final object `1`. Then `C₀ = C`, so the boundary
`(C₀ × D) ∪ (C × D₀)` is all of `C × Δ[1]`, while the wedge `({x₀} × Δ[1]) ∪ (C × {1})` misses
the vertex `(x₁, 0)`. The inclusion is nevertheless a categorical equivalence.
-/

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Examples.ProductFinalBoundaryWedge

open HigherToposTheory.Examples.ProductFiniteLimits
open HigherToposTheory.Examples.ConnectivityInvariance

noncomputable section

/-- The wedge inclusion for the walking isomorphism and `Δ[1]` is a categorical equivalence. -/
theorem categoricalEquivalences_coherentIso_deltaOne :
    categoricalEquivalences (Subcomplex.homOfLE
      (productWedge_le_productFinalBoundary (C := coherentIso.{0}) (D := Δ[1])
        (isFinal_coherentIso coherentIso.x₀) isFinal_v1)) :=
  categoricalEquivalences_productWedge_le_productFinalBoundary
    (isFinal_coherentIso coherentIso.x₀) isFinal_v1

/-- The vertex `(x₁, 0)` lies in the boundary. -/
theorem mem_productFinalBoundary_x₁_v0 :
    ((coherentIso.x₁, v0) : (coherentIso.{0} ⊗ (Δ[1] : SSet.{0})) _⦋0⦌) ∈
      (productFinalBoundary coherentIso.{0} (Δ[1] : SSet.{0})).obj (op ⦋0⦌) := by
  rw [productFinalBoundary_eq]
  exact Or.inl ⟨mem_finalObjectsSubcategory (isFinal_coherentIso _), trivial⟩

/-- The vertex `(x₁, 0)` does not lie in the wedge, so the inclusion is not an equality. -/
theorem not_mem_productWedge_x₁_v0 :
    ((coherentIso.x₁, v0) : (coherentIso.{0} ⊗ (Δ[1] : SSet.{0})) _⦋0⦌) ∉
      (productWedge coherentIso.x₀ v1).obj (op ⦋0⦌) := by
  rintro (⟨h, -⟩ | ⟨-, h⟩)
  · exact coherentIso_x₀_ne_x₁ ((mem_vertexSubcomplex_zero_iff _ _).1 h).symm
  · have := congrArg stdSimplex.obj₀Equiv ((mem_vertexSubcomplex_zero_iff _ _).1 h)
    exact absurd this (by decide)

end

end HigherToposTheory.Examples.ProductFinalBoundaryWedge
