module

public import HigherToposTheory.Chapter5.SimplicialCoveringHomology

import all HigherToposTheory.Chapter5.SimplicialCoveringHomology
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Homotopy invariance of normalized covering chains

The actual normalized equivariant chain map of a geometric weak equivalence into a Kan complex
is a chain homotopy equivalence. Its terms are free over `ℤ[G]`, so the conclusion follows
from the comparison theorem for nonnegative projective complexes.
-/

public section

open CategoryTheory

universe u

namespace HigherToposTheory

variable {G : Type u} [Group G]

/-- A geometric weak equivalence into a Kan complex induces an equivariant quasi-isomorphism
on normalized covering chains. -/
theorem quasiIso_coverNormalizedChainComplexMap_of_geometric {K X : SSet.{u}} [X.KanComplex]
    {f : K ⟶ X} (hf : simplicialGeometricWeakEquivalences f) (α : X ⟶ BG G) :
    QuasiIso (coverNormalizedChainComplexMap f α) := by
  have hFactor :
      coverNormalizedChainComplexMap f α =
        coverFromNormalized (f ≫ α) ≫ coverChainComplexMap f α ≫ coverToNormalized α := by
    ext n x
    rfl
  rw [hFactor]
  let : QuasiIso (coverChainComplexMap f α) := quasiIso_coverChainComplexMap_of_geometric hf α
  infer_instance

/-- The normalized cover-chain map of a geometric weak equivalence into a Kan complex
has a chain homotopy inverse over the group ring. -/
theorem exists_coverNormalizedChainComplexMap_homotopyEquiv_of_geometric
    {K X : SSet.{u}} [X.KanComplex] {f : K ⟶ X}
    (hf : simplicialGeometricWeakEquivalences f) (α : X ⟶ BG G) :
    ∃ e : HomotopyEquiv (coverNormalizedChainComplex (f ≫ α)) (coverNormalizedChainComplex α),
      e.hom = coverNormalizedChainComplexMap f α := by
  let : ∀ n, Projective ((coverNormalizedChainComplex (f ≫ α)).X n) := fun _ ↦ inferInstance
  let : ∀ n, Projective ((coverNormalizedChainComplex α).X n) := fun _ ↦ inferInstance
  exact (ChainComplex.quasiIso_iff_of_projective _).mp
    (quasiIso_coverNormalizedChainComplexMap_of_geometric hf α)

end HigherToposTheory
