module

import HigherToposTheory.Chapter5.CompactKanNormalizedCover
import HigherToposTheory.Chapter1.RealizedKanComparison
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection
import Mathlib.Data.ZMod.Defs

/-!
# Moving a vertex in a finite domination of covering chains

Include a point into the nerve of the codiscrete groupoid on two objects. The
homotopy from the composite through that point to the identity moves the other
vertex. The receiver gives a bounded projective model of the normalized chains
of the two-sheeted cover of the original nerve. The same point inclusion
shows that the original nerve is compact, so the compactness theorem also
applies to this cover.
-/

open CategoryTheory HomotopicalAlgebra Limits Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.WallNormalizedChainDomination

private abbrev X : SSet := nerve (Codiscrete Bool)

private def vertex (b : Bool) : X _⦋0⦌ := Codiscrete.equivFun.symm (fun _ ↦ b)

private def j : (Δ[0] : SSet) ⟶ X := SSet.const (vertex false)

private abbrev G := Multiplicative (ZMod 2)

private def α : X ⟶ BG G := SSet.const (ComposableArrows.mk₀ (SingleObj.star G))

private theorem X_kan : X.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
      (SSet.rlp_terminal_from_nerveCodiscrete Bool)))

private theorem j_homotopyInverse : HasSimplicialHomotopyInverse j := by
  let := X_kan
  exact homotopyInverse_of_terminal_point (vertex false)
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (SSet.rlp_terminal_from_nerveCodiscrete Bool))

theorem moving_prism_projective_model :
    ∃ s : X ⟶ X,
      s.app (op ⦋0⦌) (vertex true) = vertex false ∧
      Nonempty (SSet.Homotopy s (𝟙 X)) ∧
      ∃ (P : ChainComplex (ModuleCat (MonoidAlgebra ℤ G)) ℕ) (N : ℕ),
        Nonempty (HomotopyEquiv P (coverNormalizedChainComplex α)) ∧
        (∀ n, Module.Finite (MonoidAlgebra ℤ G) (P.X n)) ∧
        (∀ n, Module.Projective (MonoidAlgebra ℤ G) (P.X n)) ∧
        (∀ n ≥ N, Subsingleton (P.X n)) := by
  let := X_kan
  have hGeom := simplicialGeometricWeakEquivalences_of_homotopyInverse j_homotopyInverse
  obtain ⟨p, _, ⟨H⟩⟩ := j_homotopyInverse
  have hMove : (p ≫ j).app (op ⦋0⦌) (vertex true) = vertex false := by
    rw [show p ≫ j = SSet.const (vertex false) from SSet.comp_const _ _]
    simp [SSet.const]
  refine ⟨p ≫ j, hMove, ⟨H⟩, ?_⟩
  have H' : SSet.Homotopy ((p ≫ j) ≫ 𝟙 X) (𝟙 X) := by simpa using H
  exact exists_projective_normalizedCover_model_of_simplicial_domination hGeom H' α

theorem compact_cover_projective_model :
    ∃ (P : ChainComplex (ModuleCat (MonoidAlgebra ℤ G)) ℕ) (N : ℕ),
      Nonempty (HomotopyEquiv P (coverNormalizedChainComplex α)) ∧
      (∀ n, Module.Finite (MonoidAlgebra ℤ G) (P.X n)) ∧
      (∀ n, Module.Projective (MonoidAlgebra ℤ G) (P.X n)) ∧
      (∀ n ≥ N, Subsingleton (P.X n)) := by
  let Z : KanCat := ⟨X, X_kan⟩
  have hGeom := simplicialGeometricWeakEquivalences_of_homotopyInverse j_homotopyInverse
  exact exists_projective_normalizedCover_model_of_isCompactObject Z
    (isCompactObject_spaces_of_finite Z j hGeom) α

end HigherToposTheory.Examples.WallNormalizedChainDomination
