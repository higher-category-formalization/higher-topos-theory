module

public import HigherToposTheory.Chapter5.CompactKanFiniteDomination
public import HigherToposTheory.Chapter5.WallNormalizedChainDomination

/-!
# Projective normalized covering-chain models of compact Kan complexes

The finite simplicial domination of a compact space gives a bounded projective
chain model for the normalized chains of each cover classified on the original
Kan complex.
-/

public section

open CategoryTheory

universe u

namespace HigherToposTheory

/-- If a Kan complex represents a compact object of spaces, the normalized
chains of any cover classified on it have a bounded finitely generated
projective model over the group ring. -/
theorem exists_projective_normalizedCover_model_of_isCompactObject
    {G : Type u} [Group G] (X : KanCat.{u})
    (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X)) (α : X.obj ⟶ BG G) :
    ∃ (P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ) (N : ℕ),
      Nonempty (HomotopyEquiv P (coverNormalizedChainComplex α)) ∧
      (∀ n, Module.Finite (MonoidAlgebra ℤ G) (P.X n)) ∧
      (∀ n, Module.Projective (MonoidAlgebra ℤ G) (P.X n)) ∧
      (∀ n ≥ N, Subsingleton (P.X n)) := by
  obtain ⟨D⟩ := (isCompactObject_spaces_iff_nonempty_simplicialFiniteDomination X).1 hX
  exact exists_projective_normalizedCover_model_of_simplicial_domination
    D.geometricWeakEquivalence_unit D.homotopy α

end HigherToposTheory
