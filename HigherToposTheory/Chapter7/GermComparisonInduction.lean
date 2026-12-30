module

public import HigherToposTheory.Chapter7.SpacesConnectivityInduction

import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Connectivity induction for families of comparison maps

The proof of [HTT Corollary 7.1.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=726)
shows that a comparison map `α_F : colim_{Y ⊆ U} F(U) ⟶ (i^* F)(Y)` is `n`-connective by induction
on `n`, simultaneously for every sheaf `F`. The base case is
[HTT Corollary 7.1.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=725): every `α_F` is
surjective on path components. In the inductive step the induced map of fibre products
`* ×_{colim F} * ⟶ * ×_{(i^* F)(Y)} *` over two points is identified with `α_G` for another sheaf
`G = 1 ×_F 1`.

This module isolates that argument in the `∞`-category `spaces`. Let `α i : a i ⟶ b i` be a family
of morphisms of spaces indexed by an arbitrary type. Suppose that

1. every `α i` is an effective epimorphism (`0`-connective), and
2. the family is *closed under fibre products* (`IsFiberProductClosed`): for every index `i` and
   every pair of points `x, x'` of `a i`, the induced map of fibre products of final objects over
   `α i` (presented as a cube of pullback squares, as in
   `isNConnective_spaces_succ_of_forall_fiberProduct`) is equivalent, as an arrow, to `α j` for some
   index `j`.

Then every `α i` is `n`-connective for every `n` (`IsFiberProductClosed.isNConnective`), hence an
equivalence by Whitehead's theorem in `spaces` (`IsFiberProductClosed.isIso_homMk`, using
`IsNConnective.isIso_homMk_spaces`).

## Main results

- `IsFiberProductClosed`: closure of a family of comparison maps under fibre products of points.
- `IsFiberProductClosed.isNConnective`: the induction on `n`.
- `IsFiberProductClosed.isIso_homMk`: every member of the family is an equivalence.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

section GermComparisonInduction

variable {ι : Type v} {a b : ι → spaces.{u} _⦋0⦌}

/-- A family of morphisms of spaces `α i : a i ⟶ b i` is **closed under fibre products** if, for
every index `i` and every pair of points `x, x'` of `a i`, there is a cube
`K : (Δ¹ × Δ¹) × Δ¹ ⟶ spaces` whose `0`-face and `1`-face are pullback squares of final objects over
a morphism `f' : a' ⟶ b'` equivalent to `α i` (hitting the path components of `x` and `x'`), and
whose `(0, 0)`-edge `f₀` is equivalent, as an arrow, to `α j` for some index `j`.

In the proof of [HTT Corollary 7.1.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=726)
the edge `f₀` is the map of fibre products `* ×_{colim F} * ⟶ * ×_{(i^* F)(Y)} *` and `j`
corresponds to the sheaf `G = 1 ×_F 1`. -/
@[expose] def IsFiberProductClosed (α : ∀ i, Edge (a i) (b i)) : Prop :=
  ∀ (i : ι) (x x' : (spaces.vertexEquiv (a i)).obj _⦋0⦌),
    ∃ (K : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ spaces.{u})
      (a' b' : spaces.{u} _⦋0⦌) (f' : Edge a' b')
      (rA : Edge (a i) a') (rB : Edge (b i) b') (_ : IsIso (homMk rA)) (_ : IsIso (homMk rB))
      (_ : homMk (α i) ≫ homMk rB = homMk rA ≫ homMk f')
      (g₀ t₁₀ t₀₁ g₁ t₁₁ t₀₁' : spaces.{u} _⦋0⦌)
      (u₁ : Edge t₁₀ a') (u₂ : Edge t₀₁ a')
      (v₁ : Edge t₁₁ b') (v₂ : Edge t₀₁' b')
      (p₁ : Edge g₀ t₁₀) (p₂ : Edge g₀ t₀₁)
      (q₁ : Edge g₁ t₁₁) (q₂ : Edge g₁ t₀₁')
      (f₀ : Edge g₀ g₁) (j : ι)
      (e₀ : HomotopyCategory.mk g₀ ≅ HomotopyCategory.mk (a j))
      (e₁ : HomotopyCategory.mk g₁ ≅ HomotopyCategory.mk (b j)),
      IsPullbackSquare (SSet.ι₀ ≫ K) ∧
      IsPullbackSquare (SSet.ι₁ ≫ K) ∧
      IsSquareWithSides (SSet.ι₀ ≫ K) p₁ p₂ u₁ u₂ ∧
      IsSquareWithSides (SSet.ι₁ ≫ K) q₁ q₂ v₁ v₂ ∧
      IsFinal spaces.{u} t₁₀ ∧ IsFinal spaces.{u} t₀₁ ∧
      IsFinal spaces.{u} t₁₁ ∧ IsFinal spaces.{u} t₀₁' ∧
      lift (SSet.const (squareTensorVertex 1 1)) (𝟙 Δ[1]) ≫ K = SSet.yonedaEquiv.symm f'.edge ∧
      lift (SSet.const (squareTensorVertex 0 0)) (𝟙 Δ[1]) ≫ K = SSet.yonedaEquiv.symm f₀.edge ∧
      (∀ p : (spaces.vertexEquiv t₁₀).obj _⦋0⦌,
        π₀.mk ((spacesHom u₁).hom.app (op ⦋0⦌) p) = π₀.mk ((spacesHom rA).hom.app (op ⦋0⦌) x)) ∧
      (∀ p : (spaces.vertexEquiv t₀₁).obj _⦋0⦌,
        π₀.mk ((spacesHom u₂).hom.app (op ⦋0⦌) p) = π₀.mk ((spacesHom rA).hom.app (op ⦋0⦌) x')) ∧
      homMk f₀ ≫ e₁.hom = e₀.hom ≫ homMk (α j)

namespace IsFiberProductClosed

variable {α : ∀ i, Edge (a i) (b i)}

/-- **Connectivity induction.** If every member of a family of morphisms of spaces closed under fibre
products is an effective epimorphism, then every member is `n`-connective for every `n : ℕ`. -/
theorem isNConnective (hα : IsFiberProductClosed α) (h0 : ∀ i, IsEffectiveEpimorphism (α i))
    (n : ℕ) (i : ι) : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) (α i) := by
  induction n generalizing i with
  | zero => exact (isNConnective_zero_iff (α i)).2 (h0 i)
  | succ m ih =>
    refine isNConnective_spaces_succ_of_forall_fiberProduct (α i) m (h0 i) fun x x' ↦ ?_
    obtain ⟨K, a', b', f', rA, rB, hrA, hrB, hw, g₀, t₁₀, t₀₁, g₁, t₁₁, t₀₁', u₁, u₂, v₁, v₂,
      p₁, p₂, q₁, q₂, f₀, j, e₀, e₁, h₀, h₁, hs₀, hs₁, ht₁₀, ht₀₁, ht₁₁, ht₀₁', hf', hf₀,
      hx, hx', hcomm⟩ := hα i x x'
    exact ⟨K, a', b', f', rA, rB, hrA, hrB, hw, g₀, t₁₀, t₀₁, g₁, t₁₁, t₀₁', u₁, u₂, v₁, v₂,
      p₁, p₂, q₁, q₂, f₀, h₀, h₁, hs₀, hs₁, ht₁₀, ht₀₁, ht₁₁, ht₀₁', hf', hf₀, hx, hx',
      (isNConnective_iff_of_areHomotopic (areHomotopic_of_commSq e₀ e₁ hcomm) _).2 (ih j)⟩

/-- **Equivalence by connectivity induction.** Every member of a family of morphisms of spaces
which is closed under fibre products and consists of effective epimorphisms is an equivalence. This
is the formal structure of the proof of
[HTT Corollary 7.1.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=726).

The last step is Whitehead's theorem in `spaces` (`IsNConnective.isIso_homMk_spaces`): an
`∞`-connective morphism of spaces is an equivalence. -/
theorem isIso_homMk (hα : IsFiberProductClosed α) (h0 : ∀ i, IsEffectiveEpimorphism (α i))
    (i : ι) : IsIso (homMk (α i)) :=
  (isNConnective_top_iff.2 fun n ↦ hα.isNConnective h0 n i).isIso_homMk_spaces

end IsFiberProductClosed

end GermComparisonInduction

end

end HigherToposTheory
