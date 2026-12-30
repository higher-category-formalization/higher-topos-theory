module

import HigherToposTheory.Chapter6.GiraudFromDescent

/-!
Examples for HTT Proposition 6.1.3.19.

The printed proof of disjointness feeds the degenerate square
`(i, j) ↦ σ(0, j)` into colimit descent; that square is both a pushout and a
pullback. In `Δ¹` it is the nonconstant projection square, whose corners
`(0, 0)` and `(1, 1)` go to different vertices.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open HigherToposTheory HigherToposTheory.DisjointCoproductPullback
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

namespace GiraudFromDescentExamples

/-- The projection square of `Δ¹` moves: it is not constant. -/
example : (stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 _) (𝟙 _)) ≫ snd (Δ[1] : SSet.{0}) Δ[1] ≠
    (stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 _) (𝟙 _)) ≫ snd (Δ[1] : SSet.{0}) Δ[1] := by
  intro h
  have := congrArg (fun f ↦ SSet.yonedaEquiv f) h
  simp only [Category.assoc, lift_snd, Category.comp_id] at this
  exact absurd (congrArg (fun x ↦ stdSimplex.obj₀Equiv x) this) (by decide)

/-- The projection square of `Δ¹` is a pushout square. -/
example : IsPushoutSquare (snd (Δ[1] : SSet.{0}) Δ[1]) := by
  simpa using GiraudDisjointness.isPushoutSquare_snd_comp (𝟙 (Δ[1] : SSet.{0}))

/-- The projection square of `Δ¹` is a pullback square. -/
example : IsPullbackSquare (snd (Δ[1] : SSet.{0}) Δ[1]) := by
  simpa using GiraudDisjointness.isPullbackSquare_snd_comp (𝟙 (Δ[1] : SSet.{0}))

/-- Consumer form of HTT Proposition 6.1.3.19: under colimit descent, a pushout
square with initial upper-left corner in a presentable quasicategory is a
pullback, and groupoid objects are effective. At universes `{0, 1}` no extra input is
needed. -/
example {X : SSet.{1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{0, 1} X) (hDesc : HasColimitDescent.{0, 1} X)
    (σ : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ X)
    (h0 : LeanFormalizations.Quasicategories.IsInitial X (upperLeftCorner σ))
    (hσ : IsPushoutSquare σ) (U : SimplicialObjectIn X) (hU : IsGroupoidObject U) :
    IsPullbackSquare σ ∧ IsEffectiveGroupoid U :=
  ⟨(htt61319_of_isPresentable hX hDesc).2.2.1 σ h0 hσ,
    (htt61319_of_isPresentable hX hDesc).2.2.2 U hU⟩

end GiraudFromDescentExamples
