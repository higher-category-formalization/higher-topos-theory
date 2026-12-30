module

import HigherToposTheory.Chapter6.NToposGiraudAxioms
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.SliceGeometricMorphism

/-!
Examples for HTT Proposition 6.4.4.9 (i)–(iii).

The printed proof of (iii) forms a pushout square in `O_X = Fun(Δ¹, X)` whose
vertex `(i, j)` is the arrow `t ↦ σ(min(t, i), j)`. For the projection square
`σ(i, j) = j` of `Δ¹`, that square is a pushout in `Fun(Δ¹, Δ¹)` and it moves:
its corners `(0, 0)` and `(0, 1)` are the two distinct constant arrows.

At `n = ∞` the class `truncatedArrows X ⊤` is every arrow. In an ∞-topos it is
local by HTT Proposition 6.2.3.14, since every class descends along effective
epimorphisms. So the locality hypothesis holds there and the theorem applies
with all hypotheses discharged.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open HigherToposTheory HigherToposTheory.NToposGiraud HigherToposTheory.DisjointCoproductPullback
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

namespace NToposGiraudExamples

/-- The arrow-category square of the projection square of `Δ¹` is a pushout. -/
example : IsPushoutSquare (arrowSquare (snd (Δ[1] : SSet.{0}) Δ[1])) :=
  isPushoutSquare_arrowSquare _ (by
    simpa using GiraudDisjointness.isPushoutSquare_snd_comp (𝟙 (Δ[1] : SSet.{0})))

/-- The arrow-category square moves: its corners `(0, 0)` and `(0, 1)` differ. -/
example : arrowVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
      arrowSquareVertical 0 ≫ arrowSquare (snd (Δ[1] : SSet.{0}) Δ[1]))) ≠
    arrowVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ arrowSquareVertical 0 ≫
      arrowSquare (snd (Δ[1] : SSet.{0}) Δ[1]))) := by
  intro h
  rw [← Category.assoc (stdSimplex.δ (1 : Fin 2)), ← Category.assoc (stdSimplex.δ (0 : Fin 2)),
    arrowVertexEquiv_comp_arrowSquare, arrowVertexEquiv_comp_arrowSquare, cube_snd] at h
  have := congrArg (fun f ↦ stdSimplex.obj₀Equiv
    (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f))) h
  simp [arrowSquareVertical, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const,
    SSet.yonedaEquiv_const] at this
  exact absurd this (by decide)

/-- For `n = 1` the class is the class of monomorphisms, and for `n = ∞` it is
every arrow. -/
example {X : SSet.{0}} [X.Quasicategory] :
    truncatedArrows X 1 = truncatedEdges X (-1) ∧ truncatedArrows X ⊤ = Set.univ :=
  ⟨Set.ext fun f ↦ mem_truncatedArrows_one_iff f, truncatedArrows_top X⟩

/-- The locality hypothesis at `n = ∞` holds in every ∞-topos: the class of all
arrows is local (HTT Proposition 6.2.3.14). -/
theorem isLocalMorphismClass_truncatedArrows_top {X : SSet.{1}} (hX : IsInfinityTopos.{0, 1} X) :
    let : X.Quasicategory := hX.quasicategory_ambient
    IsLocalMorphismClass.{1, 0} (truncatedArrows X ⊤) := by
  intro
  rw [truncatedArrows_top]
  exact (hX.isLocalMorphismClass_iff_descendsAlongEffectiveEpimorphisms
    (fun _ _ _ ↦ Set.mem_univ _) (fun _ _ _ _ _ ↦ Set.mem_univ _)).2
    fun _ _ _ _ ↦ Set.mem_univ _

/-- HTT 6.4.4.9 (i)–(iii) at `n = ∞` with every hypothesis discharged: an
∞-topos has disjoint coproducts. -/
example {X : SSet.{1}} (hX : IsInfinityTopos.{0, 1} X) :
    let : X.Quasicategory := hX.quasicategory_ambient
    DisjointCoproductPullback.HasDisjointCoproducts X := by
  intro
  exact (htt6449_giraud_i_ii_iii le_top hX.isPresentableQuasicategory trivial
    hX.hasSmallUniversalColimits (isLocalMorphismClass_truncatedArrows_top hX)).2.2

end NToposGiraudExamples
