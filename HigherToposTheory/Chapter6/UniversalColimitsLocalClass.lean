module

public import HigherToposTheory.Chapter6.LocalMorphismClasses
public import HigherToposTheory.Chapter6.SmallColimitDescent
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed

/-!
# Universal colimits and the local class of all morphisms

[HTT Theorem 6.1.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566), (1) ⇔ (2),
April 9, 2017. The class of all morphisms is stable under pullbacks and coproducts for trivial
reasons, so by criterion (3) of HTT Lemma 6.1.3.7 it is local exactly when Cartesian
transformations are stable under pushouts in `Fun(Δ¹, X)`.

## Main declarations

* `SmallColimitDescent.isLocalMorphismClass_univ_iff_hasCartesianArrowPushouts`: the class of all
  morphisms of an ∞-category with pullbacks and small universal colimits is local if and only if
  the Cartesian transformations are stable under pushouts.
* `SmallColimitDescent.universal_and_cartesianArrowPushouts_iff_isLocalMorphismClass_univ`:
  HTT Theorem 6.1.3.9, (1) ⇔ (2), for a presentable ∞-category.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.SmallColimitDescent

open LocalMorphismClasses

/-- In an ∞-category with pullbacks and `w`-small universal colimits, the class of all morphisms
is local if and only if Cartesian transformations are stable under pushouts in `Fun(Δ¹, X)`. -/
theorem isLocalMorphismClass_univ_iff_hasCartesianArrowPushouts {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X) :
    LocalMorphismClasses.IsLocalMorphismClass.{u, w} (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ X)) ↔
      HasCartesianArrowPushouts X := by
  rw [isLocalMorphismClass_iff_coproductAndPushoutDescent hp hColim hUniv]
  refine ⟨fun h σ hσ hN hW ↦ ?_, fun h ↦ ⟨fun _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial,
    fun σ hσ hN hW _ _ _ ↦ ?_⟩⟩
  · obtain ⟨hS, hE, -⟩ := h.2.2 σ hσ hN hW trivial trivial trivial
    exact ⟨hS, hE⟩
  · obtain ⟨hS, hE⟩ := h σ hσ hN hW
    exact ⟨hS, hE, trivial⟩

/-- **HTT Theorem 6.1.3.9, (1) ⇔ (2).** Let `X` be a presentable ∞-category. Small colimits in `X`
are universal and Cartesian transformations are stable under pushouts in `Fun(Δ¹, X)` if and only
if small colimits in `X` are universal and the class of all morphisms of `X` is local. -/
theorem universal_and_cartesianArrowPushouts_iff_isLocalMorphismClass_univ
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X) :
    HasSmallUniversalColimits.{u + 1, u} X ∧ HasCartesianArrowPushouts X ↔
      HasSmallUniversalColimits.{u + 1, u} X ∧
        LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
          (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)) :=
  and_congr_right fun hUniv ↦ (isLocalMorphismClass_univ_iff_hasCartesianArrowPushouts
    (ElementaryToposCartesianClosed.isCartesianFibration_arrowTarget_of_isPresentable hX)
    hX.2 hUniv).symm

end HigherToposTheory.SmallColimitDescent
