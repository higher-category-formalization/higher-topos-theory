module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter6.LargeSheafificationFibers

/-!
# Essentially small homotopy fibers of large spaces

The first example passes from a strict pullback of Kan complexes to the pullback square of
`Ŝ = spaces.{1}` that it gives, and back: the strict pullback of a Kan fibration with essentially
small fibers along a map out of an essentially small Kan complex is essentially small. Here the
fiber condition is only imposed over the image of the base. The second example instantiates it with
the discrete space on two points.
-/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

/-- The discrete space on two points is essentially small. -/
private theorem isEssentiallySmallSpace_discreteKan_bool :
    IsEssentiallySmallSpace.{0} (discreteKan (ULift.{1} Bool)).obj :=
  ⟨_, fun _ ↦ small_of_injective (f := fun x : ULift.{1} Bool ↦ x.down) ULift.down_injective,
    (discreteKan (ULift.{1} Bool)).property, 𝟙 _, simplicialGeometricWeakEquivalences.of_isIso _⟩

/-- A strict pullback of Kan complexes, read as a pullback square of `spaces.{1}`: the pullback
of a Kan fibration `p` along `g : A ⟶ G` is essentially small when `A` is and the fibers of `p`
over the image of `g` are. -/
example {A B G : KanCat.{1}} (p : B ⟶ G) [Fibration p.hom] (g : A ⟶ G)
    (hA : IsEssentiallySmallSpace.{0} A.obj)
    (hp : ∀ a, IsEssentiallySmallSpace.{0}
      (pullback p.hom (SSet.const (g.hom.app _ a) : (Δ[0] : SSet.{1}) ⟶ G.obj))) :
    IsEssentiallySmallSpace.{0} (pullback g.hom p.hom) := by
  have := A.property; have := B.property; have := G.property
  have hQ := IsPullback.of_hasPullback g.hom p.hom
  have : (pullback g.hom p.hom).KanComplex := kanComplex_of_isPullback hQ.flip
  let q₁ : KanCat.of (pullback g.hom p.hom) ⟶ A := ObjectProperty.homMk (pullback.fst g.hom p.hom)
  let q₂ : KanCat.of (pullback g.hom p.hom) ⟶ B := ObjectProperty.homMk (pullback.snd g.hom p.hom)
  have h := IsPullbackSquare.isEssentiallySmallSpace_of_hasEssentiallySmallFiberAt
    (isPullbackSquare_strictKanSquareNerve_of_fibration_bottom _ _ _ _ hQ)
    (isSquareWithSides_strictKanSquareNerve q₁ q₂ g p hQ.w) hA fun a ↦ by
      have h := (hasEssentiallySmallFiberAt_iff_of_fibration p.hom (g.hom.app _ a)).2 (hp a)
      exact (spacesHom_spacesEdgeOfHom p).symm ▸ (spacesHom_spacesEdgeOfHom g).symm ▸ h
  rwa [spaces.vertexEquiv_ofKan] at h

/-- The identity of the discrete space on two points is a Kan fibration with essentially small
fibers, so its pullback along itself is essentially small. -/
example : IsEssentiallySmallSpace.{0}
    (pullback (𝟙 (discreteKan (ULift.{1} Bool)).obj) (𝟙 (discreteKan (ULift.{1} Bool)).obj)) := by
  have := (discreteKan (ULift.{1} Bool)).property
  refine isEssentiallySmallSpace_pullback_of_fibration _ _ isEssentiallySmallSpace_discreteKan_bool
    fun a ↦ ?_
  exact isEssentiallySmallSpace_fiber_of_fibration _ isEssentiallySmallSpace_discreteKan_bool
    isEssentiallySmallSpace_discreteKan_bool _
