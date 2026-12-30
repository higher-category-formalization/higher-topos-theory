module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.LargeSheafification
import HigherToposTheory.Chapter7.SheafTopos
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Sheafification of presheaves of large spaces on the real line

Let `X` be the ∞-topos of sheaves of spaces on `ℝ`. By HTT Lemma 6.3.5.28 (1), the inclusion of the
sheaves of large spaces on `X` into the presheaves of large spaces has a left exact left adjoint
`L`. By HTT Lemma 6.3.5.28 (2), `L` carries presheaves with essentially small values to sheaves with
essentially small values. The examples apply this to the representable presheaves and to the
constant presheaf whose value is the discrete space on two points; the latter is not a sheaf, since
its value at the initial object is not contractible.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.LargeUniverseToposSheaves
open scoped Simplicial

/-- The discrete space on two points is essentially small. -/
private theorem isEssentiallySmallSpace_discreteKan_bool :
    IsEssentiallySmallSpace.{0} (discreteKan (ULift.{1} Bool)).obj :=
  ⟨_, fun _ ↦ small_of_injective (f := fun x : ULift.{1} Bool ↦ x.down) ULift.down_injective,
    (discreteKan (ULift.{1} Bool)).property, 𝟙 _, simplicialGeometricWeakEquivalences.of_isIso _⟩

/-- On the sheaves of spaces on `ℝ`, sheafification of large presheaves exists, is left exact and
extends the Yoneda embedding, and the sheafification of every representable presheaf has
essentially small values. -/
example :
    let X : SSet.{1} := sheavesOfSpace (ULift.{1} ℝ) spaces.{0}
    let : X.Quasicategory := (isInfinityTopos_sheavesOfSpace (ULift.{1} ℝ)).quasicategory
    ∃ L : printedPresheaves X ⟶ (largeSheaves.{0} X : SSet.{2}),
      IsQuasicategoryLeftAdjoint L (largeSheaves.{0} X).ι ∧ IsLeftExact L ∧
        AreHomotopic (printedYonedaEmbedding X ≫ L) (smallToLargeSheaves.{0} X) ∧
        ∀ V, HasEssentiallySmallValues ((L ≫ (largeSheaves.{0} X).ι).app (op ⦋0⦌)
          ((printedYonedaEmbedding X).app (op ⦋0⦌) V)) := by
  intro X _
  have hX := isInfinityTopos_sheavesOfSpace (ULift.{1} ℝ)
  obtain ⟨L, hL, hlex, hj⟩ := exists_leftExact_leftAdjoint_largeSheaves_ι hX
  exact ⟨L, hL, hlex, hj, fun V ↦ hasEssentiallySmallValues_sheafification hX hL
    (hasEssentiallySmallValues_printedYonedaEmbedding
      (InfinityToposIsSemitopos.isLocallySmallQuasicategory_of_isInfinityTopos.{0, 1} hX) V)⟩

/-- The sheafification of the constant presheaf on the sheaves of spaces on `ℝ` with value the
discrete space on two points has essentially small values. -/
example :
    let X : SSet.{1} := sheavesOfSpace (ULift.{1} ℝ) spaces.{0}
    let : X.Quasicategory := (isInfinityTopos_sheavesOfSpace (ULift.{1} ℝ)).quasicategory
    let F : (printedPresheaves X) _⦋0⦌ := functionSpaceVertexEquiv _ _
      (SSet.const (spaces.ofKan (discreteKan (ULift.{1} Bool))))
    ∀ L : printedPresheaves X ⟶ (largeSheaves.{0} X : SSet.{2}),
      IsQuasicategoryLeftAdjoint L (largeSheaves.{0} X).ι →
        HasEssentiallySmallValues ((L ≫ (largeSheaves.{0} X).ι).app (op ⦋0⦌) F) := by
  intro X _ F L hL
  refine hasEssentiallySmallValues_sheafification (isInfinityTopos_sheavesOfSpace (ULift.{1} ℝ))
    hL fun x ↦ ?_
  simp only [presheafValue, F, presheafMap]
  exact isEssentiallySmallSpace_discreteKan_bool
