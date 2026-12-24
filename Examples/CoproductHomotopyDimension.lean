module

import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter7.CoproductHomotopyDimension
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import Examples.GeometricMorphismHomotopyDimension
import all Examples.GeometricMorphismHomotopyDimension
import all HigherToposTheory.Chapter4.StrongRetractionColimit

/-!
# Examples for HTT 7.2.1.5

Coproducts of copies of the ∞-topos of spaces in `RTop`.

- A coproduct of a nonempty small family of copies has homotopy dimension at most `0` and not at
  most `-1`. A coproduct of the empty family has homotopy dimension at most `-1`
  (this is used in the next item and is not a separate statement).
- So the ∞-topos of spaces is not a coproduct of the empty family: it is not an initial object of
  `RTop`.
- The hypothesis on the diagram can be met: the constant cone on one copy is a coproduct diagram.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheoryExamples.CoproductHomotopyDimension

open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension

variable {A : Type 2} {q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{2}) ⟶ rTop.{0}}

/-- A coproduct in `RTop` of a nonempty small family of copies of the ∞-topos of spaces has homotopy
dimension at most `0` but not at most `-1`. -/
theorem homotopyDimension_copower [Small.{0} A] [Nonempty A] {X : SSet.{1}}
    (hX : IsInfinityTopos.{0, 1} X) (hq : IsCoproductDiagram q)
    (hq₀ : colimitConeDiagram q = discreteDiagram fun _ ↦ toposVertex spacesTopos)
    (hq₁ : colimitConeApex q = toposVertex hX) {t : X _⦋0⦌} (ht : IsFinal X t) :
    HasHomotopyDimensionLE X t 0 ∧ ¬ HasHomotopyDimensionLE X t ⊥ := by
  obtain ⟨s, hs⟩ := spacesTopos.connectivityAmbient.exists_isFinal
  have h := hq.hasHomotopyDimensionLE_iff hX (fun _ ↦ spacesTopos) hq₀ hq₁ ht fun _ ↦ hs
  rw [h, h]
  exact ⟨fun _ ↦ hasHomotopyDimensionLE_zero_spaces hs,
    fun h ↦ not_hasHomotopyDimensionLE_bot_spaces hs (h (Classical.arbitrary A))⟩

/-- The ∞-topos of spaces is not a coproduct in `RTop` of the empty family. -/
theorem not_isCoproductDiagram_empty [IsEmpty A]
    (hq₁ : colimitConeApex q = toposVertex spacesTopos) : ¬ IsCoproductDiagram q := by
  intro hq
  obtain ⟨s, hs⟩ := spacesTopos.connectivityAmbient.exists_isFinal
  have : Small.{0} A := small_of_injective (β := PEmpty.{1}) (f := isEmptyElim) isEmptyElim
  exact not_hasHomotopyDimensionLE_bot_spaces hs
    ((hq.hasHomotopyDimensionLE_iff spacesTopos (Y := isEmptyElim) isEmptyElim
      (by ext d y; exact isEmptyElim (y.obj 0).as) hq₁ hs
        (s := isEmptyElim) isEmptyElim ⊥).2 isEmptyElim)

/-- The constant cone on one copy of the ∞-topos of spaces is a coproduct diagram in `RTop`, on the
family with this one member. -/
theorem exists_isCoproductDiagram_unique [Unique A] :
    ∃ q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{2}) ⟶ rTop.{0},
      IsCoproductDiagram q ∧
        colimitConeDiagram q = discreteDiagram (fun _ ↦ toposVertex spacesTopos) ∧
          colimitConeApex q = toposVertex spacesTopos := by
  let v := toposVertex spacesTopos
  let e : nerve (Discrete A) ≅ (Δ[0] : SSet.{2}) :=
    discreteNerveIsoCoproduct A ≪≫ coproductUniqueIso _
  refine ⟨SSet.const v, ?_, ?_, ?_⟩
  · have h := (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) _).1
      (isColimitDiagram_constPoint v)
    rwa [SSet.comp_const] at h
  · refine (SSet.comp_const _ _).trans ?_
    rw [← cancel_epi (discreteNerveIsoCoproduct A).inv]
    refine Sigma.hom_ext _ _ fun a ↦ ?_
    rw [← Category.assoc, ← Category.assoc, discreteNerveIsoCoproduct_inv_comp_ι,
      discreteNerveVertex_comp_discreteDiagram, SSet.comp_const, SSet.yonedaEquiv_symm_zero]
  · exact (congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans (SSet.yonedaEquiv_const v)

/-- The theorem applied to an actual coproduct diagram, in the direction from the coproduct to its
summand. -/
example [Unique A] {t : spaces.{0} _⦋0⦌} (ht : IsFinal _ t) (n : WithBot ℕ)
    (h : HasHomotopyDimensionLE spaces.{0} t n) : 0 ≤ n := by
  have : Small.{0} A := small_of_injective (β := PUnit.{1}) (f := fun _ ↦ ⟨⟩)
    fun _ _ _ ↦ Subsingleton.elim _ _
  obtain ⟨q, hq, hq₀, hq₁⟩ := exists_isCoproductDiagram_unique (A := A)
  cases n with
  | bot => exact ((homotopyDimension_copower spacesTopos hq hq₀ hq₁ ht).2 h).elim
  | coe n => exact WithBot.coe_le_coe.2 n.zero_le

end HigherToposTheoryExamples.CoproductHomotopyDimension
