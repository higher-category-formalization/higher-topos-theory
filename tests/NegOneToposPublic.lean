module

import HigherToposTheory

/-! Public root import regression test for `HigherToposTheory.Chapter6.NegOneTopos`
(HTT Remark 6.4.1.4). -/

open HigherToposTheory

example : List Lean.Name :=
  [``IsNegOneTopos,
    ``contractibleKan_truncatedObjects_neg_two,
    ``categoricalEquivalences_from_truncatedObjects_neg_two,
    ``IsNegOneTopos.quasicategory,
    ``IsNegOneTopos.of_categoricalEquivalences,
    ``isNegOneTopos_iff_of_categoricalEquivalences,
    ``IsNegOneTopos.admitsFiniteColimits_op,
    ``IsNegOneTopos.isTruncatedObject,
    ``IsNegOneTopos.isFinal,
    ``IsNegOneTopos.nonempty,
    ``IsInfinityTopos.isNegOneTopos_truncatedObjects,
    ``IsNTopos.isNegOneTopos_truncatedObjects,
    ``isNegOneTopos_truncatedPresheaves,
    ``isNegOneTopos_stdSimplex_zero,
    ``isNegOneTopos_terminal,
    ``IsNegOneTopos.kanComplex,
    ``IsNegOneTopos.trivialKanFibrations_toPoint,
    ``IsNegOneTopos.categoricalEquivalences_toPoint,
    ``IsNegOneTopos.isCategoricalEquivalence_toPoint,
    ``isNegOneTopos_iff_categoricalEquivalences_toPoint,
    ``isNegOneTopos_iff_isCategoricalEquivalence_toPoint,
    ``isNegOneTopos_iff_trivialKanFibrations_toPoint,
    ``isNegOneTopos_iff_nonempty_and_forall_isFinal,
    ``IsNegOneTopos.categoricalEquivalences_of_hom,
    ``IsNegOneTopos.exists_categoricalEquivalences,
    ``IsNegOneTopos.exists_isCategoricalEquivalence,
    ``isNegOneTopos_of_leftExactLocalization,
    ``isNegOneTopos_iff_exists_leftExactLocalization]

open CategoryTheory SSet in
open scoped Simplicial in
example : IsNegOneTopos.{0, 1} (Δ[0] : SSet.{1}) :=
  isNegOneTopos_stdSimplex_zero

open CategoryTheory SSet in
example {X Y : SSet.{1}} (hX : IsNegOneTopos.{0, 1} X) (hY : IsNegOneTopos.{0, 1} Y) :
    ∃ e : X ⟶ Y, categoricalEquivalences e :=
  hX.exists_categoricalEquivalences hY

open CategoryTheory SSet in
example {X : SSet.{1}} (h : IsNegOneTopos.{0, 1} X) :
    ∃ C : SSet.{0}, C.Quasicategory ∧
      ∃ (L : (truncatedObjects (-2) (PresheafAmbient.presheaves.{0, 1} C)).toSSet ⟶ X)
        (R : X ⟶ (truncatedObjects (-2) (PresheafAmbient.presheaves.{0, 1} C)).toSSet),
        IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧ IsLeftExact L ∧
          ∃ κ : Cardinal.{0}, IsKappaContinuousOfSize (L ≫ R) κ :=
  h
