module

public import HigherToposTheory.Chapter2.NerveLeftFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

/-!

# Duality of left and right fibrations

Simplicial opposition exchanges the left and right horn inclusions. This
exchanges the corresponding right lifting tests and their left orthogonals,
as in HTT Definition 2.0.0.3 and Remark 2.0.0.7.

Keima Akasaka's [companion fibration duality](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/FibrationDuality.lean)
uses the same horn reversal to preserve quasicategories.

-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- A right fibration lifts against every horn whose omitted face index
is positive (HTT Definition 2.0.0.3). -/
def IsRightFibration {X Y : SSet.{u}} (p : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)), 0 < i → HasLiftingProperty (horn (n + 1) i).ι p

/-- A left anodyne map has the left lifting property against all left
fibrations (HTT Definition 2.0.0.3). -/
def IsLeftAnodyne {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  ∀ ⦃X Y : SSet.{u}⦄ (p : X ⟶ Y), IsLeftFibration p → HasLiftingProperty f p

/-- A right anodyne map has the left lifting property against all right
fibrations (HTT Definition 2.0.0.3). -/
def IsRightAnodyne {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  ∀ ⦃X Y : SSet.{u}⦄ (p : X ⟶ Y), IsRightFibration p → HasLiftingProperty f p

/-- The opposite of a horn inclusion is the horn inclusion at the reversed
index, using the standard simplex's opposite isomorphism on the codomain. -/
noncomputable def oppositeHornInclusionIso (n : ℕ) (i : Fin (n + 1)) :
    Arrow.mk (opFunctor.{u}.map (horn n i).ι) ≅ Arrow.mk (horn.{u} n i.rev).ι := by
  let a := (horn.{u} n i).op
  let e := stdSimplex.opIso.{u} ⦋n⦌
  have hr : Subcomplex.range (a.ι ≫ e.hom) = horn n i.rev := by
    rw [Subcomplex.range_comp, show Subcomplex.range a.ι = a from Subfunctor.range_ι _,
      ← Subcomplex.preimage_inv, IsIso.inv_eq_of_hom_inv_id e.hom_inv_id]
    exact op_horn i
  change Arrow.mk a.ι ≅ Arrow.mk (horn n i.rev).ι
  refine Arrow.isoMk (asIso (Subcomplex.toRange (a.ι ≫ e.hom)) ≪≫
    Subcomplex.eqToIso hr) e ?_
  change (asIso (Subcomplex.toRange (a.ι ≫ e.hom)) ≪≫ Subcomplex.eqToIso hr).hom ≫
    (horn n i.rev).ι = a.ι ≫ e.hom
  rw [Iso.trans_hom, asIso_hom, Subcomplex.eqToIso_hom, Category.assoc,
    Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]

private theorem lifts_oppositeHorn_iff {X Y : SSet.{u}} (p : X ⟶ Y)
    (n : ℕ) (i : Fin (n + 1)) :
    HasLiftingProperty (horn n i.rev).ι (opFunctor.map p) ↔
      HasLiftingProperty (horn n i).ι p :=
  (HasLiftingProperty.iff_of_arrow_iso_left (oppositeHornInclusionIso n i) _).symm.trans
    (opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence _ _)

/-- Reversing simplices preserves quasicategories. -/
theorem quasicategory_op {X : SSet.{u}} [X.Quasicategory] : X.op.Quasicategory := by
  let p := Limits.terminal.from X
  let t := Limits.terminalIsTerminal.isTerminalObj opEquivalence.{u}.functor
  apply (SSet.quasicategory_iff_of_isTerminal (opFunctor.map p) t).2
  refine ⟨?_⟩
  rintro _ _ _ @⟨n, i, hi, hj⟩
  have hir : 0 < i.rev := by
    rw [← Fin.rev_last, Fin.rev_lt_rev]
    exact hj
  have hjr : i.rev < Fin.last (n + 2) := by
    rw [← Fin.rev_zero, Fin.rev_lt_rev]
    exact hi
  rw [← Fin.rev_rev i]
  exact (lifts_oppositeHorn_iff p (n + 2) i.rev).2
    (SSet.mem_innerFibrations p _ (.intro i.rev hir hjr))

/-- Simplicial opposition exchanges left fibrations and right fibrations
(HTT Remark 2.0.0.7). -/
theorem isLeftFibration_iff_op_isRightFibration {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsLeftFibration p ↔ IsRightFibration (opFunctor.map p) := by
  constructor
  · intro h n i hi
    have hrev : i.rev < Fin.last (n + 1) := by
      rw [← Fin.rev_zero, Fin.rev_lt_rev]
      exact hi
    rw [← Fin.rev_rev i]
    exact (lifts_oppositeHorn_iff p (n + 1) i.rev).2 (h n i.rev hrev)
  · intro h n i hi
    have hrev : 0 < i.rev := by
      rw [← Fin.rev_last, Fin.rev_lt_rev]
      exact hi
    exact (lifts_oppositeHorn_iff p (n + 1) i).1 (h n i.rev hrev)

/-- Simplicial opposition sends a right fibration to a left fibration. -/
theorem isLeftFibration_op_of_isRightFibration {X Y : SSet.{u}} {p : X ⟶ Y}
    (h : IsRightFibration p) : IsLeftFibration (opFunctor.map p) := by
  intro n i hi
  have hrev : 0 < i.rev := by
    rw [← Fin.rev_last, Fin.rev_lt_rev]
    exact hi
  rw [← Fin.rev_rev i]
  exact (lifts_oppositeHorn_iff p (n + 1) i.rev).2 (h n i.rev hrev)

/-- Right fibrations are exactly the maps whose simplicial opposites are left fibrations. -/
theorem isRightFibration_iff_op_isLeftFibration {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsRightFibration p ↔ IsLeftFibration (opFunctor.map p) := by
  refine ⟨isLeftFibration_op_of_isRightFibration, ?_⟩
  intro h n i hi
  have hrev : i.rev < Fin.last (n + 1) := by
    rw [← Fin.rev_zero, Fin.rev_lt_rev]
    exact hi
  exact (lifts_oppositeHorn_iff p (n + 1) i).1 (h n i.rev hrev)

private def doubleOppositeArrowIso {X Y : SSet.{u}} (p : X ⟶ Y) :
    Arrow.mk (opFunctor.map (opFunctor.map p)) ≅ Arrow.mk p :=
  Arrow.isoMk (opFunctorCompOpFunctorIso.app X) (opFunctorCompOpFunctorIso.app Y)
    (opFunctorCompOpFunctorIso.hom.naturality p).symm

/-- Simplicial opposition exchanges left and right anodyne maps
(HTT Remark 2.0.0.7). -/
theorem isLeftAnodyne_iff_op_isRightAnodyne {A B : SSet.{u}} (f : A ⟶ B) :
    IsLeftAnodyne f ↔ IsRightAnodyne (opFunctor.map f) := by
  constructor
  · intro h X Y p hp
    have l := h (opFunctor.map p) (isLeftFibration_op_of_isRightFibration hp)
    have lop := (opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence f _).2 l
    exact (HasLiftingProperty.iff_of_arrow_iso_right _ (doubleOppositeArrowIso p)).1 lop
  · intro h X Y p hp
    apply (opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence f p).1
    exact h (opFunctor.map p) ((isLeftFibration_iff_op_isRightFibration p).1 hp)

end HigherToposTheory
