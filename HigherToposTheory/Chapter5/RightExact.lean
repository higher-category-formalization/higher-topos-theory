module

public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter5.Filtered
public import LeanFormalizations.Quasicategories.FilteredRightFibrationInitialFiber
public import LeanFormalizations.Quasicategories.KappaFilteredProducts
public import LeanFormalizations.Quasicategories.KappaLeftExact
public import LeanFormalizations.Quasicategories.KappaRightExactPointTest
public import LeanFormalizations.Quasicategories.RightExactInitialVertices

/-!
# κ-right exact functors

HTT Definition 5.3.2.1 and Remark 5.3.2.2 (April 9, 2017, printed p. 389,
[PDF p. 407](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=407)),
with Proposition 5.3.2.5, partial results towards Proposition 5.3.2.4, and
Lemma 5.3.2.7 for strongly initial vertices (`IsKappaRightExact.isInitial_image`).
The printed form of Lemma 5.3.2.7, for initial objects in the sense of the
dual of Definition 1.2.12.1, is `IsKappaRightExact.isHInitial_image` in the
leaf module `HigherToposTheory.Chapter5.RightExactHInitial`.
The Book predicates use the Book right and left fibrations and the Book
`κ`-filteredness of HTT Definition 5.3.1.7. They are equivalent to the
[shared predicates](https://github.com/higher-category-formalization/lean-formalizations/blob/df2ec519b7c4e00f5102a66cdfff5681f5431e63/LeanFormalizations/Quasicategories/KappaRightExact.lean)
`LeanFormalizations.Quasicategories.IsKappaRightExact` and
`LeanFormalizations.Quasicategories.IsKappaLeftExact`, whose theorems we reuse.

## Set-theoretic scope

The cardinal `κ : Cardinal.{v}` and the `κ`-smallness of diagram shapes are
as in `HigherToposTheory.Chapter5.Filtered`. For a functor in `SSet.{u}` the
test right fibrations `B' ⟶ B` range over total spaces in the same universe
`SSet.{u}`, and the pullbacks `A ×_B B'` are the chosen pullbacks there. The
universe `u` is the universe U of small sets of HTT §1.2.15, or a larger
universe containing `A` and `B`. Proposition 5.3.2.5 reduces the test in
this universe to the point overcategories `B_{/B}`. The comparison of those
overcategory pullbacks in `HigherToposTheory.Chapter5.RightExactUniverse`
establishes invariance under enlargement of the test universe.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u v w

namespace HigherToposTheory

/-- HTT Definition 5.3.2.1. Let `F : A ⟶ B` be a functor between
∞-categories and `κ` a regular cardinal. Then `F` is `κ`-right exact if for
every right fibration `B' ⟶ B` with `B'` `κ`-filtered, the ∞-category
`A ×_B B'` is `κ`-filtered. -/
def IsKappaRightExact {A B : SSet.{u}} (F : A ⟶ B) (κ : Cardinal.{v}) : Prop :=
  A.Quasicategory ∧ B.Quasicategory ∧ κ.IsRegular ∧
    ∀ ⦃E : SSet.{u}⦄ (p : E ⟶ B), IsRightFibration p → IsKappaFiltered E κ →
      IsKappaFiltered (pullback F p) κ

/-- A functor is right exact if it is `ω`-right exact (HTT Definition 5.3.2.1). -/
abbrev IsRightExact {A B : SSet.{u}} (F : A ⟶ B) : Prop :=
  IsKappaRightExact F Cardinal.aleph0.{u}

/-- The Book predicate is the shared `κ`-right exactness predicate. -/
theorem isKappaRightExact_iff_shared {A B : SSet.{u}} (F : A ⟶ B) (κ : Cardinal.{v}) :
    IsKappaRightExact F κ ↔ LeanFormalizations.Quasicategories.IsKappaRightExact F κ := by
  constructor
  · rintro ⟨hA, hB, hκ, h⟩
    exact ⟨hA, hB, hκ, fun p hp hE ↦ (isKappaFiltered_iff_shared _ κ).1
      (h p ((isRightFibration_iff_rightFibrations p).2 hp) ((isKappaFiltered_iff_shared _ κ).2 hE))⟩
  · intro h
    exact ⟨h.sourceQuasicategory, h.targetQuasicategory, h.isRegular, fun _ p hp hE ↦
      (isKappaFiltered_iff_shared _ κ).2 (h.baseChange p
        ((isRightFibration_iff_rightFibrations p).1 hp) ((isKappaFiltered_iff_shared _ κ).1 hE))⟩

/-- `κ`-right exactness does not depend on the universe in which the
cardinal `κ` is taken. -/
theorem isKappaRightExact_lift_iff {A B : SSet.{u}} (F : A ⟶ B) (κ : Cardinal.{v}) :
    IsKappaRightExact F (Cardinal.lift.{w} κ) ↔ IsKappaRightExact F κ := by
  simp only [IsKappaRightExact, Cardinal.isRegular_lift_iff, isKappaFiltered_lift_iff]

/-- A simplicial set is `κ`-cofiltered if its opposite is `κ`-filtered. -/
abbrev IsKappaCofiltered (C : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  IsKappaFiltered C.op κ

/-- HTT Remark 5.3.2.2. The dual of Definition 5.3.2.1: a functor `G : A ⟶ B`
between ∞-categories is `κ`-left exact if for every left fibration `B' ⟶ B`
with `B'` `κ`-cofiltered, the ∞-category `A ×_B B'` is `κ`-cofiltered. -/
def IsKappaLeftExact {A B : SSet.{u}} (G : A ⟶ B) (κ : Cardinal.{v}) : Prop :=
  A.Quasicategory ∧ B.Quasicategory ∧ κ.IsRegular ∧
    ∀ ⦃E : SSet.{u}⦄ (p : E ⟶ B), IsLeftFibration p → IsKappaCofiltered E κ →
      IsKappaCofiltered (pullback G p) κ

/-- A functor is left exact if it is `ω`-left exact. -/
abbrev IsLeftExact {A B : SSet.{u}} (G : A ⟶ B) : Prop :=
  IsKappaLeftExact G Cardinal.aleph0.{u}

/-- The Book predicate is the shared `κ`-left exactness predicate. -/
theorem isKappaLeftExact_iff_shared {A B : SSet.{u}} (G : A ⟶ B) (κ : Cardinal.{v}) :
    IsKappaLeftExact G κ ↔ LeanFormalizations.Quasicategories.IsKappaLeftExact G κ := by
  constructor
  · rintro ⟨hA, hB, hκ, h⟩
    exact ⟨hA, hB, hκ, fun p hp hE ↦ (isKappaFiltered_iff_shared _ κ).1
      (h p ((isLeftFibration_iff_leftFibrations p).2 hp) ((isKappaFiltered_iff_shared _ κ).2 hE))⟩
  · intro h
    exact ⟨h.sourceQuasicategory, h.targetQuasicategory, h.isRegular, fun _ p hp hE ↦
      (isKappaFiltered_iff_shared _ κ).2 (h.baseChange p
        ((isLeftFibration_iff_leftFibrations p).1 hp) ((isKappaFiltered_iff_shared _ κ).1 hE))⟩

/-- The dual theory of HTT Remark 5.3.2.2 is obtained by passing to opposites:
`G` is `κ`-left exact exactly when `Gᵒᵖ` is `κ`-right exact. -/
theorem isKappaLeftExact_iff_op {A B : SSet.{u}} (G : A ⟶ B) (κ : Cardinal.{v}) :
    IsKappaLeftExact G κ ↔ IsKappaRightExact (SSet.opFunctor.map G) κ := by
  rw [isKappaLeftExact_iff_shared, isKappaRightExact_iff_shared]
  exact LeanFormalizations.Quasicategories.isKappaLeftExact_iff_op_rightExact G

/-- HTT Proposition 5.3.2.4(1). A composite of `κ`-right exact functors is
`κ`-right exact. -/
theorem IsKappaRightExact.comp {A B C : SSet.{u}} {κ : Cardinal.{v}} {F : A ⟶ B} {G : B ⟶ C}
    (hF : IsKappaRightExact F κ) (hG : IsKappaRightExact G κ) : IsKappaRightExact (F ≫ G) κ :=
  (isKappaRightExact_iff_shared _ κ).2
    (((isKappaRightExact_iff_shared F κ).1 hF).comp ((isKappaRightExact_iff_shared G κ).1 hG))

/-- A simplicial isomorphism of ∞-categories is `κ`-right exact, the
isomorphism case of HTT Proposition 5.3.2.4(2). -/
theorem isKappaRightExact_of_isIso {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (F : A ⟶ B) [IsIso F] : IsKappaRightExact F κ :=
  (isKappaRightExact_iff_shared F κ).2
    (LeanFormalizations.Quasicategories.isKappaRightExact_of_isIso hκ F)

/-- A simplicial isomorphism of ∞-categories is `κ`-left exact. -/
theorem isKappaLeftExact_of_isIso {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (G : A ⟶ B) [IsIso G] : IsKappaLeftExact G κ :=
  have : A.op.Quasicategory := quasicategory_op
  have : B.op.Quasicategory := quasicategory_op
  (isKappaLeftExact_iff_op G κ).2 (isKappaRightExact_of_isIso hκ (SSet.opFunctor.map G))

/-- A simplicial isomorphism of ∞-categories is left exact. -/
theorem isLeftExact_of_isIso {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (G : A ⟶ B)
    [IsIso G] : IsLeftExact G :=
  isKappaLeftExact_of_isIso Cardinal.isRegular_aleph0 G

/-- The overcategory `B_{/B}` of an object of an ∞-category is `κ`-filtered for
every regular cardinal `κ`, since the identity is strongly final (proof of HTT
Proposition 5.3.2.5). -/
theorem isKappaFiltered_simplicialOvercategory_point {B : SSet.{u}} [B.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (y : B _⦋0⦌) :
    IsKappaFiltered (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B)) κ :=
  (isKappaFiltered_iff_of_iso (simplicialOvercategoryIsoShared _) κ).2
    ((isKappaFiltered_iff_shared _ κ).2
      (LeanFormalizations.Quasicategories.isKappaFiltered_pointOvercategory hκ y))

/-- The implication (1) ⇒ (2) of HTT Proposition 5.3.2.5: if `F : A ⟶ B` is
`κ`-right exact, then `A ×_B B_{/B}` is `κ`-filtered for every object `B`. -/
theorem IsKappaRightExact.isKappaFiltered_pullback_simplicialOvercategoryProjection
    {A B : SSet.{u}} {κ : Cardinal.{v}} {F : A ⟶ B} (hF : IsKappaRightExact F κ) (y : B _⦋0⦌) :
    IsKappaFiltered
      (pullback F (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B))) κ := by
  obtain ⟨_, hB, hκ, h⟩ := hF
  exact h _ (isRightFibration_simplicialOvercategoryProjection _)
    (isKappaFiltered_simplicialOvercategory_point hκ y)

/-- The implication (2) ⇒ (1) of HTT Proposition 5.3.2.5: `F` is `κ`-right
exact if its pullback along each Book point-overcategory projection is `κ`-filtered. -/
theorem isKappaRightExact_of_isKappaFiltered_pullback_simplicialOvercategoryProjection
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (F : A ⟶ B)
    (h : ∀ y : B _⦋0⦌, IsKappaFiltered
      (pullback F (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B))) κ) :
    IsKappaRightExact F κ := by
  apply (isKappaRightExact_iff_shared F κ).2
  apply LeanFormalizations.Quasicategories.isKappaRightExact_of_pointOvercategoryPullback hκ F
  intro y
  let p : (Δ[0] : SSet.{u}) ⟶ B := SSet.const y
  let e := pullbackSymmetry F (simplicialOvercategoryProjection p) ≪≫
    simplicialOvercategoryPullbackIsoShared p F ≪≫
    pullbackSymmetry (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p) F
  exact (isKappaFiltered_iff_shared _ κ).1 ((isKappaFiltered_iff_of_iso e κ).1 (h y))

/-- A `κ`-right exact functor carries strongly initial vertices to strongly
initial vertices. HTT Lemma 5.3.2.7 is stated for right exact functors and
initial objects in the sense of the dual of Definition 1.2.12.1. That form is
`IsKappaRightExact.isHInitial_image` in `HigherToposTheory.Chapter5.RightExactHInitial`,
which deduces it from this one. -/
theorem IsKappaRightExact.isInitial_image {A B : SSet.{u}} {κ : Cardinal.{v}} {F : A ⟶ B}
    (hF : IsKappaRightExact F κ) {x : A _⦋0⦌}
    (hx : LeanFormalizations.Quasicategories.IsInitial A x) :
    LeanFormalizations.Quasicategories.IsInitial B (F.app (op ⦋0⦌) x) :=
  ((isKappaRightExact_iff_shared F κ).1 hF).isInitial_image hx

end HigherToposTheory
