module

import HigherToposTheory.Chapter6.FilteredRTopLimits
import HigherToposTheory.Chapter6.RTopSmallLimits
import HigherToposTheory.Chapter6.CartesianSectionsGeometricDetection
import HigherToposTheory.Chapter6.ContinuousOrdinalDiagrams
import HigherToposTheory.Chapter6.ClassifiedToposFibrations
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter6.FilteredToposCartesianSections
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite

/-!
# Examples for limits of ∞-topoi

The constant tower `N(ℕ)ᵒᵖ → RTop` at the presheaf ∞-topos on a point has a limit in `RTop`, and
that limit is also a limit in `Ĉat∞` (HTT Theorem 6.3.3.1, both in the filtered-poset form and
in the general form for the small filtered ∞-category `N(ℕ)`). HTT Corollary 6.3.4.7 gives binary
products in `RTop`, using the nerve of a discrete two-object category as the indexing shape.
In the opposite category, the two objects have no common target.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet HigherToposTheory
open scoped Simplicial
open ProperGeometricMorphisms

noncomputable section

namespace HigherToposTheory.Examples.FilteredRTopLimits

private abbrev Index : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (Fin 1)
private abbrev LiftedIndex : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj Index.op
private abbrev P : SSet.{1} := printedPresheaves Index

private theorem adjunction_of_iso {X Y : SSet.{1}} [Y.Quasicategory] (e : X ≅ Y) :
    IsQuasicategoryLeftAdjoint e.hom e.inv := by
  let : InnerFibration e.hom := (isCartesianFibration_of_isIso e.hom).innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration e.hom
  exact isQuasicategoryLeftAdjoint_section_trivial
    (trivialKanFibrations.of_isIso e.inv) e.hom e.hom_inv_id

private theorem leftExact_of_iso {X Y : SSet.{1}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) [IsIso f] : IsLeftExact f := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map f))

private theorem presheafTopos : IsInfinityTopos.{0, 1} P := by
  let e : PresheafAmbient.presheaves.{0, 1} Index ≅ P := uliftFunctorSelfIso.{1} P
  refine ⟨Index, inferInstance, e.hom, e.inv, adjunction_of_iso e, ?_,
    leftExact_of_iso e.hom, Cardinal.aleph0, ?_⟩
  · exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  · rw [e.hom_inv_id]
    refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K _ _ d
      obtain ⟨c, hc, hCol⟩ := exists_colimitDiagram_functorSpaces (d ≫ e.hom)
      change simplicialRightCone K ⟶ P at c
      change simplicialRightConeDiagram.app K ≫ c = d ≫ e.hom at hc
      refine ⟨c ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hCol⟩
      rw [← Category.assoc, hc, Category.assoc, e.hom_inv_id, Category.comp_id]
    · intro K _ _ c hc
      exact (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc

/-- A tower of ∞-topoi indexed by `ℕ` has a limit in `RTop` which is also a limit in `Ĉat∞`. -/
example (d : (largeClassifierBase (nerve (ULift.{1} ℕ))).op ⟶ (rTop.{0} : SSet.{2})) :
    ∃ q₀ : simplicialJoin (Δ[0] : SSet.{2}) (largeClassifierBase (nerve (ULift.{1} ℕ))).op ⟶
        (rTop.{0} : SSet.{2}),
      simplicialJoinInr _ _ ≫ q₀ = d ∧ IsLimitDiagram q₀ ∧ IsLimitDiagram (q₀ ≫ rTop.{0}.ι) :=
  FilteredRTopLimits.rTop_admitsLimit_and_preservesLimit_filteredPoset.1 d

/-- The constant tower at the presheaf ∞-topos on a point has a limit in `RTop` which is also a
limit in `Ĉat∞`. -/
example :
    ∃ q₀ : simplicialJoin (Δ[0] : SSet.{2}) (largeClassifierBase (nerve (ULift.{1} ℕ))).op ⟶
        (rTop.{0} : SSet.{2}),
      simplicialJoinInr _ _ ≫ q₀ = SSet.const (toposVertex presheafTopos) ∧
        IsLimitDiagram q₀ ∧ IsLimitDiagram (q₀ ≫ rTop.{0}.ι) :=
  FilteredRTopLimits.rTop_admitsLimit_and_preservesLimit_filteredPoset.1 _

private instance : FunctorToTypes.Small.{0} (nerve (ULift.{2} ℕ)) :=
  ContinuousOrdinalDiagrams.small_nerve _

/-- HTT Theorem 6.3.3.1 for the small filtered ∞-category `N(ℕ)` (in the universe of `Ĉat∞`):
a diagram `N(ℕ)ᵒᵖ → RTop` has a limit in `RTop` which is also a limit in `Ĉat∞`. -/
example (d : (nerve (ULift.{2} ℕ)).op ⟶ (rTop.{0} : SSet.{2})) :
    ∃ q₀ : simplicialJoin (Δ[0] : SSet.{2}) (nerve (ULift.{2} ℕ)).op ⟶ (rTop.{0} : SSet.{2}),
      simplicialJoinInr _ _ ≫ q₀ = d ∧ IsLimitDiagram q₀ ∧ IsLimitDiagram (q₀ ≫ rTop.{0}.ι) :=
  (FilteredRTopLimits.rTop_admitsFilteredLimits_and_preservesFilteredLimits
    (isFiltered_nerve_of_isDirected _)).1 d

/-- The constant `N(ℕ)ᵒᵖ`-diagram at the presheaf ∞-topos on a point has a limit in `RTop`, and
every limit diagram of this shape in `RTop` is a limit diagram in `Ĉat∞`. -/
example :
    (∃ q₀ : simplicialJoin (Δ[0] : SSet.{2}) (nerve (ULift.{2} ℕ)).op ⟶ (rTop.{0} : SSet.{2}),
      simplicialJoinInr _ _ ≫ q₀ = SSet.const (toposVertex presheafTopos) ∧
        IsLimitDiagram q₀ ∧ IsLimitDiagram (q₀ ≫ rTop.{0}.ι)) ∧
      ∀ q' : simplicialJoin (Δ[0] : SSet.{2}) (nerve (ULift.{2} ℕ)).op ⟶ (rTop.{0} : SSet.{2}),
        IsLimitDiagram q' → IsLimitDiagram (q' ≫ rTop.{0}.ι) :=
  let h := FilteredRTopLimits.rTop_admitsFilteredLimits_and_preservesFilteredLimits
    (isFiltered_nerve_of_isDirected (ULift.{2} ℕ))
  ⟨h.1 _, h.2⟩

private abbrev TwoObjects := Discrete (ULift.{2} Bool)
private abbrev TwoObjectsNerve : SSet.{2} := nerve TwoObjects

private instance twoObjectsNerve_small : FunctorToTypes.Small.{0} TwoObjectsNerve := by
  intro d
  exact small_of_injective (f := fun s : TwoObjectsNerve.obj d ↦ s.obj)
    (fun _ _ h ↦ CategoryTheory.Functor.ext (congrFun h))

/-- The two distinct objects have no common target in the opposite category. -/
private theorem twoObjectsNerve_op_not_filtered :
    ¬ HigherToposTheory.IsFiltered TwoObjectsNerve.op := by
  intro h
  have hOrd := isFiltered_nerve_iff_ordinary.1
    ((isKappaFiltered_iff_of_iso (nerveOpIso TwoObjects) Cardinal.aleph0).2 h)
  let x : TwoObjectsᵒᵖ := op (Discrete.mk (ULift.up false))
  let y : TwoObjectsᵒᵖ := op (Discrete.mk (ULift.up true))
  obtain ⟨_, f, g, _⟩ := hOrd.cocone_objs x y
  exact Bool.false_ne_true (congrArg ULift.down
    ((Discrete.eq_of_hom f.unop).symm.trans (Discrete.eq_of_hom g.unop)))

/-- A diagram indexed by two discrete objects has a product in `RTop` (HTT Corollary 6.3.4.7). -/
example (d : TwoObjectsNerve ⟶ (rTop.{0} : SSet.{2})) :
    ∃ q : simplicialLeftCone TwoObjectsNerve ⟶ (rTop.{0} : SSet.{2}),
      simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q :=
  RTopSmallLimits.admitsSmallLimits_rTop d

/-- The presheaf ∞-topos on a point has a product with itself in `RTop`. -/
example : ∃ q : simplicialLeftCone TwoObjectsNerve ⟶ (rTop.{0} : SSet.{2}),
    simplicialLeftConeDiagram.app _ ≫ q = SSet.const (toposVertex presheafTopos) ∧
      IsLimitDiagram q :=
  RTopSmallLimits.admitsSmallLimits_rTop _

end HigherToposTheory.Examples.FilteredRTopLimits
