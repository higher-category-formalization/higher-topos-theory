module

import HigherToposTheory.Chapter1.DiscreteTopologicalCategory
import HigherToposTheory.Chapter1.TopologicalEquivalences
import HigherToposTheory.Chapter1.TopologicalStrongEquivalence
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.TopologicalCategories
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Category.ULift

/-!
A discrete enrichment contrasts with the monoid [0, 1] of Remark 1.1.3.7: there a point is an
equivalence exactly when the original arrow is an isomorphism. The identity functor of the
discrete enrichment of a three-element chain passes the concrete test of Definition 1.1.3.6.
The inclusion of the one-point category into the monoid [0, 1] is an equivalence in the sense
of Definition 1.1.3.6 that is not a strong equivalence in the sense of Definition 1.1.3.1.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.TopologicalCategory

namespace TopologicalEquivalencesExamples

noncomputable section

/-- In a discretely enriched category, the equivalences are the isomorphisms. -/
example {C : Type 1} [Category.{0} C] {x y : C} (f : x ⟶ y) :
    IsMorphismEquivalence (C := discreteTopologicalCategory C) (x := x) (y := y) f ↔ IsIso f := by
  change IsIso (classOf (C := discreteTopologicalCategory C) (x := x) (y := y) f) ↔ IsIso f
  rw [← discreteHomotopyCategoryEquivalence_functor_map]
  exact isIso_iff_of_reflects_iso f (discreteHomotopyCategoryEquivalence C).functor

attribute [local instance] CategoryTheory.uliftCategory

private abbrev Objects := ULift.{1} (Fin 3)

private abbrev T : TopologicalCategory.{0, 1} := discreteTopologicalCategory Objects

/-- Both conditions of the concrete test hold for the identity of the discrete chain. -/
example : IsGeometricEquivalence (EnrichedFunctor.id CompactlyGeneratedWeakHausdorff.{0} T) :=
  (isGeometricEquivalence_iff_weakHomotopyEquivalence _).2
    ⟨fun x y ↦ isWeakHomotopyEquivalence_id (homSpace (C := T) x y),
      fun d ↦ ⟨d, ⟨Iso.refl _⟩⟩⟩

/-- The one-point topological category. -/
private abbrev Point : TopologicalCategory.{0, 0} := discreteTopologicalCategory (Discrete PUnit)

/-- The one-point category included into the monoid [0, 1] at the unit. -/
private def unitInclusion :
    EnrichedFunctor CompactlyGeneratedWeakHausdorff.{0} Point unitIntervalMonoid.{0, 0} where
  obj _ := PUnit.unit
  map _ _ := cgHom (ContinuousMap.const _ (ULift.up 1))
  map_id _ := ObjectProperty.hom_ext _ (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  map_comp _ _ _ := ObjectProperty.hom_ext _
    (ConcreteCategory.hom_ext _ _ fun _ ↦ congrArg ULift.up (mul_one 1).symm)

/-- The inclusion is an equivalence: its hom map is a homotopy equivalence onto [0, 1]. -/
example : IsGeometricEquivalence unitInclusion := by
  refine (isGeometricEquivalence_iff_weakHomotopyEquivalence _).2
    ⟨fun x y ↦ ?_, fun _ ↦ ⟨⟨PUnit.unit⟩, ⟨Iso.refl _⟩⟩⟩
  let f := cgContinuousMap (unitInclusion.map x y)
  obtain ⟨⟨⟩⟩ := x
  obtain ⟨⟨⟩⟩ := y
  let g : C(homSpace (C := unitIntervalMonoid.{0, 0}) PUnit.unit PUnit.unit,
      homSpace (C := Point) ⟨PUnit.unit⟩ ⟨PUnit.unit⟩) :=
    ContinuousMap.const _ (identityPoint (C := Point) ⟨PUnit.unit⟩)
  have hg : g.comp f = ContinuousMap.id _ := ContinuousMap.ext fun _ ↦
    Subsingleton.elim (α := (⟨PUnit.unit⟩ : Discrete PUnit) ⟶ ⟨PUnit.unit⟩) _ _
  refine isWeakHomotopyEquivalence_of_homotopyInverse f g
    ((ContinuousMap.Homotopy.refl _).cast rfl hg) ?_
  exact {
    toFun := fun p ↦ ULift.up (Set.Icc.convexComb 1 (p.2 : ULift unitInterval).down p.1)
    continuous_toFun := continuous_uliftUp.comp (Set.Icc.continuous_convexComb_prod.comp
      (continuous_const.prodMk ((continuous_uliftDown.comp continuous_snd).prodMk continuous_fst)))
    map_zero_left := fun b ↦ congrArg ULift.up (Set.Icc.convexComb_zero (1 : unitInterval) b.down)
    map_one_left := fun b ↦ congrArg ULift.up (Set.Icc.convexComb_one (1 : unitInterval) b.down) }

/-- The inclusion is not a strong equivalence: its hom map misses `0`. -/
example : ¬ IsStrongEquivalence unitInclusion := by
  intro h
  obtain ⟨t, ht⟩ := ((isStrongEquivalence_iff _).1 h).1 ⟨PUnit.unit⟩ ⟨PUnit.unit⟩ |>.surjective
    (ULift.up (0 : unitInterval))
  have := congrArg (fun s : ULift unitInterval ↦ (s.down : ℝ)) ht
  change ((1 : unitInterval) : ℝ) = ((0 : unitInterval) : ℝ) at this
  norm_num at this

end

end TopologicalEquivalencesExamples
