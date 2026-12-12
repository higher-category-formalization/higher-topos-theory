import HigherToposTheory

/-! The one-object topological category of the multiplicative monoid of real
numbers has strict triangle spaces ranging from empty to the entire real line. -/

open CategoryTheory Limits MonoidalCategory HigherToposTheory
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory.StrictOvercategory
open scoped Topology Simplicial

namespace StrictSliceTests

noncomputable section

abbrev CG := CompactlyGeneratedWeakHausdorff.{0}

abbrev line : CG := ⟨CompactlyGenerated.of ℝ, isWeakHausdorff_of_t2 ℝ⟩

def scalar (x : ℝ) : 𝟙_ CG ⟶ line :=
  cgHom (ContinuousMap.const _ x)

def mul : line ⊗ line ⟶ line :=
  cgHom ⟨fun p : ℝ × ℝ => p.1 * p.2, continuous_le_dom (compactGeneration_refines (ℝ × ℝ))
    (continuous_fst.mul continuous_snd)⟩

theorem eval_mul {A : CG} (f : A ⟶ line ⊗ line) (x : A.obj) :
    value (f ≫ mul) x =
      (show ℝ from value (f ≫ fst _ _) x) * (show ℝ from value (f ≫ snd _ _) x) := rfl

def oneObject : TopologicalCategory.{0, 0} where
  Obj := Unit
  enrichment :=
    { Hom := fun _ _ => line
      id := fun _ => scalar 1
      comp := fun _ _ _ => mul
      id_comp := by
        intro _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro x
        rw [← Category.assoc]
        change value (_ ≫ mul) x = (x : ℝ)
        rw [eval_mul, Category.assoc, Category.assoc,
          CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.leftUnitor_inv_snd]
        exact one_mul _
      comp_id := by
        intro _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro x
        rw [← Category.assoc]
        change value (_ ≫ mul) x = (x : ℝ)
        rw [eval_mul, Category.assoc, Category.assoc,
          CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.rightUnitor_inv_fst]
        exact mul_one _
      assoc := by
        intro _ _ _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro x
        rw [← Category.assoc]
        change value (_ ≫ mul) x = value (_ ≫ mul) x
        rw [eval_mul, eval_mul, Category.assoc, Category.assoc,
          CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerLeft_snd,
          ← Category.assoc, eval_mul, eval_mul, Category.assoc, Category.assoc,
          CartesianMonoidalCategory.associator_inv_fst_fst,
          CartesianMonoidalCategory.associator_inv_fst_snd,
          CartesianMonoidalCategory.associator_inv_snd]
        exact mul_assoc _ _ _ }

abbrev star : oneObject := ()

def arrow (a : ℝ) : Slice star :=
  Over.mk (ForgetEnrichment.homOf CG (X := star) (Y := star) (scalar a))

abbrev inclusion (a b : ℝ) :
    C(((show category star from arrow a) ⟶[CG] (show category star from arrow b)).obj, ℝ) :=
  value ((StrictOvercategory.forget star).map (arrow a) (arrow b))

/-- The actual strict triangle condition is scalar multiplication. -/
theorem in_range (a b x : ℝ) : x ∈ Set.range (inclusion a b) ↔ x * b = a :=
  mem_range_forget_iff (arrow a) (arrow b) x

example : Set.range (inclusion 1 0) = ∅ := by
  ext x
  rw [in_range, mul_zero]
  exact iff_false_intro zero_ne_one

example : Set.range (inclusion 6 2) = ({3} : Set ℝ) := by
  ext x
  rw [in_range, Set.mem_singleton_iff]
  exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).symm.trans (by norm_num)

example : Function.Surjective (inclusion 0 0) :=
  fun x => (in_range 0 0 x).mpr (mul_zero _)

example : Topology.IsClosedEmbedding (inclusion 0 0) :=
  forget_isClosedEmbedding (arrow 0) (arrow 0)

/-- The mixed maps distinguish every pair of structure arrows. -/
def leg (a : ℝ) : 𝟙_ CG ⟶ line :=
  (show EnrichedFunctor CG (topologicalJoin (category star) oneObject) oneObject from
    cone star).map (LeanFormalizations.Quasicategories.EnrichedJoin.left (arrow a))
      (LeanFormalizations.Quasicategories.EnrichedJoin.right star)

example : Function.Injective leg := by
  intro a b h
  exact congrArg (fun f => value f PUnit.unit) h

example :
    (simplicialOvercategoryHomEquiv (point star) _ (comparison star)).val = nerveCone star :=
  comparison_homEquiv star

example : comparison star ≫ simplicialOvercategoryProjection (point star) =
    topologicalNerveMap (projection star) :=
  comparison_projection star

example : (point (C := category star) (arrow 6) ≫ comparison star) ≫
    simplicialOvercategoryProjection (point star) = point star :=
  comparison_point_projection (arrow 6)

example (C : SmallSimplicialCategory.{0}) (X : C) :
    let x := ForgetEnrichment.of SSet.{0} X
    let F := LeanFormalizations.Quasicategories.EnrichedOver.Fibers.ofHasPullbacks SSet.{0} x
    letI := F.enrichment
    smallSimplicialComparison X ≫ simplicialOvercategoryProjection
      (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint x) =
      SimplicialNerve.map F.forget := by
  exact simplicialComparison_projection _

end

end StrictSliceTests
