module

import HigherToposTheory.Chapter1.GoodRestrictedRoot
import HigherToposTheory.Chapter1.CompactArrowGenerators
import HigherToposTheory.Chapter1.LowerCellSubtrees
import HigherToposTheory.Chapter1.SuccessorPushout
import all HigherToposTheory.Chapter1.AccessibleSubcategoryCriterion
import Mathlib.CategoryTheory.Presentable.Type

/-! The root and successor comparisons for adjoining a point to a two-element set. -/

open CategoryTheory Limits MorphismProperty HigherToposTheory
open HigherToposTheory.CellTree

namespace SmallGenerationIntersectionExamples

private noncomputable abbrev τ : Cardinal.{0} := Order.succ (2 ^ Cardinal.aleph0)
private theorem hτ : Cardinal.aleph0 ≤ τ :=
  (Cardinal.cantor Cardinal.aleph0).le.trans (Order.le_succ _)

local instance : Fact τ.IsRegular :=
  ⟨Cardinal.isRegular_succ (Cardinal.cantor Cardinal.aleph0).le⟩
attribute [local instance] Cardinal.fact_isRegular_aleph0

local instance : IsCardinalAccessibleCategory.{0} (Type 0) τ :=
  (Cardinal.SharplyLT.succ_two_pow_of_le le_rfl le_rfl).isCardinalAccessibleCategory _

private theorem topRestricted :
    ContainsSmallFilteredSubcolimits (fun (_ : Arrow (Type 0)) ↦ True) Cardinal.aleph0 τ := by
  intro A _ _ F hF c hc hp S hS
  let : IsCardinalFiltered A Cardinal.aleph0 := IsCardinalFiltered.of_le A hτ
  obtain ⟨B, hSB, hB, hBsmall⟩ := exists_small_filtered_superset
    (hasSharpCardinalBound_succ_two_pow le_rfl le_rfl) S hS
  exact ⟨B, hSB, hBsmall, hB, trivial⟩

private def emptyInitial : IsInitial (Empty : Type) :=
  IsInitial.ofUniqueHom (fun _ ↦ ↾Empty.elim) (by intro A u; ext x; exact x.elim)

private def g : Bool ⟶ Option Bool := ↾some
private def b : PUnit ⟶ Option Bool := ↾fun _ ↦ none

private theorem square :
    IsPushout (emptyInitial.to (PUnit : Type)) (emptyInitial.to Bool) b g := by
  have w : (emptyInitial.to (PUnit : Type)) ≫ b = (emptyInitial.to Bool) ≫ g :=
    emptyInitial.hom_ext _ _
  refine IsPushout.of_isColimit' ⟨w⟩ (PushoutCocone.IsColimit.mk _ (fun c ↦
    ↾fun x ↦ x.elim (c.inl PUnit.unit) c.inr) ?_ ?_ ?_)
  · intro c
    ext x
    cases x
    rfl
  · intro c
    rfl
  · intro c k hl hr
    ext x
    cases x with
    | none => exact ConcreteCategory.congr_hom hl PUnit.unit
    | some x => exact ConcreteCategory.congr_hom hr x

private def diagram : Fin 1 ⥤ Under (Bool : Type) := (Functor.const _).obj (Under.mk g)

private noncomputable def oneCell : CellTree (⊤ : MorphismProperty (Type 0)) Bool (Fin 1) where
  diagram := diagram
  cellSource _ := Empty
  cellTarget _ := PUnit
  cell _ := emptyInitial.to _
  cell_mem _ := trivial
  attach _ := emptyInitial.to _
  cellMap _ := b
  isPushout a := by
    have : IsEmpty (Set.Iio a) := ⟨fun x ↦
      x.property.ne (Subsingleton.elim x.val a)⟩
    let e := Under.mkIdInitial.uniqueUpToIso
      ((isColimitEquivIsInitialOfIsEmpty _ _).1 (colimit.isColimit (restrict diagram (Set.Iio a))))
    refine square.of_iso (Iso.refl _) (Iso.refl _) ((Under.forget _).mapIso e)
      (Iso.refl _) (by simp) (emptyInitial.hom_ext _ _)
      (by change b ≫ 𝟙 _ = 𝟙 _ ≫ b; rw [Category.comp_id, Category.id_comp]) ?_
    change g ≫ 𝟙 _ = e.hom.right ≫ (latchingMap diagram a).right
    rw [Category.comp_id, show e.hom.right = (colimit (restrict diagram (Set.Iio a))).hom by
      simpa using Under.w e.hom]
    exact (Under.w (latchingMap diagram a)).symm

private theorem presentableFinite (A : Type) [Finite A] : IsCardinalPresentable A τ :=
  (hasCardinalLT_of_finite A τ hτ).isCardinalPresentable

private theorem oneCellGood : oneCell.IsKappaGood τ :=
  ⟨fun _ ↦ presentableFinite Empty, fun _ ↦ presentableFinite PUnit,
    fun _ ↦ hasCardinalLT_of_finite _ τ hτ⟩

private noncomputable def compareRoot (B : Set (Fin 1)) :
    colimit (restrict oneCell.diagram B) ⟶ Under.mk g :=
  colimit.desc _ { pt := Under.mk g, ι.app _ := 𝟙 _ }

-- The selected restriction contains the requested vertex. Its original root
-- comparison carries the two original points to the two distinct old points.
example :
    ∃ K : Set (Fin 1), 0 ∈ K ∧ IsLowerSet K ∧ HasCardinalLT K τ ∧
      let leg := oneCell.emptyColimitIso.inv.right ≫
        (inclusion oneCell.diagram (Set.subset_union_left : ∅ ⊆ ∅ ∪ K)).right ≫
        (compareRoot (∅ ∪ K)).right
      leg false = some false ∧ leg true = some true := by
  let W : MorphismProperty (Type 0) := ⊤
  let : IsWeaklySaturated.{0} W := by
    change IsWeaklySaturated.{0} (⊤ : MorphismProperty (Type 0))
    rw [← weakSaturation_compactArrows_top (τ := τ)]
    infer_instance
  let : IsWeaklySaturated.{0} (W ⊓ W) := by rw [inf_idem]; infer_instance
  obtain ⟨K, hK, _, hKL, hKS, _⟩ :=
    exists_small_good_union_of_containsSmallFilteredSubcolimits (S := W) (W := W)
      oneCellGood (presentableFinite Bool) topRestricted (by simp [IsLowerSet])
      isLowerSet_univ (Set.empty_subset _) (fun _ _ ↦ trivial) trivial
      (Set.subset_univ ({0} : Set (Fin 1))) (hasCardinalLT_of_finite _ τ hτ)
  refine ⟨K, hK (Set.mem_singleton _), hKL, hKS, ?_⟩
  have h := Under.w (inclusion oneCell.diagram (Set.subset_union_left : ∅ ⊆ ∅ ∪ K) ≫
      compareRoot (∅ ∪ K))
  simp only [oneCell.emptyColimitIso_inv_right, Under.comp_right] at h ⊢
  exact ⟨ConcreteCategory.congr_hom h false, ConcreteCategory.congr_hom h true⟩

-- The successor square is supplied with the original nonidentity right leg.
-- Descending its labelled cocone sends each of the old points to its flipped label.
example :
    ∃ (U V : Type) (d : U ⟶ V) (u : U ⟶ Bool) (v : V ⟶ Option Bool)
      (p : IsPushout d u v g),
      compactArrows (⊤ : MorphismProperty (Type 0)) τ d ∧
        let label : Option Bool ⟶ Option Bool := ↾Option.map Bool.not
        let m := p.desc (v ≫ label) (g ≫ label) (by rw [p.w_assoc])
        m (some false) = some true ∧ m (some true) = some false := by
  obtain ⟨U, V, d, u, v, hd, p⟩ :=
    exists_compact_intersection_pushout (S := ⊤) (W := ⊤) topRestricted
      _ _ _ g square ⟨trivial, presentableFinite Empty, presentableFinite PUnit⟩ trivial
  refine ⟨U, V, d, u, v, p, ⟨trivial, hd.2⟩, ?_⟩
  let label : Option Bool ⟶ Option Bool := ↾Option.map Bool.not
  have h := p.inr_desc (v ≫ label) (g ≫ label) (by rw [p.w_assoc])
  exact ⟨ConcreteCategory.congr_hom h false, ConcreteCategory.congr_hom h true⟩

end SmallGenerationIntersectionExamples
