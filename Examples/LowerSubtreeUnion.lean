module

import HigherToposTheory.Chapter1.LowerSubtreeUnion

/-! Two lower subtrees with a shared root and a different point on each branch. -/

open CategoryTheory Limits
open HigherToposTheory.CellTree

namespace HigherToposTheory.Examples.LowerSubtreeUnion

private def diagram : Set Bool ⥤ Type where
  obj a := Option {b : Bool // b ∈ a}
  map f := ↾Option.map fun b ↦ ⟨b.val, leOfHom f b.property⟩
  map_id _ := by
    ext x
    cases x <;> rfl
  map_comp _ _ := by
    ext x
    cases x <;> rfl

private abbrev Left : Set (Set Bool) := Set.Iic ({false} : Set Bool)
private abbrev Right : Set (Set Bool) := Set.Iic ({true} : Set Bool)

private theorem empty_left : (∅ : Set Bool) ∈ Left := Set.empty_subset _
private theorem empty_right : (∅ : Set Bool) ∈ Right := Set.empty_subset _

private noncomputable def collapse (E : Set (Set Bool)) (hE : (∅ : Set Bool) ∈ E) :
    colimit (restrict diagram E) ⟶ colimit (restrict diagram E) :=
  ↾fun _ ↦ colimit.ι (restrict diagram E) ⟨∅, hE⟩ none

private theorem inclusion_collapse {E F : Set (Set Bool)} (sub : E ⊆ F)
    (hE : (∅ : Set Bool) ∈ E) :
    inclusion diagram sub ≫ collapse F (sub hE) = collapse E hE ≫ inclusion diagram sub := by
  ext x
  change colimit.ι (restrict diagram F) ⟨∅, sub hE⟩ none =
    (colimit.ι (restrict diagram E) ⟨∅, hE⟩ ≫ inclusion diagram sub) none
  rw [ι_inclusion]

private def labelCocone (E : Set (Set Bool)) : Cocone (restrict diagram E) :=
  Cocone.mk (Option Bool) {
    app := fun _ ↦ ↾Option.map Subtype.val
    naturality := by
      intro a b f
      ext x
      cases x <;> rfl
  }

private noncomputable def labels (E : Set (Set Bool)) :
    colimit (restrict diagram E) ⟶ Option Bool :=
  colimit.desc _ (labelCocone E)

private theorem labels_ι {E : Set (Set Bool)} (a : E) (x : Option {b : Bool // b ∈ a.val}) :
    labels E (colimit.ι (restrict diagram E) a x) = Option.map Subtype.val x := by
  exact congrArg (fun f : diagram.obj a.val ⟶ Option Bool ↦ f x) (colimit.ι_desc (labelCocone E) a)

private theorem collapse_ne_id {E : Set (Set Bool)} (hE : (∅ : Set Bool) ∈ E)
    (b : Bool) (hb : ({b} : Set Bool) ∈ E) : collapse E hE ≠ 𝟙 _ := by
  intro h
  have eq := congrArg (fun k : colimit (restrict diagram E) ⟶ colimit (restrict diagram E) ↦
    labels E (k (colimit.ι (restrict diagram E) ⟨{b}, hb⟩ (some ⟨b, by simp⟩)))) h
  change labels E (colimit.ι (restrict diagram E) ⟨∅, hE⟩ none) =
    labels E (colimit.ι (restrict diagram E) ⟨{b}, hb⟩ (some ⟨b, by simp⟩)) at eq
  simp only [labels_ι, Option.map_none, Option.map_some] at eq
  cases eq

-- Both stage endomorphisms collapse a point distinct from the shared empty-stage point.
example : collapse Left empty_left ≠ 𝟙 _ ∧ collapse Right empty_right ≠ 𝟙 _ :=
  ⟨collapse_ne_id empty_left false (Set.Subset.rfl), collapse_ne_id empty_right true (Set.Subset.rfl)⟩

private noncomputable def joined :
    colimit (restrict diagram (Left ∪ Right)) ⟶ colimit (restrict diagram (Left ∪ Right)) :=
  amalgamateLowerUnion diagram (B := Left) (C := Right) (IsLowerSet.Iic _) (IsLowerSet.Iic _)
    (inclusion_collapse Set.inter_subset_left ⟨empty_left, empty_right⟩)
    (inclusion_collapse Set.inter_subset_right ⟨empty_left, empty_right⟩)

-- The two distinct points in the union both map to the shared point under the specified legs.
example :
    labels (Left ∪ Right) (joined (inclusion diagram Set.subset_union_left
      (colimit.ι (restrict diagram Left) ⟨{false}, Set.Subset.rfl⟩ (some ⟨false, by simp⟩)))) = none ∧
    labels (Left ∪ Right) (joined (inclusion diagram Set.subset_union_right
      (colimit.ι (restrict diagram Right) ⟨{true}, Set.Subset.rfl⟩ (some ⟨true, by simp⟩)))) = none := by
  constructor
  · change labels (Left ∪ Right) ((inclusion diagram Set.subset_union_left ≫ joined)
      (colimit.ι (restrict diagram Left) ⟨{false}, Set.Subset.rfl⟩ (some ⟨false, by simp⟩))) = none
    rw [joined, inclusion_left_amalgamateLowerUnion]
    change labels (Left ∪ Right) ((colimit.ι (restrict diagram Left) ⟨∅, empty_left⟩ ≫
      inclusion diagram Set.subset_union_left) none) = none
    simp only [ι_inclusion, labels_ι, Option.map_none]
  · change labels (Left ∪ Right) ((inclusion diagram Set.subset_union_right ≫ joined)
      (colimit.ι (restrict diagram Right) ⟨{true}, Set.Subset.rfl⟩ (some ⟨true, by simp⟩))) = none
    rw [joined, inclusion_right_amalgamateLowerUnion]
    change labels (Left ∪ Right) ((colimit.ι (restrict diagram Right) ⟨∅, empty_right⟩ ≫
      inclusion diagram Set.subset_union_right) none) = none
    simp only [ι_inclusion, labels_ι, Option.map_none]

-- The joined map is idempotent and stays compatible with the collapse on the whole diagram.
example :
    joined ≫ joined = joined ∧
      joined ≫ inclusion diagram (Set.subset_univ (Left ∪ Right)) =
        inclusion diagram (Set.subset_univ (Left ∪ Right)) ≫ collapse Set.univ (Set.mem_univ _) := by
  constructor
  · unfold joined
    apply amalgamateLowerUnion_idempotent <;> ext x <;> rfl
  · unfold joined
    apply amalgamateLowerUnion_inclusion
    · exact (inclusion_collapse (Set.subset_univ Left) empty_left).symm
    · exact (inclusion_collapse (Set.subset_univ Right) empty_right).symm

end HigherToposTheory.Examples.LowerSubtreeUnion
