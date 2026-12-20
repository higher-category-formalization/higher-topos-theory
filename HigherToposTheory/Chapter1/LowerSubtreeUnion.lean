module

public import HigherToposTheory.Chapter1.CellTreeSaturation

/-!
# Unions of lower subtrees

In [HTT Proposition A.1.5.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=826)
(April 2017, printed p. 808), compatible idempotents on two lower-subtree colimits
amalgamate to the colimit over their union. The original intersection-to-union
square is a pushout in the undercategory of the root. We prove the colimit
comparison for diagrams in any category with the required colimits.
-/

public section

open CategoryTheory Limits

universe w v u

namespace HigherToposTheory.CellTree

variable {A : Type w} [PartialOrder A] {D : Type u} [Category.{v} D]
  [HasColimitsOfSize.{w,w} D] (F : A ⥤ D) {B C : Set A}

/-- The four canonical inclusion maps exhibit the colimit over the union of
two lower sets as the pushout of their colimits over the colimit of the intersection. -/
theorem isPushout_lowerUnion (hB : IsLowerSet B) (hC : IsLowerSet C) :
    IsPushout (inclusion F (Set.inter_subset_left : B ∩ C ⊆ B))
      (inclusion F (Set.inter_subset_right : B ∩ C ⊆ C))
      (inclusion F (Set.subset_union_left : B ⊆ B ∪ C))
      (inclusion F (Set.subset_union_right : C ⊆ B ∪ C)) := by
  classical
  have comm : CommSq (inclusion F (Set.inter_subset_left : B ∩ C ⊆ B))
      (inclusion F (Set.inter_subset_right : B ∩ C ⊆ C))
      (inclusion F (Set.subset_union_left : B ⊆ B ∪ C))
      (inclusion F (Set.subset_union_right : C ⊆ B ∪ C)) :=
    ⟨by simp⟩
  let leg (s : PushoutCocone (inclusion F (Set.inter_subset_left : B ∩ C ⊆ B))
      (inclusion F (Set.inter_subset_right : B ∩ C ⊆ C)))
      (a : (B ∪ C : Set A)) : F.obj a.val ⟶ s.pt :=
    if h : a.val ∈ B then colimit.ι (restrict F B) ⟨a.val, h⟩ ≫ s.inl
    else colimit.ι (restrict F C) ⟨a.val, a.property.resolve_left h⟩ ≫ s.inr
  have leg_left (s) {a : (B ∪ C : Set A)} (ha : a.val ∈ B) :
      leg s a = colimit.ι (restrict F B) ⟨a.val, ha⟩ ≫ s.inl := by
    simp [leg, ha]
  have leg_right (s) {a : (B ∪ C : Set A)} (ha : a.val ∈ C) :
      leg s a = colimit.ι (restrict F C) ⟨a.val, ha⟩ ≫ s.inr := by
    by_cases hb : a.val ∈ B
    · rw [leg_left s hb]
      simpa only [ι_inclusion_assoc] using
        congrArg (colimit.ι (restrict F (B ∩ C)) ⟨a.val, hb, ha⟩ ≫ ·) s.condition
    · simp [leg, hb]
  let desc (s : PushoutCocone (inclusion F (Set.inter_subset_left : B ∩ C ⊆ B))
      (inclusion F (Set.inter_subset_right : B ∩ C ⊆ C))) :
      colimit (restrict F (B ∪ C)) ⟶ s.pt :=
    colimit.desc _ (Cocone.mk _ {
      app := leg s
      naturality := fun a b f ↦ by
        have hab : a.val ≤ b.val := leOfHom f
        change F.map (homOfLE hab) ≫ leg s b = leg s a ≫ 𝟙 _
        rw [Category.comp_id]
        rcases b.property with hb | hc
        · have ha := hB hab hb
          rw [leg_left s hb, leg_left s ha]
          exact colimit.w_assoc (restrict F B)
            (homOfLE hab : (⟨a.val, ha⟩ : B) ⟶ ⟨b.val, hb⟩) s.inl
        · have ha := hC hab hc
          rw [leg_right s hc, leg_right s ha]
          exact colimit.w_assoc (restrict F C)
            (homOfLE hab : (⟨a.val, ha⟩ : C) ⟶ ⟨b.val, hc⟩) s.inr
    })
  have desc_leg (s) (a : (B ∪ C : Set A)) :
      colimit.ι (restrict F (B ∪ C)) a ≫ desc s = leg s a := colimit.ι_desc _ _
  refine IsPushout.of_isColimit' comm (PushoutCocone.IsColimit.mk _ desc ?_ ?_ ?_)
  · intro s
    apply colimit.hom_ext
    intro a
    rw [ι_inclusion_assoc, desc_leg, leg_left s a.property]
  · intro s
    apply colimit.hom_ext
    intro a
    rw [ι_inclusion_assoc, desc_leg, leg_right s a.property]
  · intro s g hl hr
    apply colimit.hom_ext
    intro a
    rw [desc_leg]
    rcases a.property with ha | ha
    · rw [leg_left s ha, ← hl, ι_inclusion_assoc]
    · rw [leg_right s ha, ← hr, ι_inclusion_assoc]

section Amalgamation

variable (hB : IsLowerSet B) (hC : IsLowerSet C)
  {eI : colimit (restrict F (B ∩ C)) ⟶ colimit (restrict F (B ∩ C))}
  {eB : colimit (restrict F B) ⟶ colimit (restrict F B)}
  {eC : colimit (restrict F C) ⟶ colimit (restrict F C)}
  (commB : inclusion F (Set.inter_subset_left : B ∩ C ⊆ B) ≫ eB =
    eI ≫ inclusion F (Set.inter_subset_left : B ∩ C ⊆ B))
  (commC : inclusion F (Set.inter_subset_right : B ∩ C ⊆ C) ≫ eC =
    eI ≫ inclusion F (Set.inter_subset_right : B ∩ C ⊆ C))

/-- Amalgamate the two compatible endomorphisms along the actual union pushout. -/
noncomputable def amalgamateLowerUnion :
    colimit (restrict F (B ∪ C)) ⟶ colimit (restrict F (B ∪ C)) :=
  (isPushout_lowerUnion F hB hC).desc
    (eB ≫ inclusion F (Set.subset_union_left : B ⊆ B ∪ C))
    (eC ≫ inclusion F (Set.subset_union_right : C ⊆ B ∪ C)) (by
      rw [← Category.assoc, ← Category.assoc, commB, commC]
      simp)

@[reassoc (attr := simp)]
theorem inclusion_left_amalgamateLowerUnion :
    inclusion F (Set.subset_union_left : B ⊆ B ∪ C) ≫
      amalgamateLowerUnion F hB hC commB commC =
    eB ≫ inclusion F (Set.subset_union_left : B ⊆ B ∪ C) := by
  unfold amalgamateLowerUnion
  exact IsPushout.inl_desc _ _ _ _

@[reassoc (attr := simp)]
theorem inclusion_right_amalgamateLowerUnion :
    inclusion F (Set.subset_union_right : C ⊆ B ∪ C) ≫
      amalgamateLowerUnion F hB hC commB commC =
    eC ≫ inclusion F (Set.subset_union_right : C ⊆ B ∪ C) := by
  unfold amalgamateLowerUnion
  exact IsPushout.inr_desc _ _ _ _

/-- The union of compatible idempotents is idempotent. -/
theorem amalgamateLowerUnion_idempotent (idemB : eB ≫ eB = eB) (idemC : eC ≫ eC = eC) :
    amalgamateLowerUnion F hB hC commB commC ≫ amalgamateLowerUnion F hB hC commB commC =
      amalgamateLowerUnion F hB hC commB commC := by
  apply (isPushout_lowerUnion F hB hC).hom_ext
  · simp only [inclusion_left_amalgamateLowerUnion_assoc,
      inclusion_left_amalgamateLowerUnion]
    rw [← Category.assoc, idemB]
  · simp only [inclusion_right_amalgamateLowerUnion_assoc,
      inclusion_right_amalgamateLowerUnion]
    rw [← Category.assoc, idemC]

/-- If the two endomorphisms intertwine an ambient endomorphism on their
canonical inclusions, then the amalgamation also intertwines it. -/
theorem amalgamateLowerUnion_inclusion {E : Set A} (subB : B ⊆ E) (subC : C ⊆ E)
    (eE : colimit (restrict F E) ⟶ colimit (restrict F E))
    (compatB : eB ≫ inclusion F subB = inclusion F subB ≫ eE)
    (compatC : eC ≫ inclusion F subC = inclusion F subC ≫ eE) :
    amalgamateLowerUnion F hB hC commB commC ≫ inclusion F (Set.union_subset subB subC) =
      inclusion F (Set.union_subset subB subC) ≫ eE := by
  apply (isPushout_lowerUnion F hB hC).hom_ext
  · rw [inclusion_left_amalgamateLowerUnion_assoc, inclusion_comp, inclusion_comp_assoc]
    exact compatB
  · rw [inclusion_right_amalgamateLowerUnion_assoc, inclusion_comp, inclusion_comp_assoc]
    exact compatC

end Amalgamation

end HigherToposTheory.CellTree
