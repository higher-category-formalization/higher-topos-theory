module

public import LeanFormalizations.Quasicategories.PartialCellAttachments
public import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Finite partial attachments of a family of cells

The pushouts attaching finite subfamilies of a given family form a filtered
diagram. Its colimit is the original simultaneous attachment, with each
partial stage retaining the original maps on the base and its cells.

This permits the cellwise pushout argument of
[HTT Proposition A.3.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=877)
to be applied to arbitrary families once equivalences are known to be
stable under filtered colimits.
-/

public section

open CategoryTheory Limits

universe w t v u

namespace HomotopicalAlgebra.AttachCells

noncomputable section

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [HasPushouts C]
  {α : Type t} {A B : α → C} {g : ∀ a, A a ⟶ B a} {X Y : C} {f : X ⟶ Y}
  (c : AttachCells.{w} g f)

/-- View the finite subsets of the cell indices as subsets. -/
abbrev finiteSubsetsInclusion : Finset c.ι ⥤ Set c.ι :=
  (show Monotone (fun s : Finset c.ι ↦ (s : Set c.ι)) from
    fun _ _ h ↦ Finset.coe_subset.mpr h).functor

/-- Attach the finite subsets of the original cells, ordered by inclusion. -/
abbrev finitePartialAttachmentDiagram : Finset c.ι ⥤ C :=
  c.finiteSubsetsInclusion ⋙ c.partialAttachmentDiagram

/-- The cocone with point the original simultaneous attachment. -/
@[expose]
def finitePartialAttachmentCocone : Cocone c.finitePartialAttachmentDiagram :=
  let all : Cocone c.partialAttachmentDiagram :=
    { pt := Y
      ι :=
        { app s := c.partialAttachmentDiagram.map (homOfLE (Set.subset_univ s)) ≫
            c.partialAttachmentUnivIso.hom
          naturality s t k := by
            erw [Functor.const_obj_map, Category.comp_id, ← Category.assoc, ← Functor.map_comp]
            rfl } }
  all.whisker c.finiteSubsetsInclusion

@[reassoc (attr := simp)]
theorem partialBase_comp_finitePartialAttachmentCocone (s : Finset c.ι) :
    c.partialBase (s : Set c.ι) ≫ c.finitePartialAttachmentCocone.ι.app s = f := by
  change c.partialBase (s : Set c.ι) ≫ c.partialTransition (Set.subset_univ _) ≫
    c.partialAttachmentUnivIso.hom = f
  rw [partialBase_transition_assoc, partialBase_comp_univIso]

@[reassoc (attr := simp)]
theorem partialCell_comp_finitePartialAttachmentCocone (s : Finset c.ι) (i : (s : Set c.ι)) :
    c.partialCell (s : Set c.ι) i ≫ c.finitePartialAttachmentCocone.ι.app s = c.cell i := by
  change c.partialCell (s : Set c.ι) i ≫ c.partialTransition (Set.subset_univ _) ≫
    c.partialAttachmentUnivIso.hom = c.cell i
  rw [partialCell_transition_assoc, partialCell_comp_univIso]

/-- The original simultaneous attachment is the colimit of its finite
partial attachments, even when the family of cells is empty. -/
def finitePartialAttachmentIsColimit : IsColimit c.finitePartialAttachmentCocone where
  desc s := by
    let base := c.partialBase (↑(∅ : Finset c.ι) : Set c.ι) ≫ s.ι.app ∅
    let cells (i : c.ι) := c.partialCell (↑({i} : Finset c.ι) : Set c.ι)
      ⟨i, Finset.mem_singleton_self i⟩ ≫ s.ι.app {i}
    refine c.desc base cells fun i ↦ ?_
    have w := s.w (homOfLE (show (∅ : Finset c.ι) ≤ {i} from Finset.empty_subset _))
    change c.partialTransition (show (↑(∅ : Finset c.ι) : Set c.ι) ⊆ ↑({i} : Finset c.ι)
      from Finset.coe_subset.mpr (Finset.empty_subset _)) ≫ s.ι.app {i} = s.ι.app ∅ at w
    dsimp only [base, cells]
    erw [← w, partialBase_transition_assoc]
    exact c.partialBase_comm_assoc (↑({i} : Finset c.ι) : Set c.ι)
      ⟨i, Finset.mem_singleton_self i⟩ (s.ι.app {i})
  fac s t := by
    apply (c.partialAttachCells (t : Set c.ι)).hom_ext
    · change c.partialBase (t : Set c.ι) ≫ c.finitePartialAttachmentCocone.ι.app t ≫ _ =
        c.partialBase (t : Set c.ι) ≫ s.ι.app t
      erw [← Category.assoc, partialBase_comp_finitePartialAttachmentCocone, comp_desc]
      have w := s.w (homOfLE (show (∅ : Finset c.ι) ≤ t from Finset.empty_subset t))
      change c.partialTransition (show (↑(∅ : Finset c.ι) : Set c.ι) ⊆ t
        from Finset.coe_subset.mpr (Finset.empty_subset t)) ≫ s.ι.app t = s.ι.app ∅ at w
      erw [← w, partialBase_transition_assoc]
    · intro i
      change c.partialCell (t : Set c.ι) i ≫ c.finitePartialAttachmentCocone.ι.app t ≫ _ =
        c.partialCell (t : Set c.ι) i ≫ s.ι.app t
      erw [← Category.assoc, partialCell_comp_finitePartialAttachmentCocone, cell_comp_desc]
      let h : ({i.val} : Finset c.ι) ⊆ t := Finset.singleton_subset_iff.mpr i.property
      have w := s.w (homOfLE h)
      change c.partialTransition (show (↑({i.val} : Finset c.ι) : Set c.ι) ⊆ t from Finset.coe_subset.mpr h) ≫
        s.ι.app t = s.ι.app {i.val} at w
      erw [← w, partialCell_transition_assoc]
  uniq s m hm := by
    change Y ⟶ s.pt at m
    apply c.hom_ext
    · erw [comp_desc, ← hm ∅, ← Category.assoc, partialBase_comp_finitePartialAttachmentCocone]
      rfl
    · intro i
      erw [cell_comp_desc, ← hm {i}, ← Category.assoc, partialCell_comp_finitePartialAttachmentCocone]
      rfl

private theorem partialTransition_isPushout_of_insert_eq {s t : Set c.ι} (a : c.ι)
    (ha : a ∉ s) (e : insert a s = t) (ht : a ∈ t) (h : s ⊆ t) :
    IsPushout (g (c.π a)) (c.attachingMap a ≫ c.partialBase s)
      (c.partialCell t ⟨a, ht⟩) (c.partialTransition h) := by
  subst t
  exact c.partialTransition_isPushout_insert s a ha

/-- The finite-stage transition that inserts a new cell is the pushout of
its original generating map along its attaching map into the earlier stage. -/
theorem finitePartialAttachmentDiagram_isPushout_insert [DecidableEq c.ι]
    (s : Finset c.ι) (a : c.ι) (ha : a ∉ s) :
    IsPushout (g (c.π a)) (c.attachingMap a ≫ c.partialBase (s : Set c.ι))
      (c.partialCell (↑(insert a s) : Set c.ι) ⟨a, Finset.mem_insert_self a s⟩)
      (c.finitePartialAttachmentDiagram.map (homOfLE (Finset.subset_insert a s))) :=
  c.partialTransition_isPushout_of_insert_eq a ha (Finset.coe_insert a s).symm
    (Finset.mem_insert_self a s) (Finset.coe_subset.mpr (Finset.subset_insert a s))

end

end HomotopicalAlgebra.AttachCells
