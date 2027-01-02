module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Comma

/-!
# Colimits of arrows after making their sources constant

Cobase change of each arrow to the source of the colimit arrow gives a
diagram in that source's undercategory. The maps to the colimit arrow are
induced by the actual colimit squares.
-/

public section

open CategoryTheory Limits

namespace HigherToposTheory.RebasedArrowColimits

noncomputable section

variable {C : Type*} [Category* C] [HasPushouts C] {J : Type*} [Category* J]
  {F : J ⥤ Arrow C} (c : Cocone F)

abbrev source (j : J) := (c.ι.app j).left
abbrev target (j : J) := (c.ι.app j).right

abbrev inl (j : J) := pushout.inl (F.obj j).hom (source c j)
abbrev inr (j : J) := pushout.inr (F.obj j).hom (source c j)

def stageMap {i j : J} (h : i ⟶ j) :
    pushout (F.obj i).hom (source c i) ⟶ pushout (F.obj j).hom (source c j) :=
  pushout.map _ _ _ _ (F.map h).right (𝟙 _) (F.map h).left (F.map h).w.symm
    (by
      rw [Category.comp_id]
      exact (congrArg (fun u ↦ u.left) (c.w h)).symm)

@[reassoc (attr := simp)]
private theorem inl_stageMap {i j : J} (h : i ⟶ j) :
    inl c i ≫ stageMap c h = (F.map h).right ≫ inl c j := pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem inr_stageMap {i j : J} (h : i ⟶ j) :
    inr c i ≫ stageMap c h = inr c j := by simp [stageMap]

/-- Push out each arrow along its source cocone leg. -/
abbrev diagram : J ⥤ Under c.pt.left where
  obj j := Under.mk (inr c j)
  map h := Under.homMk (stageMap c h) (inr_stageMap c h)
  map_id j := by
    apply Under.UnderMorphism.ext
    apply pushout.hom_ext <;> simp
  map_comp {i j k} f g := by
    apply Under.UnderMorphism.ext
    change stageMap c (f ≫ g) = stageMap c f ≫ stageMap c g
    unfold stageMap
    rw [pushout.map_comp]
    simp only [Functor.map_comp, Arrow.comp_left, Arrow.comp_right, Category.id_comp]
    rfl

@[reassoc (attr := simp)]
theorem inl_diagram_map {i j : J} (h : i ⟶ j) :
    pushout.inl (F.obj i).hom (source c i) ≫ ((diagram c).map h).right =
      (F.map h).right ≫ pushout.inl (F.obj j).hom (source c j) :=
  inl_stageMap c h

abbrev stageLeg (j : J) : (diagram c).obj j ⟶ Under.mk c.pt.hom :=
  Under.homMk (pushout.desc (target c j) c.pt.hom (c.ι.app j).w.symm) (by simp)

/-- The cocone into the given arrow, with its original target leg on the
first leg of every pushout. -/
abbrev cocone : Cocone (diagram c) where
  pt := Under.mk c.pt.hom
  ι :=
    { app := stageLeg c
      naturality := fun i j h ↦ by
        change (diagram c).map h ≫ stageLeg c j = stageLeg c i ≫ 𝟙 _
        apply Under.UnderMorphism.ext
        change stageMap c h ≫ (stageLeg c j).right = (stageLeg c i).right ≫ 𝟙 _
        rw [Category.comp_id]
        apply pushout.hom_ext
        · change inl c i ≫ stageMap c h ≫ (stageLeg c j).right = inl c i ≫ (stageLeg c i).right
          rw [inl_stageMap_assoc]
          unfold stageLeg
          simp only [Under.homMk_right, pushout.inl_desc]
          exact congrArg (fun u ↦ u.right) (c.w h)
        · change inr c i ≫ stageMap c h ≫ (stageLeg c j).right = inr c i ≫ (stageLeg c i).right
          rw [inr_stageMap_assoc]
          unfold stageLeg
          simp }

@[reassoc (attr := simp)]
theorem inl_cocone (j : J) :
    pushout.inl (F.obj j).hom (source c j) ≫ ((cocone c).ι.app j).right = target c j :=
  by unfold cocone stageLeg; exact pushout.inl_desc _ _ _

/-- The specified arrow colimit also computes the colimit after rebasing. -/
def isColimit [HasColimitsOfShape J C] (hc : IsColimit c) : IsColimit (cocone c) := by
  let hl := isColimitOfPreserves (Arrow.leftFunc : Arrow C ⥤ C) hc
  let hr := isColimitOfPreserves (Arrow.rightFunc : Arrow C ⥤ C) hc
  let legs (s : Cocone (diagram c)) : Cocone (F ⋙ Arrow.rightFunc) :=
    ⟨s.pt.right, {
      app := fun j ↦ inl c j ≫ (s.ι.app j).right
      naturality := fun i j h ↦ by
        change (F.map h).right ≫ inl c j ≫ (s.ι.app j).right =
          (inl c i ≫ (s.ι.app i).right) ≫ 𝟙 _
        rw [Category.comp_id, ← inl_diagram_map_assoc, ← Under.comp_right, s.w] }⟩
  have desc_fac (s : Cocone (diagram c)) (j : J) :
      target c j ≫ hr.desc (legs s) = inl c j ≫ (s.ι.app j).right := hr.fac _ j
  let desc (s : Cocone (diagram c)) : (cocone c).pt ⟶ s.pt :=
    Under.homMk (hr.desc (legs s)) (by
      apply hl.hom_ext
      intro j
      change source c j ≫ c.pt.hom ≫ hr.desc (legs s) = source c j ≫ s.pt.hom
      have hw : source c j ≫ c.pt.hom = (F.obj j).hom ≫ target c j := (c.ι.app j).w
      rw [← Category.assoc, hw, Category.assoc, desc_fac]
      have hpo : (F.obj j).hom ≫ inl c j = source c j ≫ inr c j := pushout.condition
      rw [reassoc_of% hpo]
      exact congrArg (source c j ≫ ·) (Under.w (s.ι.app j)))
  refine IsColimit.mk desc (fun s j ↦ ?_) (fun s m hm ↦ ?_)
  · apply Under.UnderMorphism.ext
    apply pushout.hom_ext
    · exact (inl_cocone_assoc c j _).trans (desc_fac s j)
    · exact (Under.w ((cocone c).ι.app j ≫ desc s)).trans (Under.w (s.ι.app j)).symm
  · apply Under.UnderMorphism.ext
    apply hr.hom_ext
    intro j
    change target c j ≫ m.right = target c j ≫ hr.desc (legs s)
    rw [desc_fac, ← inl_cocone_assoc, ← Under.comp_right, hm]

end

end HigherToposTheory.RebasedArrowColimits
