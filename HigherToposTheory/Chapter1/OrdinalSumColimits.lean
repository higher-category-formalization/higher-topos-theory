module

public import HigherToposTheory.Chapter1.LinearCellTrees
import Mathlib.Order.Sum.Order

/-!
# Colimits of ordinal sums

Append a diagram under the colimit of a first diagram. The colimit cocone on
the ordinal sum uses the original legs, including the maps from the first
diagram through its colimit.
-/

public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Set

universe w v u

namespace HigherToposTheory

noncomputable section

variable {C : Type u} [Category.{v} C] {I J : Type w} [Preorder I] [Preorder J]
  {F : I ⥤ C} (c : Cocone F) (G : J ⥤ Under c.pt)

private abbrev sumObj (F : I ⥤ C) {X : C} (G : J ⥤ Under X) (i : I ⊕ J) : C :=
  i.elim F.obj (fun j ↦ (G.obj j).right)

private def sumMap {i j : I ⊕ J} (h : Sum.Lex (· ≤ ·) (· ≤ ·) i j) :
    sumObj F G i ⟶ sumObj F G j :=
  match i, j with
  | .inl _, .inl _ => F.map (homOfLE (Sum.lex_inl_inl.mp h))
  | .inr _, .inr _ => (G.map (homOfLE (Sum.lex_inr_inr.mp h))).right
  | .inl a, .inr b => c.ι.app a ≫ (G.obj b).hom
  | .inr _, .inl _ => False.elim (Sum.lex_inr_inl h)

private theorem sumMap_comp {i j k : I ⊕ J} (h : Sum.Lex (· ≤ ·) (· ≤ ·) i j)
    (l : Sum.Lex (· ≤ ·) (· ≤ ·) j k) :
    sumMap c G (_root_.trans h l) = sumMap c G h ≫ sumMap c G l := by
  cases h <;> cases l
  · exact F.map_comp _ _
  · change _ = F.map _ ≫ c.ι.app _ ≫ _
    exact (c.w_assoc _ _).symm
  · exact (Under.forget c.pt).congr_map (G.map_comp _ _)
  · rename_i a b d hbd
    change c.ι.app a ≫ (G.obj d).hom = (c.ι.app a ≫ (G.obj b).hom) ≫
      (G.map (homOfLE hbd)).right
    rw [Category.assoc, Under.w]

/-- Append a diagram under a cocone's point to the original diagram. -/
def ordinalSumDiagram : (I ⊕ₗ J) ⥤ C where
  obj j := sumObj F G (ofLex j)
  map f := sumMap c G (Sum.Lex.le_def.mp (leOfHom f))
  map_id j := by
    change sumMap c G (Sum.Lex.le_def.mp (le_refl j)) = _
    change I ⊕ J at j
    cases j with
    | inl i => exact F.map_id i
    | inr i => exact (Under.forget c.pt).congr_map (G.map_id i)
  map_comp p q := sumMap_comp c G _ _

variable {G}

private def sumLeg (t : Cocone G) (i : I ⊕ J) : sumObj F G i ⟶ t.pt.right :=
  match i with
  | .inl i => c.ι.app i ≫ t.pt.hom
  | .inr j => (t.ι.app j).right

/-- The canonical cocone on the ordinal sum, keeping the right cocone's target. -/
def ordinalSumCocone (t : Cocone G) : Cocone (ordinalSumDiagram c G) where
  pt := t.pt.right
  ι.app j := sumLeg c t (ofLex j)
  ι.naturality i j f := by
    change _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.comp_id]
    change sumMap c G (Sum.Lex.le_def.mp (leOfHom f)) ≫ sumLeg c t _ = sumLeg c t _
    generalize Sum.Lex.le_def.mp (leOfHom f) = h
    cases h
    · exact c.w_assoc _ _
    · rename_i i j h
      change (G.map (homOfLE h)).right ≫ (t.ι.app j).right = (t.ι.app i).right
      exact congrArg Under.Hom.right (t.w (homOfLE h))
    · change (c.ι.app _ ≫ _) ≫ (t.ι.app _).right = _
      rw [Category.assoc, Under.w]
      rfl

/-- The original left and right colimits compute the colimit of the ordinal
sum. This holds when the right index is empty, using its colimit under the
left cocone's point. -/
def isColimit_ordinalSumCocone (hc : IsColimit c) {t : Cocone G} (ht : IsColimit t) :
    IsColimit (ordinalSumCocone c t) := by
  let left : I ⥤ I ⊕ₗ J := Sum.Lex.inl_mono.functor
  let right : J ⥤ I ⊕ₗ J := Sum.Lex.inr_mono.functor
  let sLeft (s : Cocone (ordinalSumDiagram c G)) : Cocone F := s.whisker left
  let leg (s : Cocone (ordinalSumDiagram c G)) : c.pt ⟶ s.pt := hc.desc (sLeft s)
  let sRight (s : Cocone (ordinalSumDiagram c G)) : Cocone G :=
    { pt := Under.mk (leg s)
      ι.app j := Under.homMk (s.ι.app (right.obj j)) (by
        apply hc.hom_ext
        intro i
        change c.ι.app i ≫ (G.obj j).hom ≫ s.ι.app (right.obj j) =
          c.ι.app i ≫ hc.desc (sLeft s)
        rw [← Category.assoc, hc.fac]
        exact s.w (homOfLE (Sum.Lex.inl_le_inr i j)))
      ι.naturality i j f := Under.UnderMorphism.ext (s.ι.naturality (right.map f)) }
  refine IsColimit.mk (fun s ↦ (ht.desc (sRight s)).right) ?_ ?_
  · intro s i
    change I ⊕ J at i
    cases i with
    | inl i =>
      change (c.ι.app i ≫ t.pt.hom) ≫ (ht.desc (sRight s)).right = _
      rw [Category.assoc, Under.w]
      exact hc.fac (sLeft s) i
    | inr j =>
      exact congrArg (fun h ↦ h.right) (ht.fac (sRight s) j)
  · intro s m hm
    have he : t.pt.hom ≫ m = leg s := by
      apply hc.hom_ext
      intro i
      change _ = c.ι.app i ≫ hc.desc (sLeft s)
      rw [hc.fac]
      exact (Category.assoc _ _ _).symm.trans (hm (left.obj i))
    exact congrArg (fun h ↦ h.right) (ht.uniq (sRight s) (Under.homMk m he)
      fun j ↦ Under.UnderMorphism.ext (hm (right.obj j)))

end

end HigherToposTheory
