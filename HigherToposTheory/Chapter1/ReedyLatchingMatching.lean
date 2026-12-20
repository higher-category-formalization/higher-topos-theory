module

public import HigherToposTheory.Chapter1.ReedyCategory
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Reedy latching and matching objects

[HTT Notation A.2.9.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=854)
uses proper slices of the two distinguished classes. We take full subcategories of the ambient
slice and coslice on the specified arrows with the endpoint removed. Orthogonality shows that
every triangle map is itself in the same distinguished class.
-/

@[expose] public section

namespace HigherToposTheory.ReedyCategory

open CategoryTheory Limits

universe u v u' v'

variable {J : Type u} [Category.{v} J] (R : ReedyCategory J)

/-- The latching index consists of right arrows into `j` from objects other than `j`. -/
abbrev LatchingIndex (j : J) :=
  ObjectProperty.FullSubcategory (fun f : Over j ↦ R.right f.hom ∧ f.left ≠ j)

/-- The matching index consists of left arrows out of `j` to objects other than `j`. -/
abbrev MatchingIndex (j : J) :=
  ObjectProperty.FullSubcategory (fun f : Under j ↦ R.left f.hom ∧ f.right ≠ j)

/-- An ambient triangle over `j` between distinguished right arrows has a right triangle map. -/
theorem latchingIndex_hom_right {j : J} {a b : R.LatchingIndex j} (h : a ⟶ b) :
    R.right h.hom.left := by
  apply (R.factorizationSystem.right_iff _).2
  intro A B i hi
  apply hasUniqueLiftingProperty_iff.mpr
  intro s t sq
  have composite : CommSq s i a.obj.hom (t ≫ b.obj.hom) := ⟨by
    rw [← Over.w h.hom, ← Category.assoc, sq.w, Category.assoc]⟩
  obtain ⟨d, hd, unique⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.right_iff _).1 a.property.1 i hi) composite
  have outer : CommSq (s ≫ h.hom.left) i b.obj.hom (t ≫ b.obj.hom) := ⟨by
    simp only [← Category.assoc, sq.w]⟩
  obtain ⟨e, _, uniqueOuter⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.right_iff _).1 b.property.1 i hi) outer
  have hd' : d ≫ h.hom.left = t := by
    have first : d ≫ h.hom.left = e := uniqueOuter _ ⟨
      by rw [← Category.assoc, hd.1], by rw [Category.assoc, Over.w h.hom, hd.2]⟩
    have second : t = e := uniqueOuter _ ⟨sq.w.symm, rfl⟩
    exact first.trans second.symm
  exact ⟨d, ⟨hd.1, hd'⟩, fun d' hd'' ↦ unique d' ⟨hd''.1, by
    rw [← Over.w h.hom, ← Category.assoc, hd''.2]⟩⟩

/-- An ambient triangle under `j` between distinguished left arrows has a left triangle map. -/
theorem matchingIndex_hom_left {j : J} {a b : R.MatchingIndex j} (h : a ⟶ b) :
    R.left h.hom.right := by
  apply (R.factorizationSystem.left_iff _).2
  intro A B p hp
  apply hasUniqueLiftingProperty_iff.mpr
  intro s t sq
  have composite : CommSq (a.obj.hom ≫ s) b.obj.hom p t := ⟨by
    rw [Category.assoc, sq.w, ← Category.assoc, Under.w h.hom]⟩
  obtain ⟨d, hd, unique⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.left_iff _).1 b.property.1 p hp) composite
  have outer : CommSq (a.obj.hom ≫ s) a.obj.hom p (h.hom.right ≫ t) := ⟨by
    rw [Category.assoc, sq.w]⟩
  obtain ⟨e, _, uniqueOuter⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.left_iff _).1 a.property.1 p hp) outer
  have hd' : h.hom.right ≫ d = s := by
    have first : h.hom.right ≫ d = e := uniqueOuter _ ⟨
      by rw [← Category.assoc, Under.w h.hom, hd.1], by rw [Category.assoc, hd.2]⟩
    have second : s = e := uniqueOuter _ ⟨rfl, sq.w⟩
    exact first.trans second.symm
  exact ⟨d, ⟨hd', hd.2⟩, fun d' hd'' ↦ unique d' ⟨by
    rw [← Under.w h.hom, Category.assoc, hd''.1], hd''.2⟩⟩

/-- The latching index remembers the source of each right arrow. -/
def latchingIndexToBase (j : J) : R.LatchingIndex j ⥤ J :=
  ObjectProperty.ι _ ⋙ Over.forget j

/-- The matching index remembers the target of each left arrow. -/
def matchingIndexToBase (j : J) : R.MatchingIndex j ⥤ J :=
  ObjectProperty.ι _ ⋙ Under.forget j

variable {C : Type u'} [Category.{v'} C]

/-- The original diagram evaluated on the sources of the proper right arrows into `j`. -/
def latchingDiagram (X : J ⥤ C) (j : J) : R.LatchingIndex j ⥤ C :=
  R.latchingIndexToBase j ⋙ X

/-- The original diagram evaluated on the targets of the proper left arrows out of `j`. -/
def matchingDiagram (X : J ⥤ C) (j : J) : R.MatchingIndex j ⥤ C :=
  R.matchingIndexToBase j ⋙ X

/-- The maps into `X.obj j` from the original diagram form its latching cocone. -/
def latchingCocone (X : J ⥤ C) (j : J) : Cocone (R.latchingDiagram X j) where
  pt := X.obj j
  ι.app a := X.map a.obj.hom
  ι.naturality a b h := by
    change X.map h.hom.left ≫ X.map b.obj.hom = X.map a.obj.hom ≫ 𝟙 (X.obj j)
    rw [Category.comp_id, ← X.map_comp, Over.w]

/-- The maps out of `X.obj j` from the original diagram form its matching cone. -/
def matchingCone (X : J ⥤ C) (j : J) : Cone (R.matchingDiagram X j) where
  pt := X.obj j
  π.app a := X.map a.obj.hom
  π.naturality a b h := by
    change 𝟙 (X.obj j) ≫ X.map b.obj.hom = X.map a.obj.hom ≫ X.map h.hom.right
    rw [Category.id_comp, ← X.map_comp, Under.w]

/-- The latching object is the colimit of the proper right-arrow diagram. -/
noncomputable def latchingObject (X : J ⥤ C) (j : J) [HasColimit (R.latchingDiagram X j)] : C :=
  colimit (R.latchingDiagram X j)

/-- The matching object is the limit of the proper left-arrow diagram. -/
noncomputable def matchingObject (X : J ⥤ C) (j : J) [HasLimit (R.matchingDiagram X j)] : C :=
  limit (R.matchingDiagram X j)

/-- The canonical map from the latching object to the value of the original diagram at `j`. -/
noncomputable def latchingMap (X : J ⥤ C) (j : J) [HasColimit (R.latchingDiagram X j)] :
    R.latchingObject X j ⟶ X.obj j :=
  colimit.desc (R.latchingDiagram X j) (R.latchingCocone X j)

/-- The canonical map from the value of the original diagram at `j` to the matching object. -/
noncomputable def matchingMap (X : J ⥤ C) (j : J) [HasLimit (R.matchingDiagram X j)] :
    X.obj j ⟶ R.matchingObject X j :=
  limit.lift (R.matchingDiagram X j) (R.matchingCone X j)

@[reassoc (attr := simp)]
theorem latchingMap_ι (X : J ⥤ C) (j : J) [HasColimit (R.latchingDiagram X j)]
    (a : R.LatchingIndex j) :
    colimit.ι (R.latchingDiagram X j) a ≫ R.latchingMap X j = X.map a.obj.hom :=
  colimit.ι_desc (R.latchingCocone X j) a

@[reassoc (attr := simp)]
theorem matchingMap_π (X : J ⥤ C) (j : J) [HasLimit (R.matchingDiagram X j)]
    (a : R.MatchingIndex j) :
    R.matchingMap X j ≫ limit.π (R.matchingDiagram X j) a = X.map a.obj.hom :=
  limit.lift_π (R.matchingCone X j) a

end HigherToposTheory.ReedyCategory
