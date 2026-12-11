module

public import HigherToposTheory.Chapter1.HomotopyGroupoids
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic

/-!

# The homotopy category and the fundamental groupoid

HTT Remark 1.2.3.4 identifies the homotopy category of a Kan complex with
its fundamental groupoid. The comparison and its inverse preserve vertices
and the morphisms represented by simplicial edges.

-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The canonical comparison sends the generators of the homotopy category
to their classes in the fundamental groupoid. -/
noncomputable def toFundamentalGroupoid (X : SSet.{u}) :
    X.HomotopyCategory ⥤ X.FundamentalGroupoid :=
  SSet.Truncated.HomotopyCategory.lift
    SSet.FundamentalGroupoid.mk (fun e => SSet.Truncated.FundamentalGroupoid.homMk e)
    (fun x => SSet.Truncated.FundamentalGroupoid.homMk_id x)
    (fun t => t.homMk_comp)

/-- The canonical comparison fixes vertices under the two presentations. -/
@[simp]
theorem toFundamentalGroupoid_obj_mk {X : SSet.{u}} (x : X _⦋0⦌) :
    (toFundamentalGroupoid X).obj (SSet.HomotopyCategory.mk x) =
      SSet.FundamentalGroupoid.mk x := rfl

/-- The canonical comparison sends each generating edge to its fundamental
groupoid class. -/
@[simp]
theorem toFundamentalGroupoid_map_homMk {X : SSet.{u}} {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    (toFundamentalGroupoid X).map (SSet.HomotopyCategory.homMk e) =
      SSet.FundamentalGroupoid.homMk e :=
  SSet.Truncated.HomotopyCategory.lift_map_homMk
    (V := (SSet.truncation 2).obj X) (D := X.FundamentalGroupoid)
    SSet.FundamentalGroupoid.mk (fun e => SSet.Truncated.FundamentalGroupoid.homMk e)
    (fun x => SSet.Truncated.FundamentalGroupoid.homMk_id x)
    (fun t => t.homMk_comp) e.toTruncated

/-- For a Kan complex, each edge class in the fundamental groupoid has its
corresponding class in the homotopy category, which is already a groupoid. -/
noncomputable def fromFundamentalGroupoid (X : SSet.{u}) [X.KanComplex] :
    X.FundamentalGroupoid ⥤ X.HomotopyCategory := by
  letI := homotopyCategory_isGroupoid_of_kanComplex (X := X)
  letI := Groupoid.ofIsGroupoid (C := X.HomotopyCategory)
  exact SSet.FundamentalGroupoid.desc
    SSet.HomotopyCategory.mk (fun e => SSet.HomotopyCategory.homMk e)
    (fun t => SSet.HomotopyCategory.homMk_comp_homMk t)

/-- The inverse comparison fixes vertices under the two presentations. -/
@[simp]
theorem fromFundamentalGroupoid_obj_mk {X : SSet.{u}} [X.KanComplex] (x : X _⦋0⦌) :
    (fromFundamentalGroupoid X).obj (SSet.FundamentalGroupoid.mk x) =
      SSet.HomotopyCategory.mk x := rfl

/-- The inverse comparison sends each edge class to the corresponding
generator of the homotopy category. -/
@[simp]
theorem fromFundamentalGroupoid_map_homMk {X : SSet.{u}} [X.KanComplex]
    {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    (fromFundamentalGroupoid X).map (SSet.FundamentalGroupoid.homMk e) =
      SSet.HomotopyCategory.homMk e := by
  have := homotopyCategory_isGroupoid_of_kanComplex (X := X)
  let := Groupoid.ofIsGroupoid (C := X.HomotopyCategory)
  exact SSet.FundamentalGroupoid.desc_map_homMk _ _ _ e

/-- A Kan complex's canonical comparison from its homotopy category to
its fundamental groupoid is an isomorphism of categories (HTT Remark 1.2.3.4). -/
noncomputable def homotopyCategoryIsoFundamentalGroupoid (X : SSet.{u}) [X.KanComplex] :
    Cat.of X.HomotopyCategory ≅ Cat.of X.FundamentalGroupoid where
  hom := (toFundamentalGroupoid X).toCatHom
  inv := (fromFundamentalGroupoid X).toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    refine SSet.Truncated.HomotopyCategory.functor_ext (fun _ => rfl) ?_
    intro x y e
    let f : SSet.Edge x y := SSet.Edge.ofTruncated e
    change (fromFundamentalGroupoid X).map
      ((toFundamentalGroupoid X).map (SSet.HomotopyCategory.homMk f)) =
        𝟙 _ ≫ SSet.HomotopyCategory.homMk f ≫ 𝟙 _
    rw [toFundamentalGroupoid_map_homMk]
    exact (fromFundamentalGroupoid_map_homMk f).trans (by
      rw [Category.id_comp, Category.comp_id])
  inv_hom_id := by
    apply Cat.Hom.ext
    change fromFundamentalGroupoid X ⋙ toFundamentalGroupoid X = 𝟭 X.FundamentalGroupoid
    refine SSet.FundamentalGroupoid.functor_ext (fun _ => rfl) ?_
    intro x y e
    change (toFundamentalGroupoid X).map
      ((fromFundamentalGroupoid X).map (SSet.FundamentalGroupoid.homMk e)) =
        𝟙 _ ≫ SSet.FundamentalGroupoid.homMk e ≫ 𝟙 _
    rw [fromFundamentalGroupoid_map_homMk]
    exact (toFundamentalGroupoid_map_homMk e).trans (by
      rw [Category.id_comp, Category.comp_id])

end HigherToposTheory
