module

public import HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseFactorization
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseFactorization
import all HigherToposTheory.Chapter3.MarkedPresheafBarFamilyRelative
import all HigherToposTheory.Chapter3.MarkedPresheafBarFamilyRepresentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFactorization

public section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MarkedBarFamily

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  {F : MarkedSimplicialPresheafDiagram D} {x : D} {d : SimplexCategoryᵒᵖ}
  {v : (F.diagram.presheaf.value x).obj d}

local notation "C" => MarkedBarRelativeFactorization i F x d v

local notation "E" => DegreeFactorization (degreeFunctor i d) F x v

/-- The ordinary degreewise interpretation retains exactly the same
relative factorization data and the same native arrow. -/
def relativeToDegreewise : C ⥤ E where
  obj a := ⟨a.label, relativeObjectDecoration i a⟩
  map {a b} f := by
    change MarkedBarRelativeFactorization.Hom a b at f
    exact ⟨f.val, f.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Recover the actual original enriched-degree relative factorization
from its ordinary degreewise interpretation. -/
def relativeOfDegreewise : E ⥤ C where
  obj a := decorationRelativeObject i a.label a.decoration
  map {a b} f := by
    change DegreeFactorization.Hom a b at f
    exact ⟨f.val, f.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem relativeToDegreewise_ofDegreewise :
    relativeToDegreewise (F := F) (x := x) (d := d) (v := v) i ⋙ relativeOfDegreewise i = 𝟭 C := by
  refine CategoryTheory.Functor.ext (fun a ↦ by cases a; rfl) (fun a b f ↦ ?_)
  rcases a with ⟨a, g, u, h⟩
  rcases b with ⟨b, g', u', h'⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem relativeOfDegreewise_toDegreewise :
    relativeOfDegreewise (F := F) (x := x) (d := d) (v := v) i ⋙ relativeToDegreewise i = 𝟭 E := by
  refine CategoryTheory.Functor.ext (fun a ↦ by cases a; rfl) (fun a b f ↦ ?_)
  rcases a with ⟨a, g, u, h⟩
  rcases b with ⟨b, g', u', h'⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The ordinary degreewise factorization agrees strictly with the
actual relative factorization. -/
def relativeDegreewiseIso : Cat.of C ≅ Cat.of E where
  hom := (relativeToDegreewise i).toCatHom
  inv := (relativeOfDegreewise i).toCatHom
  hom_inv_id := Cat.ext (relativeToDegreewise_ofDegreewise i)
  inv_hom_id := Cat.ext (relativeOfDegreewise_toDegreewise i)

/-- Iterated relative evaluation changes only the smaller label.
The full initial connector and coefficient remain fixed. -/
def precomposeRelative (k : A ⟶ B) :
    MarkedBarRelativeFactorization (k ≫ i) F x d v ⥤ C where
  obj a := ⟨k.obj a.label, a.connector, a.coefficient, a.augmentation⟩
  map {a b} f := by
    change MarkedBarRelativeFactorization.Hom a b at f
    exact ⟨(k.map a.label b.label).app d f.val, f.property⟩
  map_id a := Subtype.ext ((degreeFunctor k d).map_id a.label)
  map_comp f g := Subtype.ext ((degreeFunctor k d).map_comp _ _)

variable {Z : Type u} [Category.{w} Z]

/-- The family representation is strictly natural under relabeling the
smaller indexing category. -/
theorem relativeFactorizationFamilies_precompose (k : A ⟶ B) (U : C ⥤ Z) :
    relativeFactorizationFamilies (k ≫ i) (precomposeRelative i k ⋙ U) =
      degreeFunctor k d ⋙ relativeFactorizationFamilies i U := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end MarkedBarFamily

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
