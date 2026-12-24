module

public import HigherToposTheory.Chapter3.MarkedPresheafBarFamilyRelative
import all HigherToposTheory.Chapter3.MarkedPresheafBarFamilyRelative
import all HigherToposTheory.Chapter3.MarkedPresheafBarFamilyArrows
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFactorization

public section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite SSet
open scoped Simplicial

universe u w

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MarkedBarFamily

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  {F : MarkedSimplicialPresheafDiagram D} {x : D} {d : SimplexCategoryᵒᵖ}
  {v : (F.diagram.presheaf.value x).obj d} {Z : Type u} [Category.{w} Z]

local notation "C" => MarkedBarRelativeFactorization i F x d v

private def relativeLabel : C ⥤ degreeCat B d where
  obj a := a.label
  map {a b} f := (show MarkedBarRelativeFactorization.Hom a b from f).val
  map_id _ := rfl
  map_comp _ _ := rfl

private instance : (relativeLabel (F := F) (x := x) (d := d) (v := v) i).Faithful where
  map_injective h := Subtype.ext h

private def familiesObj (U : C ⥤ Z) (b : degreeCat B d) : Family F x d v Z :=
  ⟨i.obj b, U.obj ∘ decorationRelativeObject i b⟩

private def familiesMap (U : C ⥤ Z) {b c : degreeCat B d} (g : b ⟶ c) :
    Family.Hom (familiesObj i U b) (familiesObj i U c) :=
  ⟨(degreeFunctor i d).map g, fun z ↦ U.map (decorationRelativeArrow i g z)⟩

private theorem familiesMap_id (U : C ⥤ Z) (b : degreeCat B d) :
    familiesMap i U (𝟙 b) = Family.id (familiesObj i U b) := by
  let h := (degreeFunctor i d).map_id b
  apply Family.hom_ext h
  intro z
  let w := ArrowDecoration.changeArrow h z
  let BObj := decorationRelativeObject (F := F) (x := x) (d := d) (v := v) i b
  let h₁ := congrArg BObj (ArrowDecoration.source_changeArrow h z)
  let h₂ := congrArg BObj (ArrowDecoration.target_changeArrow h z).symm
  let h₀ := congrArg BObj w.source_id
  let Az := decorationRelativeArrow i (𝟙 b) z
  have hm : eqToHom h₁ ≫ Az ≫ eqToHom h₂ = eqToHom h₀ := by
    let L := relativeLabel (F := F) (x := x) (d := d) (v := v) i
    apply L.map_injective
    rw [L.map_comp, L.map_comp, eqToHom_map, eqToHom_map, eqToHom_map]
    change 𝟙 b ≫ 𝟙 b ≫ 𝟙 b = 𝟙 b
    simp
  change eqToHom (congrArg U.obj h₁) ≫ U.map Az ≫ eqToHom (congrArg U.obj h₂) =
    eqToHom (congrArg U.obj h₀)
  simpa only [U.map_comp, eqToHom_map] using congrArg U.map hm

private theorem familiesMap_comp (U : C ⥤ Z) {a b c : degreeCat B d} (g : a ⟶ b) (h : b ⟶ c) :
    familiesMap i U (g ≫ h) = Family.comp (familiesMap i U g) (familiesMap i U h) := by
  let T := degreeFunctor i d
  let he := T.map_comp g h
  apply Family.hom_ext he
  intro z
  let z' := ArrowDecoration.changeArrow he z
  let l := ArrowDecoration.leftPart (T.map g) (T.map h) z'
  let r := ArrowDecoration.rightPart (T.map g) (T.map h) z'
  let AObj := decorationRelativeObject (F := F) (x := x) (d := d) (v := v) i a
  let CObj := decorationRelativeObject (F := F) (x := x) (d := d) (v := v) i c
  let e₁ := congrArg AObj (ArrowDecoration.source_changeArrow he z)
  let e₂ := congrArg CObj (ArrowDecoration.target_changeArrow he z).symm
  let e₃ := congrArg AObj (ArrowDecoration.source_prefix (T.map g) (T.map h) z').symm
  let e₄ := congrArg CObj (ArrowDecoration.target_suffix (T.map g) (T.map h) z')
  let m := decorationRelativeArrow i (g ≫ h) z
  let m₁ := decorationRelativeArrow i g l
  let m₂ := decorationRelativeArrow i h r
  have hm : eqToHom e₁ ≫ m ≫ eqToHom e₂ = eqToHom e₃ ≫ m₁ ≫ m₂ ≫ eqToHom e₄ := by
    let L := relativeLabel (F := F) (x := x) (d := d) (v := v) i
    apply L.map_injective
    simp only [L.map_comp, eqToHom_map]
    change 𝟙 a ≫ (g ≫ h) ≫ 𝟙 c = 𝟙 a ≫ g ≫ h ≫ 𝟙 c
    simp only [Category.id_comp, Category.comp_id]
  change eqToHom (congrArg U.obj e₁) ≫ U.map m ≫ eqToHom (congrArg U.obj e₂) =
    eqToHom (congrArg U.obj e₃) ≫ U.map m₁ ≫ U.map m₂ ≫ eqToHom (congrArg U.obj e₄)
  simpa only [U.map_comp, eqToHom_map] using congrArg U.map hm

/-- A functor out of the actual relative factorization category gives
labelwise families and their exact component maps on original arrows. -/
def relativeFactorizationFamilies (U : C ⥤ Z) : degreeCat B d ⥤ Family F x d v Z where
  obj := familiesObj i U
  map := familiesMap i U
  map_id b := familiesMap_id i U b
  map_comp g h := familiesMap_comp i U g h

/-- The represented functor lies over the actual map of original labels. -/
theorem relativeFactorizationFamilies_over (U : C ⥤ Z) :
    relativeFactorizationFamilies i U ⋙ Family.labelFunctor = degreeFunctor i d := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end MarkedBarFamily

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
