module

public import HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseFactorization
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseFactorization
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

variable {D : SmallSimplicialCategory.{u}} {K Z : Type u} [SmallCategory K] [SmallCategory Z]
  {F : MarkedSimplicialPresheafDiagram D} {x : D} {d : SimplexCategoryᵒᵖ}
  {v : (F.diagram.presheaf.value x).obj d} (J : K ⥤ degreeCat D d)

local notation "C" => DegreeFactorization J F x v

private def degreeDecorationObject (b : K) (z : Decoration F x d v (J.obj b)) : C :=
  ⟨b, z⟩

private def degreeDecorationArrow {b c : K} (g : b ⟶ c) (z : ArrowDecoration F x d v (J.map g)) :
    degreeDecorationObject J b z.source ⟶ degreeDecorationObject J c z.target :=
  ⟨g, rfl, rfl⟩

private def familiesObj (U : C ⥤ Z) (b : K) : Family F x d v Z :=
  ⟨J.obj b, U.obj ∘ degreeDecorationObject J b⟩

private def familiesMap (U : C ⥤ Z) {b c : K} (g : b ⟶ c) :
    Family.Hom (familiesObj J U b) (familiesObj J U c) :=
  ⟨(J).map g, fun z ↦ U.map (degreeDecorationArrow J g z)⟩

private theorem familiesMap_id (U : C ⥤ Z) (b : K) :
    familiesMap J U (𝟙 b) = Family.id (familiesObj J U b) := by
  let h := (J).map_id b
  apply Family.hom_ext h
  intro z
  let w := ArrowDecoration.changeArrow h z
  let BObj := degreeDecorationObject (F := F) (x := x) (v := v) J b
  let h₁ := congrArg BObj (ArrowDecoration.source_changeArrow h z)
  let h₂ := congrArg BObj (ArrowDecoration.target_changeArrow h z).symm
  let h₀ := congrArg BObj w.source_id
  let Az := degreeDecorationArrow J (𝟙 b) z
  have hm : eqToHom h₁ ≫ Az ≫ eqToHom h₂ = eqToHom h₀ := by
    let L := DegreeFactorization.labels (F := F) (x := x) (v := v) (J := J)
    apply L.map_injective
    rw [L.map_comp, L.map_comp, eqToHom_map, eqToHom_map, eqToHom_map]
    change 𝟙 b ≫ 𝟙 b ≫ 𝟙 b = 𝟙 b
    simp
  change eqToHom (congrArg U.obj h₁) ≫ U.map Az ≫ eqToHom (congrArg U.obj h₂) =
    eqToHom (congrArg U.obj h₀)
  simpa only [U.map_comp, eqToHom_map] using congrArg U.map hm

private theorem familiesMap_comp (U : C ⥤ Z) {a b c : K} (g : a ⟶ b) (h : b ⟶ c) :
    familiesMap J U (g ≫ h) = Family.comp (familiesMap J U g) (familiesMap J U h) := by
  let T := J
  let he := T.map_comp g h
  apply Family.hom_ext he
  intro z
  let z' := ArrowDecoration.changeArrow he z
  let l := ArrowDecoration.leftPart (T.map g) (T.map h) z'
  let r := ArrowDecoration.rightPart (T.map g) (T.map h) z'
  let AObj := degreeDecorationObject (F := F) (x := x) (v := v) J a
  let CObj := degreeDecorationObject (F := F) (x := x) (v := v) J c
  let e₁ := congrArg AObj (ArrowDecoration.source_changeArrow he z)
  let e₂ := congrArg CObj (ArrowDecoration.target_changeArrow he z).symm
  let e₃ := congrArg AObj (ArrowDecoration.source_prefix (T.map g) (T.map h) z').symm
  let e₄ := congrArg CObj (ArrowDecoration.target_suffix (T.map g) (T.map h) z')
  let m := degreeDecorationArrow J (g ≫ h) z
  let m₁ := degreeDecorationArrow J g l
  let m₂ := degreeDecorationArrow J h r
  have hm : eqToHom e₁ ≫ m ≫ eqToHom e₂ = eqToHom e₃ ≫ m₁ ≫ m₂ ≫ eqToHom e₄ := by
    let L := DegreeFactorization.labels (F := F) (x := x) (v := v) (J := J)
    apply L.map_injective
    simp only [L.map_comp, eqToHom_map]
    change 𝟙 a ≫ (g ≫ h) ≫ 𝟙 c = 𝟙 a ≫ g ≫ h ≫ 𝟙 c
    simp only [Category.id_comp, Category.comp_id]
  change eqToHom (congrArg U.obj e₁) ≫ U.map m ≫ eqToHom (congrArg U.obj e₂) =
    eqToHom (congrArg U.obj e₃) ≫ U.map m₁ ≫ U.map m₂ ≫ eqToHom (congrArg U.obj e₄)
  simpa only [U.map_comp, eqToHom_map] using congrArg U.map hm

/-- A functor out of the actual relative factorization category gives
labelwise families and their exact component maps on original arrows. -/
def degreeFactorizationFamilies (U : C ⥤ Z) : K ⥤ Family F x d v Z where
  obj := familiesObj J U
  map := familiesMap J U
  map_id b := familiesMap_id J U b
  map_comp g h := familiesMap_comp J U g h

/-- The represented functor lies over the actual map of original labels. -/
theorem degreeFactorizationFamilies_over (U : C ⥤ Z) :
    degreeFactorizationFamilies J U ⋙ Family.labelFunctor = J := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

variable {L : Type u} [SmallCategory L]

/-- The degreewise family representation is compatible with every
ordinary restriction on the native label of a relative factorization. -/
theorem degreeFactorizationFamilies_precompose (T : L ⥤ K) (U : C ⥤ Z) :
    degreeFactorizationFamilies (T ⋙ J) (DegreeFactorization.precompose J T ⋙ U) =
      T ⋙ degreeFactorizationFamilies J U := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun b c f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end MarkedBarFamily

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
