module

public import HigherToposTheory.Chapter3.MarkedPresheafBarFamilyEvaluation
public import HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseRepresentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarFamilyEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarFamilyArrows
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseRepresentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseFactorization

public section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MarkedBarFamily

variable {D : SmallSimplicialCategory.{u}} {F : MarkedSimplicialPresheafDiagram D}
  {x : D} {d : SimplexCategoryᵒᵖ} {v : (F.diagram.presheaf.value x).obj d}
  {Z : Type u} [SmallCategory Z]

local notation "Λ" => Family.labelFunctor (F := F) (x := x) (d := d) (v := v) (Z := Z)

private theorem evaluation_degreeDecorationArrow
    {P Q : Family F x d v Z} (g : P ⟶ Q) (z : ArrowDecoration F x d v ((Λ).map g)) :
    evaluation.map (degreeDecorationArrow Λ g z) = (show Family.Hom P Q from g).2 z := by
  let g' : Family.Hom P Q := g
  let t := degreeDecorationArrow Λ g z
  have ht : DegreeFactorization.arrowDecoration t = z := ArrowDecoration.ext rfl rfl
  change (eqToHom (congrArg P.obj (DegreeFactorization.arrowDecoration_source t).symm) ≫
    g'.2 (DegreeFactorization.arrowDecoration t) ≫
      eqToHom (congrArg Q.obj (DegreeFactorization.arrowDecoration_target t))) = g'.2 z
  rw [Family.hom_apply_congr g' ht]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Evaluating the tautological families and then representing that
evaluation recovers the original family category. -/
theorem degreeFactorizationFamilies_evaluation :
    degreeFactorizationFamilies Λ (evaluation (F := F) (x := x) (d := d) (v := v) (Z := Z)) =
      𝟭 (Family F x d v Z) := by
  have h : ∀ P, (degreeFactorizationFamilies Λ evaluation).obj P = P := by
    intro P
    cases P
    rfl
  refine CategoryTheory.Functor.ext h (fun P Q g ↦ ?_)
  cases P
  cases Q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  let g' : Family.Hom _ _ := g
  let m : Family.Hom _ _ := (degreeFactorizationFamilies Λ evaluation).map g
  change m = g'
  apply Family.hom_ext (f := m) (g := g') rfl
  intro z
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact evaluation_degreeDecorationArrow g z

variable {K : Type u} [SmallCategory K]

/-- Evaluate a family-valued functor of labels on exact native
factorizations, using the asserted equality of the original label maps. -/
def degreeFactorizationFamilyDescent (T : K ⥤ Family F x d v Z)
    (R : K ⥤ degreeCat D d) (h : T ⋙ Λ = R) : DegreeFactorization R F x v ⥤ Z :=
  (eqToHom (congrArg (fun L : K ⥤ degreeCat D d ↦ Cat.of (DegreeFactorization L F x v)) h.symm)).toFunctor ⋙
    DegreeFactorization.precompose Λ T ⋙ evaluation

/-- Every family-valued functor over the prescribed label map is
represented by its actual relative factorization descent. -/
theorem degreeFactorizationFamilies_descent (T : K ⥤ Family F x d v Z)
    (R : K ⥤ degreeCat D d) (h : T ⋙ Λ = R) :
    degreeFactorizationFamilies R (degreeFactorizationFamilyDescent T R h) = T := by
  subst R
  change degreeFactorizationFamilies (T ⋙ Λ) ((𝟭 _) ⋙ DegreeFactorization.precompose Λ T ⋙ evaluation) = T
  rw [Functor.id_comp, degreeFactorizationFamilies_precompose,
    degreeFactorizationFamilies_evaluation, Functor.comp_id]

variable (R : K ⥤ degreeCat D d)

private theorem degreeDecorationArrow_inverse {a b : DegreeFactorization R F x v} (g : a ⟶ b) :
    eqToHom (congrArg (degreeDecorationObject R a.label) (DegreeFactorization.arrowDecoration_source g).symm) ≫
      degreeDecorationArrow R (DegreeFactorization.labels.map g) (DegreeFactorization.arrowDecoration g) ≫
        eqToHom (congrArg (degreeDecorationObject R b.label) (DegreeFactorization.arrowDecoration_target g)) = g := by
  let L := DegreeFactorization.labels (F := F) (x := x) (v := v) (J := R)
  apply L.map_injective
  rw [L.map_comp, L.map_comp, eqToHom_map, eqToHom_map]
  change 𝟙 a.label ≫ L.map g ≫ 𝟙 b.label = L.map g
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Descent of the families of a native factorization functor recovers
that exact functor. -/
theorem degreeFactorizationFamilyDescent_represent (U : DegreeFactorization R F x v ⥤ Z) :
    degreeFactorizationFamilyDescent (degreeFactorizationFamilies R U) R
      (degreeFactorizationFamilies_over R U) = U := by
  let V := degreeFactorizationFamilies R U
  have h₀ : V ⋙ Λ = R := by rfl
  change degreeFactorizationFamilyDescent V R h₀ = U
  change (𝟭 _) ⋙ DegreeFactorization.precompose Λ V ⋙ evaluation = U
  rw [Functor.id_comp]
  have h : ∀ a, (DegreeFactorization.precompose Λ V ⋙ evaluation).obj a = U.obj a := by
    intro a
    cases a
    rfl
  refine CategoryTheory.Functor.ext h (fun a b g ↦ ?_)
  let L := DegreeFactorization.labels (F := F) (x := x) (v := v) (J := R)
  let s := congrArg (degreeDecorationObject R a.label) (DegreeFactorization.arrowDecoration_source g).symm
  let t := congrArg (degreeDecorationObject R b.label) (DegreeFactorization.arrowDecoration_target g)
  let m := degreeDecorationArrow R (L.map g) (DegreeFactorization.arrowDecoration g)
  change eqToHom (congrArg U.obj s) ≫ U.map m ≫ eqToHom (congrArg U.obj t) =
    eqToHom (h a) ≫ U.map g ≫ eqToHom (h b).symm
  have ha : h a = rfl := Subsingleton.elim _ _
  have hb : h b = rfl := Subsingleton.elim _ _
  rw [ha, hb, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  simpa only [U.map_comp, eqToHom_map] using congrArg U.map (degreeDecorationArrow_inverse R g)

/-- Labelwise families jointly detect equality of functors out of
the actual degreewise relative factorization category. -/
theorem degreeFactorizationFamilies_injective :
    Function.Injective (degreeFactorizationFamilies (F := F) (x := x) (v := v) (Z := Z) R) := by
  intro U V h'
  let A := {T : K ⥤ Family F x d v Z // T ⋙ Λ = R}
  let represent (U : DegreeFactorization R F x v ⥤ Z) : A :=
    ⟨degreeFactorizationFamilies R U, degreeFactorizationFamilies_over R U⟩
  let descend (T : A) := degreeFactorizationFamilyDescent T.val R T.property
  have ht : represent U = represent V := Subtype.ext h'
  exact (degreeFactorizationFamilyDescent_represent R U).symm.trans
    ((congrArg descend ht).trans (degreeFactorizationFamilyDescent_represent R V))

end MarkedBarFamily

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
