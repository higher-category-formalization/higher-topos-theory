module

public import HigherToposTheory.Chapter3.MarkedPresheafBarFamilyUniversalProperty
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseFactorization
import all HigherToposTheory.Chapter3.MarkedPresheafBarFamilyUniversalProperty

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MarkedBarFamily

variable {D : SmallSimplicialCategory.{u}} {F : MarkedSimplicialPresheafDiagram D}
  {x : D} {d : SimplexCategoryᵒᵖ} {v : (F.diagram.presheaf.value x).obj d}
  {A B C E Z : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory E]
  [SmallCategory Z]

local notation "Λ" => Family.labelFunctor (F := F) (x := x) (d := d) (v := v) (Z := Z)

variable {R₀ : A ⥤ degreeCat D d} {R₁ : B ⥤ degreeCat D d} {R₂ : E ⥤ degreeCat D d}

private def degreeFactorizationRelabel (j : A ⥤ B) (h : R₀ = j ⋙ R₁) :
    DegreeFactorization R₀ F x v ⥤ DegreeFactorization R₁ F x v :=
  (eqToHom (congrArg (fun R : A ⥤ degreeCat D d ↦ Cat.of (DegreeFactorization R F x v)) h)).toFunctor ⋙
    DegreeFactorization.precompose R₁ j

private theorem degreeFactorizationRelabel_natural (j : A ⥤ B) (h : R₀ = j ⋙ R₁)
    (U : DegreeFactorization R₁ F x v ⥤ Z) :
    degreeFactorizationFamilies R₀ (degreeFactorizationRelabel j h ⋙ U) =
      j ⋙ degreeFactorizationFamilies R₁ U := by
  subst R₀
  change degreeFactorizationFamilies (j ⋙ R₁) ((𝟭 _) ⋙ DegreeFactorization.precompose R₁ j ⋙ U) = _
  rw [Functor.id_comp, degreeFactorizationFamilies_precompose]

private theorem degreeFactorizationRelabel_comp (j : A ⥤ B) (k : B ⥤ E)
    (h₁ : R₀ = j ⋙ R₁) (h₂ : R₁ = k ⋙ R₂) :
    degreeFactorizationRelabel (F := F) (x := x) (v := v) j h₁ ⋙ degreeFactorizationRelabel k h₂ =
      degreeFactorizationRelabel (j ⋙ k) (h₁.trans (congrArg (j ⋙ ·) h₂)) := by
  subst R₀
  subst R₁
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem degreeFactorizationRelabel_eq {j j' : A ⥤ E} (e : j = j')
    (h : R₀ = j ⋙ R₂) (h' : R₀ = j' ⋙ R₂) :
    degreeFactorizationRelabel (F := F) (x := x) (v := v) j h = degreeFactorizationRelabel j' h' := by
  subst j'
  rfl

variable {j : A ⥤ B} {k : A ⥤ C} {l : B ⥤ E} {r : C ⥤ E}
  (sq : IsPushout j.toCatHom k.toCatHom l.toCatHom r.toCatHom)
  (R : E ⥤ degreeCat D d)

private abbrev squareLabelEq : j ⋙ l = k ⋙ r := congrArg Cat.Hom.toFunctor sq.w

private abbrev squareLabelApex := (j ⋙ l) ⋙ R
private abbrev squareLabelLeft := l ⋙ R
private abbrev squareLabelRight := r ⋙ R

/-- The map of degreewise relative factorizations over the left label map
of the given pushout. -/
def degreeFactorizationPushoutLeft :
    DegreeFactorization ((j ⋙ l) ⋙ R) F x v ⥤ DegreeFactorization (l ⋙ R) F x v :=
  degreeFactorizationRelabel j rfl

/-- The map of degreewise relative factorizations over the right label map
of the given pushout. -/
def degreeFactorizationPushoutRight :
    DegreeFactorization ((j ⋙ l) ⋙ R) F x v ⥤ DegreeFactorization (r ⋙ R) F x v :=
  degreeFactorizationRelabel k (congrArg (· ⋙ R) (squareLabelEq sq))

private theorem degreeFactorizationPushout_commutes :
    degreeFactorizationPushoutLeft (j := j) (l := l) (F := F) (x := x) (v := v) R ⋙
        DegreeFactorization.precompose R l =
      degreeFactorizationPushoutRight sq R ⋙ DegreeFactorization.precompose R r := by
  change degreeFactorizationRelabel j (rfl : squareLabelApex R = j ⋙ squareLabelLeft R) ⋙
      DegreeFactorization.precompose R l =
    degreeFactorizationRelabel k (congrArg (· ⋙ R) (squareLabelEq sq)) ⋙ DegreeFactorization.precompose R r
  have hl : DegreeFactorization.precompose (F := F) (x := x) (v := v) R l = degreeFactorizationRelabel l rfl :=
    rfl
  have hr : DegreeFactorization.precompose (F := F) (x := x) (v := v) R r = degreeFactorizationRelabel r rfl :=
    rfl
  rw [hl, hr, degreeFactorizationRelabel_comp, degreeFactorizationRelabel_comp]
  exact degreeFactorizationRelabel_eq (squareLabelEq sq) _ _

/-- Relative bar factorization categories preserve the actual pushout
of ordinary label categories in a fixed simplicial degree. The proof
uses the category of decorated arrow families over the full label. -/
theorem isPushout_degreeFactorization :
    IsPushout
      (degreeFactorizationPushoutLeft (j := j) (l := l) (F := F) (x := x) (v := v) R).toCatHom
      (degreeFactorizationPushoutRight sq R).toCatHom
      (DegreeFactorization.precompose R l).toCatHom (DegreeFactorization.precompose R r).toCatHom := by
  let p := degreeFactorizationPushoutLeft (j := j) (l := l) (F := F) (x := x) (v := v) R
  let q := degreeFactorizationPushoutRight (F := F) (x := x) (v := v) sq R
  let lb := DegreeFactorization.precompose (F := F) (x := x) (v := v) R l
  let rb := DegreeFactorization.precompose (F := F) (x := x) (v := v) R r
  let Ra := squareLabelApex (j := j) (l := l) R
  let Rl := squareLabelLeft (l := l) R
  let Rr := squareLabelRight (r := r) R
  refine ⟨⟨Cat.ext (degreeFactorizationPushout_commutes sq R)⟩,
    ⟨PushoutCocone.isColimitAux' _ (fun s ↦ ?_)⟩⟩
  let U := s.inl.toFunctor
  let V := s.inr.toFunctor
  let Ul := degreeFactorizationFamilies Rl U
  let Vr := degreeFactorizationFamilies Rr V
  have huv : j ⋙ Ul = k ⋙ Vr := by
    calc
      j ⋙ Ul = degreeFactorizationFamilies Ra (p ⋙ U) :=
        (degreeFactorizationRelabel_natural j rfl U).symm
      _ = degreeFactorizationFamilies Ra (q ⋙ V) :=
        congrArg (degreeFactorizationFamilies Ra) (congrArg Cat.Hom.toFunctor s.condition)
      _ = k ⋙ Vr := degreeFactorizationRelabel_natural k _ V
  let W := (sq.desc Ul.toCatHom Vr.toCatHom (Cat.ext huv)).toFunctor
  have hWl : l ⋙ W = Ul := congrArg Cat.Hom.toFunctor (sq.inl_desc _ _ _)
  have hWr : r ⋙ W = Vr := congrArg Cat.Hom.toFunctor (sq.inr_desc _ _ _)
  let P := Family.labelFunctor (F := F) (x := x) (d := d) (v := v) (Z := s.pt)
  have hWCat : (W ⋙ P).toCatHom = R.toCatHom := by
    apply sq.hom_ext
    · exact Cat.ext ((congrArg (· ⋙ P) hWl).trans (degreeFactorizationFamilies_over Rl U))
    · exact Cat.ext ((congrArg (· ⋙ P) hWr).trans (degreeFactorizationFamilies_over Rr V))
  have hW : W ⋙ P = R := congrArg Cat.Hom.toFunctor hWCat
  let W' := degreeFactorizationFamilyDescent W R hW
  have hw : degreeFactorizationFamilies R W' = W := degreeFactorizationFamilies_descent W R hW
  have hl : lb ⋙ W' = U := by
    apply degreeFactorizationFamilies_injective Rl
    rw [degreeFactorizationFamilies_precompose, hw]
    exact hWl
  have hr : rb ⋙ W' = V := by
    apply degreeFactorizationFamilies_injective Rr
    rw [degreeFactorizationFamilies_precompose, hw]
    exact hWr
  refine ⟨W'.toCatHom, Cat.ext hl, Cat.ext hr, ?_⟩
  intro m ml mr
  apply Cat.ext
  apply degreeFactorizationFamilies_injective R
  change degreeFactorizationFamilies R m.toFunctor = degreeFactorizationFamilies R W'
  rw [hw]
  have hM : (degreeFactorizationFamilies R m.toFunctor).toCatHom = W.toCatHom := by
    apply sq.hom_ext
    · exact Cat.ext ((degreeFactorizationFamilies_precompose R l m.toFunctor).symm.trans
        ((congrArg (degreeFactorizationFamilies Rl) (congrArg Cat.Hom.toFunctor ml)).trans hWl.symm))
    · exact Cat.ext ((degreeFactorizationFamilies_precompose R r m.toFunctor).symm.trans
        ((congrArg (degreeFactorizationFamilies Rr) (congrArg Cat.Hom.toFunctor mr)).trans hWr.symm))
  exact congrArg Cat.Hom.toFunctor hM

end MarkedBarFamily

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
