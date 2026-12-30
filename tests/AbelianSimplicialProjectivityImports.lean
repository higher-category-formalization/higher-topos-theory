module

import HigherToposTheory.Chapter5.AbelianSimplicialProjectivity

/-! Narrow public-import boundary and universe-polymorphism check for
`HigherToposTheory.Chapter5.AbelianSimplicialProjectivity` (HTT Example 5.5.8.21, first
assertion). -/

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial
open HigherToposTheory.AbelianSimplicialProjectivity

universe v u

namespace AbelianSimplicialProjectivityImportsTest

/-- Public declarations exported by `HigherToposTheory.Chapter5.AbelianSimplicialProjectivity`. -/
def exportedDeclarations : List Lean.Name :=
  [ ``cechCocone,
    ``isColimitCechCocone,
    ``exists_lift_of_preservesColimit_cechNerve,
    ``projective_of_preservesSimplicialColimits,
    ``preservesSimplicialColimits_of_preservesFiniteColimits,
    ``isColimitCoforkOfSurjectivePairs,
    ``exists_reflexivePair_lift_of_projective,
    ``preservesSimplicialColimits_of_projective,
    ``projective_iff_preservesSimplicialColimits,
    ``preservesFiniteColimits_preadditiveCoyonedaObj_iff_preservesSimplicialColimits,
    ``preservesHomology_preadditiveCoyoneda_iff_preservesSimplicialColimits,
    ``exact_preadditiveCoyoneda_iff_preservesSimplicialColimits,
    ``projective_addCommGrpCat_ulift_int,
    ``preservesSimplicialColimits_forget_addCommGrpCat,
    ``preservesSimplicialColimits_comp_forget_addCommGrpCat ]

/-- Multi-step narrow-import derivation across independent universes `u, v`: from homology
preservation of `preadditiveCoyoneda.obj (op P)` and an effective epimorphism `a.hom`, the exported
public imports alone synthesize the wide pullbacks of `a.cechNerve`, preserve the Čech colimit
cocone `cechCocone a` with apex `a.right`, lift any `f : P ⟶ a.right` through `a.hom`, and deduce
`Projective P`. -/
example {A : Type u} [Category.{v} A] [Abelian A] (P : A)
    (hH : (preadditiveCoyoneda.obj (op P)).PreservesHomology)
    (a : Arrow A) [EffectiveEpi a.hom] (f : P ⟶ a.right) :
    Nonempty (IsColimit ((coyoneda.obj (op P)).mapCocone (cechCocone a))) ∧
      (∃ l : P ⟶ a.left, l ≫ a.hom = f) ∧
      Projective P := by
  let _ : PreservesColimitsOfShape SimplexCategoryᵒᵖ (coyoneda.obj (op P)) :=
    (preservesHomology_preadditiveCoyoneda_iff_preservesSimplicialColimits P).1 hH
  have hcech : IsColimit ((coyoneda.obj (op P)).mapCocone (cechCocone a)) :=
    isColimitOfPreserves (coyoneda.obj (op P)) (isColimitCechCocone a)
  have hlift : ∃ l : P ⟶ a.left, l ≫ a.hom = f :=
    exists_lift_of_preservesColimit_cechNerve a P f
  exact ⟨⟨hcech⟩, hlift, projective_of_preservesSimplicialColimits P⟩

/-- Multi-step narrow-import derivation across independent universes `u, v`: from `Projective P`,
chain through `preservesFiniteColimits_preadditiveCoyonedaObj_iff_preservesSimplicialColimits`,
`exact_preadditiveCoyoneda_iff_preservesSimplicialColimits`, and
`preservesSimplicialColimits_comp_forget_addCommGrpCat (preadditiveCoyoneda.obj (op P))` (identifying
`preadditiveCoyoneda.obj (op P) ⋙ forget AddCommGrpCat.{v}` with `coyoneda.obj (op P)`) to map an
arbitrary simplicial colimit cocone `c` to a `Type v` colimit cocone. -/
example {A : Type u} [Category.{v} A] [Abelian A] (P : A) [hP : Projective P]
    {K : SimplicialObject A} {c : Cocone K} (hc : IsColimit c) :
    PreservesFiniteColimits (preadditiveCoyonedaObj P) ∧
      PreservesFiniteLimits (preadditiveCoyoneda.obj (op P)) ∧
      Nonempty (IsColimit ((coyoneda.obj (op P)).mapCocone c)) := by
  have hsimp : PreservesColimitsOfShape SimplexCategoryᵒᵖ (coyoneda.obj (op P)) :=
    (projective_iff_preservesSimplicialColimits P).1 hP
  have hmod : PreservesFiniteColimits (preadditiveCoyonedaObj P) :=
    (preservesFiniteColimits_preadditiveCoyonedaObj_iff_preservesSimplicialColimits P).2 hsimp
  obtain ⟨hlim, hcolim⟩ :=
    (exact_preadditiveCoyoneda_iff_preservesSimplicialColimits P).2 hsimp
  let _ : PreservesFiniteColimits (preadditiveCoyoneda.obj (op P)) := hcolim
  have hcomp :
      PreservesColimitsOfShape SimplexCategoryᵒᵖ
        (preadditiveCoyoneda.obj (op P) ⋙ forget AddCommGrpCat.{v}) :=
    preservesSimplicialColimits_comp_forget_addCommGrpCat (preadditiveCoyoneda.obj (op P))
  let _ : PreservesColimitsOfShape SimplexCategoryᵒᵖ (coyoneda.obj (op P)) := by
    change PreservesColimitsOfShape SimplexCategoryᵒᵖ
      (preadditiveCoyoneda.obj (op P) ⋙ forget AddCommGrpCat.{v})
    exact hcomp
  exact ⟨hmod, hlim, ⟨isColimitOfPreserves (coyoneda.obj (op P)) hc⟩⟩

end AbelianSimplicialProjectivityImportsTest
