module

public import HigherToposTheory.Chapter5.ChosenSmallRelativeNerveClassifyingLimits
public import HigherToposTheory.Chapter6.WithInitialCospanSquare
public import HigherToposTheory.Chapter7.RelativeDiagramCoreFinalVertexCone
import all HigherToposTheory.Chapter5.ChosenSmallRelativeNerveClassifyingLimits
import all HigherToposTheory.Chapter7.RelativeDiagramCoreFinalVertexCone

/-! The classifier's actual final-vertex rectangle as a Book pullback square. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.SimplicialObjectRestriction (FaceCospan)
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The product of the opposite last-vertex map `[n] ⟶ [0]` with the time interval. The corners
`(0,0), (1,0), (0,1), (1,1)` go to `(n,0), (0,0), (n,1), (0,1)` respectively. -/
@[expose] def finalVertexRectangle (n : ℕ) :
    SquarePoset.{u} ⥤ (AsSmall.{u} SimplexCategory)ᵒᵖ × Fin 2 :=
  let down : SquarePoset.{u} ⥤ Fin 2 × Fin 2 := {
    obj p := p.down
    map {p q} f :=
      let h : p.down ≤ q.down := (show p ≤ q from leOfHom f)
      (homOfLE h.1, homOfLE h.2)
    map_id _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    map_comp _ _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
  let a : op (AsSmall.up.obj ⦋n⦌ : AsSmall.{u} SimplexCategory) ⟶
      op (AsSmall.up.obj ⦋0⦌ : AsSmall.{u} SimplexCategory) :=
    (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).op
  down ⋙ (ComposableArrows.mk₁ a).prod (𝟭 (Fin 2))

set_option backward.isDefEq.respectTransparency false in
/-- The Book-oriented rectangle restricts to the original complete final-vertex index functor. -/
theorem withInitialCospanToSquare_comp_finalVertexRectangle (n : ℕ) :
    withInitialCospanToSquare.{u} ⋙ finalVertexRectangle n = finalVertexSquareIndex n := by
  have hObj (j : WithInitial FaceCospan.{u}) :
      (withInitialCospanToSquare.{u} ⋙ finalVertexRectangle n).obj j =
        (finalVertexSquareIndex n).obj j := by
    cases j with
    | star => rfl
    | of j =>
      obtain ⟨j⟩ := j
      rcases j with _ | (_ | _) <;> rfl
  refine CategoryTheory.Functor.ext hObj ?_
  intro i j f
  cases i with
  | star =>
    cases j with
    | star => rfl
    | of j =>
      obtain ⟨j⟩ := j
      rcases j with _ | (_ | _)
      · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        apply Prod.ext
        · change finalVertexHom n = finalVertexHom n ≫ 𝟙 _
          rw [Category.comp_id]
        · exact Subsingleton.elim _ _
      · rfl
      · rfl
  | of i =>
    cases j with
    | star => exact (show PEmpty from f).elim
    | of j =>
      obtain ⟨i⟩ := i
      obtain ⟨j⟩ := j
      change ULift (WidePullbackShape.Hom i j) at f
      obtain ⟨f⟩ := f
      cases f with
      | id i => rcases i with _ | (_ | _) <;> rfl
      | term j => cases j <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The cone in the chosen small classifier is the literal Book chart of the classified
final-vertex rectangle. -/
theorem chosenSmallRelativeNerveClassifyingCone_finalVertexSquareIndex
    {C : SSet.{u + 1}}
    (Q : C ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ × Fin 2) ⟶ spaces.{u}) (n : ℕ) :
    chosenSmallRelativeNerveClassifyingCone ((C ◁ nerveMap (finalVertexSquareIndex n)) ≫ Q) =
      faceSquareShapeIso.{u + 1}.hom ≫ squareIsoNerve.hom ≫ nerveMap (finalVertexRectangle n) ≫ curry Q := by
  change nerveLeftCone withInitialCospanCone.{u + 1} ≫
    curry ((C ◁ nerveMap (finalVertexSquareIndex n)) ≫ Q) = _
  rw [curry_natural_left, ← withInitialCospanToSquare_comp_finalVertexRectangle]
  change nerveLeftCone withInitialCospanCone.{u + 1} ≫
    (nerveMap withInitialCospanToSquare.{u + 1} ≫ nerveMap (finalVertexRectangle n)) ≫ curry Q = _
  simp only [Category.assoc, nerveLeftCone_withInitialCospanToSquare_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The original classifier restriction is limiting exactly when the classified rectangle is a
Book pullback square in the functor simplicial set. -/
theorem isLimitDiagram_chosenSmallRelativeNerveClassifyingCone_finalVertexSquareIndex_iff
    {C : SSet.{u + 1}}
    (Q : C ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ × Fin 2) ⟶ spaces.{u}) (n : ℕ) :
    IsLimitDiagram (chosenSmallRelativeNerveClassifyingCone
      ((C ◁ nerveMap (finalVertexSquareIndex n)) ≫ Q)) ↔
      IsPullbackSquare (squareIsoNerve.{u + 1}.hom ≫ nerveMap (finalVertexRectangle n) ≫ curry Q) := by
  rw [chosenSmallRelativeNerveClassifyingCone_finalVertexSquareIndex,
    isLimitDiagram_faceSquareShapeIso_iff]

end

end HigherToposTheory
