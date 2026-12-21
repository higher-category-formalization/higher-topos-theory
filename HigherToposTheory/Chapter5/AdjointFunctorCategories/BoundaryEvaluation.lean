module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.VaryingEvaluation
public import LeanFormalizations.Quasicategories.InitialObjects

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed SSet Opposite
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Reverse the parameter on the actual boundary. -/
def boundaryParameterIso (n : ℕ) : (boundary.{u} n).toSSet ≅ (boundary.{u} n).toSSet.op :=
  (LeanFormalizations.Quasicategories.opBoundaryIso n).symm

@[reassoc]
theorem boundaryParameterIso_ι (n : ℕ) :
    (boundaryParameterIso n).hom ≫ opFunctor.map (boundary.{u} n).ι =
      (boundary.{u} n).ι ≫ (stdSimplex.opIso ⦋n⦌).inv := by
  apply (cancel_mono (stdSimplex.opIso.{u} ⦋n⦌).hom).1
  rw [Category.assoc, ← LeanFormalizations.Quasicategories.opBoundaryIso_hom_ι,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact Iso.inv_hom_id_assoc (LeanFormalizations.Quasicategories.opBoundaryIso n) _

/-- Evaluate with the left parameter held at the given vertex. -/
theorem evaluationAlong_fixedLeft {C D K L A : SSet.{u}}
    (l : L ⟶ (FunLeft C D : SSet)) (r : K ⟶ (FunRight D C : SSet).op)
    (x : (Δ[0] : SSet.{u}) ⟶ L) (s : A ⟶ K.op) :
    evaluationAlong l r s (stdSimplex.isTerminalObj₀.from A ≫ x) =
      leftAt l x ▷ A ≫ D ◁ s ≫ rightFamily r := by
  have hConst : C ◁ (stdSimplex.isTerminalObj₀.from A ≫ x) = fst C A ≫ atPoint C x := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [atPoint]
    · rw [whiskerLeft_snd, atPoint, Category.assoc, lift_snd]
      exact congrArg (· ≫ x) (stdSimplex.isTerminalObj₀.hom_ext
        (snd C A ≫ stdSimplex.isTerminalObj₀.from A) (fst C A ≫ stdSimplex.isTerminalObj₀.from C))
  have hProj : leftAt l x ▷ A ≫ D ◁ s =
      lift (fst C A ≫ leftAt l x) (snd C A ≫ s) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc (leftAt l x ▷ A), hProj, evaluationAlong, hConst, Category.assoc]
  rfl

theorem evaluationAlong_fixedRight {C D K L A : SSet.{u}}
    (l : L ⟶ (FunLeft C D : SSet)) (r : K ⟶ (FunRight D C : SSet).op)
    (x : (Δ[0] : SSet.{u}) ⟶ K) (t : A ⟶ L) :
    evaluationAlong l r
      (stdSimplex.isTerminalObj₀.from A ≫ (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map x) t =
        (C ◁ t ≫ leftFamily l) ≫ rightAt r x := by
  rw [evaluationAlong, rightAt, atPoint]
  conv_rhs => rw [← Category.assoc, comp_lift, Category.comp_id]
  congr 1

end
end HigherToposTheory.AdjointFunctorCategories
