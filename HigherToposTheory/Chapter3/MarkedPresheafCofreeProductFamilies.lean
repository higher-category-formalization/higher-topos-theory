module

public import HigherToposTheory.Chapter3.MarkedPresheafPointwiseLimits
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} {J : Type u}
  (b : J → B) (L R : J → MarkedSSet.{u} ⥤ MarkedSSet.{u}) (a : ∀ j, L j ⊣ R j)
  (X : J → MarkedSSet.{u})

local instance : HasLimitsOfShape (Discrete J) (MarkedSimplicialPresheafDiagram B) :=
  hasLimitsOfShape_of_markedValues

local notation "D" => MarkedSimplicialPresheafDiagram B

/-- Each product factor represents a marked family at the corresponding
original evaluation. -/
def cofreeProductFamilyObject : D :=
  ∏ᶜ fun j ↦ (cofreeMarkedEvaluation (b j)).obj ((R j).obj (X j))

private def cofreeProductFamilyAdjunction (j : J) :
    evaluate (b j) ⋙ L j ⊣ R j ⋙ cofreeMarkedEvaluation (b j) :=
  (cofreeMarkedEvaluationAdjunction (b j)).comp (a j)

/-- The actual cofree product represents all component families. -/
def cofreeProductFamilyEquiv (F : D) :
    (F ⟶ cofreeProductFamilyObject b R X) ≃
      (∀ j, ((evaluate (b j)) ⋙ L j).obj F ⟶ X j) where
  toFun f j := ((cofreeProductFamilyAdjunction b L R a j).homEquiv F (X j)).symm
    (f ≫ Pi.π _ j)
  invFun t := Pi.lift fun j ↦ (cofreeProductFamilyAdjunction b L R a j).homEquiv F (X j) (t j)
  left_inv f := by
    let P (j : J) := (cofreeMarkedEvaluation (b j)).obj ((R j).obj (X j))
    let e (j : J) := (cofreeProductFamilyAdjunction b L R a j).homEquiv F (X j)
    let t (j : J) : F ⟶ P j := e j ((e j).symm (f ≫ Pi.π P j))
    change Pi.lift t = f
    apply Pi.hom_ext
    intro j
    exact (Pi.lift_comp_π t j).trans (Equiv.apply_symm_apply _ _)
  right_inv t := by
    funext j
    let P (j : J) := (cofreeMarkedEvaluation (b j)).obj ((R j).obj (X j))
    let e (j : J) := (cofreeProductFamilyAdjunction b L R a j).homEquiv F (X j)
    let h (k : J) : F ⟶ P k := e k (t k)
    change (e j).symm (Pi.lift h ≫ Pi.π P j) = t j
    exact (congrArg (e j).symm (Pi.lift_comp_π h j)).trans (Equiv.symm_apply_apply _ _)

/-- Component families of the cofree product transform by actual
precomposition. -/
theorem cofreeProductFamilyEquiv_precomp {F G : D} (f : F ⟶ G)
    (t : G ⟶ cofreeProductFamilyObject b R X) (j : J) :
    cofreeProductFamilyEquiv b L R a X F (f ≫ t) j =
      (evaluate (b j) ⋙ L j).map f ≫ cofreeProductFamilyEquiv b L R a X G t j := by
  let e := cofreeProductFamilyAdjunction b L R a j
  let π := Pi.π (fun j ↦ (cofreeMarkedEvaluation (b j)).obj ((R j).obj (X j))) j
  change (e.homEquiv F (X j)).symm ((f ≫ t) ≫ π) =
    (evaluate (b j) ⋙ L j).map f ≫ (e.homEquiv G (X j)).symm (t ≫ π)
  rw [Category.assoc, e.homEquiv_naturality_left_symm]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
