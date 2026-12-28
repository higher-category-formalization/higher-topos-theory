module

public import HigherToposTheory.Chapter7.WielandTwoFormula
public import HigherToposTheory.Chapter7.WielandEMAdd
public import HigherToposTheory.Chapter7.WielandCochainPath
import HigherToposTheory.Chapter7.WielandTwoNatural
import HigherToposTheory.Chapter7.WielandTwoNormalized

/-!
# The degree-five correction for the second square

The correction comparing Sq² Sq² and Sq³ Sq¹ on degree-two cocycles
vanishes on every subcomplex where the input vanishes.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}}

/-- Apply the normalized degree-five primitive on each simplex of the source. -/
noncomputable def twoPath (f : X ⟶ EM 2) : X ⟶ cochains (ZMod 2) 5 where
  app m := TypeCat.ofHom fun x ↦
    ⟨twoPrimitive (f.app m x).1.1, twoPrimitive_normalized (f.app m x).1.2⟩
  naturality m l θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext β
    change twoPrimitive (f.app l (X.map θ x)).1.1 β = _
    rw [f.naturality_apply]
    exact twoPrimitive_comp (f.app m x).1.1 θ.unop β

/-- Evaluation on a test simplex recovers its triangle formula. -/
theorem twoPath_eval (f : X ⟶ EM 2) {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    ((twoPath f).app m x).1 = twoPrimitive (f.app m x).1.1 := by rfl

/-- The correction restricts to zero wherever the cocycle does. -/
theorem twoPath_zero (A : X.Subcomplex) (f : X ⟶ EM 2) (hf : A.ι ≫ f = emZero 2) :
    A.ι ≫ twoPath f = coZero 5 := by
  change twoPath (A.ι ≫ f) = _
  rw [hf]
  ext m x
  apply Subtype.ext
  exact twoPrimitive_zero

end HigherToposTheory.WielandTower
