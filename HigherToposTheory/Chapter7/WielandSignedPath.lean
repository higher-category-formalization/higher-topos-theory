module

public import HigherToposTheory.Chapter7.WielandSignedCorrection
public import HigherToposTheory.Chapter7.WielandEMAdd
public import HigherToposTheory.Chapter7.WielandCochainPath

/-!
# The relative correction for the first-index Adem relation

Applying the signed correction simplex by simplex gives a cochain that
vanishes on every subcomplex where the input cocycle vanishes.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {n k N : ℕ} (h : n + n = N + k)

/-- The signed correction of a cocycle represented by a simplicial map. -/
noncomputable def signedPath (f : X ⟶ EM n) : X ⟶ cochains (ZMod 2) N where
  app m := TypeCat.ofHom fun x ↦
    ⟨signedCorrection h (f.app m x).1.1, signedCorrection_normalized h (f.app m x).1.2⟩
  naturality m l θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext β
    change signedCorrection h (f.app l (X.map θ x)).1.1 β = _
    rw [f.naturality_apply]
    exact signedCorrection_comp h (f.app m x).1.1 θ.unop β

/-- Evaluation recovers the correction on the cocycle of the test simplex. -/
theorem signedPath_eval (f : X ⟶ EM n) {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    ((signedPath h f).app m x).1 = signedCorrection h (f.app m x).1.1 := by rfl

/-- The signed correction preserves vanishing on a subcomplex. -/
theorem signedPath_zero (A : X.Subcomplex) (f : X ⟶ EM n) (hf : A.ι ≫ f = emZero n) :
    A.ι ≫ signedPath h f = coZero N := by
  change signedPath h (A.ι ≫ f) = _
  rw [hf]
  ext m x
  apply Subtype.ext
  exact signedCorrection_zero h

end HigherToposTheory.WielandTower
