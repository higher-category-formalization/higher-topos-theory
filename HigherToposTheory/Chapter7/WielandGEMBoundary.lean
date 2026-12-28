module

public import HigherToposTheory.Chapter7.WielandEMDiscrete
public import HigherToposTheory.Chapter7.WielandEMEvaluation
public import HigherToposTheory.Chapter7.WielandEMPositive
public import HigherToposTheory.Chapter7.WielandEMTranslate
public import HigherToposTheory.Chapter7.WielandGEMCylinder
public import HigherToposTheory.Chapter7.WielandRelativeBoundary

/-!
# Relative homotopy classes of maps into products of cocycle complexes

In characteristic two, subtraction is addition. A primitive vanishing on
the subcomplex already forces the two maps to agree there.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

variable {X : SSet.{0}} {m : ℕ} {ι : Type} {d : ι → ℕ}

/-- A cocycle is relatively null exactly when it is a relative boundary. -/
theorem relCylinder_emZero_iff (A : X.Subcomplex) (g : X ⟶ EM m) :
    RelCylinder A (emZero m) g ↔ IsRelBoundary A m (emEval g) := by
  cases m with
  | zero =>
    rw [relCylinder_em_zero_iff, IsRelBoundary]
    exact ⟨by rintro rfl x; rfl, fun h => emEval_ext fun x => (h x).symm⟩
  | succ m =>
    exact (relCylinder_emZero_succ_iff A g).trans (isRelBoundary_iff_exists_lift A g).symm

/-- Relative homotopy in a single factor is detected by the difference of cocycles. -/
theorem relCylinder_em_iff (A : X.Subcomplex) (f g : X ⟶ EM m) :
    RelCylinder A f g ↔ IsRelBoundary A m (fun x => emEval f x + emEval g x) :=
  relCylinder_iff_emZero_emAdd.trans (relCylinder_emZero_iff A (emAdd f g))

/-- No local finiteness or connectivity restriction is needed on the factors. -/
theorem relCylinder_gem_boundary_iff (A : X.Subcomplex) (f g : X ⟶ gem d) :
    RelCylinder A f g ↔ ∀ i, IsRelBoundary A (d i)
      (fun x => emEval (f ≫ gemProjection d i) x + emEval (g ≫ gemProjection d i) x) :=
  (relCylinder_gem_iff d A f g).trans (forall_congr' fun _ => relCylinder_em_iff A _ _)

end HigherToposTheory.WielandTower
