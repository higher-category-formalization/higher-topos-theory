module

public import HigherToposTheory.Chapter7.WielandEMEvaluation
public import HigherToposTheory.Chapter7.WielandTwoWitnessData

/-!
# Pointed projections on the two-simplex witness

Each generator has the zero cocycle in one coordinate. Projecting onto the
two factors therefore separates the generators when the input evaluates to one.
-/

public section

open CategoryTheory SSet Simplicial CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.TwoWitness

open SimplicialEilenbergMacLane

variable (u : (EM 2) _⦋2⦌)

/-- Restrict the first projection to the generated subcomplex. -/
@[expose] noncomputable def f : K u ⟶ EM 2 := (W u).ι ≫ fst _ _

/-- Restrict the second projection to the generated subcomplex. -/
@[expose] noncomputable def g : K u ⟶ EM 2 := (W u).ι ≫ snd _ _

theorem f_point : (f u).app _ (z u) = zeroVertex (ZMod 2) 2 :=
  @Subsingleton.elim _ (subsingleton_cocycles_obj (by decide : 0 < 2)) _ _

theorem g_point : (g u).app _ (z u) = zeroVertex (ZMod 2) 2 :=
  @Subsingleton.elim _ (subsingleton_cocycles_obj (by decide : 0 < 2)) _ _

/-- The evaluations of the pointed projections form the identity matrix. -/
theorem matrix (hu : emEval (𝟙 (EM 2)) u = 1) :
    emEval (f u) (a u) = 1 ∧ emEval (f u) (b u) = 0 ∧
    emEval (g u) (a u) = 0 ∧ emEval (g u) (b u) = 1 :=
  ⟨hu, emEval_emZero 2 u, emEval_emZero 2 u, hu⟩

end HigherToposTheory.WielandTower.TwoWitness
