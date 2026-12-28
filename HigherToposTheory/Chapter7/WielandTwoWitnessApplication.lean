module

public import HigherToposTheory.Chapter7.WielandTwoWitnessFinite
public import HigherToposTheory.Chapter7.WielandTwoWitnessFillers
public import HigherToposTheory.Chapter7.WielandTwoWitnessReduced
public import HigherToposTheory.Chapter7.WielandTwoWitnessMaps
public import HigherToposTheory.Chapter7.WielandTwoWitnessTop
public import HigherToposTheory.Chapter7.WielandEMEvaluation

/-!
# Two independent spherical tests on a finite input

The two coordinate simplices generate a finite subcomplex. Their projections
give the identity evaluation matrix even though every boundary through
dimension two fills. This provides a test input for the initial comparison
in the study of HTT Warning 7.2.2.31.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TwoWitness

open SimplicialEilenbergMacLane

/-- Two spherical simplices detected separately by pointed maps. -/
theorem exists_pair :
    ∃ (X : SSet.{0}) (x : X _⦋0⦌) (s t : X _⦋2⦌) (p q : X ⟶ EM 2),
      SSet.Finite X ∧ (∀ n, n < 2 → Subsingleton (X _⦋n⦌)) ∧
      (∀ n, n ≤ 2 → ∀ h : (∂Δ[n] : SSet.{0}) ⟶ X, ∃ j : Δ[n] ⟶ X, (boundary n).ι ≫ j = h) ∧
      (∀ v : X _⦋2⦌, ∀ i : Fin 3, X.δ i v = (SSet.const (X := X) x).app _ (X.δ i v)) ∧
      p.app _ x = zeroVertex (ZMod 2) 2 ∧ q.app _ x = zeroVertex (ZMod 2) 2 ∧
      emEval p s = 1 ∧ emEval p t = 0 ∧ emEval q s = 0 ∧ emEval q t = 1 := by
  obtain ⟨u, hu⟩ := exists_top
  exact ⟨K u, z u, a u, b u, f u, g u, finite_pair (left u) (right u), low u,
    fills (z u) (low u), spherical u, f_point u, g_point u, matrix u hu⟩

end HigherToposTheory.WielandTower.TwoWitness
