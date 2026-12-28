module

public import HigherToposTheory.Chapter7.WielandGeometricStage
public import HigherToposTheory.Chapter7.WielandLoopUnitSurjection
import HigherToposTheory.Chapter7.WielandGEMKan

/-!
# Exactness at a geometric stage of the Wieland tower

For HTT Warning 7.2.2.31, the shifted product detects the entire projection
kernel on pointed classes from any simplicial set.
-/

@[expose] public noncomputable section

open SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

variable {M : UnstableModule} {t s : ℕ} {Z : SSet.{0}}
    {A : GeometricStage M t s} {B : GeometricStage M t (s + 1)}

/-- A pointed class projects to the constant class exactly when it comes from
the shifted product by the geometric connecting map. -/
theorem StageLink.geometric_exact (L : StageLink A B) [A.X.KanComplex]
    (z : Z _⦋0⦌) (a : PClass z B.x) :
    pushClass L.p L.point a = RelativeMorphism.const.homotopyClass ↔
      ∃ b, pushClass (geometricConnecting M s t L.e) (geometricConnecting_point M s t L.e) b = a := by
  have := gem_kanComplex (generatorDegree M (s + 1) (s + t))
  rw [L.e.exact_iff z L.point a]
  refine (push_shiftLoopUnit_surjective z _ _ (loopUnit_degrees M s t)).exists.trans ?_
  refine exists_congr fun b => ?_
  rw [← L.e.push_connectMap, pushClass_comp]
  rfl

end HigherToposTheory.WielandTower
