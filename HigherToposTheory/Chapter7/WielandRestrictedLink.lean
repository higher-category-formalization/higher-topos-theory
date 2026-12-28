module

public import HigherToposTheory.Chapter7.WielandNextStageLink
public import HigherToposTheory.Chapter7.WielandRestrictedComposite

/-!
# Restricting the next obstruction along a geometric connecting map

For the tower in HTT Warning 7.2.2.31, keep the comparison representative
fixed when choosing the next differential.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

/-- Nullity after the comparison representative gives nullity on the connecting
product. Nullity on all of `B.X` gives a successor using the same differential. -/
theorem StageLink.restricted_and_next {M : UnstableModule} {t s : ℕ}
    {A : GeometricStage M t s} {B : GeometricStage M t (s + 1)} (L : StageLink A B)
    (r : gem (generatorDegree M (s + 1) (s + 1 + t)) ⟶
      gem (generatorDegree M (s + 2) (s + 1 + t)))
    (hcomp : RelCylinder (.ofSimplex (gemPoint _)) (geometricConnecting M s t L.e ≫ B.f) r)
    (g : gem (generatorDegree M (s + 2) (s + 1 + t)) ⟶
      gem (generatorDegree M (s + 3) (s + 1 + t)))
    (b : gem (generatorDegree M (s + 2) (s + 1 + t + 1)) ⟶
      gem (generatorDegree M (s + 3) (s + 1 + t + 1)))
    (hg : g.app _ (gemPoint _) = gemPoint _)
    (hr : MatrixAction (coverDegrees M (s + 2)) (coverDegrees M (s + 3)) (s + 1 + t + 1)
      (kernelVectors M (s + 2)) b)
    (hd : UnitDescentPair (coverDegrees M (s + 2)) (coverDegrees M (s + 3)) (s + 1 + t) g b)
    (hn : RelCylinder (.ofSimplex (gemPoint _)) (r ≫ g) (SSet.const (gemPoint _))) :
    RelCylinder (.ofSimplex (gemPoint _)) (geometricConnecting M s t L.e ≫ B.f ≫ g)
      (SSet.const (gemPoint _)) ∧
    (RelCylinder (.ofSimplex B.x) (B.f ≫ g) (SSet.const (gemPoint _)) →
      ∃ C : GeometricStage M t (s + 2), Nonempty (StageLink B C)) := by
  have := gem_kanComplex (generatorDegree M (s + 3) (s + 1 + t))
  exact ⟨relCylinder_restricted_composite hcomp hn, fun h => exists_next_stage_link B hg hr h hd⟩

end HigherToposTheory.WielandTower
