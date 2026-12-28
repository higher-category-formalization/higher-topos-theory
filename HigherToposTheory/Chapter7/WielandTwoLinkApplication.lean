module

public import HigherToposTheory.Chapter7.WielandTwoLinkLimit
public import HigherToposTheory.Chapter7.WielandFirstKernel
import HigherToposTheory.Chapter7.WielandRemainingAll

/-!
# From the first obstruction to a limit with two prescribed links

For HTT Warning 7.2.2.31, the pointed Adem laws give the first attachment
and the projection kernel calculation without additional algebraic hypotheses.
Vanishing on the full first stage gives a second link. The remaining
extension condition then starts at stage two.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- The differential tested on the projection kernel is the one used to
obtain the second link. The tail invariant must contain this second stage. -/
theorem exists_two_link_application (M : UnstableModule) (t : ℕ) :
    ∃ (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
      (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
      (B : GeometricStage M t 1) (L : StageLink (initialStage M t q hq) B)
      (g : gem (generatorDegree M 2 (1 + t)) ⟶ gem (generatorDegree M 3 (1 + t))),
      MatrixAction (coverDegrees M 2) (coverDegrees M 3) (1 + t) (kernelVectors M 2) g ∧
      (∀ {Z : SSet.{0}} (z : Z _⦋0⦌) (a : Z ⟶ B.X), a.app _ z = B.x →
        RelCylinder (.ofSimplex z) (a ≫ L.p) (SSet.const (gemPoint _)) →
        RelCylinder (.ofSimplex z) (a ≫ B.f ≫ g) (SSet.const (gemPoint _))) ∧
      (RelCylinder (.ofSimplex B.x) (B.f ≫ g) (SSet.const (gemPoint _)) →
        ∃ (C : GeometricStage M t 2) (K : StageLink B C),
          ∀ (P : ∀ s, GeometricStage M t s → Prop), P 2 C →
            (∀ s, 2 ≤ s → ∀ U, P s U → ∃ V, Nonempty (StageLink U V) ∧ P (s + 1) V) →
            TwoLinkLimit L K P) := by
  obtain ⟨q, hq, B, L, g, hg, hker, hnext⟩ :=
    exists_first_kernel_obstruction M t (pointedSquares_adem _) (pointedSquares_adem _)
  refine ⟨q, hq, B, L, g, hg, hker, ?_⟩
  intro h
  obtain ⟨C, ⟨K⟩⟩ := hnext h
  exact ⟨C, K, exists_two_link_limit M t q hq L K⟩

end HigherToposTheory.WielandTower
