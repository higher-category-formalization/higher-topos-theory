module

public import HigherToposTheory.Chapter7.WielandLiftLimitTensor
public import HigherToposTheory.Chapter7.WielandLiftLimitTerminal

/-!
# The pointed Wieland limit under the tensor condition

For HTT Warning 7.2.2.31, the same bound on the original module gives
simultaneous lifts at compatible stages and, for finite grades, pointed
nullhomotopies of maps from the cyclic classifying space.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.LiftLimit

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod
open CompatibleTower

/-- A tensor factorization at each compatible stage suffices to construct the pointed
tower limit. Grade finiteness is needed only for cyclic nullity. -/
theorem exists_tensor_limit (M : UnstableModule) (t : ℕ) {m : ℕ}
    (hm : ∀ k, m < k → Subsingleton (M.grade k))
    (h : ∀ s (A : GeometricStage M t s), StageCompatible M s t A.x A.f A.point →
      TensorCondition A.f A.x (gemPoint _) A.point (s + t) M (s + 2)) :
    ∃ (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
      (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
      (S : ∀ s, GeometricStage M t s) (L : ∀ s, StageLink (S s) (S (s + 1)))
      (y : (limit (stageDiagram S L)) _⦋0⦌),
      S 0 = initialStage M t q hq ∧
      (∀ s, StageCompatible M s t (S s).x (S s).f (S s).point) ∧
      (∀ s, stagePoint (limit.cone (stageDiagram S L)) y s = (S s).x) ∧
      ((∀ k, Finite (M.grade k)) →
        ∀ (g : B2 ⟶ limit (stageDiagram S L)) (hg : g.app _ b2 = y),
          Nonempty ((RelativeMorphism.ofSimplex₀ g b2 y hg).Homotopy RelativeMorphism.const)) := by
  have lifts : LocalLifts M t := by
    intro s A hA
    exact canLift_of_tensor A.f A.x (gemPoint _) A.point (s + t) M (s + 2) hm (h s A hA)
  obtain ⟨q, hq, S, L, y, h₀, hc, hy, hnull⟩ := exists_lift_limit M t lifts
  exact ⟨q, hq, S, L, y, h₀, hc, hy, fun hfin => hnull hfin hm⟩

end HigherToposTheory.WielandTower.LiftLimit
