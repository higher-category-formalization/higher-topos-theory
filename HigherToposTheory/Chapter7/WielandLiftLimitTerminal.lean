module

public import HigherToposTheory.Chapter7.WielandLiftLimitPair

/-!
# From local simultaneous lifts to a pointed Wieland limit

For HTT Warning 7.2.2.31, realize the upper map tested at each compatible
stage while retaining its prescribed lower differential for the next stage.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.LiftLimit

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open ActualRange CompatibleTower ClassifyingSteenrod

/-- A simultaneous lift at each compatible stage realizes the chosen descent pair. -/
theorem has_pairs (M : UnstableModule) (t : ℕ) (h : LocalLifts M t) :
    CompatibleTower.HasPairs M t := by
  intro s A ha
  obtain ⟨g, r, _, hr, hd, _, _, _, _, ht⟩ := exists_tested_stage A ha
  exact ⟨g, r, hr, realized_of_tested (coverDegrees M (s + 1)) (syzygy M (s + 2))
    (s + t) A.x A.f A.point hd ht (h s A ha)⟩

/-- Every compatible stage extends by a link to another compatible stage. -/
theorem LocalLifts.step {M : UnstableModule} {t : ℕ} (h : LocalLifts M t)
    (s : ℕ) (A : GeometricStage M t s) (ha : StageCompatible M s t A.x A.f A.point) :
    ∃ B : GeometricStage M t (s + 1), Nonempty (StageLink A B) ∧
      StageCompatible M (s + 1) t B.x B.f B.point :=
  (has_pairs M t h).step s A ha

/-- Local lifts give a pointed limit of compatible stages. For bounded modules
with finite grades, every pointed map from the cyclic nerve to this limit is null. -/
theorem exists_lift_limit (M : UnstableModule) (t : ℕ) (h : LocalLifts M t) :
    ∃ (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
      (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
      (S : ∀ s, GeometricStage M t s) (L : ∀ s, StageLink (S s) (S (s + 1)))
      (y : (limit (stageDiagram S L)) _⦋0⦌),
      S 0 = initialStage M t q hq ∧
      (∀ s, StageCompatible M s t (S s).x (S s).f (S s).point) ∧
      (∀ s, stagePoint (limit.cone (stageDiagram S L)) y s = (S s).x) ∧
      ((∀ k, Finite (M.grade k)) → ∀ {D : ℕ}, (∀ k, D < k → Subsingleton (M.grade k)) →
        ∀ (g : B2 ⟶ limit (stageDiagram S L)) (hg : g.app _ b2 = y),
          Nonempty ((RelativeMorphism.ofSimplex₀ g b2 y hg).Homotopy RelativeMorphism.const)) :=
  exists_compatible_limit M t (has_pairs M t h)

end HigherToposTheory.WielandTower.LiftLimit
