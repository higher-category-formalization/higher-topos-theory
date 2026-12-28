module

public import HigherToposTheory.Chapter7.WielandCompatibleStep
public import HigherToposTheory.Chapter7.WielandStageCriterion
import HigherToposTheory.Chapter7.WielandCompatibleInitial
import HigherToposTheory.Chapter7.WielandCompatibleSequence
import HigherToposTheory.Chapter7.WielandLimitVertex

/-!
# The pointed limit of compatible Wieland stages

For HTT Warning 7.2.2.31, realized pairs at compatible stages let us
iterate from the initial matrix. The links preserve the chosen vertices,
so the limit has a point projecting to each of them.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.CompatibleTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

/-- The tower is compatible at every stage. If the grades are finite and bounded
above, every pointed map from the cyclic nerve to its limit is nullhomotopic. -/
theorem exists_compatible_limit (M : UnstableModule) (t : ℕ) (h : HasPairs M t) :
    ∃ (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
      (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
      (S : ∀ s, GeometricStage M t s) (L : ∀ s, StageLink (S s) (S (s + 1)))
      (y : (limit (stageDiagram S L)) _⦋0⦌),
      S 0 = initialStage M t q hq ∧
      (∀ s, StageCompatible M s t (S s).x (S s).f (S s).point) ∧
      (∀ s, stagePoint (limit.cone (stageDiagram S L)) y s = (S s).x) ∧
      ((∀ k, Finite (M.grade k)) → ∀ {D : ℕ}, (∀ k, D < k → Subsingleton (M.grade k)) →
        ∀ (g : B2 ⟶ limit (stageDiagram S L)) (hg : g.app _ b2 = y),
          Nonempty ((RelativeMorphism.ofSimplex₀ g b2 y hg).Homotopy RelativeMorphism.const)) := by
  obtain ⟨q, hq, hstart⟩ := exists_start M t
  obtain ⟨S, L, h₀, hcompat⟩ :=
    exists_sequence (initialStage M t q hq) hstart h.step
  let F := stageDiagram S L
  obtain ⟨y, hy⟩ := exists_limit_vertex (limit.cone F) (limit.isLimit F)
    (fun s => (S s).x) (stageDiagram_point S L)
  refine ⟨q, hq, S, L, y, h₀, hcompat, hy, ?_⟩
  intro hfin D hM g hg
  exact nullhomotopy_of_stage_links S L (limit.cone F) y hy (limit.isLimit F)
    hfin hM q hq h₀ g hg

end HigherToposTheory.WielandTower.CompatibleTower
