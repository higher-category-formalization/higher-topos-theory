module

public import HigherToposTheory.Chapter7.WielandStageCriterion
public import HigherToposTheory.Chapter7.WielandFirstStageLink
import HigherToposTheory.Chapter7.WielandStageRecursion
import HigherToposTheory.Chapter7.WielandLimitVertex

/-!
# From local attachments to the pointed inverse limit

Choose the first fiber before specifying the invariant for later attachments.
Once every admissible stage has an admissible successor, dependent choice
produces the diagram. Its distinguished vertices determine a point in the
limit, where the cyclic nerve criterion applies.
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

/-- The hypothesis on later stages is local. It must still be proved for
an invariant containing the chosen first attachment. -/
theorem exists_local_limit (M : UnstableModule) (t : ℕ)
    (h : (pointedSquares (gemPoint (generatorDegree M 0 (0 + t)))).Adem) :
    ∃ (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
      (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
      (B : GeometricStage M t 1),
      Nonempty (StageLink (initialStage M t q hq) B) ∧
      ∀ (P : ∀ s, GeometricStage M t s → Prop), P 1 B →
        (∀ s, 0 < s → ∀ U, P s U → ∃ V, Nonempty (StageLink U V) ∧ P (s + 1) V) →
        ∃ (S : ∀ s, GeometricStage M t s) (L : ∀ s, StageLink (S s) (S (s + 1)))
          (y : (limit (stageDiagram S L)) _⦋0⦌),
          S 0 = initialStage M t q hq ∧ S 1 = B ∧
          (∀ s, stagePoint (limit.cone (stageDiagram S L)) y s = (S s).x) ∧
          ((∀ k, Finite (M.grade k)) → ∀ {D : ℕ}, (∀ k, D < k → Subsingleton (M.grade k)) →
            ∀ (g : B2 ⟶ limit (stageDiagram S L)) (hg : g.app _ b2 = y),
              Nonempty ((RelativeMorphism.ofSimplex₀ g b2 y hg).Homotopy RelativeMorphism.const)) := by
  obtain ⟨q, hq, B, ⟨l⟩⟩ := exists_first_stage_link M t h
  refine ⟨q, hq, B, ⟨l⟩, ?_⟩
  intro P hb step
  obtain ⟨S, h₀, h₁, ⟨L⟩⟩ := exists_stage_sequence _ B l P hb step
  let F := stageDiagram S L
  obtain ⟨y, hy⟩ := exists_limit_vertex (limit.cone F) (limit.isLimit F)
    (fun s => (S s).x) (stageDiagram_point S L)
  refine ⟨S, L, y, h₀, h₁, hy, ?_⟩
  intro hfin D hM g hg
  exact nullhomotopy_of_stage_links S L (limit.cone F) y hy (limit.isLimit F)
    hfin hM q hq h₀ g hg

end HigherToposTheory.WielandTower
