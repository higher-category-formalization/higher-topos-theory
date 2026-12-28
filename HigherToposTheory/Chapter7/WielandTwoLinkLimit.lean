module

public import HigherToposTheory.Chapter7.WielandStageCriterion
import HigherToposTheory.Chapter7.WielandTwoLinks
import HigherToposTheory.Chapter7.WielandLimitVertex

/-!
# A pointed Wieland limit with two prescribed links

For HTT Warning 7.2.2.31, the first two attachments can be chosen before
starting the recursion. Retaining the links fixes the projections used
in the obstruction calculation as well as the stages they connect.
-/

@[expose] public noncomputable section

open CategoryTheory Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

/-- A pointed limit extending both chosen links, with the invariant from stage
two onward and the cyclic nerve criterion under finiteness and boundedness. -/
def TwoLinkLimit {M : UnstableModule} {t : ℕ} {A : GeometricStage M t 0}
    {B : GeometricStage M t 1} {C : GeometricStage M t 2}
    (l : StageLink A B) (k : StageLink B C) (P : ∀ s, GeometricStage M t s → Prop) : Prop :=
  ∃ (S : ∀ s, GeometricStage M t s) (L : ∀ s, StageLink (S s) (S (s + 1)))
    (y : (limit (stageDiagram S L)) _⦋0⦌),
    S 0 = A ∧ S 1 = B ∧ S 2 = C ∧ HEq (L 0) l ∧ HEq (L 1) k ∧
    (∀ s, 2 ≤ s → P s (S s)) ∧
    (∀ s, stagePoint (limit.cone (stageDiagram S L)) y s = (S s).x) ∧
    ((∀ n, Finite (M.grade n)) → ∀ {D : ℕ}, (∀ n, D < n → Subsingleton (M.grade n)) →
      ∀ (g : B2 ⟶ limit (stageDiagram S L)) (hg : g.app _ b2 = y),
        Nonempty ((RelativeMorphism.ofSimplex₀ g b2 y hg).Homotopy RelativeMorphism.const))

/-- Local successors preserving the invariant suffice once the second stage
satisfies it. The limit uses the same links as the prescribed prefix. -/
theorem exists_two_link_limit (M : UnstableModule) (t : ℕ)
    (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
    (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
    {B : GeometricStage M t 1} {C : GeometricStage M t 2}
    (l : StageLink (initialStage M t q hq) B) (k : StageLink B C)
    (P : ∀ s, GeometricStage M t s → Prop) (hc : P 2 C)
    (step : ∀ s, 2 ≤ s → ∀ U, P s U → ∃ V, Nonempty (StageLink U V) ∧ P (s + 1) V) :
    TwoLinkLimit l k P := by
  obtain ⟨S, L, h₀, h₁, h₂, hl, hk, hP⟩ := exists_two_link_sequence l k P hc step
  let F := stageDiagram S L
  obtain ⟨y, hy⟩ := exists_limit_vertex (limit.cone F) (limit.isLimit F)
    (fun s => (S s).x) (stageDiagram_point S L)
  refine ⟨S, L, y, h₀, h₁, h₂, hl, hk, hP, hy, ?_⟩
  intro hfin D hM g hg
  exact nullhomotopy_of_stage_links S L (limit.cone F) y hy (limit.isLimit F)
    hfin hM q hq h₀ g hg

end HigherToposTheory.WielandTower
