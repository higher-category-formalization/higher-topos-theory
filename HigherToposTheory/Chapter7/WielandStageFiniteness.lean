module

public import HigherToposTheory.Chapter7.WielandStageDiagram
public import HigherToposTheory.Chapter7.WielandGeneratorDegree
public import HigherToposTheory.Chapter7.WielandTowerKanStages

/-!
# Finiteness and the Kan condition for linked geometric stages

For the tower in the Sullivan argument for HTT Warning 7.2.2.31, the initial
product and the fiber identifications suffice to check the stage hypotheses
for passage to the limit.
-/

public section

open CategoryTheory Opposite

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {M : UnstableModule} {t : ℕ} (S : ∀ s, GeometricStage M t s)
    (L : ∀ s, StageLink (S s) (S (s + 1)))
    {q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t))}
    {hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q}
    (h0 : S 0 = initialStage M t q hq)

include L h0

/-- Finite grades suffice for degreewise finiteness at every stage. -/
theorem finite_geometricStages (hfin : ∀ k, Finite (M.grade k)) :
    ∀ s k, Finite ((S s).X.obj k) := by
  have hinit : ∀ k, Finite ((S 0).X.obj k) := by
    rw [h0]
    have hd : LocallyFinite (generatorDegree M 0 (0 + t)) := by
      rw [generatorDegree_eq]
      exact (syzygy_locallyFinite hfin 0).shift _
    exact finite_gem hd
  exact fun s => finite_resolutionTower M hfin (stageDiagram S L) hinit (· + 1) (· + t)
    (fun n => (S n).f) (fun n => (L n).e.iso) (op s)

/-- Every linked stage is Kan, even without finiteness of the grades. -/
theorem kan_geometricStages : ∀ s, (S s).X.KanComplex := by
  have hinit : (S 0).X.KanComplex := by
    rw [h0]
    exact gem_kanComplex (generatorDegree M 0 (0 + t))
  exact fun s => kan_gemTower (stageDiagram S L) hinit
    (fun n => generatorDegree M (n + 1) (n + t)) (fun n => (S n).f)
    (fun n => (L n).e.iso) (op s)

end HigherToposTheory.WielandTower
