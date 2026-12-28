module

public import HigherToposTheory.Chapter7.WielandStageDiagram
public import HigherToposTheory.Chapter7.WielandGeometricCriterion
import HigherToposTheory.Chapter7.WielandLinkTransport

/-!
# Cyclic nullhomotopy for a sequence of geometric stages

For HTT Warning 7.2.2.31, the links supply both the fiber steps and their
geometric comparisons. Transport them together to the projections of a
chosen limit vertex before applying the cyclic nerve criterion.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

private theorem exists_initial_stage_iso (M : UnstableModule) (t : ℕ)
    (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
    (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
    (A : GeometricStage M t 0) (h : A = initialStage M t q hq) :
    ∃ i : A.X ≅ gem (generatorDegree M 0 (0 + t)),
      i.hom.app _ A.x = gemPoint _ ∧ i.hom ≫ q = A.f := by
  subst A
  exact ⟨Iso.refl _, rfl, Category.id_comp q⟩

/-- Every pointed map from the cyclic nerve to the limit is relatively
nullhomotopic when the links start at the prescribed first differential. -/
theorem nullhomotopy_of_stage_links {M : UnstableModule} {t : ℕ}
    (S : ∀ s, GeometricStage M t s) (L : ∀ s, StageLink (S s) (S (s + 1)))
    (c : Cone (stageDiagram S L)) (y : c.pt _⦋0⦌)
    (hy : ∀ s, stagePoint c y s = (S s).x) (hc : IsLimit c)
    (hfin : ∀ k, Finite (M.grade k)) {D : ℕ} (hM : ∀ k, D < k → Subsingleton (M.grade k))
    (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
    (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
    (h0 : S 0 = initialStage M t q hq)
    (g : B2 ⟶ c.pt) (hg : g.app _ b2 = y) :
    Nonempty ((RelativeMorphism.ofSimplex₀ g b2 y hg).Homotopy RelativeMorphism.const) := by
  obtain ⟨i, hi, hf⟩ := exists_initial_stage_iso M t q hq (S 0) h0
  obtain ⟨e, hgeom⟩ := StageLink.transportFamily S L
    (p := fun s => (stageDiagram S L).map (homOfLE (Nat.le_succ s)).op)
    (x := stagePoint c y) (stageDiagram_map S L) hy
  exact nullhomotopy_of_geometric_composites c y M t i
    ((congrArg (i.hom.app _) (hy 0)).trans hi) (fun s => (S s).f) e hc hfin hM q hq hf hgeom g hg

end HigherToposTheory.WielandTower
