module

import HigherToposTheory.Chapter7.WielandCompatibleFirst
import HigherToposTheory.Chapter7.WielandCompatibleLimit
import HigherToposTheory.Chapter7.WielandCyclicClasses
import HigherToposTheory.Chapter7.WielandGeneratorDegree
import HigherToposTheory.Chapter7.WielandSingleDegree

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.CompatibleTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

-- The same first link works before any choice of pointed cyclic input.
example (M : UnstableModule) (t : ℕ) :
    ∃ (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
      (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
      (B : GeometricStage M t 1),
      Nonempty (StageLink (initialStage M t q hq) B) ∧
      ∀ f : PMap b2 (gemPoint (generatorDegree M 0 (0 + t))),
        StageCompatible M 0 t b2 (f.map ≫ q) (stagePull_point f hq.point) := by
  obtain ⟨q, hq, hc⟩ := exists_start M t
  obtain ⟨B, link⟩ := (initialStage M t q hq).exists_link_of_compatible hc
  exact ⟨q, hq, B, link, fun f => hc.pull f⟩

-- A nonconstant cyclic input can have a pointed null composite with the test
-- differential. Give every positive coordinate the coefficient one.
example (M : UnstableModule) :
    ∃ (f : PMap b2 (gemPoint (generatorDegree M 0 0)))
      (q : gem (generatorDegree M 0 0) ⟶ gem (generatorDegree M 1 0))
      (d : gem (generatorDegree M 1 0) ⟶ gem (generatorDegree M 2 0)),
      f.homotopyClass ≠ RelativeMorphism.const.homotopyClass ∧
      MatrixAction (coverDegrees M 0) (coverDegrees M 1) 0 (kernelVectors M 0) q ∧
      MatrixAction (coverDegrees M 1) (coverDegrees M 2) 0 (kernelVectors M 1) d ∧
      RelCylinder (.ofSimplex b2) ((f.map ≫ q) ≫ d) (SSet.const (gemPoint _)) := by
  let D := generatorDegree M 0 0
  let a : PositiveTuple D := fun i => ⟨if D i = 0 then 0 else 1, fun h => ite_eq_left h⟩
  obtain ⟨f, hf⟩ := ((cyclicClassEquiv D).symm a).eq_homotopyClass
  obtain ⟨q, hq, _, _, pulls⟩ := exists_first M 0
  obtain ⟨d, _, hd, _, _, hnull⟩ := (pulls b2 f).2
  refine ⟨f, q, d, ?_, hq, hd, hnull⟩
  intro h
  have e := congrArg (cyclicClassEquiv D) (hf.symm.trans h)
  rw [Equiv.apply_symm_apply, cyclicClassEquiv_const] at e
  have h₁ := congrArg Subtype.val (congrFun e ⟨1, 0⟩)
  simp [a, D, generatorDegree_apply] at h₁

-- At shift zero the coefficient supported in degree n supplies both finiteness
-- and the bound. Only the local realization of pairs remains a hypothesis.
example (n : ℕ) (h : HasPairs (single n) 0) :
    ∃ (S : ∀ s, GeometricStage (single n) 0 s) (L : ∀ s, StageLink (S s) (S (s + 1)))
      (y : (limit (stageDiagram S L)) _⦋0⦌),
      (∀ s, StageCompatible (single n) s 0 (S s).x (S s).f (S s).point) ∧
      (∀ s, stagePoint (limit.cone (stageDiagram S L)) y s = (S s).x) ∧
      ∀ (g : B2 ⟶ limit (stageDiagram S L)) (hg : g.app _ b2 = y),
        Nonempty ((RelativeMorphism.ofSimplex₀ g b2 y hg).Homotopy RelativeMorphism.const) := by
  obtain ⟨_, _, S, L, y, _, hc, hy, null⟩ := exists_compatible_limit (single n) 0 h
  exact ⟨S, L, y, hc, hy, null (single_finite n) (single_above n)⟩

end HigherToposTheory.WielandTower.CompatibleTower
