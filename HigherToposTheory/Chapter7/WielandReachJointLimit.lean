module

public import HigherToposTheory.Chapter7.WielandReachJointSequence
public import HigherToposTheory.Chapter7.WielandStageCriterion
import HigherToposTheory.Chapter7.WielandJointTowerCone
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# A limit comparison from reachable stages

For HTT Warning 7.2.2.31, it suffices to continue the comparisons reachable
from the chosen initial comparison. Their base maps form a cone with vertex
the original pointed simplicial set.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ReachJoint

open JointTower WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

/-- Realize the base maps of a sequence reachable from the initial comparison
as projections of one map. For finite bounded grades, every pointed map from
the cyclic nerve to this limit is relatively nullhomotopic. -/
theorem exists_reachable_limit {M : UnstableModule} {t : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌}
    (U : Compared M t z 0) (h : CanContinue U)
    (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
    (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
    (hu : U.A = initialStage M t q hq) :
    ∃ (S : ∀ s, Compared M t z s) (L : ∀ s, StageLink (S s).A (S (s + 1)).A)
      (f : Z ⟶ limit (stageDiagram (fun s => (S s).A) L)),
      S 0 = U ∧
      (∀ s, Follows (S s) (S (s + 1)) (L s)) ∧
      (∀ s, f ≫ limit.π (stageDiagram (fun s => (S s).A) L) (Opposite.op s) = (S s).base.map) ∧
      (∀ s, stagePoint (limit.cone (stageDiagram (fun s => (S s).A) L)) (f.app _ z) s =
        (S s).A.x) ∧
      ((∀ k, Finite (M.grade k)) → ∀ {D : ℕ}, (∀ k, D < k → Subsingleton (M.grade k)) →
        ∀ (g : B2 ⟶ limit (stageDiagram (fun s => (S s).A) L)) (hg : g.app _ b2 = f.app _ z),
          Nonempty ((RelativeMorphism.ofSimplex₀ g b2 (f.app _ z) hg).Homotopy
            RelativeMorphism.const)) := by
  obtain ⟨S, L, h₀, hL⟩ := exists_reachable U h
  let A := fun s => (S s).A
  obtain ⟨f, hf⟩ := exists_cone_map z A L (fun s => (S s).base) (fun s => (hL s).over)
  have hy (s : ℕ) : stagePoint (limit.cone (stageDiagram A L)) (f.app _ z) s = (A s).x :=
    (congr($(hf s).app _ z)).trans (pointedMapEquiv _ _ (S s).base).property
  refine ⟨S, L, f, h₀, hL, hf, hy, ?_⟩
  intro hfin D hM g hg
  exact nullhomotopy_of_stage_links A L _ _ hy (limit.isLimit _) hfin hM q hq
    ((congrArg Compared.A h₀).trans hu) g hg

end HigherToposTheory.WielandTower.ReachJoint
