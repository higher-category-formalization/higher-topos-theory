module

public import HigherToposTheory.Chapter7.WielandImageBoundLink
public import HigherToposTheory.Chapter7.WielandRestrictedSpanIteration
import all HigherToposTheory.Chapter7.WielandRestrictedSpanIteration

/-!
# Image bounds along reachable Wieland comparisons

For HTT Warning 7.2.2.31, degreewise finiteness of the target's pointed
cohomology lets us apply the image criterion at each reachable comparison.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.ImageBound

open JointTower ReachJoint RestrictedSpan WielandUnstableSquares
open WielandUnstableSquares.TensorResolution ClassifyingSteenrod

variable {M : UnstableModule} {t : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- Every comparison reachable from `U` admits a lift satisfying the image bound. -/
def BoundedContinuation (U : Compared M t z 0) : Prop :=
  ∀ s (V : Compared M t z s), Reach U s V → Bounded V

/-- For a degreewise finite target, the image bound and the span test agree
at every reachable comparison. -/
theorem bounded_iff_continues (U : Compared M t z 0) (hfin : ∀ n, Finite (PointH z n)) :
    BoundedContinuation U ↔ Continues U :=
  ⟨fun h s V hV => (bounded_iff (U := V) hfin).mp (h s V hV),
   fun h s V hV => (bounded_iff (U := V) hfin).mpr (h s V hV)⟩

/-- Reachable image bounds give a pointed comparison to the tower limit
with the nullhomotopy conclusion of `exists_limit_span`. -/
theorem exists_limit_bound
    (U : Compared M t z 0) (hfin : ∀ n, Finite (PointH z n)) (h : BoundedContinuation U)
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
            RelativeMorphism.const)) :=
  exists_limit_span U ((bounded_iff_continues U hfin).mp h) q hq hu

end HigherToposTheory.WielandTower.ImageBound
