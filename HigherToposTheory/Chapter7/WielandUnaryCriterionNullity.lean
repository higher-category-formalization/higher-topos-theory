module

public import HigherToposTheory.Chapter7.WielandUnaryCriterionLimit
public import HigherToposTheory.Chapter7.WielandUnaryCriterionBounds

/-!
# Cyclic nullity of the Wieland tower limit

For HTT Warning 7.2.2.31, concentration supplies the finite grades and
degree bound for the unshifted tower. The nullhomotopies take place in
the limit at the image of the input basepoint.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.UnaryCriterion

open ClassifyingSteenrod StartTower JointTower SeedKernel

variable {X : SSet.{0}}

/-- Choose a comparison to the tower limit under supported unary generation
and joint generation. Every pointed map from the cyclic nerve to this limit
is homotopic to the constant map relative to the basepoint. -/
theorem nullity (x : X _⦋0⦌) (hu : SupportedUnary x) (hc : Concentrated x)
    (hg : JointGeneration (input x 0) 0 x) :
    ∃ (E : Evaluated x) (h : E.Generated)
      (S : ∀ s, Compared (input x 0) 0 x s) (L : ∀ s, StageLink (S s).A (S (s + 1)).A)
      (f : X ⟶ limit (stageDiagram (fun s => (S s).A) L)),
      S 0 = compared E.R (E.kernel_iff.mpr h) ∧
      (∀ s, Follows (S s) (S (s + 1)) (L s)) ∧
      (∀ s, f ≫ limit.π (stageDiagram (fun s => (S s).A) L) (Opposite.op s) =
        (S s).base.map) ∧
      (∀ s, stagePoint (limit.cone (stageDiagram (fun s => (S s).A) L)) (f.app _ x) s =
        (S s).A.x) ∧
      (∀ (g : B2 ⟶ limit (stageDiagram (fun s => (S s).A) L)) (hp : g.app _ b2 = f.app _ x),
        Nonempty ((RelativeMorphism.ofSimplex₀ g b2 (f.app _ x) hp).Homotopy
          RelativeMorphism.const)) := by
  obtain ⟨E, h, S, L, f, hzero, hstep, hπ, hpoint, hnull⟩ := exists_limit x hu hc hg
  obtain ⟨hfin, d, hbound⟩ := bounds hc
  exact ⟨E, h, S, L, f, hzero, hstep, hπ, hpoint, hnull hfin (D := d) hbound⟩

end HigherToposTheory.WielandTower.UnaryCriterion
