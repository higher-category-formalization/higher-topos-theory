module

public import HigherToposTheory.Chapter7.WielandLoopClassProjection
public import HigherToposTheory.Chapter7.WielandGEMCylinder

/-!
# Recognizing a cyclic loop in the image of a pointed map

The coordinates must be read on the same loop of the source. Their
homotopies need only agree on the two ends and the basepoint path.
-/

public section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

/-- A single family of coordinate comparisons supplies a preimage for
the tuple in the pointed homotopy classes of loops. -/
theorem cyclicLoopClass_mem_range {X : SSet.{0}} {ι : Type} (x : X _⦋0⦌)
    (d : ι → ℕ) (q : X ⟶ gem d) (hq : q.app _ x = gemPoint d)
    (H : B2 ⊗ Δ[1] ⟶ X) (hH : (loopSides b2).ι ≫ H = SSet.const x)
    (a : PositiveTuple (fun i => d i - 1))
    (ha : ∀ i, RelCylinder (loopSides b2) (H ≫ q ≫ gemProjection d i)
      (cyclicLoopCoordinate (d i) (a i))) :
    ∃ l : PClass b2 (loopPoint x), pushClass (loopMap q _ _ hq)
      (loopMap_point q _ _ hq) l = cyclicLoopClass d a := by
  have h := (isLoopAt_iff b2 x H).mpr hH
  let u : PMap b2 (loopPoint x) :=
    RelativeMorphism.ofSimplex₀ (loopOfCylinder x H h.1 h.2.1) _ _
      (loopOfCylinder_point x H h.1 h.2.1 b2 h.2.2)
  have he : u.map ▷ Δ[1] ≫ loopEval x = H := loopOfCylinder_eval x H h.1 h.2.1
  refine ⟨u.homotopyClass, pushClass_loopMap_of_loopSides q _ _ hq u (cyclicLoopMap d a) ?_⟩
  rw [← Category.assoc, he, cyclicLoopMap_eval]
  apply (relCylinder_gem_iff d _ _ _).mpr
  intro i
  rw [Category.assoc, gemLift_projection]
  exact ha i

end HigherToposTheory.WielandTower
