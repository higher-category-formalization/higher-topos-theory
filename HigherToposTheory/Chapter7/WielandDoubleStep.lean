module

public import HigherToposTheory.Chapter7.WielandDoubleImage
import HigherToposTheory.Chapter7.WielandConnectingTransport

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

/-- For HTT Warning 7.2.2.31, the same attachment on the chosen tower stage
reads connecting coefficients and lifts every loop detected by a double family. -/
theorem exists_double_step {X V Y : SSet.{0}} {ι : Type}
    {p : V ⟶ X} {f : X ⟶ Y} {x : X _⦋0⦌} {v : V _⦋0⦌} {y : Y _⦋0⦌}
    (e : FiberStep p f x v y) (d : ι → ℕ) (g : Y ⟶ gem d) (hg : g.app _ y = gemPoint d)
    (h : RelCylinder (.ofSimplex x) (f ≫ g) (SSet.const (gemPoint d)))
    {E : ι → ℕ} (hE : E = fun i => d i - 1) :
    ∃ (r : V ⟶ gem E) (hr : r.app _ v = gemPoint E),
      (∀ (l : PClass b2 (loopPoint y)) (a : PositiveTuple (fun i => d i - 1)),
        pushClass (loopMap g _ _ hg) (loopMap_point g _ _ hg) l = cyclicLoopClass d a →
        ∀ i, (cyclicClassEquiv E (pushClass r hr (e.connect b2 l)) i).val = (a i).val) ∧
      ∀ b : PositiveTuple (fun i => E i - 1), DoubleReads y d g E b →
        ∃ l : PClass b2 (loopPoint v),
          pushClass (loopMap r _ _ hr) (loopMap_point r _ _ hr) l = cyclicLoopClass E b := by
  obtain ⟨q, hq, hact, hlift⟩ := exists_double_image f x y e.pointed d g hg h hE
  have hr : (e.iso.hom ≫ q).app _ v = gemPoint E := (congrArg (q.app _) e.point).trans hq
  refine ⟨e.iso.hom ≫ q, hr, hact.transfer e _ hr rfl, ?_⟩
  intro b hb
  obtain ⟨l, hl⟩ := hlift b hb
  obtain ⟨k, rfl⟩ := pushLoop_iso_surjective b2 e.iso e.point l
  exact ⟨k, (pushLoop_comp e.iso.hom e.point q hq k).symm.trans hl⟩

end HigherToposTheory.WielandTower
