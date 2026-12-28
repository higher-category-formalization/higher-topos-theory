module

import HigherToposTheory.Chapter7.WielandDoubleImage
import HigherToposTheory.Chapter7.WielandDoubleProduct

/-!
# The identity on a product reads every double coefficient

With a constant first map the null composite is automatic. The next
attachment then hits every pointed loop class, including when some factors
have degree zero or one.
-/

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

variable {ι : Type} (d : ι → ℕ)

private theorem doubleReads_id (a : PositiveTuple (fun i => d i - 1 - 1)) :
    DoubleReads (gemPoint d) d (𝟙 _) (fun i => d i - 1) a := by
  obtain ⟨u, hu, he⟩ := exists_doubleLoopProduct d a
  refine ⟨u, a, hu, fun _ => rfl, fun i => ?_⟩
  rw [Category.id_comp, he]
  exact .refl _ _

example {X : SSet.{0}} (x : X _⦋0⦌) :
    let f : X ⟶ gem d := SSet.const (gemPoint d)
    ∃ (q : fiberOf f (gemPoint d) (pathStart _) (pathEnd _) ⟶ gem (fun i => d i - 1))
      (hq : q.app _ (fiberPoint f x (gemPoint d) rfl) = gemPoint _),
      Function.Surjective (pushClass (x := b2) (loopMap q _ _ hq) (loopMap_point q _ _ hq)) := by
  intro f
  have h : RelCylinder (.ofSimplex x) (f ≫ 𝟙 _) (SSet.const (gemPoint d)) := by
    rw [Category.comp_id]
    exact .refl _ _
  obtain ⟨q, hq, _, hl⟩ := exists_double_image f x (gemPoint d) rfl d (𝟙 _) rfl h rfl
  refine ⟨q, hq, ?_⟩
  intro b
  obtain ⟨a, rfl⟩ := cyclicLoopClass_surjective (fun i => d i - 1) b
  exact hl a (doubleReads_id d a)

end HigherToposTheory.WielandTower
