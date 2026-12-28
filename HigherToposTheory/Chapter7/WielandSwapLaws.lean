module

public import HigherToposTheory.Chapter7.WielandSwapAct

/-!
# Functoriality of postcomposition on four-output operations
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp.Swap

private theorem action_ext {u v : complex ⟶ complex}
    (h : ∀ (k : ℕ) (z : Obj k) (m : SimplexCategory) (i : ℕ),
      (u.f k z).val m i = (v.f k z).val m i) : u = v := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro z
  exact Subtype.ext (funext fun m => funext fun i => h k z m i)

/-- The identity on the outputs fixes every operation. -/
theorem act_id : act (𝟙 outputs) = 𝟙 complex := by
  apply action_ext
  intro k z m i
  exact (act_val _ k z m i).trans (Category.comp_id (z.val m i))

/-- Successive changes of outputs act in the order of postcomposition. -/
theorem act_comp (e f : outputs ⟶ outputs) : act (e ≫ f) = act e ≫ act f := by
  apply action_ext
  intro k z m i
  refine (act_val (e ≫ f) k z m i).trans ?_
  refine Eq.trans ?_ (act_val f k ((act e).f k z) m i).symm
  rw [act_val e k z m i]
  exact (Category.assoc (z.val m i) ((e.app m).f (k + i)) ((f.app m).f (k + i))).symm

end HigherToposTheory.WielandTower.FourOp.Swap
