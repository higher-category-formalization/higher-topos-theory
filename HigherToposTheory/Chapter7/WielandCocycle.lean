module

public import HigherToposTheory.Chapter7.WielandCochainDelta
public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# Normalized cocycles for the Wieland tower

For the obstruction classes in the Sullivan argument of HTT Warning 7.2.2.31,
restrict the cochain equivalence to maps into the cocycle subcomplex.
-/

@[expose] public section

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {m : ℕ}

/-- Maps to the mod-two Eilenberg–MacLane complex classify normalized cocycles,
including in degree zero. -/
def cycleEquiv (X : SSet.{0}) (m : ℕ) : (X ⟶ EM m) ≃ NCycle X m where
  toFun f := ⟨ncEquiv X m (f ≫ (cocycles (ZMod 2) m).ι), by
    intro x
    unfold ncDelta
    rw [Equiv.symm_apply_apply]
    exact congrFun ((mem_cocycles_iff _).mp (f.app _ x).property) (𝟙 _)⟩
  invFun φ := Subcomplex.lift ((ncEquiv X m).symm φ.val) (by
    rintro k _ ⟨y, rfl⟩
    apply (mem_cocycles_iff _).mpr
    funext β
    -- Evaluate the coboundary on the simplex pulled back along β.
    exact (cochain_eval_map ((ncEquiv X m).symm φ.val ≫ coboundary (ZMod 2) m) y β).symm.trans
      (φ.property (X.map β.op y)))
  left_inv f := by
    apply (cancel_mono (cocycles (ZMod 2) m).ι).mp
    rw [Subcomplex.lift_ι]
    exact (ncEquiv X m).symm_apply_apply _
  right_inv φ := by
    apply Subtype.ext
    exact (ncEquiv X m).apply_symm_apply φ.val

/-- Evaluate a map on the identity simplex. -/
@[simp] lemma cycleEquiv_apply (f : X ⟶ EM m) (x : X _⦋m⦌) :
    (cycleEquiv X m f).val.val x = (f.app _ x).val.val (𝟙 _) := rfl

/-- The inverse evaluates the cocycle on each pullback of a simplex. -/
@[simp] lemma cycleEquiv_symm_app_val (φ : NCycle X m) {k : SimplexCategoryᵒᵖ}
    (y : X.obj k) (α : ⦋m⦌ ⟶ k.unop) :
    (((cycleEquiv X m).symm φ).app k y).val.val α = φ.val.val (X.map α.op y) := rfl

end HigherToposTheory.WielandTower
