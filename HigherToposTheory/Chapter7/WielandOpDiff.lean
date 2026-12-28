module

public import HigherToposTheory.Chapter7.WielandOpSubmodule
public import HigherToposTheory.Chapter7.WielandOpLinear
public import HigherToposTheory.Chapter7.WielandOpNatural
public import HigherToposTheory.Chapter7.WielandOpClosed

/-!
# The differential on natural four-output operations
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
namespace HigherToposTheory.WielandTower.FourOp
noncomputable section

/-- Restrict the boundary to natural operations, landing in chain maps at degree zero. -/
def diff (k : ℕ) : Obj (k+1) ⟶ Obj k :=
  ModuleCat.ofHom ((bdLinear k).restrict (p := ops (k+1)) (q := ops k)
    fun z hz => ⟨bd_natural hz.1, bd_closed z⟩)

theorem diff_val (k : ℕ) (z : Obj (k+1)) : (diff k z).val = bd z.val := rfl

end
end HigherToposTheory.WielandTower.FourOp
