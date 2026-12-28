module

public import HigherToposTheory.Chapter7.WielandUniversalPrimitive

/-!
# Restriction of a universal primitive to the cocycle fiber

Over the zero cocycle a pointed operation takes value zero, so its primitive
restricts to a cocycle. Strict vanishing on this fiber implies pointedness.
-/

@[expose] public noncomputable section

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {n k : ℕ} {f : EM (n + 1) ⟶ EM (k + 1)}

/-- Restrict a universal primitive to obtain a pointed map of cocycle spaces. -/
theorem UniversalPrimitive.restrict {u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k}
    (h : UniversalPrimitive f u)
    (hf : f.app _ (zeroVertex (ZMod 2) (n + 1)) = zeroVertex (ZMod 2) (k + 1)) :
    ∃ g : EM n ⟶ EM k, g.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) k ∧
      g ≫ (cocycles (ZMod 2) k).ι = (cocycles (ZMod 2) n).ι ≫ u := by
  refine exists_endpointCycle_pointed (zeroVertex (ZMod 2) n)
    ((cocycles (ZMod 2) n).ι ≫ u) ?_ ?_
  · rw [Category.assoc, h.boundary, ← Category.assoc, cocycles_ι_coboundary,
      emZero, SSet.const_comp, hf, emZero]
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h.zero _)
      ((zeroVertex (ZMod 2) n).val)

/-- A primitive vanishing on the whole cocycle fiber vanishes at the zero cochain. -/
theorem universal_of_relative (u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k)
    (h0 : (cocycles (ZMod 2) n).ι ≫ u = coZero k)
    (hb : u ≫ coboundaryToCocycles (ZMod 2) k = coboundaryToCocycles (ZMod 2) n ≫ f) :
    UniversalPrimitive f u := by
  refine ⟨?_, hb⟩
  change (emZero n ≫ (cocycles (ZMod 2) n).ι) ≫ u = _
  rw [Category.assoc, h0]
  rfl

end HigherToposTheory.WielandTower
