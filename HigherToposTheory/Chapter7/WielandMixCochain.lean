module

public import HigherToposTheory.Foundations.SimplicialEilenbergMacLane
public import Mathlib.Data.ZMod.Basic

/-!
# Finite sums of normalized cochains for the mixed cup terms
-/

@[expose] public section

namespace HigherToposTheory.WielandTower

open CategoryTheory SimplicialEilenbergMacLane

variable {X : SSet.{0}} {N : ℕ}

/-- Sum the correction maps simplex by simplex, retaining repeated terms. -/
def mixCochainSum (L : List (X ⟶ cochains (ZMod 2) N)) : X ⟶ cochains (ZMod 2) N where
  app m := TypeCat.ofHom fun x ↦
    ⟨(L.map fun a ↦ (a.app m x).1).sum, by
      intro α hα
      induction L with
      | nil => rfl
      | cons a L ih =>
        rw [List.map_cons, List.sum_cons, Pi.add_apply, (a.app m x).2 α hα, ih, zero_add]⟩
  naturality m l θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext α
    change (L.map fun a ↦ (a.app l (X.map θ x)).1).sum α =
      (L.map fun a ↦ (a.app m x).1).sum (α ≫ θ.unop)
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.map_cons, List.sum_cons, Pi.add_apply, List.map_cons, List.sum_cons,
        Pi.add_apply, ih, a.naturality_apply, cochains_map_val]

theorem mixCochainSum_app (L : List (X ⟶ cochains (ZMod 2) N))
    {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    ((mixCochainSum L).app m x).1 = (L.map fun a ↦ (a.app m x).1).sum := rfl

end HigherToposTheory.WielandTower
