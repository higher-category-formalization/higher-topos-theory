module

public import HigherToposTheory.Foundations.EilenbergMacLaneComparison
public import Mathlib.Data.ZMod.Basic

/-!
# Normalized cochains on simplicial sets and maps into the cochain complex
-/

@[expose] public section

namespace HigherToposTheory.WielandTower

open CategoryTheory Simplicial SSet Opposite SimplicialEilenbergMacLane

/-- Normalized mod-two cochains on the simplicial set at a stage of the tower. -/
def NC (X : SSet.{0}) (m : ℕ) :=
  {φ : X _⦋m⦌ → ZMod 2 // ∀ (k : SimplexCategory) (y : X.obj (op k))
    (α : ⦋m⦌ ⟶ k), ¬ Mono α → φ (X.map α.op y) = 0}

variable {X Y : SSet.{0}} {m : ℕ}

lemma cochain_eval_map (f : X ⟶ cochains (ZMod 2) m) {k : SimplexCategoryᵒᵖ}
    (y : X.obj k) (α : ⦋m⦌ ⟶ k.unop) :
    (f.app _ (X.map α.op y)).val (𝟙 _) = (f.app k y).val α := by
  rw [f.naturality_apply, cochains_map_val, Category.id_comp]
  rfl

/-- Evaluate on the identity simplex. The inverse restricts a cochain to each simplex. -/
def ncEquiv (X : SSet.{0}) (m : ℕ) : (X ⟶ cochains (ZMod 2) m) ≃ NC X m where
  toFun f := ⟨fun x ↦ (f.app _ x).val (𝟙 _), fun k y α hα ↦
    (cochain_eval_map f y α).trans ((f.app _ y).property α hα)⟩
  invFun φ := homOfCochain φ.val φ.property
  left_inv f := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro y
    exact Subtype.ext (funext (cochain_eval_map f y))
  right_inv φ := by
    apply Subtype.ext
    funext x
    change φ.val (X.map (𝟙 _).op x) = φ.val x
    simp

@[simp]
lemma ncEquiv_apply (f : X ⟶ cochains (ZMod 2) m) (x : X _⦋m⦌) :
    (ncEquiv X m f).val x = (f.app _ x).val (𝟙 _) := rfl

@[simp]
lemma ncEquiv_symm_apply (φ : NC X m) {k : SimplexCategoryᵒᵖ} (y : X.obj k)
    (α : ⦋m⦌ ⟶ k.unop) :
    (((ncEquiv X m).symm φ).app k y).val α = φ.val (X.map α.op y) := rfl

lemma ncEquiv_naturality (g : Y ⟶ X) (f : X ⟶ cochains (ZMod 2) m) (y : Y _⦋m⦌) :
    (ncEquiv Y m (g ≫ f)).val y = (ncEquiv X m f).val (g.app _ y) := rfl

end HigherToposTheory.WielandTower
