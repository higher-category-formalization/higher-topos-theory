module

public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# Evaluation of maps into the mod-two Eilenberg–MacLane complex

Naturality recovers every coordinate of a map to `EM m` from its values on
the identity simplex in degree `m`, including when `m = 0`.
-/

@[expose] public section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} {m : ℕ}

/-- Evaluate the cocycle assigned to an `m`-simplex at the identity. -/
def emEval (f : X ⟶ EM m) (x : X _⦋m⦌) : ZMod 2 :=
  (f.app _ x).val.val (𝟙 _)

@[simp]
lemma emEval_emAdd (f g : X ⟶ EM m) (x : X _⦋m⦌) :
    emEval (emAdd f g) x = emEval f x + emEval g x := rfl

@[simp]
lemma emEval_emZero (m : ℕ) (x : X _⦋m⦌) :
    emEval (emZero m) x = 0 := rfl

@[simp]
lemma emEval_comp (i : Y ⟶ X) (f : X ⟶ EM m) (y : Y _⦋m⦌) :
    emEval (i ≫ f) y = emEval f (i.app _ y) := rfl

private lemma emEval_map (f : X ⟶ EM m) {n : SimplexCategoryᵒᵖ} (x : X.obj n)
    (α : ⦋m⦌ ⟶ n.unop) :
    emEval f (X.map α.op x) = (f.app _ x).val.val α := by
  unfold emEval
  rw [f.naturality_apply]
  change (f.app _ x).val.val (𝟙 _ ≫ α) = _
  rw [Category.id_comp]

/-- A map to `EM m` is determined by evaluation on the `m`-simplices of its source. -/
lemma emEval_ext {f g : X ⟶ EM m} (h : ∀ x, emEval f x = emEval g x) : f = g := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  funext α
  rw [← emEval_map, ← emEval_map, h]

end HigherToposTheory.WielandTower
