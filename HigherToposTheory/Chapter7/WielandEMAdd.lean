module

public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Addition of maps into mod-two Eilenberg–MacLane spaces

Translation by a fixed map is its own inverse, including in degree zero.
Precomposition lets us restrict this translation to cylinder ends and subcomplexes.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The normalized cocycle model of `K(ℤ/2, m)`. -/
abbrev EM (m : ℕ) := (cocycles (ZMod 2) m : SSet.{0})

variable {X Y : SSet.{0}} {m : ℕ}

/-- The constant map at the zero cocycle. -/
def emZero (m : ℕ) : X ⟶ EM m := SSet.const (zeroVertex (ZMod 2) m)

/-- Addition of the represented cocycles, before passing to homotopy classes. -/
def emAdd (f g : X ⟶ EM m) : X ⟶ EM m := addCocycles f g

@[simp ↓]
lemma emZero_app_val (m : ℕ) {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    ((emZero m).app n x).1.1 = 0 := zeroCocycle_app_val X m x

@[simp ↓]
lemma emAdd_app_val (f g : X ⟶ EM m) {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    ((emAdd f g).app n x).1.1 = (f.app n x).1.1 + (g.app n x).1.1 :=
  addCocycles_app_val f g x

@[simp]
lemma comp_emZero (u : Y ⟶ X) (m : ℕ) : u ≫ emZero m = emZero m := rfl

@[simp]
lemma comp_emAdd (u : Y ⟶ X) (f g : X ⟶ EM m) :
    u ≫ emAdd f g = emAdd (u ≫ f) (u ≫ g) := rfl

private lemma em_ext {f g : X ⟶ EM m}
    (h : ∀ n (x : X.obj n), (f.app n x).1.1 = (g.app n x).1.1) : f = g :=
  NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (Subtype.ext (h n x)))

@[simp]
lemma emAdd_self (f : X ⟶ EM m) : emAdd f f = emZero m := by
  apply em_ext
  intro n x
  rw [emAdd_app_val, emZero_app_val]
  exact funext fun _ ↦ zmod2_add_self _

@[simp]
lemma emAdd_left_cancel (f g : X ⟶ EM m) : emAdd f (emAdd f g) = g := by
  apply em_ext
  intro n x
  rw [emAdd_app_val, emAdd_app_val, ← add_assoc]
  funext α
  simp

@[simp]
lemma emZero_emAdd (f : X ⟶ EM m) : emAdd (emZero m) f = f := by
  apply em_ext
  intro n x
  rw [emAdd_app_val, emZero_app_val, zero_add]

@[simp]
lemma emAdd_emZero (f : X ⟶ EM m) : emAdd f (emZero m) = f := by
  apply em_ext
  intro n x
  rw [emAdd_app_val, emZero_app_val, add_zero]

end HigherToposTheory.WielandTower
