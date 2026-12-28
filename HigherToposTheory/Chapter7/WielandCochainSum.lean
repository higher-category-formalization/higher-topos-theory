module

public import HigherToposTheory.Chapter7.WielandCochainPath
public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# Addition of normalized mod-two cochains in the Wieland tower

To compare two lifts of the same coboundary, we need to add their cochains
before imposing the cocycle condition. On cocycles this sum agrees with
`emAdd` after forgetting the cocycle condition.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X Y : SSet.{0}} {m : ℕ}

/-- Add the two normalized cochains on each simplex of the source. -/
def coSum (a b : X ⟶ cochains (ZMod 2) m) : X ⟶ cochains (ZMod 2) m where
  app n := TypeCat.ofHom fun x ↦
    ⟨(a.app n x).val + (b.app n x).val, fun α hα ↦ by
      simp [(a.app n x).property α hα, (b.app n x).property α hα]⟩
  naturality n k θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    have ha := ConcreteCategory.congr_hom (a.naturality θ) x
    have hb := ConcreteCategory.congr_hom (b.naturality θ) x
    simp only [ConcreteCategory.comp_apply] at ha hb
    change (a.app k (X.map θ x)).val + (b.app k (X.map θ x)).val = _
    rw [ha, hb]
    rfl

@[simp]
lemma comp_coSum (u : Y ⟶ X) (a b : X ⟶ cochains (ZMod 2) m) :
    u ≫ coSum a b = coSum (u ≫ a) (u ≫ b) := rfl

@[simp]
lemma coSum_self (a : X ⟶ cochains (ZMod 2) m) : coSum a a = coZero m := by
  ext n x
  apply Subtype.ext
  exact funext fun _ ↦ zmod2_add_self _

@[simp]
lemma coSum_coZero (a : X ⟶ cochains (ZMod 2) m) : coSum a (coZero m) = a := by
  ext n x
  apply Subtype.ext
  exact add_zero (a.app n x).val

/-- The inclusion of cocycles into cochains preserves addition. -/
lemma coSum_cocycles (a b : X ⟶ EM m) :
    coSum (a ≫ (cocycles (ZMod 2) m).ι) (b ≫ (cocycles (ZMod 2) m).ι) =
      emAdd a b ≫ (cocycles (ZMod 2) m).ι := rfl

end HigherToposTheory.WielandTower
