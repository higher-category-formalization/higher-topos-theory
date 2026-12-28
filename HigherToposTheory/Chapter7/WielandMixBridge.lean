module

public import HigherToposTheory.Chapter7.WielandMixRow
import HigherToposTheory.Chapter7.WielandEMPositive
import HigherToposTheory.Chapter7.WielandEMTranslate

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- A normalized primitive for the sum of two rows identifies their cohomology classes. -/
theorem mixRow_eq_of_cobdry (b n j l : ℕ) (p : EM n ⟶ cochains (ZMod 2) (n + b + 1))
    (hp : ∀ {m : SimplexCategoryᵒᵖ} (x : (EM n).obj m),
      cobdry (p.app m x).1 = ((mixRow b n j).app m x).1.1 + ((mixRow b n l).app m x).1.1) :
    Quotient.mk (cocycleSetoid (EM n) (n + b + 2)) (mixRow b n j) =
      Quotient.mk (cocycleSetoid (EM n) (n + b + 2)) (mixRow b n l) := by
  apply Quotient.sound
  apply (RelCylinder.iff_homotopy (RelativeMorphism.botEquiv.symm _)
    (RelativeMorphism.botEquiv.symm _)).mp
  rw [relCylinder_iff_emZero_emAdd, relCylinder_emZero_succ_iff]
  refine ⟨p, Subsingleton.elim _ _, ?_⟩
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  apply Subtype.ext
  apply Subtype.ext
  rw [emAdd_app_val]
  exact hp x

end HigherToposTheory.WielandTower
