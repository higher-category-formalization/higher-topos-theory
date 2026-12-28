module

public import HigherToposTheory.Chapter7.WielandPointRepresentative
import all HigherToposTheory.Chapter7.WielandOneGenerated

/-!
# Pointed classes and mixed simplices on K(ℤ/2,1)

For the primitive test in HTT Warning 7.2.2.31, classify pointed classes
using a chosen cocycle and evaluate representatives on simplices with a
zero consecutive edge.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- A cocycle taking value one on every all-one spine represents every nonzero class. -/
theorem one_alternative {k : ℕ} (f : EM 1 ⟶ EM k)
    (hf : f.app _ (zeroVertex (ZMod 2) 1) = zeroVertex (ZMod 2) k)
    (H : ∀ x : (EM 1) _⦋k⦌, (∀ i : Fin k, x.1.1 (SimplexCategory.mkOfSucc i) = 1) →
      (f.app _ x).1.1 (𝟙 _) = 1)
    (a : PointH (zeroVertex (ZMod 2) 1) k) : a = 0 ∨ a = pointRep _ f hf := by
  obtain ⟨g, rfl⟩ := a.eq_homotopyClass
  rcases one_classify g.map f H with h | h
  · have hz : g = RelativeMorphism.ofSimplex₀ (emZero k) _ _ rfl := RelativeMorphism.ext h
    rw [hz]
    exact Or.inl (pointRep_zero _ _)
  · have he : g = RelativeMorphism.ofSimplex₀ f _ _ hf := RelativeMorphism.ext h
    rw [he]
    exact Or.inr rfl

/-- A zero consecutive edge forces every normalized cocycle to vanish on the simplex. -/
theorem one_mixed_zero {k : ℕ} (f : EM 1 ⟶ EM k) (x : (EM 1) _⦋k⦌)
    (h : ∃ i : Fin k, x.1.1 (SimplexCategory.mkOfSucc i) = 0) :
    (f.app _ x).1.1 (𝟙 _) = 0 := by
  obtain ⟨i, hi⟩ := h
  by_contra hn
  exact zero_ne_one (hi.symm.trans (one_support f x hn i))

end HigherToposTheory.WielandTower
