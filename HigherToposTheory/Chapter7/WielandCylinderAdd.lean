module

public import HigherToposTheory.Chapter7.CyclicNerveCohomology
public import HigherToposTheory.Chapter7.WielandEMAdd
public import HigherToposTheory.Chapter7.WielandRelCylinder

/-!
# Addition of relative cylinders in mod-two Eilenberg–MacLane spaces

For the realization of sums in HTT Warning 7.2.2.31, both summands may vary
along the cylinder. Their sum stays fixed on the same subcomplex.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane

variable {X : SSet.{0}} {m : ℕ}

/-- Add two homotopies that are stationary on the same subcomplex. -/
theorem RelCylinder.emAdd {A : X.Subcomplex} {f f' g g' : X ⟶ EM m}
    (h : RelCylinder A f f') (k : RelCylinder A g g') :
    RelCylinder A (emAdd f g) (emAdd f' g') := by
  obtain ⟨H, h₀, h₁, hA⟩ := h
  obtain ⟨K, k₀, k₁, kA⟩ := k
  refine ⟨WielandTower.emAdd H K, ?_, ?_, ?_⟩
  · rw [comp_emAdd, h₀, k₀]
  · rw [comp_emAdd, h₁, k₁]
  · rw [comp_emAdd, hA, kA, comp_emAdd A.ι, comp_emAdd]

/-- The sum of two pointed maps still sends the chosen vertex to zero. -/
theorem emAdd_point {x : X _⦋0⦌} {f g : X ⟶ EM m}
    (hf : f.app _ x = zeroVertex (ZMod 2) m) (hg : g.app _ x = zeroVertex (ZMod 2) m) :
    (emAdd f g).app _ x = zeroVertex (ZMod 2) m := by
  apply Subtype.ext
  apply Subtype.ext
  rw [emAdd_app_val, hf, hg]
  exact zero_add _

/-- Evaluation on the alternating simplex preserves addition in every degree. -/
theorem evalAlt_emAdd (f g : B2 ⟶ EM m) : evalAlt (emAdd f g) = evalAlt f + evalAlt g :=
  evalAlt_addCocycles f g

end HigherToposTheory.WielandTower
