module

public import HigherToposTheory.Chapter7.WielandLoopSides
public import HigherToposTheory.Chapter7.WielandEndpointCycle
import HigherToposTheory.Chapter7.WielandCylinderLift

/-!
# Reading a cocycle from a pointed loop

Lift a loop through the coboundary fibration relative to the basepoint.
Its final cochain is closed because the loop returns to zero.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial
open scoped SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A pointed loop in degree `m + 1` lifts from zero to a pointed cocycle
in degree `m`, staying zero over the basepoint throughout. -/
theorem exists_loop_lift {X : SSet.{0}} {m : ℕ} (x : X _⦋0⦌)
    (H : X ⊗ Δ[1] ⟶ EM (m + 1)) (h : IsLoopAt x (zeroVertex (ZMod 2) _) H) :
    ∃ (L : X ⊗ Δ[1] ⟶ cochains (ZMod 2) m) (c : X ⟶ EM m),
      L ≫ coboundaryToCocycles (ZMod 2) m = H ∧ ι₀ ≫ L = coZero m ∧
      lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫ L = coZero m ∧
      ι₁ ≫ L = c ≫ (cocycles (ZMod 2) m).ι ∧ c.app _ x = zeroVertex (ZMod 2) m := by
  let A := Subcomplex.ofSimplex x
  have hA : A.ι ▷ Δ[1] ≫ H = fst _ _ ≫ A.ι ≫ coZero m ≫ coboundaryToCocycles (ZMod 2) m := by
    have e : A.ι ▷ Δ[1] = snd _ _ ≫ lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) := by
      ext <;> simp [A]
    rw [e, Category.assoc, h.2.2, coZero_comp_coboundary]
    rfl
  obtain ⟨L, hL, h₀, hLA⟩ := exists_relCylinder_lift A
    (coboundaryToCocycles (ZMod 2) m) (coZero m) H (by rw [coZero_comp_coboundary]; exact h.1) hA
  have hx : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫ L = coZero m := by
    let p : (Δ[1] : SSet.{0}) ⟶ A := SSet.const ⟨x, Subcomplex.mem_ofSimplex_obj x⟩
    have hp : p ≫ A.ι = SSet.const x := by simp [p, A]
    rw [← hp, ← lift_whiskerRight_assoc, hLA, lift_fst_assoc]
    rfl
  have h₁ : (ι₁ ≫ L) ≫ coboundaryToCocycles (ZMod 2) m = emZero _ := by
    rw [Category.assoc, hL, h.2.1]
    rfl
  have hbase : A.ι ≫ ι₁ ≫ L = coZero m := by
    rw [← ι₁_comp_assoc, hLA, ι₁_fst_assoc]
    rfl
  obtain ⟨c, hc, he⟩ := exists_endpointCycle_pointed x (ι₁ ≫ L) h₁
    (ConcreteCategory.congr_hom (NatTrans.congr_app hbase _) ⟨x, Subcomplex.mem_ofSimplex_obj x⟩)
  exact ⟨L, c, hL, h₀, hx, he.symm, hc⟩

end HigherToposTheory.WielandTower
