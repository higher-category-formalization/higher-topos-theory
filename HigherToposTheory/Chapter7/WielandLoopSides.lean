module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The fixed sides of a pointed loop cylinder

For the tower argument of HTT Warning 7.2.2.31, a relative homotopy between
loop representatives fixes both ends of the cylinder and the basepoint path.
-/

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

variable {X Y : SSet.{0}}

/-- The two ends of the cylinder together with the path over the basepoint. -/
noncomputable def loopSides (x : X _⦋0⦌) : (X ⊗ Δ[1]).Subcomplex :=
  Subcomplex.range (ι₀ (X := X)) ⊔ Subcomplex.range (ι₁ (X := X)) ⊔
    Subcomplex.range (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})))

/-- A cylinder map representing a pointed family of loops at `y`. -/
abbrev IsLoopAt (x : X _⦋0⦌) (y : Y _⦋0⦌) (H : X ⊗ Δ[1] ⟶ Y) :=
  ι₀ ≫ H = SSet.const y ∧ ι₁ ≫ H = SSet.const y ∧
    lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫ H = SSet.const y

/-- Agreement on the fixed subcomplex can be tested on its three branches. -/
theorem loopSides_eq_iff (x : X _⦋0⦌) (H K : X ⊗ Δ[1] ⟶ Y) :
    (loopSides x).ι ≫ H = (loopSides x).ι ≫ K ↔
      ι₀ ≫ H = ι₀ ≫ K ∧ ι₁ ≫ H = ι₁ ≫ K ∧
        lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫ H =
          lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫ K := by
  constructor
  · intro h
    have branch {Z : SSet.{0}} (f : Z ⟶ X ⊗ Δ[1])
        (hf : Subcomplex.range f ≤ loopSides x) : f ≫ H = f ≫ K := by
      simpa only [← Category.assoc, Subcomplex.lift_ι] using
        congrArg (Subcomplex.lift f hf ≫ ·) h
    exact ⟨branch _ (le_sup_left.trans le_sup_left),
      branch _ (le_sup_right.trans le_sup_left), branch _ le_sup_right⟩
  · rintro ⟨h₀, h₁, hx⟩
    ext n ⟨z, hz⟩
    rcases hz with ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) a
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) a
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hx _) a

/-- Pointed loops are precisely the cylinder maps constant on the fixed sides. -/
theorem isLoopAt_iff (x : X _⦋0⦌) (y : Y _⦋0⦌) (H : X ⊗ Δ[1] ⟶ Y) :
    IsLoopAt x y H ↔ (loopSides x).ι ≫ H = SSet.const y := by
  simpa only [SSet.comp_const] using (loopSides_eq_iff x H (SSet.const y)).symm

end HigherToposTheory.WielandTower
