module

public import HigherToposTheory.Chapter7.WielandCochainPath

/-!
# Vanishing on a union of cylinders

In the relative contraction for HTT Warning 7.2.2.31, the cochain difference
vanishes separately over the two zero loci.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A cochain vanishing over each subcomplex vanishes over their union. -/
theorem cylinder_union_zero {X : SSet.{0}} {k : ℕ} (A B : X.Subcomplex)
    (H : X ⊗ Δ[1] ⟶ cochains (ZMod 2) k)
    (ha : A.ι ▷ Δ[1] ≫ H = coZero k) (hb : B.ι ▷ Δ[1] ≫ H = coZero k) :
    (A ⊔ B).ι ▷ Δ[1] ≫ H = coZero k := by
  ext m p
  obtain ⟨⟨x, hx⟩, t⟩ := p
  rcases (show x ∈ A.obj m ∨ x ∈ B.obj m from hx) with h | h
  · exact congrArg (fun f : A.toSSet ⊗ Δ[1] ⟶ cochains (ZMod 2) k ↦ f.app m (⟨x, h⟩, t)) ha
  · exact congrArg (fun f : B.toSSet ⊗ Δ[1] ⟶ cochains (ZMod 2) k ↦ f.app m (⟨x, h⟩, t)) hb

end HigherToposTheory.WielandTower
