module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Fixed sides of a relative loop cylinder

For HTT Warning 7.2.2.31, a second loop must stay fixed over all the
sides of the first loop. We allow any subcomplex as the fixed locus.
-/

@[expose] public noncomputable section

open CategoryTheory Simplicial MonoidalCategory SSet

namespace HigherToposTheory.WielandTower

variable {X Y : SSet.{0}}

/-- Both ends of the cylinder and the whole cylinder over `A`. -/
def relativeSides (A : X.Subcomplex) : (X ⊗ Δ[1]).Subcomplex :=
  Subcomplex.range (ι₀ (X := X)) ⊔ Subcomplex.range (ι₁ (X := X)) ⊔
    Subcomplex.range (A.ι ▷ (Δ[1] : SSet.{0}))

/-- Agreement on the relative sides amounts to agreement on each of the three maps. -/
theorem relativeSides_eq_iff (A : X.Subcomplex) (H K : X ⊗ Δ[1] ⟶ Y) :
    (relativeSides A).ι ≫ H = (relativeSides A).ι ≫ K ↔
      ι₀ ≫ H = ι₀ ≫ K ∧ ι₁ ≫ H = ι₁ ≫ K ∧
        (A.ι ▷ (Δ[1] : SSet.{0})) ≫ H = (A.ι ▷ (Δ[1] : SSet.{0})) ≫ K := by
  constructor
  · intro h
    have branch {Z : SSet.{0}} (f : Z ⟶ X ⊗ Δ[1])
        (hf : Subcomplex.range f ≤ relativeSides A) : f ≫ H = f ≫ K := by
      simpa only [← Category.assoc, Subcomplex.lift_ι] using
        congrArg (Subcomplex.lift f hf ≫ ·) h
    exact ⟨branch _ (le_sup_left.trans le_sup_left),
      branch _ (le_sup_right.trans le_sup_left), branch _ le_sup_right⟩
  · rintro ⟨h₀, h₁, hA⟩
    ext n ⟨z, hz⟩
    rcases hz with ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) a
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) a
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hA _) a

end HigherToposTheory.WielandTower
