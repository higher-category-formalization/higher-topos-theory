module

public import Mathlib.AlgebraicTopology.SimplicialSet.RegularEpi

/-!
# Descent along degreewise surjections of simplicial sets

The universal coboundary is degreewise surjective. To descend a primitive
along it, it suffices to show that the primitive agrees on pairs of maps
with equal coboundary.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

/-- A simplicial map constant on the fibers of a degreewise surjection factors through it. -/
theorem descend_surjective {X Y Z : SSet.{0}} (p : X ⟶ Y)
    (hp : ∀ i, Function.Surjective (p.app i)) (a : X ⟶ Z)
    (ha : ∀ (T : SSet.{0}) (x y : T ⟶ X), x ≫ p = y ≫ p → x ≫ a = y ≫ a) :
    ∃ b : Y ⟶ Z, p ≫ b = a := by
  have : ∀ i, Epi (p.app i) := fun i ↦ (epi_iff_surjective _).2 (hp i)
  have : Epi p := NatTrans.epi_of_epi_app p
  have : IsRegularEpi p := IsRegularEpiCategory.regularEpiOfEpi p
  exact ⟨_, EffectiveEpi.fac p a (fun {T} ↦ ha T)⟩

end HigherToposTheory.WielandTower
