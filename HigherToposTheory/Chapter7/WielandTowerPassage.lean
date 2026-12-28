module

public import HigherToposTheory.Chapter7.WielandTowerApproximation
public import HigherToposTheory.Chapter7.WielandTowerCompact
public import HigherToposTheory.Chapter7.WielandTowerCylinder
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Relative homotopies in a degreewise finite tower

For the tower step of Strom's Theorem 19, take pointwise limits of cylinders
on longer and longer finite stretches. Each tower equation at a simplex uses
only two coordinates and holds on a tail, so it survives passage to the limit.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet Opposite Filter
open scoped Simplicial

namespace HigherToposTheory.WielandTower

universe u

/-- Two maps to the limit of a tower of degreewise finite simplicial sets are
homotopic relative to `A` if their projections are so at every stage.
The stage homotopies need not be compatible. -/
theorem rel_of_stages {F : ℕᵒᵖ ⥤ SSet.{u}} {c : Cone F} (hc : IsLimit c)
    (hfin : ∀ j k, Finite ((F.obj j).obj k)) {X : SSet.{u}}
    (A : X.Subcomplex) (f g : X ⟶ c.pt)
    (h : ∀ n : ℕ, Rel A (f ≫ c.π.app (op n)) (g ≫ c.π.app (op n))) : Rel A f g := by
  obtain ⟨H, h₀, h₁, hA, hw⟩ := exists_truncations c A f g h
  let := hfin
  choose K hK using fun j => exists_pointwise_limit (fun n => H n j)
  -- Both endpoints and the restriction to A are fixed precompositions.
  have fixed (j : ℕᵒᵖ) {Z : SSet.{u}} (p : Z ⟶ X ⊗ Δ[1]) (q : Z ⟶ F.obj j)
      (e : ∀ n, p ≫ H n j = q) : p ≫ K j = q := by
    ext k x
    obtain ⟨n, hn⟩ := (hK j k (p.app k x)).exists
    exact hn.symm.trans (congrArg (fun r : Z ⟶ F.obj j => r.app k x) (e n))
  refine rel_of_compatible hc A f g K ?_ (fun j => fixed j _ _ (fun n => h₀ n j))
    (fun j => fixed j _ _ (fun n => h₁ n j)) (fun j => fixed j _ _ (fun n => hA n j))
  intro i j a
  ext k x
  have large := (eventually_ge_atTop i.unop).filter_mono (Ultrafilter.of_le _)
  obtain ⟨n, hi, hj, hn⟩ := ((hK i k x).and ((hK j k x).and large)).exists
  change (F.map a).app k ((K i).app k x) = (K j).app k x
  rw [← hi, ← hj]
  exact congrArg (fun r : X ⊗ Δ[1] ⟶ F.obj j => r.app k x) (hw n i j a hn)

end HigherToposTheory.WielandTower
