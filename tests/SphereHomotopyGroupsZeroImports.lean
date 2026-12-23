module

import HigherToposTheory.Chapter6.SphereHomotopyGroupsZero

/-! Import test for the homotopy group of a morphism in degree zero. -/

open CategoryTheory HigherToposTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

/-- Every pullback of the `0`-truncation of `f` is equivalent to every model of `π₀(f)`. -/
example {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) {x y : X _⦋0⦌}
    {f : Edge x y} (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {T : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {τ : Edge (overcategoryVertex f) T}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge))
    {k : (∂Δ[0 + 1] : SSet.{u + 1}) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsRelativeSphereHomotopyGroup f 0 k b) :
    Nonempty (HomotopyCategory.mk t ≅ HomotopyCategory.mk (P.functor.app (op ⦋0⦌) T)) := by
  obtain ⟨b', hb'⟩ := hX.exists_isRelativeSphereHomotopyGroup_zero_slicePullback P hτ k
  obtain ⟨i, -⟩ := hb.exists_iso hb'
  exact ⟨i⟩

example : List Lean.Name := [
  ``HigherToposTheory.isCotensorComponents_twoPoints_of_isLimitDiagram,
  ``HigherToposTheory.IsInfinityTopos.isSphereHomotopyGroup_zero_overcategory,
  ``HigherToposTheory.IsInfinityTopos.exists_isRelativeSphereHomotopyGroup_zero,
  ``HigherToposTheory.IsInfinityTopos.exists_isSphereHomotopyGroup,
  ``HigherToposTheory.IsInfinityTopos.exists_isRelativeSphereHomotopyGroup]
