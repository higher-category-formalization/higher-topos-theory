module

import HigherToposTheory.Chapter7.SphereComultiplication

/-! Import test for the comultiplication of the sphere and the multiplication on homotopy groups,
HTT text after Lemma 6.5.1.2. -/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial MonObj

universe u

/-- The map induced by the comultiplication does not depend on the choice of the Kan complex, the
anodyne map and the representative `c`, as long as the wedge is the same. -/
example {C W R R' : SSet.{u}} [C.Quasicategory] [R.KanComplex] [R'.KanComplex] {x : C _⦋0⦌} {n : ℕ}
    {r : R _⦋0⦌} {r' : R' _⦋0⦌} {i₁ i₂ : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ W} {j : W ⟶ R} {j' : W ⟶ R'}
    {c : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ R} {c' : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ R'}
    (h : IsSphereComultiplication i₁ i₂ j r c) (h' : IsSphereComultiplication i₁ i₂ j' r' c')
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
    {p : simplicialJoin (Δ[0] : SSet.{u}) W ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    (hp : simplicialJoinInr _ _ ≫ p = SSet.const x) (hplim : IsLimitDiagram p) (m) :
    IsCotensorMap hp hplim hq hlim j h.inl_app c h.comul_app m ↔
      IsCotensorMap hp hplim hq hlim j' h'.inl_app c' h'.comul_app m :=
  (h.isCotensorMap_iff hq hlim hp hplim m).trans (h'.isCotensorMap_iff hq hlim hp hplim m).symm

example : List Lean.Name := [
  ``IsSphereHomotopyGroup.exists_grpObj_comultiplication,
  ``IsInfinityTopos.sphereHomotopyGroup_mul_iff,
  ``IsSphereComultiplication.exists_sphereClass_mul_eq,
  ``exists_isSphereComultiplication,
  ``IsCotensorMap.cotensorMap_comp,
  ``isIso_lift_cotensorMap]
