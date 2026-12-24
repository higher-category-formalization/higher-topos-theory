module

public import HigherToposTheory.Chapter3.MarkedPresheafChangeOfLabelQuillen
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpParameter

public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

set_option backward.isDefEq.respectTransparency false

/-- The relative lifting problem for a new enriched Hom cell. A lift of the
previous action on the boundary extends along the same sharply marked
simplicial cell, over an objectwise marked trivial fibration. -/
theorem exists_lift_markedHomCell {A B : SSet.{u}} (j : A ⟶ B) [Mono j]
    {U V W Z : MarkedSSet.{u}} (q : U ⟶ V) (p : W ⟶ Z)
    (hp : MarkedSSet.cofibrations.rlp p)
    (a : sharp.obj A ⊗ U ⟶ W) (b : sharp.obj B ⊗ V ⟶ Z)
    (h : a ≫ p = (sharp.map j ▷ U) ≫ (sharp.obj B ◁ q) ≫ b) :
    ∃ l : sharp.obj B ⊗ U ⟶ W,
      (sharp.map j ▷ U) ≫ l = a ∧ l ≫ p = (sharp.obj B ◁ q) ≫ b := by
  let k := sharp.map j ▷ U
  let r := (sharp.obj B ◁ q) ≫ b
  have hc : MarkedSSet.cofibrations k := whiskerRight_cofibrations (sharp.map j)
    ((cofibrations_iff _).2 (inferInstanceAs (Mono j))) U
  let s : CommSq a k p r := ⟨h⟩
  obtain ⟨l⟩ := ((hp _ hc).sq_hasLift s).exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩

/-- The relative marked lifting problem for the boundary generator of HTT
A.3.2.2, with exact commutation at the two values of an original diagram. -/
theorem exists_lift_markedHomBoundary {B : SmallSimplicialCategory.{u}}
    {F G : MarkedSimplicialPresheafDiagram B} (p : F ⟶ G) (hp : projectiveTrivialFibrations B p)
    (x y : B) (n : ℕ) (a : sharp.obj (SSet.boundary n : SSet.{u}) ⊗ F.value y ⟶ F.value x)
    (b : sharp.obj (Δ[n] : SSet.{u}) ⊗ G.value y ⟶ G.value x)
    (h : a ≫ component p x =
      (sharp.map (SSet.boundary n).ι ▷ F.value y) ≫ (sharp.obj (Δ[n] : SSet.{u}) ◁ component p y) ≫ b) :
    ∃ l : sharp.obj (Δ[n] : SSet.{u}) ⊗ F.value y ⟶ F.value x,
      (sharp.map (SSet.boundary n).ι ▷ F.value y) ≫ l = a ∧
      l ≫ component p x = (sharp.obj (Δ[n] : SSet.{u}) ◁ component p y) ≫ b :=
  exists_lift_markedHomCell (SSet.boundary n).ι (component p y) (component p x) (hp x) a b h

end HigherToposTheory.MarkedSimplicialPresheafDiagram
