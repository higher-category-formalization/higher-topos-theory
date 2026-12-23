module

import HigherToposTheory.Chapter6.SphereHomotopyGroupsInverseImage

/-! Import test for inverse images of homotopy groups. -/

open CategoryTheory HigherToposTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

/-- If `πₙ(F g)` is trivial, then the image of `πₙ(g)` is a final object. -/
example {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y) {F : Y ⟶ X} {G : X ⟶ Y}
    (hAdj : IsQuasicategoryLeftAdjoint F G) (hF : IsLeftExact F) {x y : Y _⦋0⦌} {g : Edge x y}
    {n : ℕ} {k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsRelativeSphereHomotopyGroup g n k b)
    (h : HasTrivialHomotopyGroup (overcategoryVertex (g.map F)) n) :
    LeanFormalizations.Quasicategories.IsFinal _ ((pointSliceMap F x).app (op ⦋0⦌) t) :=
  (hX.isRelativeSphereHomotopyGroup_map hY hAdj hF hb).isFinal_iff.2 h

example : List Lean.Name := [
  ``HigherToposTheory.IsInfinityTopos.isPointedZeroTruncation_map_pointSliceMap,
  ``HigherToposTheory.IsInfinityTopos.isRelativeSphereHomotopyGroup_map]
