module

public import HigherToposTheory.Chapter7.LocallyHomotopyDimension
public import HigherToposTheory.Chapter7.StalkwiseEquivalences

import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter7.LocalHomotopyDimensionHypercomplete
import all HigherToposTheory.Chapter6.HypercompletionWhitehead

/-!
# Enough points for sheaves of spaces

Let `X` be a topological space such that the ∞-topos `Shv(X)` is locally of homotopy dimension `≤ n`
for some integer `n`. We show that `Shv(X)` has enough points
([HTT Corollary 7.2.1.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=742)), and that it is
enough to consider the points `x_*` of `Shv(X)` which come from the points `x` of `X`. There are no
separation or paracompactness conditions.

* `IsLocallyOfHomotopyDimensionLE.isIso_iff_forall_isIso_map`: a morphism is an equivalence exactly
  when its stalks at the points of `X` are equivalences.
* `IsLocallyOfHomotopyDimensionLE.hasEnoughPoints_sheavesOfSpace`: the corollary.
* `hasEnoughPoints_sheavesOfSpace_iff`: for every space `X`, the ∞-topos `Shv(X)` has enough points
  if and only if it is hypercomplete, and then the points of `X` suffice.

## Size

`X` is a space in `Type (u + 1)` which is `u`-small, for example `ULift.{u + 1} Y` for a space `Y`
in `Type u`. This is the convention for `sheavesOfSpace` in the library.
-/

public section

open CategoryTheory SSet TopologicalSpace
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]

/-- Suppose that `Shv(X)` is locally of homotopy dimension `≤ n` for some integer `n`. Then a
morphism `f` of sheaves of spaces on `X` is an equivalence if and only if the stalk `x^*(f)` is an
equivalence for every point `x` of `X`. -/
theorem IsLocallyOfHomotopyDimensionLE.isIso_iff_forall_isIso_map {n : WithBot ℕ}
    (hn : IsLocallyOfHomotopyDimensionLE.{u} (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) n)
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G} :
    IsIso (homMk f) ↔ ∀ x : X, IsIso (homMk (f.map (pointOfSpace x).inverseImage)) :=
  ⟨fun hf ↦ isNConnective_top_iff_forall_isIso_map.1 (isNConnective_top_of_isIso hf),
    fun h ↦ hn.isIso_homMk_of_isNConnective_top (isInfinityTopos_sheavesOfSpace X)
      (isNConnective_top_iff_forall_isIso_map.2 h)⟩

/-- **HTT Corollary 7.2.1.17.** Let `X` be a topological space. If `Shv(X)` is locally of homotopy
dimension `≤ n` for some integer `n`, then `Shv(X)` has enough points. -/
theorem IsLocallyOfHomotopyDimensionLE.hasEnoughPoints_sheavesOfSpace {n : WithBot ℕ}
    (hn : IsLocallyOfHomotopyDimensionLE.{u} (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) n) :
    HasEnoughPoints (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
  fun _ _ _ h ↦ hn.isIso_iff_forall_isIso_map.2 fun x ↦ h (pointOfSpace x)

/-- For every topological space `X`, the ∞-topos `Shv(X)` has enough points if and only if it is
hypercomplete. This is stated in item (6) of the list after HTT Counterexample 6.5.4.8
([PDF p. 704](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=704), printed p. 686). -/
theorem hasEnoughPoints_sheavesOfSpace_iff :
    HasEnoughPoints (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ↔
      hypercompletion (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) = ⊤ :=
  ⟨fun h ↦ h.hypercompletion_eq_top, fun h _ _ f hf ↦ by
    have hc := isNConnective_top_iff_forall_isIso_map.2 fun x ↦ hf (pointOfSpace x)
    have he : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm f.edge))).edge = f.edge :=
      Equiv.apply_symm_apply _ _
    exact isIso_homMk_of_edge_eq _ _ he (hypercompletion_eq_top_iff.1 h
      (SSet.yonedaEquiv.symm f.edge) ((isNConnective_iff_of_edge_eq he _).2 hc))⟩

end HigherToposTheory
