module

public import HigherToposTheory.Chapter6.ZeroToposClassification
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves

/-!
# Compact objects and accessibility for nerves of posets

Let `A` be a poset. [HTT Definition 5.3.4.5 and Proposition 5.4.2.2
(3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=441) are expressed here for the
`∞`-category `N(A)` through the order of `A`. Only one implication of each equivalence is stated.

* `IsKappaCompactObject.exists_le_posetNerveEval`: if `a` is a `κ`-compact object of `N(A)` and lies
  below the least upper bound of a small `κ`-filtered diagram, then `a` lies below a member of the
  diagram.
* `IsKappaCompactObject.exists_le_of_isLUB`: the same for a monotone map from a small `κ`-directed
  poset.
* `HasSmallKappaFilteredColimits.exists_isLUB_range`: if `N(A)` has small `κ`-filtered colimits,
  then such a map has a least upper bound.
* `IsKappaAccessibleQuasicategory.exists_diagram_isLUB`: if `N(A)` is `κ`-accessible, then every
  element of `A` is the least upper bound of a small `κ`-filtered diagram of `κ`-compact objects.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

variable {A : Type u} [PartialOrder A] {κ : Cardinal.{v}}

/-- Edges of a simplicial set are sent to inequalities by a map to the nerve of a poset. -/
theorem posetNerveEval_le_of_nonempty_edge {K : SSet.{u}} (p : K ⟶ nerve A) {x y : K _⦋0⦌}
    (h : Nonempty (K.Edge x y)) : posetNerveEval p x ≤ posetNerveEval p y :=
  h.elim fun e ↦ leOfHom (CategoryTheory.nerve.homEquiv (e.map p))

/-- Let `a` be a `κ`-compact object of `N(A)`. If `a` is at most the least upper bound of the
values of a small `κ`-filtered diagram, then `a` is at most one of these values. -/
theorem IsKappaCompactObject.exists_le_posetNerveEval {x : (nerve A) _⦋0⦌}
    (hx : IsKappaCompactObject.{u, v, w} κ x) {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
    (hK : IsKappaFiltered K κ) (p : K ⟶ nerve A) {b : A}
    (hb : IsLUB (Set.range (posetNerveEval p)) b) (h : nerveEquiv x ≤ b) :
    ∃ k, nerveEquiv x ≤ posetNerveEval p k := by
  obtain ⟨c, rfl, hc⟩ := hx.1.exists_colimit hK p
  obtain rfl : rightConeApex c = b := ((isColimitDiagram_nerve_iff c).1 hc).unique hb
  let y : (nerve A) _⦋0⦌ := nerveEquiv.symm (rightConeApex c)
  have hy : simplicialRightConePoint.app K ≫ c = SSet.const y := by
    refine nerve_poset_hom_ext fun z ↦ ?_
    obtain rfl : z = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
    exact (nerveEquiv.symm_apply_apply _).symm
  obtain ⟨k, i, _⟩ := factor_along_cone_leg c hy
    (CategoryTheory.nerve.homEquiv.symm (homOfLE h) : (nerve A).Edge x y)
    ((compactTestCone_iff_geometric x c).1 (hx.2 hK c hc))
  exact ⟨k, leOfHom (CategoryTheory.nerve.homEquiv i)⟩

private theorem range_posetNerveEval_nerveMap {J : Type u} [PartialOrder J] (F : J →o A) :
    Set.range (posetNerveEval (nerveMap F.monotone.functor : nerve J ⟶ nerve A)) = Set.range F := by
  ext a
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨nerveEquiv k, hk⟩, fun ⟨j, hj⟩ ↦ ⟨nerveEquiv.symm j, hj⟩⟩

private theorem small_nerve_of_small (J : Type u) [PartialOrder J] [Small.{w} J] :
    FunctorToTypes.Small.{w} (nerve J) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{w} (ComposableArrows J n)
    refine small_of_injective (f := fun (x : ComposableArrows J n) (i : Fin (n + 1)) ↦ x.obj i) ?_
    intro x y h
    exact ComposableArrows.ext (congrFun h) (by subsingleton)

/-- Let `a` be a `κ`-compact object of `N(A)`, and let `F` be a monotone map to `A` from a small
poset `J` in which all subsets with fewer than `κ` elements have an upper bound. If `a` is at most
the least upper bound of the values of `F`, then `a` is at most one of these values. -/
theorem IsKappaCompactObject.exists_le_of_isLUB {x : (nerve A) _⦋0⦌}
    (hx : IsKappaCompactObject.{u, v, w} κ x) {J : Type u} [PartialOrder J] [Small.{w} J]
    (hJ : ∀ S : Set J, HasCardinalLT S κ → ∃ b : J, ∀ j ∈ S, j ≤ b) (F : J →o A) {b : A}
    (hb : IsLUB (Set.range F) b) (h : nerveEquiv x ≤ b) : ∃ j, nerveEquiv x ≤ F j := by
  have hK : IsKappaFiltered (nerve J) κ := (isKappaFiltered_nerve_iff hx.1.isRegular).2 hJ
  have : FunctorToTypes.Small.{w} (nerve J) := small_nerve_of_small J
  obtain ⟨k, hk⟩ := hx.exists_le_posetNerveEval hK _ ((range_posetNerveEval_nerveMap F).symm ▸ hb) h
  exact ⟨nerveEquiv k, hk⟩

/-- If `N(A)` has small `κ`-filtered colimits, then every monotone map to `A` from a small poset `J`
in which all subsets with fewer than `κ` elements have an upper bound has a least upper bound. -/
theorem HasSmallKappaFilteredColimits.exists_isLUB_range
    (h : HasSmallKappaFilteredColimits.{u, v, w} (nerve A) κ) {J : Type u} [PartialOrder J]
    [Small.{w} J] (hJ : ∀ S : Set J, HasCardinalLT S κ → ∃ b : J, ∀ j ∈ S, j ≤ b) (F : J →o A) :
    ∃ b, IsLUB (Set.range F) b := by
  have hK : IsKappaFiltered (nerve J) κ := (isKappaFiltered_nerve_iff h.isRegular).2 hJ
  have : FunctorToTypes.Small.{w} (nerve J) := small_nerve_of_small J
  obtain ⟨c, hc, hcolim⟩ := h.exists_colimit hK (nerveMap F.monotone.functor : nerve J ⟶ nerve A)
  have hc' : IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app _ ≫ c)))
    (rightConeApex c) := (isColimitDiagram_nerve_iff c).1 hcolim
  rw [hc, range_posetNerveEval_nerveMap] at hc'
  exact ⟨_, hc'⟩

/-- If `N(A)` is `κ`-accessible, then every element of `A` is the least upper bound of the values
of a small `κ`-filtered diagram whose values are `κ`-compact objects of `N(A)`. -/
theorem IsKappaAccessibleQuasicategory.exists_diagram_isLUB
    (h : IsKappaAccessibleQuasicategory.{u, v, w} (nerve A) κ) (a : A) :
    ∃ (K : SSet.{u}) (_ : FunctorToTypes.Small.{w} K) (_ : IsKappaFiltered K κ)
      (p : K ⟶ nerve A),
      (∀ k, IsKappaCompactObject.{u, v, w} κ (p.app (op ⦋0⦌) k)) ∧
        IsLUB (Set.range (posetNerveEval p)) a := by
  obtain ⟨_, B, _, _, f, _, hf, hgen⟩ := h
  obtain ⟨K, hK, hKf, d, c, hd, hc, ⟨e⟩⟩ := hgen (nerveEquiv.symm a)
  refine ⟨K, hK, hKf, d ≫ f, fun k ↦ hf _, ?_⟩
  have hv : nerveEquiv (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) = rightConeApex c := by
    have h₀ : (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{u}) _⦋0⦌) =
        stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
    exact congrArg (fun z ↦ nerveEquiv (c.app (op ⦋0⦌)
      ((simplicialRightConePoint.app K).app (op ⦋0⦌) z))) h₀
  have ha : rightConeApex c = a := hv.symm.trans (le_antisymm
    (leOfHom (CategoryTheory.nerve.homEquiv (exists_edge_of_homotopyCategory_hom e.hom).choose))
    (leOfHom (CategoryTheory.nerve.homEquiv (exists_edge_of_homotopyCategory_hom e.inv).choose)))
  rw [← hd, ← ha]
  exact (isColimitDiagram_nerve_iff c).1 hc

end HigherToposTheory
