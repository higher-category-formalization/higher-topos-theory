module

import HigherToposTheory.Chapter6.NToposCechInduction
import HigherToposTheory.Chapter3.CartesianExponentials
import all Examples.EffectiveGroupoidsInSpaces
import Examples.TruncatedMorphisms
import HigherToposTheory.Chapter7.SheafLimits
import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.SetTheory.Cardinal.Finite

/-!
Examples for `HigherToposTheory.Chapter6.NToposCechInduction`, in the ∞-category of spaces.

* The Čech nerve of the collapse `Bool → *` is a nonconstant groupoid object which is
  `0`-efficient: its matching map `U₁ → U₀ × U₀` is an equivalence, because the augmentation `*`
  is `(-1)`-truncated. So `U₁` is the space of all pairs of points of `Bool`.
* Truncation in `Fun(K, S)` is tested at every vertex. The constant diagram at the collapse
  `Bool → *` is not `(-1)`-truncated in `Fun(K, S)` as soon as `K` has a vertex.
* Whole-diagram lifting along the identity of spaces: the Čech nerve above lifts to a groupoid
  object `Q` with `Q ≃ U•` (`IsGroupoidObject.exists_lift`), and `Q` is `0`-efficient, by moving
  `0`-efficiency along `Q ≃ U•` and reflecting it through the identity
  (`IsNEfficientGroupoid.of_comp`).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial

namespace NToposCechInductionExamples

noncomputable section

/-- The Čech nerve of the collapse `Bool → *` of spaces is a nonconstant `0`-efficient groupoid
object. -/
example : ∃ U : SimplicialObjectIn spaces.{0},
    (∀ x : spaces.{0} _⦋0⦌, U ≠ SSet.const x) ∧ IsNEfficientGroupoid 0 U := by
  obtain ⟨V, hV⟩ := EffectiveGroupoidsInSpacesExamples.exists_collapseCech
  refine ⟨V.forget, EffectiveGroupoidsInSpacesExamples.collapseCech_nonconstant hV,
    hV.1.isNEfficientGroupoid_forget ?_⟩
  rw [hV.augmentation]
  exact TruncatedMorphismsExamples.isTruncatedObject_neg_two_point_in_spaces.mono (by norm_num)

/-- The identity of spaces is fully faithful. -/
private theorem isFullyFaithful_idSpaces : SimplicialMap.IsFullyFaithful (𝟙 spaces.{0}) :=
  ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences.of_isIso _))).1

/-- The Čech nerve of the collapse `Bool → *` lifts along the identity of spaces to a
`0`-efficient groupoid object equivalent to it. The lift comes from `IsGroupoidObject.exists_lift`,
and its `0`-efficiency from `IsNEfficientGroupoid.of_comp`. -/
example : ∃ U Q : SimplicialObjectIn spaces.{0},
    AreHomotopic (Q ≫ 𝟙 spaces.{0}) U ∧ IsNEfficientGroupoid 0 Q := by
  obtain ⟨V, hV⟩ := EffectiveGroupoidsInSpacesExamples.exists_collapseCech
  have hU : IsNEfficientGroupoid 0 V.forget := hV.1.isNEfficientGroupoid_forget (by
    rw [hV.augmentation]
    exact TruncatedMorphismsExamples.isTruncatedObject_neg_two_point_in_spaces.mono (by norm_num))
  obtain ⟨Q, hQU, -⟩ := hU.isGroupoidObject.exists_lift admitsFiniteColimits_op_spaces
    (isLeftExact_of_isIso _) isFullyFaithful_idSpaces
    ⟨HomotopyCategory.mk (SSet.yonedaEquiv (V.forget.degree 0)), ⟨Iso.refl _⟩⟩
    ⟨HomotopyCategory.mk (SSet.yonedaEquiv (V.forget.degree 1)), ⟨Iso.refl _⟩⟩
  exact ⟨V.forget, Q, hQU, IsNEfficientGroupoid.of_comp admitsFiniteColimits_op_spaces
    (isLeftExact_of_isIso _) isFullyFaithful_idSpaces
    ((isNEfficientGroupoid_iff_of_areHomotopic 0 hQU).2 hU)⟩

/-- Truncation of an edge depends only on its underlying `1`-simplex. -/
private theorem isTruncatedMorphism_of_edge_eq {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {x y x' y' : C _⦋0⦌} {e : Edge x y} {e' : Edge x' y'} (h : e.edge = e'.edge)
    (he : IsTruncatedMorphism k e) : IsTruncatedMorphism k e' := by
  obtain rfl : x = x' := by rw [← e.src_eq, ← e'.src_eq, h]
  obtain rfl : y = y' := by rw [← e.tgt_eq, ← e'.tgt_eq, h]
  obtain rfl := Edge.ext h
  exact he

/-- The constant diagram at the collapse `Bool → *` is not `(-1)`-truncated in `Fun(K, S)` when
`K` has a vertex `k`: its value at `k` is the collapse, which is not `(-1)`-truncated. -/
example (K : SSet.{1}) (k : K _⦋0⦌) :
    let : ((ihom K).obj spaces.{0}).Quasicategory := functorSimplicialSet_quasicategory K _
    ¬ IsTruncatedMorphism (-1)
      (EffectiveGroupoidsInSpacesExamples.f.map (curry (CartesianMonoidalCategory.snd K _))) := by
  intro _ h
  have hk := (isTruncatedMorphism_functorSpaces_iff_forall (by norm_num) _).1 h k
  have hev : curry (CartesianMonoidalCategory.snd K spaces.{0}) ≫ evalAtVertex k spaces.{0} =
      𝟙 _ := by
    rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]
  refine TruncatedMorphismsExamples.not_isTruncatedMorphism_neg_one_bool_to_point.2
    (isTruncatedMorphism_of_edge_eq ?_ hk)
  rw [Edge.map_edge, Edge.map_edge]
  exact (congrArg (fun φ : spaces.{0} ⟶ spaces.{0} ↦ φ.app (op ⦋1⦌)
    EffectiveGroupoidsInSpacesExamples.f.edge) hev :)

/-! ### The Čech fibre-tuple regression -/

/-- Tuples of points of `α` which lie in one fibre of `q`. -/
abbrev FiberTuples {α β : Type} (q : α → β) (m : ℕ) : Type :=
  {x : Fin (m + 1) → α // ∀ i j, q (x i) = q (x j)}

/-- The degree-`m` term of the Čech nerve of `q : α → β` in `Type` is the type of `(m + 1)`-tuples
of points of `α` in one fibre of `q`. -/
def cechNerveObjEquiv {α β : Type} (q : α → β) (m : ℕ) :
    (Arrow.mk (TypeCat.ofHom q)).cechNerve.obj (op ⦋m⦌) ≃ FiberTuples q m :=
  (Types.limitEquivSections (WidePullbackShape.wideCospan β (fun _ : Fin (m + 1) ↦ α)
    fun _ ↦ TypeCat.ofHom q)).trans
  { toFun u := ⟨fun i ↦ u.1 (some i), fun i j ↦
      (u.2 (WidePullbackShape.Hom.term i)).trans (u.2 (WidePullbackShape.Hom.term j)).symm⟩
    invFun x := ⟨fun j ↦ match j with
        | none => q (x.1 0)
        | some i => x.1 i, by
      rintro j j' (f : WidePullbackShape.Hom _ _)
      cases f with
      | id => rfl
      | term i => exact x.2 i 0⟩
    left_inv u := by
      apply Subtype.ext
      funext j
      rcases j with _ | i
      · exact u.2 (WidePullbackShape.Hom.term 0)
      · rfl
    right_inv x := rfl }

/-- A map `Fin 3 → Bool` with fibres `{0, 1}` and `{2}`. -/
private def splitMap (x : Fin 3) : Bool := decide (x = 2)

/-- The collapse `Fin 3 → Unit`. -/
private def collapseMap (_ : Fin 3) : Unit := ()

example : Nat.card ((Arrow.mk (TypeCat.ofHom splitMap)).cechNerve.obj (op ⦋1⦌)) = 5 := by
  rw [Nat.card_congr (cechNerveObjEquiv splitMap 1), Nat.card_eq_fintype_card]
  decide

example : Nat.card ((Arrow.mk (TypeCat.ofHom splitMap)).cechNerve.obj (op ⦋2⦌)) = 9 := by
  rw [Nat.card_congr (cechNerveObjEquiv splitMap 2), Nat.card_eq_fintype_card]
  decide

example : Nat.card ((Arrow.mk (TypeCat.ofHom collapseMap)).cechNerve.obj (op ⦋1⦌)) = 9 := by
  rw [Nat.card_congr (cechNerveObjEquiv collapseMap 1), Nat.card_eq_fintype_card]
  decide

example : Nat.card ((Arrow.mk (TypeCat.ofHom collapseMap)).cechNerve.obj (op ⦋2⦌)) = 27 := by
  rw [Nat.card_congr (cechNerveObjEquiv collapseMap 2), Nat.card_eq_fintype_card]
  decide

end

end NToposCechInductionExamples
