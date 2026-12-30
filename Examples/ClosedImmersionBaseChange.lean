module

import HigherToposTheory.Chapter7.CellLikeToposFibres
import HigherToposTheory.Chapter7.ClosedImmersionBaseChange
import HigherToposTheory.Chapter7.ClosedSubtoposSheaves
import HigherToposTheory.Chapter7.InverseImageSheaves
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The pullback of the closed point `0` of the real line along a point `t`

Let `U = ℝ ∖ {0}`. By HTT Corollary 7.3.2.10 the direct image along the inclusion of the closed
subset `{0} = ℝ ∖ U` is a closed immersion `Shv({0}) ⟶ Shv(ℝ)`, through an equivalence
`Shv({0}) ⟶ Shv(ℝ)/U`. A point `t` of the line gives a geometric morphism
`t_* : Shv(pt) ⟶ Shv(ℝ)`. The pullback of the closed immersion along `t_*` exists in `RTop`, and by
HTT Corollary 7.3.2.13 its projection to `Shv(pt)` is again a closed immersion.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open HigherToposTheory.ClosedComplementSubtopos HigherToposTheory.ClosedSubtoposLocalization
open HigherToposTheory.ProperGeometricMorphisms HigherToposTheory.CellLikeProperMorphisms
open HigherToposTheory.CellLikeToposFibres HigherToposTheory.ClosedImmersionBaseChange

namespace ClosedImmersionBaseChangeExamples

noncomputable section

/-- The real line. -/
abbrev Line : Type 1 := ULift.{1} ℝ

/-- The space with one point. -/
abbrev Pt : Type 1 := PUnit.{2}

/-- `Shv(ℝ)`. -/
abbrev T : SSet.{1} := (sheavesOfSpace Line spaces.{0} : SSet.{1})

/-- `Shv(pt)`. -/
abbrev P : SSet.{1} := (sheavesOfSpace Pt spaces.{0} : SSet.{1})

instance : T.Quasicategory := (isInfinityTopos_sheavesOfSpace Line).quasicategory
instance : P.Quasicategory := (isInfinityTopos_sheavesOfSpace Pt).quasicategory

/-- The complement of `0`. -/
def U : Opens Line := ⟨{x | x.down ≠ 0}, isOpen_ne.preimage continuous_uliftDown⟩

/-- The closed subset `{0} = ℝ ∖ U`. -/
abbrev Zero : Type 1 := ↥(U : Set Line)ᶜ

/-- `Shv({0})`. -/
abbrev Z : SSet.{1} := (sheavesOfSpace Zero spaces.{0} : SSet.{1})

instance : Z.Quasicategory := (isInfinityTopos_sheavesOfSpace Zero).quasicategory

/-- The point `t` of the line. -/
def point (t : ℝ) : C(Pt, Line) := ⟨fun _ ↦ ⟨t⟩, continuous_const⟩

/-- The geometric morphism `t_* : Shv(pt) ⟶ Shv(ℝ)`. -/
def pointMorphism (t : ℝ) : GeometricMorphism.{0, 1} P T where
  sourceTopos := isInfinityTopos_sheavesOfSpace Pt
  targetTopos := isInfinityTopos_sheavesOfSpace Line
  pushforward := sheafDirectImage (point t) spaces.{0}
  inverseImage := sheafPullback (point t)
  adjunction := sheafPullback_isLeftAdjoint (point t)
  leftExact := isLeftExact_sheafPullback (point t)

/-- The point `0` of the line is closed: the direct image `Shv({0}) ⟶ Shv(ℝ)` is a closed immersion
which factors through an equivalence onto `Shv(ℝ)/U`. Its pullback along `t_*` exists in `RTop`,
and the projection of the pullback to `Shv(pt)` is a closed immersion. -/
theorem exists_isToposFiberProduct_isClosedImmersion (t : ℝ) :
    ∃ (W : SSet.{1}) (q : GeometricMorphism.{0, 1} Z T)
      (q' : GeometricMorphism.{0, 1} W P) (s : GeometricMorphism.{0, 1} W Z),
      q.pushforward = sheafDirectImage (⟨Subtype.val, continuous_subtype_val⟩ : C(Zero, Line))
        spaces.{0} ∧
      IsClosedImmersion q.pushforward ∧ IsToposFiberProduct q' s (pointMorphism t) q ∧
      IsClosedImmersion q'.pushforward := by
  have hT := isInfinityTopos_sheavesOfSpace Line
  obtain ⟨hcl, e, he, hei⟩ := isClosedImmersion_sheafDirectImage_compl (X := Line) U
  obtain ⟨jL, hjL, hjL'⟩ := isGeometricMorphism_closedSubtopos_ι hT (openSubterminal U)
  let j : GeometricMorphism.{0, 1} (closedSubtopos T (openSubterminal U) : SSet.{1}) T :=
    ⟨isInfinityTopos_closedSubtopos hT _, hT, _, jL, hjL, hjL'⟩
  let e' := GeometricMorphism.ofCategoricalEquivalences (isInfinityTopos_closedSubtopos hT _) he
  have he' : e'.pushforward = e := GeometricMorphism.ofCategoricalEquivalences_pushforward _ _
  have hq : (e'.comp j).pushforward =
      sheafDirectImage (⟨Subtype.val, continuous_subtype_val⟩ : C(Zero, Line)) spaces.{0} := by
    change e'.pushforward ≫ j.pushforward = _
    rw [he']
    exact hei
  obtain ⟨W, q', s, h⟩ := exists_isToposFiberProduct_comp_closedSubtopos (pointMorphism t)
    (openSubterminal U) (j := j) rfl e' (he'.symm ▸ he)
  exact ⟨W, e'.comp j, q', s, hq, hq ▸ hcl, h,
    isClosedImmersion_top_of_isToposFiberProduct h (hq ▸ hcl)⟩

end

end ClosedImmersionBaseChangeExamples
