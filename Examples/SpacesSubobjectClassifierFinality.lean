module

import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter6.SpacesSubobjectClassifierFinality

/-!
# Examples for the subobject classifier of spaces

* HTT Example 6.1.6.2 gives a classifying arrow: the inclusion of `true` into `{0, 1}`
  classifies the monomorphisms of `spaces` in the sense of Definition 6.1.6.1.
* The fibers of `O^(mono) → spaces` are homotopy discrete; for instance over `{0, 1}` itself.
* The two inclusions of a point into `{0, 1}` are different morphisms of the homotopy category
  of `spaces`, because they hit different components (`mapπ₀_eq_of_homMk_spacesEdge_eq`).
* The inclusion of `true` into `{0, 1}` is a monomorphism but not an equivalence of `spaces`
  (`isEquivalenceEdge_spacesEdge_iff`): it misses the component of `false`.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.SpacesSubobjectClassifierFinality

/-- The inclusion of `true` classifies the monomorphisms of `spaces`. -/
example : ClassifiesArrowClass (monomorphismArrows spaces.{u}) spacesTrueArrow :=
  (classifiesArrowClass_iff spacesTrueArrow_mem_monomorphismArrows).2 isHFinal_spacesTrueVertex

/-- The fiber of `O^(mono) → spaces` over `{0, 1}` is homotopy discrete. -/
example : IsHomotopyTruncated 0 (pullback (arrowClassPullbackTarget (monomorphismArrows spaces.{u}))
    (SSet.const (spaces.ofKan (discreteKan (ULift.{u} Bool))) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) :=
  isHomotopyTruncated_zero_monomorphismFiber exists_isInfinityLimit_spaces_horn22 _

/-- The components of `{0, 1}` hit by `true` and by `false` differ. -/
private theorem π₀_mk_true_ne_false :
    (π₀.mk (⟨true⟩ : ULift.{u} Bool) : π₀ (discreteKan (ULift.{u} Bool)).obj) ≠
      π₀.mk (⟨false⟩ : ULift.{u} Bool) := by
  intro h
  have h' := congrArg (discreteLabelComponents (𝟙 (discreteKan (ULift.{u} Bool)).obj) ⟨true⟩) h
  simp [discreteLabelComponents, π₀.lift_mk] at h'

/-- The inclusions of `true` and of `false` are different morphisms of the homotopy category of
`spaces`, not only different edges. -/
example : SSet.HomotopyCategory.homMk (spacesEdge (discreteKanPoint (⟨true⟩ : ULift.{u} Bool))) ≠
    SSet.HomotopyCategory.homMk (spacesEdge (discreteKanPoint (⟨false⟩ : ULift.{u} Bool))) := by
  intro h
  have h' := congrFun (mapπ₀_eq_of_homMk_spacesEdge_eq h) (π₀.mk PUnit.unit)
  rw [mapπ₀_mk, mapπ₀_mk] at h'
  exact π₀_mk_true_ne_false h'

/-- The inclusion of `true` into `{0, 1}` is a monomorphism of `spaces` that is not an
equivalence: a simplicial homotopy equivalence is bijective on components. -/
example : IsMonomorphism (spacesEdge (discreteKanPoint (⟨true⟩ : ULift.{u} Bool))) ∧
    ¬ IsEquivalenceEdge
      (SSet.yonedaEquiv.symm (spacesEdge (discreteKanPoint (⟨true⟩ : ULift.{u} Bool))).edge) := by
  refine ⟨isMonomorphism_spacesEdge_discreteKanPoint _, fun h ↦ ?_⟩
  have hinv := (isEquivalenceEdge_spacesEdge_iff _).1 h
  obtain ⟨c, hc⟩ := (bijective_mapπ₀_of_localized_isIso
    LeanFormalizations.Quasicategories.toKanHomotopyCategory _
    ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      hinv)).2 (π₀.mk (⟨false⟩ : ULift.{u} Bool))
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  rw [mapπ₀_mk] at hc
  exact π₀_mk_true_ne_false hc

end HigherToposTheory.Examples.SpacesSubobjectClassifierFinality
