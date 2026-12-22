module

import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import HigherToposTheory.Chapter7.SpacesPointClasses
import all Examples.GeometricMorphismHomotopyDimension
import all Examples.SpacesEffectiveEpimorphisms

/-!
# Connectivity of a pointed space and of its base point

Let `Y` be a Kan complex with a base point `s : pt ⟶ Y`, and let `p : Y ⟶ pt`. Then `p ∘ s` is an
identity, so it is `∞`-connective. The two cancellations for this triangle say that `p` is
`1`-connective if and only if `s` is `0`-connective, that is, `Y` is connected.

1. `Y = B(ℤ/2)` is connected. So `Y ⟶ pt` is `1`-connective, although `s` is not an equivalence.
2. `Y` is the discrete space with two points. Then `p` is `0`-connective but not `1`-connective. So
   in HTT Proposition 6.5.1.16(5) the hypothesis that `f = s` is `n`-connective cannot be omitted:
   for `n = 1`, the composite `h = p ∘ s` is `n`-connective and `g = p` is not. Also `f` is not
   `0`-connective although `g` and `h` are, so there is no cancellation for the first factor in the
   same degree.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open scoped Simplicial

namespace HigherToposTheory.Examples.ConnectiveMorphisms

/-- The exactness properties of the ∞-category of spaces. -/
theorem spacesAmbient : ConnectivityAmbient spaces.{0} :=
  HigherToposTheoryExamples.GeometricMorphismHomotopyDimension.spacesTopos.connectivityAmbient

section Pointed

variable {Y : SSet.{0}} [Y.KanComplex] (s : pt ⟶ Y)

/-- The map to the one-point space. -/
def toPt (Y : SSet.{0}) : Y ⟶ pt := SSet.const PUnit.unit

/-- The composite of the base point and the projection is an identity of `spaces`. -/
theorem comp_eq : homMk (spacesEdge s) ≫ homMk (spacesEdge (toPt Y)) =
    homMk (Edge.id (spaces.ofKan (KanCat.of pt))) := by
  rw [spacesEdge_eq_spacesEdgeOfHom, spacesEdge_eq_spacesEdgeOfHom, HomotopyCategory.homMk_id]
  refine (homMk_spacesEdgeOfHom_comp (X := KanCat.of pt) (Y := KanCat.of Y) (Z := KanCat.of pt)
    (ObjectProperty.homMk s) (ObjectProperty.homMk (toPt Y))).symm.trans ?_
  have h : (ObjectProperty.homMk s : KanCat.of pt ⟶ KanCat.of Y) ≫
      (ObjectProperty.homMk (toPt Y) : KanCat.of Y ⟶ KanCat.of pt) = 𝟙 _ := by
    ext n x
    rfl
  rw [h, homMk_spacesEdgeOfHom_id]

/-- A pointed space is `1`-connective over the point if and only if it is connected. -/
theorem isNConnective_one_iff : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
    (spacesEdge (toPt Y)) ↔ Function.Surjective (mapπ₀ s) := by
  have := spacesAmbient.quasicategory
  have hid (n : WithBot (WithTop ℕ)) := isNConnective_of_isIso
    (Edge.id (spaces.ofKan (KanCat.of pt))) (by rw [HomotopyCategory.homMk_id]; infer_instance) n
  rw [← isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀, ← isNConnective_zero_iff]
  exact ⟨fun hp ↦ spacesAmbient.isNConnective_of_comp_of_succ (n := 0) (comp_eq s) hp (hid _),
    fun hs ↦ spacesAmbient.isNConnective_succ_of_comp (n := 0) (comp_eq s) hs (hid _)⟩

end Pointed

-- `B(ℤ/2)` is `1`-connective, and its base point is not an equivalence.
example : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (spacesEdge (toPt B2)) ∧
    ¬ IsIso (homMk (spacesEdge basepoint)) :=
  ⟨(isNConnective_one_iff basepoint).2 surjective_mapπ₀_basepoint, not_isIso_basepoint⟩

-- The discrete space with two points is `0`-connective and not `1`-connective, although the
-- composite with the inclusion of a point is `∞`-connective.
example : ∃ (h : Edge (spaces.ofKan (KanCat.of pt)) (spaces.ofKan (KanCat.of pt))),
    homMk (spacesEdge inlBool) ≫ homMk (spacesEdge (toPt discBool)) = homMk h ∧
      IsNConnective ⊤ h ∧ IsNConnective 0 (spacesEdge (toPt discBool)) ∧
        ¬ IsNConnective 0 (spacesEdge inlBool) ∧
          ¬ IsNConnective 1 (spacesEdge (toPt discBool)) := by
  have := spacesAmbient.quasicategory
  have hid (n : WithBot (WithTop ℕ)) := isNConnective_of_isIso
    (Edge.id (spaces.ofKan (KanCat.of pt))) (by rw [HomotopyCategory.homMk_id]; infer_instance) n
  refine ⟨_, comp_eq inlBool, hid _, (isNConnective_zero_iff _).2
    (spacesAmbient.isEffectiveEpimorphism_of_comp (comp_eq inlBool)
      ((isNConnective_zero_iff _).1 (hid _))),
    fun h ↦ not_isEffectiveEpimorphism_inlBool ((isNConnective_zero_iff _).1 h),
    fun h ↦ not_surjective_mapπ₀_inlBool ((isNConnective_one_iff inlBool).1 h)⟩

end HigherToposTheory.Examples.ConnectiveMorphisms
