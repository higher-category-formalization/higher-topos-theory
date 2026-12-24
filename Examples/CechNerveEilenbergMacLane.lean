module

import HigherToposTheory.Chapter7.CechNerveEilenbergMacLane
import HigherToposTheory.Chapter7.EilenbergMacLaneGroupObjects
import all Examples.ConnectiveMorphisms
import all Examples.EilenbergMacLaneObjects
import all Examples.SpacesEffectiveEpimorphisms

/-!
# Connected pointed spaces and the loop object of `B(ℤ/2)`

In the `∞`-topos of spaces:
1. The pointed space `B(ℤ/2)` is a connected pointed object, so its base point is an effective
   epimorphism (HTT Lemma 7.2.2.11(1), key step), and it lies in the source `X₀` of the Čech
   equivalence of HTT Lemma 7.2.2.11(1).
2. Its base point is a `0`-truncated morphism, because `B(ℤ/2)` is `1`-truncated.
3. The loop object of `B(ℤ/2)`, given by any pullback square of the base point along itself, is
   `0`-truncated and `0`-connective, because `B(ℤ/2)` is an Eilenberg-MacLane object of degree `1`
   (HTT Lemma 7.2.2.11(2), observation (b)).
4. The two-point discrete space with any base point is not in `X₀`, and that base point is not an
   effective epimorphism.
5. Every term of the Čech group object `p(B(ℤ/2))` is `0`-truncated and `0`-connective, and
   `p(B(ℤ/2))` is equivalent to the image of a group object of `EM_0(S)` under
   `Grp(EM_0(S)) ⊆ Grp(S_*) ⟶ Grp(S)` (HTT Lemma 7.2.2.11(2), first inclusion).
-/

open CategoryTheory HigherToposTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowVertexOfEdge)
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open scoped Simplicial

namespace HigherToposTheory.Examples.CechNerveEilenbergMacLane

noncomputable section

/-- The base point of `B(ℤ/2)` is an effective epimorphism, since `B(ℤ/2)` is connected. -/
theorem isEffectiveEpimorphism_basepoint :
    IsEffectiveEpimorphism (spacesEdge basepoint) :=
  (spacesAmbient.isEffectiveEpimorphism_pointed_iff_isConnectedObject isFinal_pt _).2
    isConnectedObject_xB2

/-- The pointed space `B(ℤ/2)` is a connected pointed object. -/
example : pointedB2 ∈ (connectedPointedObjects spaces.{0}).obj (op ⦋0⦌) :=
  (arrowVertexOfEdge_mem_connectedPointedObjects_iff _).2 ⟨isFinal_pt, isConnectedObject_xB2⟩

-- The Čech nerve functor restricts to an equivalence from connected pointed spaces to effective
-- group objects of spaces.
example : SimplicialMap.IsCategoricalEquivalence
    (cechUnderlyingGroupoidConnectedPointed spacesAmbient) :=
  spacesAmbient.isCategoricalEquivalence_cechUnderlyingGroupoid_connectedPointed_effectiveGroupObjects

/-- The base point of `B(ℤ/2)` is `0`-truncated. -/
example : letI := spacesAmbient.quasicategory
    IsTruncatedMorphism 0 (spacesEdge basepoint) := by
  let := spacesAmbient.quasicategory
  have h := ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff _).1
    isEilenbergMacLaneObject_pointedB2).2.1
  have h' := (spacesAmbient.isTruncatedObject_iff_pointed isFinal_pt
    isEffectiveEpimorphism_basepoint (k := ((1 : ℕ) : ℤ)) (by norm_num)).1 h
  simpa using h'

/-- The loop object of `B(ℤ/2)` is `0`-truncated and `0`-connective. -/
theorem loopObject_B2 {l : spaces.{0} _⦋0⦌} {S : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ spaces.{0}}
    (hS : IsPullbackSquare S) {f f' : Edge l (spaces.ofKan (KanCat.of pt))}
    (h : IsSquareWithSides S f f' (spacesEdge basepoint) (spacesEdge basepoint)) :
    letI := spacesAmbient.quasicategory
    IsTruncatedObject ((0 : ℕ) : ℤ) l ∧
      IsNConnectiveObject (((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) l :=
  (spacesAmbient.isEilenbergMacLaneObject_succ_iff_of_isPullbackSquare isFinal_pt
    isEffectiveEpimorphism_basepoint hS h 0).1 isEilenbergMacLaneObject_pointedB2

-- A loop square of `B(ℤ/2)` exists, so `B(ℤ/2)` has a `0`-truncated and `0`-connective loop
-- object.
example : ∃ l : spaces.{0} _⦋0⦌,
    letI := spacesAmbient.quasicategory
    IsTruncatedObject ((0 : ℕ) : ℤ) l ∧
      IsNConnectiveObject (((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) l := by
  obtain ⟨l, f, f', S, hS, h⟩ := spacesAmbient.exists_loopObject (spacesEdge basepoint)
  exact ⟨l, loopObject_B2 hS h⟩

-- With any base point, the two-point discrete space is not a connected pointed object, and the
-- base point is not an effective epimorphism.
example {t : spaces.{0} _⦋0⦌} (ht : IsFinal spaces.{0} t) (p : Edge t xBool) :
    arrowVertexOfEdge p ∉ (connectedPointedObjects spaces.{0}).obj (op ⦋0⦌) ∧
      ¬ IsEffectiveEpimorphism p :=
  ⟨fun h ↦ not_isConnectedObject_xBool
      ((arrowVertexOfEdge_mem_connectedPointedObjects_iff p).1 h).2,
    fun h ↦ not_isConnectedObject_xBool
      ((spacesAmbient.isEffectiveEpimorphism_pointed_iff_isConnectedObject ht p).1 h)⟩

/-- Every term of the Čech group object of `B(ℤ/2)` is `0`-truncated and `0`-connective. -/
theorem terms_cechUnderlyingGroupoid_pointedB2 (k : ℕ) :
    letI := spacesAmbient.quasicategory
    IsTruncatedObject ((0 : ℕ) : ℤ) (SSet.yonedaEquiv ((simplicialObjectVertexEquiv spaces.{0}
        ((cechUnderlyingGroupoid spaces.{0} spacesAmbient.hasZeroTruncationLimits).app (op ⦋0⦌)
          pointedB2)).degree k)) ∧
      IsNConnectiveObject (((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
        (SSet.yonedaEquiv ((simplicialObjectVertexEquiv spaces.{0}
          ((cechUnderlyingGroupoid spaces.{0} spacesAmbient.hasZeroTruncationLimits).app (op ⦋0⦌)
            pointedB2)).degree k)) :=
  (spacesAmbient.isEilenbergMacLaneObject_succ_iff_cechUnderlyingGroupoid pointedB2
    isEilenbergMacLaneObject_pointedB2.connectedPointedObjectProperty 0).1
    isEilenbergMacLaneObject_pointedB2 k

-- HTT Lemma 7.2.2.11(2), first inclusion: `p(B(ℤ/2))` is equivalent to the image of a group
-- object of `EM_0(S)` under `Grp(EM_0(S)) ⊆ Grp(S_*) ⟶ Grp(S)`.
example : letI := spacesAmbient.quasicategory
    ∃ H : (eilenbergMacLaneGroupObjects spaces.{0} 0 : SSet.{1}) _⦋0⦌,
      Nonempty (HomotopyCategory.mk
          ((eilenbergMacLaneGroupObjectsForget spacesAmbient 0).app (op ⦋0⦌) H) ≅
        HomotopyCategory.mk ((cechUnderlyingGroupoid spaces.{0}
          spacesAmbient.hasZeroTruncationLimits).app (op ⦋0⦌) pointedB2)) :=
  spacesAmbient.exists_eilenbergMacLaneGroupObject_of_isEilenbergMacLaneObject 0 pointedB2
    isEilenbergMacLaneObject_pointedB2

end

end HigherToposTheory.Examples.CechNerveEilenbergMacLane
