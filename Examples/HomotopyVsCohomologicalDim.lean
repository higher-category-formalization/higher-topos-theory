module

import HigherToposTheory.Chapter7.HomotopyVsCohomologicalDim
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter7.SpacesPointClasses
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import Examples.GeometricMorphismHomotopyDimension
import all Examples.GeometricMorphismHomotopyDimension
import Examples.PresheafHomotopyDimension
import all Examples.PresheafHomotopyDimension

/-!
# Examples for HTT Corollary 7.2.2.30

Positive and negative/boundary witnesses for `HigherToposTheory.HomotopyVsCohomologicalDim`:

1. **Positive witness (`X = 𝒮`, `n = 0`)**: `spaces.{0}` has homotopy dimension `≤ 0`, finite
   homotopy dimension, `HasTruncatedConnectiveGlobalSections spaces.{0} t 0`, and Eilenberg–MacLane
   cohomological dimension `≤ 0`.
2. **Explicit instantiation of Part (2) at `n = 2, k = 3` on `spaces.{0}`**: starting from finite
   homotopy dimension bound `k = 3` and `HasTruncatedConnectiveGlobalSections spaces.{0} t 2`,
   Part (2) recovers `HasHomotopyDimensionLE spaces.{0} t 2`, and the full equivalence
   `hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE` is instantiated at `n = 2`.
3. **Boundary witness (`X = 𝒮`, `n = -1`)**: `spaces.{0}` fails homotopy dimension `≤ -1`, fails
   `HasTruncatedConnectiveGlobalSections spaces.{0} t ⊥` (witnessed by the empty space, which is
   `0`-truncated and `(-1)`-connective with no global section), and fails
   `HasEilenbergMacLaneCohomologicalDimLE spaces.{0} t ⊥` (witnessed by the discrete two-point
   space `Bool`, which is an Eilenberg–MacLane object of degree `0 > -1` with two distinct global
   sections). Thus `spaces.{0}` has exact homotopy dimension `0` and exact Eilenberg–MacLane
   cohomological dimension `0`.
4. **Negative contrast (`P(span)` at `n = 0`)**: the presheaf `∞`-topos `presheaves span` fails
   both `HasHomotopyDimensionLE (presheaves span) t 0` and
   `HasTruncatedConnectiveGlobalSections (presheaves span) t 0`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.HomotopyVsCohomologicalDim
open LeanFormalizations.Quasicategories (IsFinal arrowVertexOfEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheoryExamples.HomotopyVsCohomologicalDim

noncomputable section

open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos identity)
open HigherToposTheoryExamples.PresheafHomotopyDimension (span SpanIndex toSpan elements
  twoPoints isEmpty_edge_twoPoints not_hasHomotopyDimensionLE_zero_span)

/-! ### 1. Positive witness: `spaces.{0}` at `n = 0` -/

/-- `spaces.{0}` has homotopy dimension `≤ 0`, finite homotopy dimension, the truncated-connective
global sections property at `0`, and Eilenberg–MacLane cohomological dimension `≤ 0`. -/
example :
    let t := spaces.ofKan onePointSpace.{0}
    HasHomotopyDimensionLE spaces.{0} t 0 ∧
      HasFiniteHomotopyDimension spaces.{0} t ∧
      HasTruncatedConnectiveGlobalSections spaces.{0} t 0 ∧
      HasEilenbergMacLaneCohomologicalDimLE spaces.{0} t 0 := by
  intro t
  have ht : IsFinal spaces.{0} t := isFinal_onePointSpace
  have hDim0 : HasHomotopyDimensionLE spaces.{0} t 0 := hasHomotopyDimensionLE_zero_spaces ht
  exact ⟨hDim0, ⟨0, hDim0⟩,
    hasTruncatedConnectiveGlobalSections_of_hasHomotopyDimensionLE ht hDim0,
    hasEilenbergMacLaneCohomologicalDimLE_of_hasHomotopyDimensionLE spacesTopos ht hDim0⟩

/-! ### 2. Explicit instantiation of Part (2) at `n = 2, k = 3` on `spaces.{0}` -/

/-- Part (2) instantiated explicitly at `n = 2` and finite homotopy dimension bound `k = 3` on
`spaces.{0}`, together with the full `n = 2` equivalence. -/
example :
    let t := spaces.ofKan onePointSpace.{0}
    HasHomotopyDimensionLE spaces.{0} t 3 ∧
      HasHomotopyDimensionLE spaces.{0} t 2 ∧
      (HasHomotopyDimensionLE spaces.{0} t 2 ↔
        HasEilenbergMacLaneCohomologicalDimLE spaces.{0} t 2) := by
  intro t
  have ht : IsFinal spaces.{0} t := isFinal_onePointSpace
  have hDim0 : HasHomotopyDimensionLE spaces.{0} t 0 := hasHomotopyDimensionLE_zero_spaces ht
  have hDim3 : HasHomotopyDimensionLE spaces.{0} t 3 :=
    hasHomotopyDimensionLE_mono (WithBot.coe_le_coe.2 (by omega : 0 ≤ 3)) hDim0
  have hTrunc2 : HasTruncatedConnectiveGlobalSections spaces.{0} t 2 :=
    hasTruncatedConnectiveGlobalSections_mono (WithBot.coe_le_coe.2 (by omega : 0 ≤ 2))
      (hasTruncatedConnectiveGlobalSections_of_hasHomotopyDimensionLE ht hDim0)
  have hDim2 : HasHomotopyDimensionLE spaces.{0} t 2 :=
    hasHomotopyDimensionLE_of_hasTruncatedConnectiveGlobalSections_of_bound
      spacesTopos ht hTrunc2 hDim3
  have hEquiv : HasHomotopyDimensionLE spaces.{0} t 2 ↔
      HasEilenbergMacLaneCohomologicalDimLE spaces.{0} t 2 :=
    hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE spacesTopos ht
      (le_refl 2) ⟨3, hDim3⟩ (fun _ ↦ hTrunc2)
  exact ⟨hDim3, hDim2, hEquiv⟩

/-! ### 3. Boundary witness: `spaces.{0}` fails dimension `≤ -1` -/

/-- `spaces.{0}` fails `HasTruncatedConnectiveGlobalSections` at `⊥` (`-1`): the empty space is
`0`-truncated and `(-1)`-connective, yet admits no global section from the one-point space. -/
example :
    let t := spaces.ofKan onePointSpace.{0}
    ¬ HasHomotopyDimensionLE spaces.{0} t ⊥ ∧
      ¬ HasTruncatedConnectiveGlobalSections spaces.{0} t ⊥ := by
  intro t
  have ht : IsFinal spaces.{0} t := isFinal_onePointSpace
  refine ⟨not_hasHomotopyDimensionLE_bot_spaces ht, fun hTrunc ↦ ?_⟩
  let emptyObj : spaces.{0} _⦋0⦌ := spaces.ofKan presheaves.emptySpace
  have hConn : IsNConnectiveObject (degreeOfWithBot ⊥) emptyObj := isNConnectiveObject_bot ht
  have hTr : IsTruncatedObject 0 emptyObj := isTruncatedObject_ofKan_discreteKan PEmpty.{1}
  obtain ⟨e⟩ := hTrunc emptyObj hConn ⟨0, hTr⟩
  obtain ⟨v⟩ := presheaves.spaceNonempty_of_edge e (nonempty_vertex_of_isFinal_spaces ht)
  exact v.elim

/-- `spaces.{0}` fails `HasEilenbergMacLaneCohomologicalDimLE` at `⊥` (`-1`): the discrete
two-point space `Bool` pointed at `true` is an Eilenberg–MacLane object of degree `0 > -1` with
two distinct global sections (`true` and `false`) in the homotopy category. -/
example :
    let t := spaces.ofKan onePointSpace.{0}
    ¬ HasEilenbergMacLaneCohomologicalDimLE spaces.{0} t ⊥ := by
  intro t hCoh
  rw [hasEilenbergMacLaneCohomologicalDimLE_iff_homotopyCategory] at hCoh
  have ht : IsFinal spaces.{0} t := isFinal_onePointSpace
  let B : KanCat.{0} := discreteKan Bool
  let bObj : spaces.{0} _⦋0⦌ := spaces.ofKan B
  let eTrue : Edge t bObj := spacesEdgeOfHom (pointHom (Y := B) true)
  let eFalse : Edge t bObj := spacesEdgeOfHom (pointHom (Y := B) false)
  have hTr : IsTruncatedObject 0 bObj := isTruncatedObject_ofKan_discreteKan Bool
  have hConn : IsNConnectiveObject (((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) bObj := by
    obtain ⟨f₀, hsrc, htgt⟩ := ht.exists_hom bObj
    let f : Edge bObj t := Edge.mk f₀ hsrc htgt
    refine (isNConnectiveObject_iff ht f).2 ((isNConnective_zero_iff f).2 ?_)
    rw [isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀]
    intro c
    have := subsingleton_π₀_of_isFinal_spaces ht
    exact ⟨π₀.mk (X := (spaces.vertexEquiv bObj).obj) true, Subsingleton.elim _ _⟩
  have hEM : IsEilenbergMacLaneObject 0 (arrowVertexOfEdge eTrue) :=
    (isEilenbergMacLaneObject_arrowVertexOfEdge_iff eTrue).2 ⟨ht, hTr, hConn⟩
  have hSub := (hCoh 0 (WithBot.bot_lt_coe 0) (arrowVertexOfEdge eTrue) hEM).2
  rw [LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one] at hSub
  have hEq : homMk eTrue = homMk eFalse := hSub.elim _ _
  let u : π₀ (spaces.vertexEquiv t).obj := π₀.mk (X := onePointSpace.obj) PUnit.unit
  have hπ := congrArg (fun g : HomotopyCategory.mk t ⟶ HomotopyCategory.mk bObj ↦
    π₀DiscreteKanEquiv Bool (spacesπ₀.map g u)) hEq
  have hEval (b : Bool) :
      π₀DiscreteKanEquiv Bool (spacesπ₀.map (homMk (spacesEdgeOfHom (pointHom (Y := B) b))) u) =
        b := by
    rw [spacesπ₀_map_homMk (spacesEdgeOfHom (pointHom (Y := B) b)) u, spacesHom_spacesEdgeOfHom]
    rfl
  exact Bool.false_ne_true ((hEval false).symm.trans (hπ.symm.trans (hEval true)))

/-! ### 4. Negative contrast: `presheaves span` fails dimension `≤ 0` -/

/-- `presheaves span` fails both `HasHomotopyDimensionLE` and
`HasTruncatedConnectiveGlobalSections` at `0`: the discrete `0`-connective presheaf `twoPoints`
admits no global section from a final presheaf. -/
example :
    ∃ t : (presheaves span) _⦋0⦌, IsFinal (presheaves span) t ∧
      ¬ HasHomotopyDimensionLE (presheaves span) t 0 ∧
      ¬ HasTruncatedConnectiveGlobalSections (presheaves span) t 0 := by
  obtain ⟨t, ht⟩ := exists_isFinal_presheaves span
  refine ⟨t, ht, not_hasHomotopyDimensionLE_zero_span ht, fun hTrunc ↦ ?_⟩
  have hval (s) : IsFinal spaces.{0} ((evalAtVertex s spaces.{0}).app (op ⦋0⦌) t) :=
    (presheaves.isLeftExact_value _ s).isFinal_image ht
  obtain ⟨f₀, h₁, h₀⟩ := ht.exists_hom twoPoints
  let f : Edge twoPoints t := Edge.mk f₀ h₁ h₀
  have hf : IsEffectiveEpimorphism f := by
    refine HigherToposTheoryExamples.PresheafHomotopyDimension.isEffectiveEpimorphism_of_forall_value
      f fun s ↦ ?_
    rw [isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀]
    have := subsingleton_π₀_of_isFinal_spaces (hval s)
    have hs := evalAtVertex_functionSpaceVertexEquiv (toSpan ≫ discreteSpacesDiagram elements) s
    have c := (HigherToposTheoryExamples.PresheafHomotopyDimension.element
      (toSpan.app (op ⦋0⦌) s)).symm
      ⟨_, (nerveEquiv (toSpan.app (op ⦋0⦌) s)).down.2.some_mem⟩
    exact fun _ ↦ ⟨hs ▸ c, Subsingleton.elim _ _⟩
  have hConn : IsNConnectiveObject (degreeOfWithBot 0) twoPoints :=
    (isNConnectiveObject_iff ht f).2 ((isNConnective_zero_iff f).2 hf)
  have hTr : IsTruncatedObject 0 twoPoints := by
    refine isTruncatedObject_functionSpaceVertexEquiv (toSpan ≫ discreteSpacesDiagram elements)
      fun s ↦ ?_
    change IsTruncatedObject 0 ((discreteSpacesDiagram elements).app (op ⦋0⦌)
      (toSpan.app (op ⦋0⦌) s))
    rw [HigherToposTheoryExamples.PresheafHomotopyDimension.elements_vertex]
    exact isTruncatedObject_ofKan_discreteKan _
  obtain ⟨g⟩ := hTrunc twoPoints hConn ⟨0, hTr⟩
  obtain ⟨T, rfl⟩ := (functionSpaceVertexEquiv SpanIndex spaces.{0}).surjective t
  exact (isEmpty_edge_twoPoints fun x ↦ evalAtVertex_functionSpaceVertexEquiv T x ▸ hval x).false g

end

end HigherToposTheoryExamples.HomotopyVsCohomologicalDim
