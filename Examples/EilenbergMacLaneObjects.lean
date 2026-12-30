module

import HigherToposTheory.Chapter6.ConnectedObjects
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.EilenbergMacLaneObjects
import HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.SpacesPointClasses
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import all Examples.ConnectiveMorphisms
import all Examples.GeometricMorphismHomotopyDimension
import all Examples.PostnikovTowerExtension
import all Examples.SpacesEffectiveEpimorphisms

/-!
# The classifying space of `ℤ/2` as an Eilenberg-MacLane object

In the `∞`-topos of spaces:

1. `B(ℤ/2)` is connected, although it is not final. With its base point it is an Eilenberg-MacLane
   object of degree `1`, and it is not one of degree `0`.
2. The product of two copies of the pointed space `B(ℤ/2)`, formed in the full subcategory of
   Eilenberg-MacLane objects of degree `1`, is not trivial: its underlying space is not final.
3. The discrete space with two points is its own `0`-truncation and it is not final. So it is not
   connected, and it is not an Eilenberg-MacLane object of degree `1` for any choice of a point.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge
  arrowVertexOfEdge_endpoint_one exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial

namespace HigherToposTheory.Examples.EilenbergMacLaneObjects

noncomputable section

/-- The space `B(ℤ/2)` as an object of `spaces`. -/
abbrev xB2 : spaces.{0} _⦋0⦌ := spaces.ofKan (KanCat.of B2)

/-- The discrete space with two points as an object of `spaces`. -/
abbrev xBool : spaces.{0} _⦋0⦌ := spaces.ofKan (KanCat.of discBool)

theorem isFinal_pt : IsFinal spaces.{0} (spaces.ofKan (KanCat.of pt)) :=
  isFinal_ofKan_discreteKan PUnit

theorem isConnectedObject_xB2 : IsConnectedObject xB2 := by
  have := spacesAmbient.quasicategory
  exact isConnectedObject_iff.2 ((isNConnectiveObject_iff isFinal_pt (spacesEdge (toPt B2))).2
    ((isNConnective_one_iff basepoint).2 surjective_mapπ₀_basepoint))

theorem isTerminal_mk {t : spaces.{0} _⦋0⦌} (ht : IsFinal spaces.{0} t) :
    Nonempty (Limits.IsTerminal (HomotopyCategory.mk t)) :=
  have := spacesAmbient.quasicategory
  ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory

theorem not_isFinal_xB2 : ¬ IsFinal spaces.{0} xB2 := by
  intro h
  obtain ⟨h₁⟩ := isTerminal_mk h
  obtain ⟨h₀⟩ := isTerminal_mk isFinal_pt
  exact not_isIso_basepoint ⟨h₀.from _, h₀.hom_ext _ _, h₁.hom_ext _ _⟩

theorem not_isTruncatedObject_zero_xB2 : ¬ IsTruncatedObject 0 xB2 := fun h ↦
  not_isFinal_xB2 (spacesAmbient.isFinal_of_isTruncatedObject_zero isConnectedObject_xB2 h)

/-- The pointed space `B(ℤ/2)`, as an object of `Fun(Δ¹, 𝒮)`. -/
def pointedB2 := arrowVertexOfEdge (spacesEdge basepoint)

/-- `B(ℤ/2)` is an Eilenberg-MacLane object of degree `1`. -/
theorem isEilenbergMacLaneObject_pointedB2 : IsEilenbergMacLaneObject 1 pointedB2 :=
  (isEilenbergMacLaneObject_arrowVertexOfEdge_iff _).2 ⟨isFinal_pt,
    (isTruncatedObject_spaces_iff 1 B2).2 PostnikovTowerExtension.isHomotopyTruncated_one_B2,
    isConnectedObject_iff.1 isConnectedObject_xB2⟩

-- It is not an Eilenberg-MacLane object of degree `0`.
example : ¬ IsEilenbergMacLaneObject 0 pointedB2 := fun h ↦
  not_isTruncatedObject_zero_xB2 ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff _).1 h).2.1

/-- A product of a nonempty family of copies of `B(ℤ/2)` is not final. -/
theorem not_isFinal_of_isProductDiagram {A : Type 1}
    {q : simplicialJoin (Δ[0] : SSet.{1}) (nerve (Discrete A)) ⟶ spaces.{0}}
    (hq : IsProductDiagram q)
    (h : ∀ a, (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a) = xB2) (a : A) :
    ¬ IsFinal spaces.{0} (limitConeApex q) := by
  intro hfin
  obtain ⟨hterm⟩ := isTerminal_mk hfin
  obtain ⟨h₀⟩ := isTerminal_mk isFinal_pt
  -- The diagonal of `B(ℤ/2)` followed by a projection is an isomorphism.
  obtain ⟨χ, hχ⟩ := hq.exists_comp_leg (w := xB2) fun a ↦
    eqToHom (congrArg HomotopyCategory.mk (h a).symm)
  let r := homMk (limitConeLeg q (discreteVertex a)) ≫ eqToHom (congrArg HomotopyCategory.mk (h a))
  have hr : χ ≫ r = 𝟙 _ := by
    rw [← Category.assoc, hχ, eqToHom_trans, eqToHom_refl]
  let e : HomotopyCategory.mk xB2 ≅ HomotopyCategory.mk (limitConeApex q) :=
    ⟨χ, r, hr, hterm.hom_ext _ _⟩
  exact not_isFinal_xB2 ((SimplicialMap.isHFinal_iff_isFinal _).1
    ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e).2
      ((SimplicialMap.isHFinal_iff_isFinal _).2 hfin)))

-- The product of two copies of `B(ℤ/2)` in the full subcategory of Eilenberg-MacLane objects of
-- degree `1`. Its underlying space is not final.
example : ∃ q : simplicialJoin (Δ[0] : SSet.{1}) (nerve (Discrete (ULift.{1} Bool))) ⟶
      (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}),
    IsProductDiagram q ∧ IsEilenbergMacLaneObject 1 (limitConeApex q).val ∧
      ¬ IsFinal spaces.{0} ((arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) (limitConeApex q).val) := by
  let v : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}) _⦋0⦌ :=
    ⟨pointedB2, mem_eilenbergMacLaneObjects_iff.2 isEilenbergMacLaneObject_pointedB2⟩
  obtain ⟨q, hq, hlim, hlim'⟩ :=
    spacesTopos.exists_isProductDiagram_eilenbergMacLaneObjects 1 fun _ : ULift.{1} Bool ↦ v
  have : (nerve (Discrete (ULift.{1} Bool))).Finite :=
    SSet.finite_of_iso (discreteNerveIsoCoproduct _).symm
  refine ⟨q, hlim, mem_eilenbergMacLaneObjects_iff.1 (limitConeApex q).property, ?_⟩
  refine not_isFinal_of_isProductDiagram
    (spacesAmbient.isLimitDiagram_comp_arrowEndpoint hlim' 1) (fun a ↦ ?_) ⟨true⟩
  change (arrowEndpoint spaces.{0} 1).app (op ⦋0⦌)
    ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)).val = _
  rw [hq, discreteDiagram_app_zero]
  exact arrowVertexOfEdge_endpoint_one _

/-- The discrete space with two points is not connected. -/
theorem not_isConnectedObject_xBool : ¬ IsConnectedObject xBool := by
  have := spacesAmbient.quasicategory
  intro h
  exact not_surjective_mapπ₀_inlBool ((isNConnective_one_iff inlBool).1
    ((isNConnectiveObject_iff isFinal_pt (spacesEdge (toPt discBool))).1
      (isConnectedObject_iff.1 h)))

-- The identity is a `0`-truncation of the space with two points, so this space is not final.
example : IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{0})
    (SSet.yonedaEquiv.symm (Edge.id xBool).edge) ∧ ¬ IsFinal spaces.{0} xBool := by
  have := spacesAmbient.quasicategory
  have h₀ : IsTruncatedObject 0 xBool := isTruncatedObject_ofKan_discreteKan Bool
  have hu := isLocalizationMorphism_zero_of_bijective (Edge.id xBool) h₀ fun Z _ ↦ by
    simp only [HomotopyCategory.homMk_id, Category.id_comp]
    exact Function.bijective_id
  exact ⟨hu, fun h ↦ not_isConnectedObject_xBool
    ((spacesTopos.isConnectedObject_iff_isFinal hu).2 h)⟩

-- No choice of a point makes it an Eilenberg-MacLane object of degree `1`.
example {t : spaces.{0} _⦋0⦌} (p : Edge t xBool) :
    ¬ IsEilenbergMacLaneObject 1 (arrowVertexOfEdge p) := fun h ↦
  not_isConnectedObject_xBool
    (isConnectedObject_iff.2 ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff p).1 h).2.2)

end

end HigherToposTheory.Examples.EilenbergMacLaneObjects
