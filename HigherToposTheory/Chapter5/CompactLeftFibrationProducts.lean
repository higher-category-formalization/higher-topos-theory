module

public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.CardinalFilteredColimitLimits
import HigherToposTheory.Chapter5.CovariantTowerHomotopyLimits
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.FilteredFibrationalPullbacks
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter4.StrictFilteredRightCones
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter2.CovariantQuillenBaseChange
import all HigherToposTheory.Chapter3.RelativeNerveQuillen
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import all HigherToposTheory.Chapter5.CompactLeftFibrationBaseChange
import all HigherToposTheory.Chapter5.CompactObjectsInProducts
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.KanTowerHomotopyEquivalence
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Identity and products of κ-compact left fibrations

Closure properties of `IsKappaCompactLeftFibration` toward
[HTT Lemma 5.3.4.8(3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=415)
(April 2017, printed p. 397), used by Corollary 5.3.4.14:

- `IsKappaCompactLeftFibration.id`: the identity (terminal) left fibration `C ⟶ C` is κ-compact.
- `IsKappaCompactLeftFibration.pi`: a κ-small strict product of κ-compact left fibrations in
  `Over C` is κ-compact, with no comparison between the universes `u` and `w`.

Strict pullbacks along a left fibration and towers are covered by
`IsKappaCompactLeftFibration.of_isPullback` and `isKappaCompactLeftFibration_limit_of_tower`.
-/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Cardinal CategoryTheory.Join CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

/-! ### Cofinal reindexing for the geometric compactness test -/

set_option backward.isDefEq.respectTransparency false in
private theorem compactLeftFibrationTestCone_reindex {J K C : SSet.{u}} (f : J ⟶ K)
    (P : Over C) (c : simplicialRightCone K ⟶ C) :
    compactLeftFibrationTestCone P (simplicialRightConeFunctor.map f ≫ c) =
      simplicialRightConeFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map f) ≫
        compactLeftFibrationTestCone P c := by
  let L := SSet.uliftFunctor.{u + 1, u}
  have h : L.map (simplicialRightConeFunctor.map f) ≫ (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).hom =
      (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).hom ≫ simplicialRightConeFunctor.map (L.map f) := by
    change L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ _ = _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (L.map f ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))
    simp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom]
    have hj := uliftJoinIso_naturality.{u, u + 1} f (𝟙 (Δ[0] : SSet.{u}))
    rw [← Category.assoc,
      show L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ (uliftJoinIso K Δ[0]).hom = _ from hj,
      Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    apply congrArg ((uliftJoinIso.{u, u + 1} J Δ[0]).hom ≫ ·)
    apply congrArg LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    change (L.map f ≫ 𝟙 _ ×ₘ L.map (𝟙 (Δ[0] : SSet.{u})) ≫ (uliftStdIso ⦋0⦌).hom) =
      (𝟙 _ ≫ L.map f ×ₘ (uliftStdIso ⦋0⦌).hom ≫ 𝟙 _)
    rw [Category.comp_id, Category.id_comp, Category.comp_id,
      show L.map (𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ from L.map_id _, Category.id_comp]
  let e := uliftJoinStdIso.{u, u + 1} J ⦋0⦌
  let e' := uliftJoinStdIso.{u, u + 1} K ⦋0⦌
  have hinv : e.inv ≫ L.map (simplicialRightConeFunctor.map f) =
      simplicialRightConeFunctor.map (L.map f) ≫ e'.inv := by
    apply (cancel_mono e'.hom).1
    rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [compactLeftFibrationTestCone, Functor.map_comp, Category.assoc]
  exact congrArg (· ≫ L.map c ≫ smallLeftFibrationDiagram P.hom) hinv

private theorem restrictionGeometric_reindex_iff {J K C : SSet.{u}} {f : J ⟶ K} (hf : IsCofinal f)
    (P : Over C) (hP : leftFibrations P.hom) (c : simplicialRightCone K ⟶ C) :
    restrictionGeometric (simplicialRightConeDiagram.app J)
        ((Over.pullback (simplicialRightConeFunctor.map f ≫ c)).obj P) ↔
      restrictionGeometric (simplicialRightConeDiagram.app K) ((Over.pullback c).obj P) := by
  have hf' : IsCofinal ((SSet.uliftFunctor.{u + 1, u}).map f) :=
    (isCofinal_cofinalLift_iff f).2 hf
  have h1 := compactTestCone_iff_geometric_of_classification P hP
    (simplicialRightConeFunctor.map f ≫ c) _ (smallLeftFibration_classification P.hom hP)
  have h2 := compactTestCone_iff_geometric_of_classification P hP c _
    (smallLeftFibration_classification P.hom hP)
  have h3 : IsColimitDiagram (compactLeftFibrationTestCone P (simplicialRightConeFunctor.map f ≫ c)) ↔
      IsColimitDiagram (compactLeftFibrationTestCone P c) := by
    rw [compactLeftFibrationTestCone_reindex f P c]
    exact hf'.isColimitDiagram_reindex_iff (compactLeftFibrationTestCone P c)
  exact h1.symm.trans (h3.trans h2)

@[expose] public section

/-! ### Terminal (identity) left fibration -/

/-- The identity left fibration `C ⟶ C` is κ-compact whenever `C` admits small
κ-filtered colimits. -/
theorem IsKappaCompactLeftFibration.id {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    IsKappaCompactLeftFibration.{u, v, w} κ (Over.mk (𝟙 C)) := by
  have hid : leftFibrations (𝟙 C) := leftFibrations.of_isIso (𝟙 C)
  refine (isKappaCompactLeftFibration_iff_geometric hid).2 ⟨hC, fun {K} _ hK c _ ↦ ?_⟩
  let f : pullback (pullback.snd (𝟙 C) c) (simplicialRightConeDiagram.app K) ⟶
      pullback (𝟙 C) c :=
    pullback.fst (pullback.snd (𝟙 C) c) (simplicialRightConeDiagram.app K)
  have hIsIso₁ : IsIso (pullback.snd (𝟙 C) c) := inferInstance
  have hIsIso₂ : IsIso (pullback.snd (pullback.snd (𝟙 C) c) (simplicialRightConeDiagram.app K)) :=
    inferInstance
  have hcomp : f ≫ pullback.snd (𝟙 C) c =
      pullback.snd (pullback.snd (𝟙 C) c) (simplicialRightConeDiagram.app K) ≫
        simplicialRightConeDiagram.app K := pullback.condition
  have hwc : simplicialGeometricWeakEquivalences (simplicialRightConeDiagram.app K) :=
    simplicialGeometricWeakEquivalences_of_isWeaklyContractible
      (simplicialRightConeDiagram.app K) hK.isWeaklyContractible
      (isWeaklyContractible_simplicialRightCone K)
  apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso f
    (pullback.snd (𝟙 C) c)).1
  rw [hcomp, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact hwc

/-! ### κ-small products of κ-compact left fibrations -/

set_option backward.isDefEq.respectTransparency false in
/-- A κ-small product in `Over C` of κ-compact left fibrations is κ-compact. -/
theorem IsKappaCompactLeftFibration.pi {I : Type u} {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (hI : HasCardinalLT I κ)
    (P : I → Over C) (hP : ∀ i, IsKappaCompactLeftFibration.{u, v, w} κ (P i)) :
    IsKappaCompactLeftFibration.{u, v, w} κ (∏ᶜ P) := by
  have hPl (i : I) : leftFibrations (P i).hom := (hP i).2.1
  have hProd : leftFibrations (∏ᶜ P).hom := leftFibrations_productInSlice P hPl
  refine (isKappaCompactLeftFibration_iff_geometric hProd).2 ⟨hC, fun {K} _ hK c hc ↦ ?_⟩
  obtain ⟨τ, hτ, hIτ, hτκ⟩ := exists_ambient_product_bound hC.isRegular hI
  have hKτ : IsKappaFiltered K τ := by
    have hLift : IsKappaFiltered K (Cardinal.lift.{u} κ) := (isKappaFiltered_lift_iff K κ).2 hK
    exact (isKappaFiltered_lift_iff K τ).1 (hLift.of_le hτ.lift hτκ)
  let : Fact τ.IsRegular := ⟨hτ⟩
  obtain ⟨J, _, i, b, hi⟩ := exists_cofinal_filteredPoset hKτ
  let : IsCardinalFiltered J τ := isCardinalFiltered_of_poset_condition b
  let d := simplicialRightConeFunctor.map i ≫ c
  let Q := fun j ↦ (Over.pullback d).obj (P j)
  have hQl (j : I) : leftFibrations (Q j).hom := leftFibrations_pullbackObject d (P j) (hPl j)
  have hQg (j : I) : restrictionGeometric (simplicialRightConeDiagram.app (nerve J)) (Q j) :=
    (restrictionGeometric_reindex_iff hi (P j) (hPl j) c).2
      (((isKappaCompactLeftFibration_iff_geometric (hPl j)).1 (hP j)).2 hK c hc)
  have hpg := geometric_restrict_productInSlice_ordinaryCone hIτ Q hQl hQg
  let : (Over.pullback d).IsRightAdjoint := (Over.mapPullbackAdj d).isRightAdjoint
  let e : (Over.pullback d).obj (∏ᶜ P) ≅ ∏ᶜ Q := PreservesProduct.iso (Over.pullback d) P
  have hz := LeftFibrationCovariantZigzag.of_iso e (leftFibrations_productInSlice Q hQl)
  have hd : restrictionGeometric (simplicialRightConeDiagram.app (nerve J))
      ((Over.pullback d).obj (∏ᶜ P)) :=
    (hz.geometric_restriction_iff (simplicialRightConeDiagram.app (nerve J))).2 hpg
  exact (restrictionGeometric_reindex_iff hi (∏ᶜ P) hProd c).1 hd

end

end

end HigherToposTheory
