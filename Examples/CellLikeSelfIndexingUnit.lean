module

public import Examples.CellLikeArbitraryBaseConverse
public import HigherToposTheory.Chapter7.CellLikeSelfIndexingUnit

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.RightMappingComparisonSquare
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import LeanFormalizations.Quasicategories.FinalObjects

/-!
# Unit reindexing for the Sierpiński projection

The transition uses a map from the constant three-point sheaf to the constant two-point
sheaf over the nonhypercomplete pseudosphere. Both slices are over nonterminal objects.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.CellLikeSelfIndexingUnit HigherToposTheory.CellLikeToposFibres
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.CellLikeSliceShapeEquivalence HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.CellLikeShapeEquivalence (sheafGlobalSectionsGeometricMorphism)
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.CellLikeSelfIndexingUnit

open HigherToposTheory.Examples.CellLikeArbitraryBaseConverse
  (BaseSpace projGeometricMorphism isToposCellLike_proj isProperGeometricMorphism_proj
    isIso_unit_etale_locally_constant_nonterminal_charts_baseSpace)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The sheaf topos on the infinite pseudosphere. -/
abbrev baseTopos : SSet.{1} := sheavesOfSpace BaseSpace spaces.{0}

/-- The two-point constant sheaf used as the target of the transition. -/
abbrev twoPointChart : baseTopos _⦋0⦌ :=
  (sheafGlobalSectionsGeometricMorphism BaseSpace).inverseImage.app (op ⦋0⦌)
    (spaces.ofKan (discreteKan Bool))

/-- The three-point constant sheaf used as the source of the transition. -/
abbrev threePointChart : baseTopos _⦋0⦌ :=
  (sheafGlobalSectionsGeometricMorphism BaseSpace).inverseImage.app (op ⦋0⦌)
    (spaces.ofKan (discreteKan (Fin 3)))

private theorem nonterminal_chart_transition :
    ¬ IsFinal baseTopos twoPointChart ∧ ¬ IsFinal baseTopos threePointChart ∧
      ∃ f : Edge threePointChart twoPointChart, ¬ IsIso (homMk f) := by
  let p := projGeometricMorphism
  let : baseTopos.Quasicategory := p.leftExact.1
  let := p.leftExact.2.1
  obtain ⟨adj⟩ := p.adjunction.nonempty_adjunction
  obtain ⟨hU, hV, _⟩ := isIso_unit_etale_locally_constant_nonterminal_charts_baseSpace adj
  let q₀ := sheafGlobalSectionsGeometricMorphism BaseSpace
  let t : baseTopos _⦋0⦌ := q₀.inverseImage.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{0})
  have ht : IsFinal baseTopos t := q₀.leftExact.isFinal_image isFinal_onePointSpace
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  let s : Edge t twoPointChart := (spacesEdge (discreteKanPoint true)).map q₀.inverseImage
  obtain ⟨f, hF⟩ := exists_edge_of_homotopyCategory_hom
    (ht'.from (HomotopyCategory.mk threePointChart) ≫ homMk s)
  refine ⟨hU, hV, f, ?_⟩
  intro hf
  let r := inv (homMk f) ≫ ht'.from (HomotopyCategory.mk threePointChart)
  have hrs : r ≫ homMk s = 𝟙 _ := by
    dsimp only [r]
    rw [Category.assoc, ← hF, IsIso.inv_hom_id]
  exact hU (isFinal_of_nonempty_iso ht ⟨⟨homMk s, r, ht'.hom_ext _ _, hrs⟩⟩)

/-- The map from the three-point chart to the two-point chart is chosen through the
true section. Reindexing the native units for the Sierpiński projection along this map
gives an isomorphism of endofunctor values that respects the units. -/
theorem exists_native_sliceUnit_comparison_nonterminal_charts :
    ¬ IsFinal baseTopos twoPointChart ∧ ¬ IsFinal baseTopos threePointChart ∧
    ∃ f : Edge threePointChart twoPointChart, ¬ IsIso (homMk f) ∧
      let p := projGeometricMorphism
      let Q := mapHomotopyCategory (slicePullbackMorphism p.targetTopos f).inverseImage
      let TU := mapHomotopyCategory (sliceGeometricMorphism p twoPointChart).inverseImage ⋙
        mapHomotopyCategory (sliceGeometricMorphism p twoPointChart).pushforward
      let TV := mapHomotopyCategory (sliceGeometricMorphism p threePointChart).inverseImage ⋙
        mapHomotopyCategory (sliceGeometricMorphism p threePointChart).pushforward
      ∃ β : TU ⋙ Q ≅ Q ⋙ TV, ∀ F,
        Q.map ((sliceUnitAdjunction p twoPointChart).unit.app F) ≫ β.hom.app F =
          (sliceUnitAdjunction p threePointChart).unit.app (Q.obj F) := by
  obtain ⟨hU, hV, f, hf⟩ := nonterminal_chart_transition
  refine ⟨hU, hV, f, hf, ?_⟩
  let p := projGeometricMorphism
  let : baseTopos.Quasicategory := p.leftExact.1
  let := p.leftExact.2.1
  let Q := mapHomotopyCategory (slicePullbackMorphism p.targetTopos f).inverseImage
  have hFull : SimplicialMap.IsFullyFaithful p.inverseImage := isToposCellLike_proj.2
  have hUnit (W : baseTopos _⦋0⦌) : IsIso (sliceUnitAdjunction p W).unit := by
    let pW := sliceGeometricMorphism p W
    let : (sliceOver W).Quasicategory := quasicategory_simplicialOvercategory _
    let : (sliceOver (p.inverseImage.app (op ⦋0⦌) W)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have hSliceFull : SimplicialMap.IsFullyFaithful pW.inverseImage := by
      change SimplicialMap.IsFullyFaithful (sliceGeometricMorphism p W).inverseImage
      rw [sliceGeometricMorphism_inverseImage]
      exact isFullyFaithful_sliceInverseImage_of_isFullyFaithful p W hFull
    have := (pW.adjunction.isFullyFaithful_iff_isIso_unit (sliceUnitAdjunction p W)).1 hSliceFull
    exact NatIso.isIso_of_isIso_app _
  have := hUnit twoPointChart
  have := hUnit threePointChart
  let β := Functor.isoWhiskerRight (asIso (sliceUnitAdjunction p twoPointChart).unit).symm Q ≪≫
    Q.leftUnitor ≪≫ Q.rightUnitor.symm ≪≫
    Functor.isoWhiskerLeft Q (asIso (sliceUnitAdjunction p threePointChart).unit)
  refine ⟨β, fun F ↦ ?_⟩
  have hβ : β.hom.app F = Q.map ((asIso (sliceUnitAdjunction p twoPointChart).unit).inv.app F) ≫
      (sliceUnitAdjunction p threePointChart).unit.app (Q.obj F) := by
    simp [β]
  rw [hβ, ← Category.assoc]
  have hInv : (sliceUnitAdjunction p twoPointChart).unit.app F ≫
      (asIso (sliceUnitAdjunction p twoPointChart).unit).inv.app F = 𝟙 _ :=
    (asIso (sliceUnitAdjunction p twoPointChart).unit).hom_inv_id_app F
  exact (congrArg (fun m ↦ m ≫ (sliceUnitAdjunction p threePointChart).unit.app (Q.obj F))
    ((Q.map_comp _ _).symm.trans (congrArg Q.map hInv))).trans
    (by rw [Q.map_id, Category.id_comp])

/-- On the same transition between nonterminal charts, the proper base-change
mate intertwines the units of the two actual topos fiber products. -/
theorem exists_proper_baseChange_unit_nonterminal_charts :
    ∃ (f : Edge threePointChart twoPointChart) (_ : ¬ IsIso (homMk f))
      (XU XV : SSet.{1})
      (pU : GeometricMorphism.{0, 1} XU (sliceOver twoPointChart))
      (pV : GeometricMorphism.{0, 1} XV (sliceOver threePointChart))
      (adjU : mapHomotopyCategory pU.inverseImage ⊣ mapHomotopyCategory pU.pushforward)
      (adjV : mapHomotopyCategory pV.inverseImage ⊣ mapHomotopyCategory pV.pushforward),
      let Q := mapHomotopyCategory (slicePullbackMorphism projGeometricMorphism.targetTopos f).inverseImage
      let TU := mapHomotopyCategory pU.inverseImage ⋙ mapHomotopyCategory pU.pushforward
      let TV := mapHomotopyCategory pV.inverseImage ⋙ mapHomotopyCategory pV.pushforward
      ∃ β : TU ⋙ Q ≅ Q ⋙ TV, ∀ F,
        Q.map (adjU.unit.app F) ≫ β.hom.app F = adjV.unit.app (Q.obj F) := by
  obtain ⟨_, _, f, hf⟩ := nonterminal_chart_transition
  let p := projGeometricMorphism
  obtain ⟨π, _, _⟩ := IsInfinityTopos.exists_geometricMorphism_slice p.targetTopos twoPointChart
  obtain ⟨XU, _, pU, hU⟩ := exists_isToposFiberProduct p π
  let q := (slicePullbackMorphism p.targetTopos f).toGeometricMorphism
  obtain ⟨XV, _, pV, hV⟩ := exists_isToposFiberProduct pU q
  let : XU.Quasicategory := pU.leftExact.2.1
  let : XV.Quasicategory := pV.leftExact.2.1
  let : (sliceOver twoPointChart).Quasicategory := pU.leftExact.1
  let : (sliceOver threePointChart).Quasicategory := pV.leftExact.1
  obtain ⟨adjU⟩ := pU.adjunction.nonempty_adjunction
  obtain ⟨adjV⟩ := pV.adjunction.nonempty_adjunction
  obtain ⟨σ, hσ, _, _, hLeft, hRight⟩ := hU
  exact ⟨f, hf, XU, XV, pU, pV, adjU, adjV,
    exists_unitIso_of_isToposFiberProduct
      (isProperGeometricMorphism_of_isPullbackSquare σ hσ hLeft hRight isProperGeometricMorphism_proj)
      hV adjU adjV⟩

end

end HigherToposTheory.Examples.CellLikeSelfIndexingUnit
