module

public import Examples.CellLikeSelfIndexingUnit
import HigherToposTheory.Chapter7.CellLikeSliceUnitFilteredColimits
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
# A growing filtered diagram on a nonterminal chart

The filtered diagram has actual finite discrete values `Fin n`. Its constant
image in the slice over the two-point chart of the Sierpiński projection has
an actual colimit. On that cone the native slice unit is invertible at the
apex by the proper ambient morphism's filtered-colimit comparison.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.CellLikeSelfIndexingUnit HigherToposTheory.CellLikeSliceShapeEquivalence
open HigherToposTheory.SliceClassification HigherToposTheory.EtaleSliceFibration
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory.Examples.CellLikeArbitraryBaseConverse
  (projGeometricMorphism isToposCellLike_proj isProperGeometricMorphism_proj)
open HigherToposTheory.Examples.CellLikeSelfIndexingUnit
  (baseTopos twoPointChart exists_native_sliceUnit_comparison_nonterminal_charts)
open scoped Simplicial

namespace HigherToposTheory.Examples.CellLikeSliceUnitFilteredColimits

noncomputable section

/-- The filtered sequence is indexed by the ordinary natural numbers in the ambient universe. -/
abbrev Index : SSet.{1} := nerve (ULift.{1} ℕ)

private def growing : ULift.{1} ℕ ⥤ Type where
  obj n := Fin n.down
  map h := ↾Fin.castLE (leOfHom h : _)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The actual diagram of growing finite discrete spaces. -/
def diagram : Index ⟶ spaces.{0} := discreteSpacesDiagram growing

private instance smallIndex : FunctorToTypes.Small.{0} Index := small_nerve_uliftNat

private theorem filteredIndex : IsKappaFiltered Index Cardinal.aleph0.{0} := by
  let : CategoryTheory.IsFiltered (ULift.{1} ℕ) :=
    { nonempty := ⟨⟨0⟩⟩
      cocone_objs := fun a b ↦ ⟨⟨max a.down b.down⟩,
        homOfLE (le_max_left a.down b.down), homOfLE (le_max_right a.down b.down), trivial⟩
      cocone_maps := fun _ b _ _ ↦ ⟨b, 𝟙 b, Subsingleton.elim _ _⟩ }
  refine (isKappaFiltered_lift_iff.{1, 0, 1} Index Cardinal.aleph0.{0}).1 ?_
  rw [Cardinal.lift_aleph0]
  exact isFiltered_nerve_iff_ordinary.2 inferInstance

private theorem diagram_value (n : ℕ) :
    diagram.app (op ⦋0⦌) (nerveVertex (ULift.up n)) = spaces.ofKan (discreteKan (Fin n)) :=
  discreteSpacesDiagram_vertex growing (ULift.up n)

private theorem diagram_zero_ne_one :
    diagram.app (op ⦋0⦌) (nerveVertex (ULift.up 0)) ≠
      diagram.app (op ⦋0⦌) (nerveVertex (ULift.up 1)) := by
  intro h
  rw [diagram_value, diagram_value] at h
  have hKan := congrArg spaces.vertexEquiv h
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hKan
  have hFin : Fin 0 = Fin 1 := congrArg (fun X : KanCat.{0} ↦ X.obj.obj (op ⦋0⦌)) hKan
  exact Fin.elim0 (cast hFin.symm 0)

set_option maxHeartbeats 1200000 in
/-- Apply the native slice unit comparison to the constant-object image of the actual
unbounded sequence of finite discrete spaces over the original two-point chart. -/
theorem growing_sliceUnit_colimit :
    let p := projGeometricMorphism
    let U := twoPointChart
    ∃ (q : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0})
      (c : simplicialRightCone Index ⟶ sliceOver U),
      ¬ IsFinal baseTopos U ∧
      (∀ n : ℕ, diagram.app (op ⦋0⦌) (nerveVertex (ULift.up n)) =
        spaces.ofKan (discreteKan (Fin n))) ∧
      (diagram.app (op ⦋0⦌) (nerveVertex (ULift.up 0)) ≠
        diagram.app (op ⦋0⦌) (nerveVertex (ULift.up 1))) ∧
      simplicialRightConeDiagram.app Index ≫ c = diagram ≫ q.inverseImage ∧
      IsColimitDiagram c ∧
      IsColimitDiagram (c ≫ (sliceGeometricMorphism p U).inverseImage ≫
        (sliceGeometricMorphism p U).pushforward) ∧
      IsIso ((sliceUnitAdjunction p U).unit.app
        (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex Index)))) := by
  let p := projGeometricMorphism
  let U := twoPointChart
  let pU := sliceGeometricMorphism p U
  obtain ⟨q⟩ := pU.targetTopos.nonempty_geometricMorphism_to_spaces
  obtain ⟨b, hb, hbCol⟩ := exists_colimitDiagram_spaces diagram
  let c := b ≫ q.inverseImage
  have hc := q.adjunction.isColimitDiagram_comp b hbCol
  let : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceOver (p.inverseImage.app (op ⦋0⦌) U)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hFull : SimplicialMap.IsFullyFaithful pU.inverseImage := by
    change SimplicialMap.IsFullyFaithful (sliceGeometricMorphism p U).inverseImage
    rw [sliceGeometricMorphism_inverseImage]
    exact isFullyFaithful_sliceInverseImage_of_isFullyFaithful p U isToposCellLike_proj.2
  have hVert := (pU.adjunction.isFullyFaithful_iff_isIso_unit (sliceUnitAdjunction p U)).1 hFull
  refine ⟨q, c, exists_native_sliceUnit_comparison_nonterminal_charts.1, diagram_value,
    diagram_zero_ne_one, ?_, hc, ?_, ?_⟩
  · change simplicialRightConeDiagram.app Index ≫ b ≫ q.inverseImage = _
    rw [← Category.assoc, hb]
  · have hPush := preservesColimitsOfShape_slicePushforward_of_isProper p isProperGeometricMorphism_proj U
      filteredIndex _ (pU.adjunction.isColimitDiagram_comp c hc)
    exact Category.assoc c pU.inverseImage pU.pushforward ▸ hPush
  · exact isIso_sliceUnit_of_filtered_colimit_of_isProper p isProperGeometricMorphism_proj U
      filteredIndex c hc (fun _ ↦ hVert _)

end

end HigherToposTheory.Examples.CellLikeSliceUnitFilteredColimits
