module

public import Examples.CompactArrowPointComma
public import HigherToposTheory.Chapter7.CompactArrowCommaRelativeHom
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
import all Examples.CompactArrowPointComma
import HigherToposTheory.Chapter6.EtaleSliceFibration

/-! The fixed-endpoint identification retains the arrow at the transported
compact comma object along the empty-to-point map in spaces. -/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactArrowPointComma

noncomputable section

/-- Move the compact comma object to the empty parameter, then compare the
identity arrow at that actual object in the two fixed-endpoint models. -/
theorem moving_compact_comma_fixedEndpoint :
    ∃ (z : (Δ[0] : SSet.{1}) ⟶
        pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) V)),
      (compactArrowPointCommaSource Y F).app (op ⦋0⦌)
        (SSet.yonedaEquiv (z ≫ pullback.fst _ _)) ≠ A ∧
      let x := SSet.yonedaEquiv z
      let i := (cylinderMappingFiberVertexEquiv x x).symm (Edge.id x)
      let w := (compactCommaFixedEndpointIso isInfinityTopos_spaces F V x x).hom.app (op ⦋0⦌) i
      (compactCommaFixedEndpointArrow F V x x).app (op ⦋0⦌) w =
        (pullback.fst (arrowEndpoints _)
          (SSet.const (X := (Δ[0] : SSet.{1})) (x, x))).app (op ⦋0⦌) i := by
  obtain ⟨e, _, he, _, _, hMove, _⟩ := moving_cartesian_transport
  let e₀ := stdSimplex.δ (1 : Fin 2) ≫ e
  have h₀ : e₀ ≫ compactArrowPointCommaBase Y F = SSet.const V := by
    change (stdSimplex.δ (1 : Fin 2) ≫ e) ≫ _ = _
    rw [Category.assoc, he, baseChange, stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq,
      SSet.yonedaEquiv_symm_zero]
    rfl
  let z := pullback.lift e₀ (𝟙 (Δ[0] : SSet.{1}))
    (h₀.trans (Category.id_comp _).symm)
  refine ⟨z, ?_, ?_⟩
  · rw [show z ≫ pullback.fst _ _ = e₀ from pullback.lift_fst _ _ _]
    exact hMove
  · intro x i w
    exact ConcreteCategory.congr_hom
      (congr_app (compactCommaFixedEndpointIso_hom_arrow isInfinityTopos_spaces F V x x)
        (op ⦋0⦌)) i

open HigherToposTheory.RelativeHomotopyBoundary (typedSlicePullback)
open HigherToposTheory.SliceClassification (sliceOver)

/-- The native Hom test along the actual map from four points to the point
is represented at the probe given by that same map into the point. -/
theorem moving_slice_relativeHom :
    let p := arrow
    let a : Y.Edge A A := Edge.id A
    let b := overcategoryVertex a
    ∃ (ga : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm a.edge) 1) ⟶
        simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm a.edge) 0))
      (_ : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm a.edge)).IsAssociatedRight ga)
      (gp : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm p.edge) 1) ⟶
        simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm p.edge) 0))
      (_ : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm p.edge)).IsAssociatedRight gp)
      (l : sliceOver A ⟶ sliceOver A),
      let test := typedSlicePullback p gp ≫ typedSlicePullback a ga ≫ l
      let q := arrowsIntoProjection test b
      ∃ (hq : rightFibrations q) (z : (arrowsInto test b) _⦋0⦌),
        IsFinal (arrowsInto test b) z ∧
        let m := rightFibrationSliceRepresentative q hq z
        HasSimplicialHomotopyInverse
          ((sectionSpacePostcomposeNatTrans _ _ m.left m.w).app
            (op (Over.mk (SSet.const (X := Δ[0]) (overcategoryVertex p))))) := by
  intro p a b
  have hCart := EtaleSliceFibration.isCartesianFibration_targetEval isInfinityTopos_spaces
  obtain ⟨ga, ha⟩ := exists_slicePullbackFunctor hCart (SSet.yonedaEquiv.symm a.edge)
  obtain ⟨gp, hp⟩ := exists_slicePullbackFunctor hCart (SSet.yonedaEquiv.symm p.edge)
  obtain ⟨l, _, _, _, _, _, z, hz, _, hNat⟩ :=
    exists_sliceRelativeHomRepresentative isInfinityTopos_spaces a p b ha hp
  let : (sliceOver A).Quasicategory := quasicategory_simplicialOvercategory _
  exact ⟨ga, ha, gp, hp, l, rightFibrations_arrowsIntoProjection _ _, z, hz, hNat _⟩


open SSet.HomotopyCategory (mk)

/-- The native Hom attached to the transported compact comma point compares
with its original fixed-endpoint core, and the identity probe recovers
the same source in the actual target slice. -/
theorem moving_compact_comma_relativeHom_at_endpoint :
    let C := pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) V)
    ∃ (x : C _⦋0⦌) (T : Y _⦋0⦌) (j : C ⟶ sliceOver T)
      (test : sliceOver V ⟶ sliceOver T),
      (compactArrowPointCommaSource Y F).app (op ⦋0⦌)
        ((pullback.fst (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) V)).app (op ⦋0⦌) x) ≠ A ∧
      HasSimplicialHomotopyInverse
        ((compactCommaFixedEndpointIso isInfinityTopos_spaces F V x x).inv ≫
          cylinderMappingFiberMap j x x) ∧
      Nonempty (mk (test.app (op ⦋0⦌) (SliceClassification.sliceOne V)) ≅
        mk (j.app (op ⦋0⦌) x)) := by
  intro C
  obtain ⟨z, hMove, _⟩ := moving_compact_comma_fixedEndpoint
  let x := SSet.yonedaEquiv z
  obtain ⟨π, _, j, hj, g, _, P, _, _, _, _, _, hIdentity, _⟩ :=
    exists_compactCommaRelativeHomAt isInfinityTopos_spaces F V x x
  exact ⟨x, _, j, typedSlicePullback _ g ≫ P,
    by simpa only [SSet.yonedaEquiv_comp, x] using hMove, hj, hIdentity⟩

end

end HigherToposTheory.Examples.CompactArrowPointComma
