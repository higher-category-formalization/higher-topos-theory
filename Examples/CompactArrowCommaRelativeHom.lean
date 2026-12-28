module

public import Examples.CompactArrowPointComma
public import HigherToposTheory.Chapter7.CompactArrowCommaCounitTransport
public import HigherToposTheory.Chapter7.CompactArrowCommaTargetChart
public import HigherToposTheory.Chapter7.CompactArrowCommaRelativeHom
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
import all Examples.CompactArrowPointComma
import Examples.CartesianCotensorRestriction
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter7.ProperGeometricMorphisms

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
open HigherToposTheory.SliceClassification (sliceOver sliceProj)
open SSet.HomotopyCategory (mk homMk)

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
      test.app (op ⦋0⦌) (SliceClassification.sliceOne V) = j.app (op ⦋0⦌) x := by
  intro C
  obtain ⟨z, hMove, _⟩ := moving_compact_comma_fixedEndpoint
  let x := SSet.yonedaEquiv z
  obtain ⟨_, _, j, hj, _, _, _, _, _, _, _, _, test, _, hIdentity, _, _⟩ :=
    exists_compactCommaRelativeHomAt isInfinityTopos_spaces F V x x
  exact ⟨x, _, j, test,
    by simpa only [SSet.yonedaEquiv_comp, x] using hMove, hj, hIdentity⟩

/-- Transpose an actual slice counit at the compact endpoint obtained
by transport to the empty parameter. Its lift has the identity class
in the original strict comma. -/
theorem moving_compact_comma_counitLift :
    let C := pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) V)
    ∃ (x : C _⦋0⦌) (w : (compactCommaFixedEndpointCore F V x x) _⦋0⦌),
      (compactArrowPointCommaSource Y F).app (op ⦋0⦌)
        ((pullback.fst (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) V)).app (op ⦋0⦌) x) ≠ A ∧
      homMk (cylinderMappingFiberVertexEquiv x x
        ((compactCommaFixedEndpointIso isInfinityTopos_spaces F V x x).inv.app (op ⦋0⦌) w)) = 𝟙 (mk x) := by
  intro C
  obtain ⟨z, hMove, _⟩ := moving_compact_comma_fixedEndpoint
  let x := SSet.yonedaEquiv z
  let : (sliceOver V).Quasicategory := quasicategory_simplicialOvercategory (SSet.const V)
  obtain ⟨π, hπ, _⟩ := isInfinityTopos_spaces.exists_geometricMorphism_slice V
  let T := π.inverseImage.app (op ⦋0⦌) F
  obtain ⟨j, hj, _⟩ := exists_compactCommaTargetSliceMappingComparison isInfinityTopos_spaces V F π hπ
  let a := j.app (op ⦋0⦌) x
  let X := sliceOver T
  let : X.Quasicategory := quasicategory_simplicialOvercategory (SSet.const T)
  obtain ⟨adj⟩ := (ProperGeometricMorphisms.isQuasicategoryLeftAdjoint_id_of_isInfinityTopos
    (isInfinityTopos_simplicialOvercategory
      (isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces V) T)).nonempty_adjunction
  obtain ⟨ε, hε⟩ : ∃ ε : X.Edge a a, homMk ε = adj.counit.app (mk a) :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (adj.counit.app (mk a))
  obtain ⟨w, _, hw⟩ := exists_compactCommaFixedEndpoint_counitLift
    isInfinityTopos_spaces F V (Z := X) (Z' := X) adj j hj x x (a := a) (b := a) (Iso.refl _) (Iso.refl _) ε
  refine ⟨x, w, by simpa only [SSet.yonedaEquiv_comp, x] using hMove, ?_⟩
  symm
  exact (hw (𝟙 (mk x))).1 (by
    dsimp only
    have hjId := (mapHomotopyCategory j).map_id (mk x)
    erw [hjId, Category.id_comp]
    exact (Category.id_comp _).trans hε.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation in the fixed target slice detects the change in the
domain of the compact arrow along the empty-to-point probe. -/
theorem moving_compactCommaArrowToFixedTargetSlice :
    let p := compactArrowPointCommaBase Y F
    ∃ l : (Δ[1] : SSet.{1}) ⟶
        (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p Δ[1])).toSSet,
      l ≫ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p Δ[1])).ι ≫
        leftFibrationCotensorProjection p Δ[1] = baseChange ∧
      let q := compactCommaArrowToFixedTargetSlice isInfinityTopos_spaces F
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ l ≫ q ≫
        (cartesianEdgeSubcomplex (arrowEndpoint (sliceOver F) 1)).ι ≫
        arrowEndpoint (sliceOver F) 1 ≫ sliceProj F) ≠ A := by
  intro p
  obtain ⟨l, hbase, hmove⟩ := moving_terminalCotensorRestriction
  refine ⟨l, hbase, ?_⟩
  dsimp only
  rw [compactCommaArrowToFixedTargetSlice_endpoint_assoc,
    show arrowEndpoint (compactArrowPointComma Y F) 1 =
      evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) (compactArrowPointComma Y F) from rfl]
  have hVertex : (stdSimplex.δ.{1} (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      stdSimplex.obj₀Equiv.symm (1 : Fin 2) := rfl
  simpa only [hVertex, ← SSet.yonedaEquiv_comp, Category.assoc] using hmove

/-- The coherent product target over the empty-to-point probe is the
actual pullback square of the counit at the fixed three-point target. -/
theorem moving_cartesianTargetCounitSection :
    ∃ (r : Y ⟶ sliceOver F) (σ : Y ⟶ arrowPointComma F),
      σ ≫ arrowPointCommaSlice F = r ∧
      (baseChange ≫ σ ≫ arrowPointCommaEval F) ≫ arrowEndpoint Y 1 = baseChange ∧
      IsCartesianEdge (arrowEndpoint Y 1) (baseChange ≫ σ ≫ arrowPointCommaEval F) := by
  let : (sliceOver F).Quasicategory := quasicategory_simplicialOvercategory (SSet.const F)
  obtain ⟨π, hπ, _⟩ := isInfinityTopos_spaces.exists_geometricMorphism_slice F
  obtain ⟨_, _, σ, _, hs, hbase, hcart⟩ :=
    exists_cartesianTargetCounitSection isInfinityTopos_spaces F π.inverseImage hπ
  refine ⟨π.inverseImage, σ, hs, ?_, (hcart baseChange).2⟩
  change (baseChange ≫ σ ≫ arrowPointCommaEval F) ≫ arrowEndpoint Y 1 = baseChange
  rw [Category.assoc, Category.assoc,
    show arrowPointCommaEval F ≫ arrowEndpoint Y 1 = arrowPointCommaBase F from rfl,
    hbase, Category.comp_id]

open MonoidalClosed
open LeanFormalizations.Quasicategories (curry_arrowEndpoint leftCylinderEndpoint)

/-- The actual compact endpoint changes along the empty-to-point probe.
The chart pullback in the fixed-target slice retains this domain and the
prism still projects to the same base edge. -/
theorem moving_compactEndpointCounitPullbackSquare :
    ∃ (P : (Δ[2] : SSet.{1}) ⊗ Δ[1] ⟶ Y)
      (Q : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ sliceOver F),
      leftCylinderEndpoint 1 Δ[1] ≫ outerSquareInclusion ≫ P = baseChange ∧
      IsPullbackSquare Q ∧
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
        leftCylinderEndpoint 0 Δ[1] ≫ Q ≫ sliceProj F) ≠ A := by
  obtain ⟨e, _, hb, he, _, hmove, _⟩ := moving_cartesian_transport
  let : (sliceOver F).Quasicategory := quasicategory_simplicialOvercategory (SSet.const F)
  obtain ⟨π, hπ, _⟩ := isInfinityTopos_spaces.exists_geometricMorphism_slice F
  obtain ⟨_, _, h⟩ :=
    exists_compactEndpointCounitPullbackSquare isInfinityTopos_spaces F π.inverseImage hπ
  obtain ⟨P, Q, _, houter, _, hQ, hleft, _⟩ := h e he
  refine ⟨P, Q, ?_, hQ, ?_⟩
  · rw [houter, ← curry_arrowEndpoint, curry_uncurry, Category.assoc]
    exact hb
  · rw [← Category.assoc (leftCylinderEndpoint 0 Δ[1]) Q (sliceProj F), hleft,
      ← Category.assoc (stdSimplex.δ (1 : Fin 2)), SSet.yonedaEquiv_comp]
    exact hmove

/-- Base change of the coherent chart along the empty-to-point probe is an
equivalence. The chart of the actual transported compact arrow still has
the changed domain. -/
theorem moving_arrowPointCommaTargetChartEquivalence :
    let Z := sliceOver F
    let p := arrowPointCommaBase F
    ∃ (r : Y ⟶ Z)
      (j : arrowPointComma F ⟶ pullback (arrowEndpoint Z 1) r)
      (hj : j ≫ pullback.snd (arrowEndpoint Z 1) r = p)
      (d : (Δ[1] : SSet.{1}) ⟶ arrowPointComma F),
      d ≫ p = baseChange ∧ categoricalEquivalences (baseChangeMap hj baseChange) ∧
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ d ≫ j ≫
        pullback.fst (arrowEndpoint Z 1) r ≫ arrowEndpoint Z 0 ≫ sliceProj F) ≠ A := by
  intro Z p
  let : Z.Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨π, hπ, _⟩ := isInfinityTopos_spaces.exists_geometricMorphism_slice F
  obtain ⟨_, _, _, j, hj, _, _, _, hsource, _, hchart⟩ :=
    exists_arrowPointCommaTargetChartEquivalence isInfinityTopos_spaces F π.inverseImage hπ
  obtain ⟨e, _, hb, _, _, hmove, _⟩ := moving_cartesian_transport
  let i : compactArrowPointComma Y F ⟶ arrowPointComma F :=
    pullback.lift (compactArrowPointCommaEval Y F) (compactArrowPointCommaSlice Y F)
      (indexedArrowPointCommaEval_arrowEndpoint_zero _ _)
  have hi₀ : i ≫ arrowPointCommaEval F = compactArrowPointCommaEval Y F :=
    pullback.lift_fst _ _ _
  have hi₁ : i ≫ arrowPointCommaSlice F = compactArrowPointCommaSlice Y F :=
    pullback.lift_snd _ _ _
  refine ⟨π.inverseImage, j, hj, e ≫ i, ?_, hchart baseChange, ?_⟩
  · change (e ≫ i) ≫ arrowPointCommaEval F ≫ arrowEndpoint Y 1 = _
    rw [Category.assoc e i, ← Category.assoc i, hi₀]
    exact hb
  · have hsource' : j ≫ pullback.fst (arrowEndpoint Z 1) π.inverseImage ≫ arrowEndpoint Z 0 =
        arrowPointCommaSlice F := hsource
    have hsrc : i ≫ j ≫ pullback.fst (arrowEndpoint Z 1) π.inverseImage ≫ arrowEndpoint Z 0 ≫ sliceProj F =
        compactArrowPointCommaSource Y F := by
      calc
        _ = i ≫ (j ≫ pullback.fst (arrowEndpoint Z 1) π.inverseImage ≫ arrowEndpoint Z 0) ≫
            sliceProj F := by simp only [Category.assoc]
        _ = _ := by rw [hsource', ← Category.assoc i, hi₁]
    simp only [Category.assoc]
    rw [hsrc, ← Category.assoc (stdSimplex.δ (1 : Fin 2)), SSet.yonedaEquiv_comp]
    exact hmove


end

end HigherToposTheory.Examples.CompactArrowPointComma
