module

public import HigherToposTheory.Chapter7.CompactArrowCommaExponential
import HigherToposTheory.Chapter7.CompactArrowCommaCounitTransport
import HigherToposTheory.Chapter5.PresheafRecognition
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
public import HigherToposTheory.Chapter4.RepresentableRightFibrations
public import HigherToposTheory.Chapter5.SiftedColimitProducts
public import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
public import HigherToposTheory.Chapter6.ProductDiagramLegs
public import HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
public import HigherToposTheory.Chapter6.UniversalArrows
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
public import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
import HigherToposTheory.Chapter5.IdempotentCompletionSlice
import all HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.RelativeHomotopyOriginalSlices
import all HigherToposTheory.Chapter6.UniversalArrows
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import all HigherToposTheory.Chapter7.CompactArrowPointComma
import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.KanFiberEquivalence

/-!
# Fixed-endpoint spaces of the compact comma

The fibre of the arrow core over a pair of compact comma objects is the
cylinder mapping space. The identification preserves the arrow itself.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private def coreIsoOfKan (X : SSet.{v}) [X.KanComplex] :
    (equivalenceCore X : SSet.{v}) ≅ X where
  hom := (equivalenceCore X).ι
  inv := (equivalenceCoreLiftEquiv X X).symm (𝟙 X)
  inv_hom_id := (equivalenceCoreLiftEquiv X X).apply_symm_apply _
  hom_inv_id := by
    apply (cancel_mono (equivalenceCore X).ι).1
    rw [Category.assoc, show (equivalenceCoreLiftEquiv X X).symm (𝟙 X) ≫
      (equivalenceCore X).ι = 𝟙 X from (equivalenceCoreLiftEquiv X X).apply_symm_apply _]
    simp

private abbrev endpointPoint {X : SSet.{v}} (x y : X _⦋0⦌) :
    (Δ[0] : SSet.{v}) ⟶ X ⊗ X := SSet.const (x, y)

private def endpointCorePoint {X : SSet.{v}} (x y : X _⦋0⦌) :
    (Δ[0] : SSet.{v}) ⟶ (equivalenceCore (X ⊗ X) : SSet.{v}) :=
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  (equivalenceCoreLiftEquiv _ _).symm (endpointPoint x y)

private theorem endpointCorePoint_ι {X : SSet.{v}} (x y : X _⦋0⦌) :
    endpointCorePoint x y ≫ (equivalenceCore (X ⊗ X)).ι = endpointPoint x y :=
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  (equivalenceCoreLiftEquiv _ _).apply_symm_apply _

private theorem coreEndpointPullback {X : SSet.{v}} [X.Quasicategory]
    (x y : X _⦋0⦌) :
    IsPullback
      (equivalenceCoreMap (pullback.fst (arrowEndpoints X) (endpointPoint x y)))
      (equivalenceCoreMap (pullback.snd (arrowEndpoints X) (endpointPoint x y)))
      (equivalenceCoreMap (arrowEndpoints X))
      (equivalenceCoreMap (endpointPoint x y)) := by
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let : (X ⊗ X).Quasicategory := quasicategory_tensorSquare X
  exact (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
    (IsPullback.of_hasPullback (arrowEndpoints X) (endpointPoint x y)).flip
    (quasicategoryIsofibrations_arrowEndpoints X)).flip

set_option backward.isDefEq.respectTransparency false in
private theorem fixedEndpointCorePullback {X : SSet.{v}} [X.Quasicategory]
    (x y : X _⦋0⦌) :
    let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
    IsPullback
      ((coreIsoOfKan (cylinderMappingFiber x y)).inv ≫
        equivalenceCoreMap (pullback.fst (arrowEndpoints X) (endpointPoint x y)))
      (pullback.snd (arrowEndpoints X) (endpointPoint x y))
      (equivalenceCoreMap (arrowEndpoints X))
      (endpointCorePoint x y) := by
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  apply (coreEndpointPullback x y).of_iso
    (coreIsoOfKan (cylinderMappingFiber x y)) (Iso.refl _)
    (coreIsoOfKan (Δ[0] : SSet.{v})) (Iso.refl _)
  · simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  · exact equivalenceCoreMap_ι _
  · simp
  · simp only [Iso.refl_hom, Category.comp_id]
    rw [← cancel_mono (equivalenceCore (X ⊗ X)).ι, equivalenceCoreMap_ι,
      Category.assoc, endpointCorePoint_ι]
    rfl

/-- The core of the arrow simplicial set with two prescribed endpoints. -/
def fixedEndpointArrowCore {X : SSet.{v}} (x y : X _⦋0⦌) :=
  pullback (equivalenceCoreMap (arrowEndpoints X)) (endpointCorePoint x y)

/-- Forget the endpoint witnesses and keep the original arrow. -/
def fixedEndpointArrowCoreArrow {X : SSet.{v}} (x y : X _⦋0⦌) :
    fixedEndpointArrowCore x y ⟶ (ihom (Δ[1] : SSet.{v})).obj X :=
  pullback.fst _ _ ≫ (equivalenceCore _).ι

set_option backward.isDefEq.respectTransparency false in
private theorem fixedEndpointCorePullback_iso_hom_arrow {X : SSet.{v}} [X.Quasicategory]
    (x y : X _⦋0⦌) :
    (fixedEndpointCorePullback x y).isoPullback.hom ≫ fixedEndpointArrowCoreArrow x y =
      pullback.fst (arrowEndpoints X) (endpointPoint x y) := by
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  change (fixedEndpointCorePullback x y).isoPullback.hom ≫
    pullback.fst (equivalenceCoreMap (arrowEndpoints X)) (endpointCorePoint x y) ≫
    (equivalenceCore _).ι = _
  rw [← Category.assoc, (fixedEndpointCorePullback x y).isoPullback_hom_fst, Category.assoc]
  rw [equivalenceCoreMap_ι, ← Category.assoc]
  exact (coreIsoOfKan (cylinderMappingFiber x y)).inv_hom_id_assoc _

/-- The simultaneous endpoint fibre of the core of the arrow simplicial set
of the strict compact comma at the parameter U. -/
def compactCommaFixedEndpointCore {Y : SSet.{u + 1}} [Y.Quasicategory]
    (F U : Y _⦋0⦌)
    (x y : (pullback (compactArrowPointCommaBase Y F)
      (SSet.const (X := Δ[0]) U)) _⦋0⦌) : SSet.{u + 1} :=
  fixedEndpointArrowCore x y

/-- Forget the core condition and the endpoint witnesses, keeping the same
arrow in the original strict compact comma. -/
def compactCommaFixedEndpointArrow {Y : SSet.{u + 1}} [Y.Quasicategory]
    (F U : Y _⦋0⦌)
    (x y : (pullback (compactArrowPointCommaBase Y F)
      (SSet.const (X := Δ[0]) U)) _⦋0⦌) :
    compactCommaFixedEndpointCore F U x y ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj
        (pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) U)) :=
  fixedEndpointArrowCoreArrow x y

private theorem quasicategory_compactCommaAt {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F U : Y _⦋0⦌) :
    (pullback (compactArrowPointCommaBase Y F)
      (SSet.const (X := Δ[0]) U)).Quasicategory := by
  let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  let p := compactArrowPointCommaBase Y F
  let b : (Δ[0] : SSet.{u + 1}) ⟶ Y := SSet.const U
  let : InnerFibration (pullback.snd p b) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p b)
      (isCartesianFibration_compactArrowPointCommaBase hY F)).innerFibration
  exact quasicategory_of_innerFibration (pullback.snd p b)

/-- The mapping space between the original endpoints is the strict endpoint fibre
of the actual arrow core. -/
def compactCommaFixedEndpointIso {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F U : Y _⦋0⦌)
    (x y : (pullback (compactArrowPointCommaBase Y F)
      (SSet.const (X := Δ[0]) U)) _⦋0⦌) :
    cylinderMappingFiber x y ≅ compactCommaFixedEndpointCore F U x y :=
  let := quasicategory_compactCommaAt hY F U
  (fixedEndpointCorePullback x y).isoPullback

set_option backward.isDefEq.respectTransparency false in
/-- The identification takes the first projection to the same actual arrow. -/
@[reassoc]
theorem compactCommaFixedEndpointIso_hom_arrow {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F U : Y _⦋0⦌)
    (x y : (pullback (compactArrowPointCommaBase Y F)
      (SSet.const (X := Δ[0]) U)) _⦋0⦌) :
    (compactCommaFixedEndpointIso hY F U x y).hom ≫ compactCommaFixedEndpointArrow F U x y =
      pullback.fst (arrowEndpoints _)
        (SSet.const (X := (Δ[0] : SSet.{u + 1})) (x, y)) := by
  let := quasicategory_compactCommaAt hY F U
  exact fixedEndpointCorePullback_iso_hom_arrow x y

/-- Reindexing a fixed-endpoint cylinder carries its original arrow by the
chosen functor between the strict comma fibres. -/
theorem compactCommaFixedEndpointIso_reindex_arrow {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F U V : Y _⦋0⦌)
    (m : pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) U) ⟶
      pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) V))
    (x y : (pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) U)) _⦋0⦌) :
    let x' := m.app (op ⦋0⦌) x
    let y' := m.app (op ⦋0⦌) y
    cylinderMappingFiberMap m x y ≫ (compactCommaFixedEndpointIso hY F V x' y').hom ≫
        compactCommaFixedEndpointArrow F V x' y' =
      (compactCommaFixedEndpointIso hY F U x y).hom ≫
        compactCommaFixedEndpointArrow F U x y ≫ (ihom (Δ[1] : SSet.{u + 1})).map m := by
  intro x' y'
  rw [compactCommaFixedEndpointIso_hom_arrow, compactCommaFixedEndpointIso_hom_arrow_assoc]
  exact cylinderMappingFiberMap_comp_fst m x y

open SliceClassification (sliceOver)

attribute [local instance] quasicategory_simplicialOvercategory
open RelativeHomotopyBoundary (typedSlicePullback)

private theorem exists_adjoints_typedSlicePullback {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {T W : Y _⦋0⦌} (p : Y.Edge T W)
    {g : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm p.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm p.edge) 0)}
    (hg : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm p.edge)).IsAssociatedRight g) :
    ∃ (l : sliceOver T ⟶ sliceOver W) (r : sliceOver T ⟶ sliceOver W),
      IsQuasicategoryLeftAdjoint l (typedSlicePullback p g) ∧
      IsQuasicategoryLeftAdjoint (typedSlicePullback p g) r := by
  let e := SSet.yonedaEquiv.symm p.edge
  obtain ⟨l, hl, _, _⟩ := EtaleSliceFibration.exists_leftAdjoint_slicewiseEquivalence_slicePullback hY e hg
  obtain ⟨φ, hφ, _⟩ := EtaleSliceFibration.exists_etaleGeometricMorphism_slicePullback hY e hg
  have hr : IsQuasicategoryLeftAdjoint g φ.pushforward := hφ ▸ φ.adjunction
  have h₀ : edgeEndpointPoint e 0 = SSet.const T := by
    rw [edgeEndpointPoint_zero, p.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have h₁ : edgeEndpointPoint e 1 = SSet.const W := by
    rw [edgeEndpointPoint_one, p.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have transport {t w : (Δ[0] : SSet.{u + 1}) ⟶ Y}
      (ht : edgeEndpointPoint e 0 = t) (hw : edgeEndpointPoint e 1 = w) :
      let k := eqToHom (congrArg simplicialOvercategory hw.symm) ≫ g ≫
        eqToHom (congrArg simplicialOvercategory ht)
      ∃ (a b : simplicialOvercategory t ⟶ simplicialOvercategory w),
        IsQuasicategoryLeftAdjoint a k ∧ IsQuasicategoryLeftAdjoint k b := by
    subst t
    subst w
    exact ⟨l, φ.pushforward, by simpa using hl, by simpa using hr⟩
  unfold typedSlicePullback
  exact transport h₀ h₁

/-- The internal Hom from the actual arrow a into b in the slice over T,
followed by dependent product along the target projection p. Its
universal arrow represents the right fibration of tests into b on every
simplicial probe in the slice over W. -/
theorem exists_sliceRelativeHomRepresentative
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    {A T W : Y _⦋0⦌} (a : Y.Edge A T) (p : Y.Edge T W) (b : (sliceOver T) _⦋0⦌)
    {ga : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm a.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm a.edge) 0)}
    (ha : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm a.edge)).IsAssociatedRight ga)
    {gp : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm p.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm p.edge) 0)}
    (hp : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm p.edge)).IsAssociatedRight gp) :
    ∃ (postcomposeA dependentProductA : sliceOver A ⟶ sliceOver T)
      (dependentProductP : sliceOver T ⟶ sliceOver W),
      IsQuasicategoryLeftAdjoint postcomposeA (typedSlicePullback a ga) ∧
      IsQuasicategoryLeftAdjoint (typedSlicePullback a ga) dependentProductA ∧
      IsQuasicategoryLeftAdjoint (typedSlicePullback p gp) dependentProductP ∧
      let test := typedSlicePullback p gp ≫ typedSlicePullback a ga ≫ postcomposeA
      let relativeHom := (typedSlicePullback a ga ≫ dependentProductA ≫ dependentProductP).app
        (op ⦋0⦌) b
      let q := arrowsIntoProjection test b
      ∃ (z : (arrowsInto test b) _⦋0⦌),
        IsFinal (arrowsInto test b) z ∧ q.app (op ⦋0⦌) z = relativeHom ∧
        let representative := rightFibrationSliceRepresentative q
          (rightFibrations_arrowsIntoProjection test b) z
        ∀ K : (Over (sliceOver W))ᵒᵖ, HasSimplicialHomotopyInverse
          ((sectionSpacePostcomposeNatTrans _ _ representative.left representative.w).app K) := by
  obtain ⟨l, ra, hl, hra⟩ := exists_adjoints_typedSlicePullback hY a ha
  obtain ⟨_, rp, _, hrp⟩ := exists_adjoints_typedSlicePullback hY p hp
  refine ⟨l, ra, rp, hl, hra, hrp, ?_⟩
  intro test relativeHom q
  have hHom := isQuasicategoryLeftAdjoint_comp _ _ _ _ hra hl
  have hAdj : IsQuasicategoryLeftAdjoint test (typedSlicePullback a ga ≫ ra ≫ rp) := by
    rw [← Category.assoc (typedSlicePullback a ga) ra rp]
    exact isQuasicategoryLeftAdjoint_comp _ _ _ _ hrp hHom
  obtain ⟨ε, hε⟩ := hAdj.exists_isUniversalArrowTo
  let : (arrowsInto test b).Quasicategory := quasicategory_arrowsInto test b
  let z : (arrowsInto test b) _⦋0⦌ := arrowsIntoVertex test (SliceClassification.homEdge ε b)
  have hz : IsFinal (arrowsInto test b) z :=
    (isUniversalArrowTo_iff_isFinal test _).1 (hε b)
  refine ⟨z, hz, arrowsIntoVertex_projection test _, ?_⟩
  let hq := rightFibrations_arrowsIntoProjection test b
  let m := rightFibrationSliceRepresentative q hq z
  have hm := (isFinal_iff_rightFibrationPointwiseEquivalence_sliceRepresentative q hq z).1 hz
  have hSections := ((rightFibrationPointwiseEquivalence_tfae m
    (rightFibrations_leftJoinExtensionsProjection _) hq).out 1 3).1 hm
  exact fun K ↦ (hSections K.unop).2.2

/-- Pull the same degree-zero point back along the two projections of its
product. The projected edges in the original comma have pullback squares of
compact arrows. -/
theorem exists_compactCommaUniversalEndpointPullbacks
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌) (z : compactArrowCommaCore F _⦋0⦌) :
    let q := compactArrowCommaCoreBase F
    let R := q.app (op ⦋0⦌) z
    ∃ c : simplicialLeftCone (binaryProductShape.{u + 1}) ⟶ Y,
      IsLimitDiagram c ∧
      simplicialLeftConeDiagram.app binaryProductShape ≫ c = SSet.const R ∧
      ∀ i : Bool,
        let k := SSet.yonedaEquiv (if i then coprod.inr else coprod.inl :
          (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape)
        let projection := SSet.yonedaEquiv.symm (limitConeLeg c k).edge
        ∃ e : (Δ[1] : SSet.{u + 1}) ⟶ compactArrowCommaCore F,
          stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const z ∧
          e ≫ q = projection ∧
          IsPullbackSquare (MonoidalClosed.uncurry (e ≫
            (cartesianEdgeSubcomplex (compactArrowPointCommaBase Y F)).ι ≫
            compactArrowPointCommaEval Y F)) := by
  intro q R
  obtain ⟨c, hc, hcLim⟩ := exists_binaryProduct_of_admitsFiniteColimits_op hY.admitsFiniteColimits_op (SSet.const R)
  refine ⟨c, hcLim, hc, ?_⟩
  intro i k projection
  have hR : ((simplicialLeftConeDiagram.app binaryProductShape) ≫ c).app (op ⦋0⦌) k = R := by
    rw [hc]
    exact const_app_zero_vertex _ _
  have hLift : SSet.const z ≫ q = stdSimplex.δ (0 : Fin 2) ≫ projection := by
    rw [SSet.const_comp, stdSimplex.δ_comp_yonedaEquiv_symm, Edge.tgt_eq,
      SSet.yonedaEquiv_symm_zero]
    exact congrArg (SSet.const (X := (Δ[0] : SSet.{u + 1}))) hR.symm
  obtain ⟨e, hz, he, _⟩ :=
    (isRightFibration_compactArrowCommaCoreBase hY F).isCartesianFibration.2
      projection (SSet.const z) hLift
  refine ⟨e, hz, he, ?_⟩
  rw [← Category.assoc]
  exact isPullbackSquare_compactArrowPointCommaEval_of_isCartesianEdge hY F
    (isCartesianEdge_comp_cartesianEdgeSubcomplex_ι e)

open SliceClassification (sliceProj)
open scoped SSet.modelCategoryQuillen

private theorem hasSimplicialHomotopyInverse_cylinderMap_of_fullyFaithful
    {X Z : SSet.{v}} [X.Quasicategory] [Z.Quasicategory] (i : X ⟶ Z)
    (hi : SimplicialMap.IsFullyFaithful i) (x y : X _⦋0⦌) :
    HasSimplicialHomotopyInverse (cylinderMappingFiberMap i x y) := by
  let x' := i.app (op ⦋0⦌) x
  let y' := i.app (op ⦋0⦌) y
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  let : (cylinderMappingFiber x' y').KanComplex := cylinderMappingFiber_kanComplex x' y'
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x' y').KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x' y'
  let K := toKanHomotopyCategory
  let s := rightMappingSpaceToCylinderFiber x y
  let t := rightMappingSpaceToCylinderFiber x' y'
  let u := LeanFormalizations.Quasicategories.rightMappingSpaceMap i x y
  let w := cylinderMappingFiberMap i x y
  have hs : IsIso (K.map s) := (isIso_toKanHomotopyCategory_map_iff_of_kan s).2
    (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y)
  have ht : IsIso (K.map t) := (isIso_toKanHomotopyCategory_map_iff_of_kan t).2
    (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x' y')
  have hu : IsIso (K.map u) := (isIso_toKanHomotopyCategory_map_iff_of_kan u).2
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
      i).1 hi x y)
  have hComp : IsIso (K.map s ≫ K.map w) := by
    rw [← Functor.map_comp, rightMappingSpaceToCylinderFiber_naturality i x y,
      Functor.map_comp]
    infer_instance
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan w).1
    (IsIso.of_isIso_comp_left (K.map s) (K.map w))

/-- A comparison of strict two-endpoint cores given by postcomposition
with a fully faithful chart has a simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_fixedEndpointArrowCore_postcompose
    {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (hf : SimplicialMap.IsFullyFaithful f) (x y : X _⦋0⦌)
    (g : fixedEndpointArrowCore x y ⟶ fixedEndpointArrowCore (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))
    (hg : g ≫ fixedEndpointArrowCoreArrow _ _ = fixedEndpointArrowCoreArrow x y ≫ (ihom Δ[1]).map f) :
    HasSimplicialHomotopyInverse g := by
  let x' := f.app (op ⦋0⦌) x
  let y' := f.app (op ⦋0⦌) y
  let I : cylinderMappingFiber x y ≅ fixedEndpointArrowCore x y :=
    (fixedEndpointCorePullback x y).isoPullback
  let J : cylinderMappingFiber x' y' ≅ fixedEndpointArrowCore x' y' :=
    (fixedEndpointCorePullback x' y').isoPullback
  let c := cylinderMappingFiberMap f x y
  have hI : I.hom ≫ fixedEndpointArrowCoreArrow x y =
      pullback.fst (arrowEndpoints X) (endpointPoint x y) :=
    fixedEndpointCorePullback_iso_hom_arrow x y
  have hJ : J.hom ≫ fixedEndpointArrowCoreArrow x' y' =
      pullback.fst (arrowEndpoints Y) (endpointPoint x' y') :=
    fixedEndpointCorePullback_iso_hom_arrow x' y'
  let : Mono (endpointCorePoint x' y') := stdSimplex.isTerminalObj₀.mono_from _
  let : Mono (fixedEndpointArrowCoreArrow x' y') := by
    unfold fixedEndpointArrowCoreArrow
    let : Mono (pullback.fst (equivalenceCoreMap (arrowEndpoints Y)) (endpointCorePoint x' y')) :=
      (IsPullback.of_hasPullback _ _).mono_fst_of_mono
    exact mono_comp (pullback.fst (equivalenceCoreMap (arrowEndpoints Y)) (endpointCorePoint x' y'))
      (equivalenceCore ((ihom (Δ[1] : SSet.{v})).obj Y)).ι
  have h : I.hom ≫ g = c ≫ J.hom := by
    apply (cancel_mono (fixedEndpointArrowCoreArrow x' y')).1
    rw [Category.assoc, hg, ← Category.assoc, hI, Category.assoc, hJ]
    exact (cylinderMappingFiberMap_comp_fst f x y).symm
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  let : (cylinderMappingFiber x' y').KanComplex := cylinderMappingFiber_kanComplex x' y'
  let : Fibration I.inv := (fibration_iff _).2 ((fibrations SSet.{v}).of_isIso _)
  let : Fibration J.inv := (fibration_iff _).2 ((fibrations SSet.{v}).of_isIso _)
  let : (fixedEndpointArrowCore x y).KanComplex := isFibrant_of_fibration I.inv
  let : (fixedEndpointArrowCore x' y').KanComplex := isFibrant_of_fibration J.inv
  exact hasSimplicialHomotopyInverse_of_iso_square c g I.hom J.hom h.symm
    (hasSimplicialHomotopyInverse_cylinderMap_of_fullyFaithful f hf x y)

/-- A single chart comparison at each parameter identifies the mapping
spaces of all pairs of actual compact comma objects with maps in the slice
over the pullback of the fixed target. -/
theorem exists_compactCommaTargetSliceMappingComparison
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (U F : Y _⦋0⦌) (π : GeometricMorphism.{u, u + 1} (sliceOver U) Y)
    (hπ : IsQuasicategoryLeftAdjoint (sliceProj U) π.inverseImage) :
    let C := pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) U)
    let T := π.inverseImage.app (op ⦋0⦌) F
    ∃ j : C ⟶ sliceOver T, SimplicialMap.IsFullyFaithful j ∧
      ∀ x y : C _⦋0⦌, HasSimplicialHomotopyInverse (cylinderMappingFiberMap j x y) := by
  intro C T
  let S := compactSliceSubcategory U
  let p := S.ι ≫ sliceProj U
  let t := sliceProj T
  let q := sliceProj F
  let D := pullback p q
  let : C.Quasicategory := quasicategory_compactCommaAt hY F U
  let : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceOver T).Quasicategory := quasicategory_simplicialOvercategory _
  let : S.toSSet.Quasicategory := by
    unfold S compactSliceSubcategory
    exact fullSubcategory_quasicategory _
  let : InnerFibration t := (isRightFibration_simplicialOvercategoryProjection _).innerFibration
  let : InnerFibration (pullback.fst p q) := by
    apply (innerFibration_iff _).2
    exact innerFibrations.of_isPullback (IsPullback.of_hasPullback p q).flip
      (isRightFibration_simplicialOvercategoryProjection (SSet.const F)).innerFibration.1
  let : D.Quasicategory := quasicategory_of_innerFibration (pullback.fst p q)
  obtain ⟨m, hm⟩ := categoricalEquivalences_compactFiberChartComparison hY F U
  obtain ⟨M, l, r, hl, hr, _⟩ := exists_compactSliceFiberRepresentingSpan U F π hπ
  have hlR : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp l := by
    rw [SSet.rlp_monomorphisms]
    exact hl
  have hrR : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp r := by
    rw [SSet.rlp_monomorphisms]
    exact hr
  let : InnerFibration l :=
    ⟨fun _ _ k hk ↦ hlR k (innerHornInclusions_le_monomorphisms _ hk)⟩
  let : M.Quasicategory := quasicategory_of_innerFibration l
  let : (pullback S.ι t).Quasicategory := by
    let : InnerFibration (pullback.fst S.ι t) :=
      (innerFibration_iff _).2
        (innerFibrations.of_isPullback (IsPullback.of_hasPullback S.ι t).flip
          ((innerFibration_iff t).1 inferInstance))
    exact quasicategory_of_innerFibration (pullback.fst S.ι t)
  have hml := categoricalEquivalences.comp_mem l m (categoricalEquivalence_of_rlp_monomorphisms hlR) hm
  obtain ⟨k, hmk, hkm⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hml
  have hk : categoricalEquivalences k :=
    (categoricalEquivalences_iff_exists_inverse _).2 ⟨l ≫ m, hkm, hmk⟩
  have ff_of_equiv {P Q : SSet.{u + 1}} [P.Quasicategory] [Q.Quasicategory]
      {f : P ⟶ Q} (hf : categoricalEquivalences f) : SimplicialMap.IsFullyFaithful f :=
    ((SimplicialMap.isGeometricEquivalence_iff f).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).2 hf)).1
  let : (pullback t S.ι).Quasicategory := by
    let : InnerFibration (pullback.snd t S.ι) :=
      (innerFibration_iff _).2
        (innerFibrations.of_isPullback (IsPullback.of_hasPullback t S.ι)
          ((innerFibration_iff t).1 inferInstance))
    exact quasicategory_of_innerFibration (pullback.snd t S.ι)
  have hst : SimplicialMap.IsFullyFaithful (pullback.snd S.ι t) := by
    rw [← pullbackSymmetry_hom_comp_fst]
    exact (ff_of_equiv (categoricalEquivalences.of_isIso (pullbackSymmetry S.ι t).hom)).comp
      (isFullyFaithful_pullback_fst_of_innerFibration t S.ι (isFullyFaithful_fullSubcategory_ι _))
  let j := k ≫ r ≫ pullback.snd S.ι t
  have hj : SimplicialMap.IsFullyFaithful j :=
    (ff_of_equiv hk).comp ((ff_of_equiv (categoricalEquivalence_of_rlp_monomorphisms hrR)).comp hst)
  exact ⟨j, hj, hasSimplicialHomotopyInverse_cylinderMap_of_fullyFaithful j hj⟩

open RelativeHomotopyBoundary (pointSliceMapTo pointSliceMapTo_trivialKanFibrations)
open SSet.HomotopyCategory (mk)
open ElementaryToposCartesianClosed (IsProductWithFunctor isCartesianClosed_of_isInfinityTopos)

set_option backward.isDefEq.respectTransparency false in
/-- Once the two chart endpoints are identified with the source of a
counit and the pullback of its target, transpose the counit to a vertex
of the strict original two-endpoint arrow core. Its class is determined
by the counit equation. -/
theorem exists_compactCommaFixedEndpoint_counitLift
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F U : Y _⦋0⦌)
    {Z Z' : SSet.{u + 1}} [Z.Quasicategory] [Z'.Quasicategory]
    {L : Z' ⟶ Z} {R : Z ⟶ Z'}
    (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory R)
    (j : pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) U) ⟶ Z')
    (hj : SimplicialMap.IsFullyFaithful j)
    (x y : (pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) U)) _⦋0⦌)
    {a b : Z _⦋0⦌}
    (i : mk a ≅ (mapHomotopyCategory L).obj (mk (j.app (op ⦋0⦌) x)))
    (k : mk (j.app (op ⦋0⦌) y) ≅ (mapHomotopyCategory R).obj (mk b))
    (ε : Z.Edge a b) :
    let I := compactCommaFixedEndpointIso hY F U x y
    let project (w : (compactCommaFixedEndpointCore F U x y) _⦋0⦌) :=
      cylinderMappingFiberVertexEquiv x y (I.inv.app (op ⦋0⦌) w)
    let evaluate (f : mk x ⟶ mk y) :=
      i.hom ≫ (mapHomotopyCategory L).map ((mapHomotopyCategory j).map f ≫ k.hom) ≫
        adj.counit.app (mk b)
    ∃ w, evaluate (SSet.HomotopyCategory.homMk (project w)) =
        SSet.HomotopyCategory.homMk ε ∧
      ∀ f : mk x ⟶ mk y, evaluate f = SSet.HomotopyCategory.homMk ε ↔
        f = SSet.HomotopyCategory.homMk (project w) := by
  intro I project evaluate
  let : (pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) U)).Quasicategory :=
    quasicategory_compactCommaAt hY F U
  obtain ⟨ff⟩ := hj.ordinary
  let B := mk b
  let A := (mapHomotopyCategory j).obj (mk x)
  let g : (mapHomotopyCategory j).obj (mk x) ⟶ (mapHomotopyCategory j).obj (mk y) :=
    (adj.homEquiv A B) (i.inv ≫ SSet.HomotopyCategory.homMk ε) ≫ k.inv
  let liftClass : mk x ⟶ mk y := ff.preimage g
  obtain ⟨e, he⟩ : ∃ e : Edge x y, SSet.HomotopyCategory.homMk e = liftClass :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom liftClass
  let z := (cylinderMappingFiberVertexEquiv x y).symm e
  let w := I.hom.app (op ⦋0⦌) z
  have wz : I.inv.app (op ⦋0⦌) w = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app I.hom_inv_id (op ⦋0⦌)) z
  have hw : project w = e := by
    change cylinderMappingFiberVertexEquiv x y (I.inv.app (op ⦋0⦌) w) = e
    rw [wz, Equiv.apply_symm_apply]
  have hg : (mapHomotopyCategory j).map (SSet.HomotopyCategory.homMk e) ≫ k.hom =
      (adj.homEquiv A B) (i.inv ≫ SSet.HomotopyCategory.homMk ε) := by
    rw [he]
    change (mapHomotopyCategory j).map (ff.preimage g) ≫ k.hom = _
    rw [ff.map_preimage]
    dsimp only [g]
    rw [Category.assoc, k.inv_hom_id, Category.comp_id]
  have hε : evaluate (SSet.HomotopyCategory.homMk e) = SSet.HomotopyCategory.homMk ε := by
    change i.hom ≫ (mapHomotopyCategory L).map
      ((mapHomotopyCategory j).map (SSet.HomotopyCategory.homMk e) ≫ k.hom) ≫
        adj.counit.app B = _
    have hc := adj.homEquiv_counit A B ((adj.homEquiv A B)
      (i.inv ≫ SSet.HomotopyCategory.homMk ε))
    rw [Equiv.symm_apply_apply] at hc
    exact (congrArg (fun v ↦ i.hom ≫ (mapHomotopyCategory L).map v ≫ adj.counit.app B)
      hg).trans ((congrArg (i.hom ≫ ·) hc.symm).trans (Iso.hom_inv_id_assoc i _))
  refine ⟨w, by rw [hw]; exact hε, fun f ↦ ?_⟩
  rw [hw]
  constructor
  · intro hf
    apply ff.map_injective
    apply (cancel_mono k.hom).1
    rw [hg]
    apply (adj.homEquiv A B).symm.injective
    rw [adj.homEquiv_counit, Equiv.symm_apply_apply]
    exact (Iso.eq_inv_comp i).2 hf
  · rintro rfl
    exact hε

private theorem productWithFinal_iso {X : SSet.{v}} [X.Quasicategory]
    {x t : X _⦋0⦌} {P : X ⟶ X} (hP : IsProductWithFunctor x P) (ht : IsFinal X t) :
    Nonempty (mk (P.app (op ⦋0⦌) t) ≅ mk x) := by
  obtain ⟨g, hg, hPg⟩ := hP
  obtain ⟨s⟩ := nonempty_isTerminal_of_isFinal (hg.isFinal_map ht)
  obtain ⟨s'⟩ := nonempty_isTerminal_of_isFinal (isFinal_overcategoryVertex_id x)
  obtain ⟨i⟩ := hPg.iso_app_zero t
  let j := (mapHomotopyCategory (sliceProj x)).mapIso (s.uniqueUpToIso s')
  exact ⟨i ≪≫ j ≪≫ eqToIso (congrArg mk (simplicialOvercategoryProjection_overcategoryVertex (Edge.id x)))⟩

private theorem exists_test_normalized_at_vertex
    {B X : SSet.{v}} [X.Quasicategory] (G : B ⟶ X) (q : B _⦋0⦌) (x : X _⦋0⦌)
    (h : Nonempty (mk (G.app (op ⦋0⦌) q) ≅ mk x)) :
    ∃ G' : B ⟶ X, AreHomotopic G G' ∧ G'.app (op ⦋0⦌) q = x := by
  obtain ⟨i⟩ := h
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i.hom
  let v : (Δ[0] : SSet.{v}) ⟶ B := SSet.const q
  let : Mono v := stdSimplex.isTerminalObj₀.mono_from v
  have hd : AreHomotopic (v ≫ G) (SSet.const x) := by
    have h' := (areHomotopic_const_of_isIso e
      (show IsIso (SSet.HomotopyCategory.homMk e) from he ▸ Iso.isIso_hom i)).comp_left
        (stdSimplex.δ (0 : Fin 2))
    rw [SSet.comp_const, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
      SSet.yonedaEquiv_symm_zero] at h'
    change AreHomotopic ((SSet.const q : (Δ[0] : SSet.{v}) ⟶ B) ≫ G) (SSet.const x)
    rw [SSet.const_comp]
    exact h'
  obtain ⟨G', hv, hG⟩ := exists_areHomotopic_extension_of_mono v G hd
  have hv' : (SSet.const (X := (Δ[0] : SSet.{v})) q) ≫ G' = SSet.const x := hv
  rw [SSet.const_comp] at hv'
  have heval := congrArg (SSet.yonedaEquiv (X := X)) hv'
  exact ⟨G', hG, by simpa only [SSet.yonedaEquiv_const] using heval⟩

/-- For the two actual endpoints in the strict comma at W, build the Hom
test over W using the actual slice projection of the pulled-back target.
The comparison to the chart retains every endpoint mapping space, and at
the identity probe the test has the first endpoint as its source, so its strict
fibre models the original fixed-endpoint core. -/
theorem exists_compactCommaRelativeHomAt
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F W : Y _⦋0⦌)
    (x y : (pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) W)) _⦋0⦌) :
    let C := pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) W)
    ∃ (π : GeometricMorphism.{u, u + 1} (sliceOver W) Y)
      (_ : IsQuasicategoryLeftAdjoint (sliceProj W) π.inverseImage),
      let t := π.inverseImage.app (op ⦋0⦌) F
      let T := (sliceProj W).app (op ⦋0⦌) t
      let p := overVertexEdgeStruct W t
      ∃ (j : C ⟶ sliceOver T),
        HasSimplicialHomotopyInverse
          ((compactCommaFixedEndpointIso hY F W x y).inv ≫ cylinderMappingFiberMap j x y) ∧
        let a := j.app (op ⦋0⦌) x
        let b := j.app (op ⦋0⦌) y
        ∃ (g : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm p.edge) 1) ⟶
              simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm p.edge) 0))
          (_ : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm p.edge)).IsAssociatedRight g)
          (P E : sliceOver T ⟶ sliceOver T)
          (pushforward : sliceOver T ⟶ sliceOver W),
          IsProductWithFunctor a P ∧ IsQuasicategoryLeftAdjoint P E ∧
          IsQuasicategoryLeftAdjoint (typedSlicePullback p g) pushforward ∧
          let H := (E ≫ pushforward).app (op ⦋0⦌) b
          ∃ test : sliceOver W ⟶ sliceOver T,
            AreHomotopic (typedSlicePullback p g ≫ P) test ∧
            test.app (op ⦋0⦌) (SliceClassification.sliceOne W) = a ∧
            let q := arrowsIntoProjection test b
            Nonempty (toKanHomotopyCategory.obj
                (pullback q (SSet.const (X := Δ[0]) (SliceClassification.sliceOne W))) ≅
              toKanHomotopyCategory.obj (compactCommaFixedEndpointCore F W x y)) ∧
            ∃ (z : (arrowsInto test b) _⦋0⦌),
            IsFinal (arrowsInto test b) z ∧ q.app (op ⦋0⦌) z = H ∧
            RightFibrationSectionEquivalence
              (rightFibrationSliceRepresentative q (rightFibrations_arrowsIntoProjection test b) z) := by
  intro C
  obtain ⟨π, hπ, _⟩ := hY.exists_geometricMorphism_slice W
  refine ⟨π, hπ, ?_⟩
  intro t T p
  obtain ⟨j₀, hj₀, _⟩ := exists_compactCommaTargetSliceMappingComparison hY W F π hπ
  let : C.Quasicategory := quasicategory_compactCommaAt hY F W
  let k : sliceOver t ⟶ sliceOver T := pointSliceMapTo (sliceProj W) rfl
  have hkR : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp k := by
    rw [SSet.rlp_monomorphisms]
    exact pointSliceMapTo_trivialKanFibrations
      (isRightFibration_simplicialOvercategoryProjection (SSet.const W)) rfl
  have hk : SimplicialMap.IsFullyFaithful k :=
    ((SimplicialMap.isGeometricEquivalence_iff k).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences k).2
        (categoricalEquivalence_of_rlp_monomorphisms hkR))).1
  let j := j₀ ≫ k
  let i := compactCommaFixedEndpointIso hY F W x y
  let m := cylinderMappingFiberMap j x y
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  let : (cylinderMappingFiber (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  let : Fibration i.inv := (fibration_iff _).2 ((fibrations SSet.{u + 1}).of_isIso _)
  let : (compactCommaFixedEndpointCore F W x y).KanComplex := isFibrant_of_fibration i.inv
  have hm : HasSimplicialHomotopyInverse m :=
    hasSimplicialHomotopyInverse_cylinderMap_of_fullyFaithful j (hj₀.comp hk) x y
  have hStrict : HasSimplicialHomotopyInverse (i.inv ≫ m) :=
    hasSimplicialHomotopyInverse_of_iso_square m (i.inv ≫ m) i.hom (𝟙 _)
      (by simp only [Category.comp_id, Iso.hom_inv_id_assoc]) hm
  refine ⟨j, hStrict, ?_⟩
  intro a b
  obtain ⟨g, hg⟩ := exists_slicePullbackFunctor (EtaleSliceFibration.isCartesianFibration_targetEval hY)
    (SSet.yonedaEquiv.symm p.edge)
  obtain ⟨_, pushforward, hLeft, hRight⟩ := exists_adjoints_typedSlicePullback hY p hg
  obtain ⟨P, E, hP, hE⟩ :=
    (isCartesianClosed_of_isInfinityTopos (isInfinityTopos_simplicialOvercategory hY T)).2 a
  refine ⟨g, hg, P, E, pushforward, hP, hE, hRight, ?_⟩
  intro H
  let q₀ := SliceClassification.sliceOne W
  have hFinal := hLeft.isFinal_map (isFinal_overcategoryVertex_id W)
  obtain ⟨test, htest, htestId⟩ :=
    exists_test_normalized_at_vertex (typedSlicePullback p g ≫ P) q₀ a (productWithFinal_iso hP hFinal)
  refine ⟨test, htest, htestId, ?_, ?_⟩
  · let K := toKanHomotopyCategory
    let f := arrowsIntoFiberToMap test q₀ b
    let : IsIso f := isIso_arrowsIntoFiberToMap test q₀ b
    let e := asIso f ≪≫ eqToIso (congrArg
      (fun x ↦ LeanFormalizations.Quasicategories.rightMappingSpace x b) htestId)
    let : (LeanFormalizations.Quasicategories.rightMappingSpace a b).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
    let r := rightMappingSpaceToCylinderFiber a b
    let : IsIso (K.map r) := (isIso_toKanHomotopyCategory_map_iff_of_kan r).2
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber a b)
    let : IsIso (K.map (i.inv ≫ m)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hStrict
    exact ⟨K.mapIso e ≪≫ asIso (K.map r) ≪≫ (asIso (K.map (i.inv ≫ m))).symm⟩
  let q := arrowsIntoProjection test b
  have hAdj := (isQuasicategoryLeftAdjoint_comp _ _ _ _ hRight hE).of_areHomotopic_left htest
  obtain ⟨ε, hε⟩ := hAdj.exists_isUniversalArrowTo
  let z : (arrowsInto test b) _⦋0⦌ :=
    arrowsIntoVertex test (SliceClassification.homEdge ε b)
  let : (arrowsInto test b).Quasicategory := quasicategory_arrowsInto test b
  have hz : IsFinal (arrowsInto test b) z := (isUniversalArrowTo_iff_isFinal test _).1 (hε b)
  let hq := rightFibrations_arrowsIntoProjection test b
  let m := rightFibrationSliceRepresentative q hq z
  have hm := (isFinal_iff_rightFibrationPointwiseEquivalence_sliceRepresentative q hq z).1 hz
  exact ⟨z, hz, arrowsIntoVertex_projection test _,
    ((rightFibrationPointwiseEquivalence_tfae m
      (rightFibrations_leftJoinExtensionsProjection _) hq).out 1 3).1 hm⟩

open SSet.HomotopyCategory (homMk)
open SliceClassification (IsHoProduct homEdge)

private theorem relativeHomTestProductProjections
    {C Z : SSet.{v + 1}} [Z.Quasicategory] (hZ : IsInfinityTopos.{v, v + 1} Z)
    (g : C ⟶ Z) (a : Z _⦋0⦌) {P : Z ⟶ Z} {test : C ⟶ Z}
    (hP : IsProductWithFunctor a P) (htest : AreHomotopic test (g ≫ P)) (w : C _⦋0⦌) :
    ∃ (l : mk (test.app (op ⦋0⦌) w) ⟶ mk a)
      (r : mk (test.app (op ⦋0⦌) w) ⟶ mk (g.app (op ⦋0⦌) w)),
      Nonempty (IsLimit (BinaryFan.mk l r)) := by
  obtain ⟨G, hG, hPG⟩ := hP
  obtain ⟨ε, hε, _⟩ := exists_cartesianTargetCounitSection hZ a G hG
  let z := g.app (op ⦋0⦌) w
  let p := homMk (overVertexEdgeStruct a (G.app (op ⦋0⦌) z))
  let q := homMk (homEdge ε z)
  have hpq : IsHoProduct p q := (hε z).2
  have hT : AreHomotopic test (g ≫ (G ≫ sliceProj a)) := htest.trans (hPG.comp_left g)
  obtain ⟨i⟩ := hT.nonempty_iso_app w
  let l := i.hom ≫ p
  let r := i.hom ≫ q
  have hProd : IsHoProduct l r := by
    intro v
    constructor
    · intro e f h
      apply (cancel_mono i.hom).1
      apply (hpq v).1
      simpa only [l, r, Category.assoc] using h
    · rintro ⟨f, h⟩
      obtain ⟨k, hk⟩ := (hpq v).2 (f, h)
      exact ⟨k ≫ i.inv, by simpa only [l, r, Category.assoc, Iso.inv_hom_id_assoc] using hk⟩
  choose k hk using fun b : BinaryFan (mk a) (mk z) ↦
    (hProd (HomotopyCategory.objEquiv b.pt)).2 (b.fst, b.snd)
  refine ⟨l, r, ⟨BinaryFan.isLimitMk k (fun b ↦ congrArg Prod.fst (hk b))
    (fun b ↦ congrArg Prod.snd (hk b)) ?_⟩⟩
  intro b m hm hn
  exact (hProd (HomotopyCategory.objEquiv b.pt)).1
    (Prod.ext (hm.trans (congrArg Prod.fst (hk b)).symm)
      (hn.trans (congrArg Prod.snd (hk b)).symm))

/-- Identify the actual product at a probe with the value of the native
test functor. The comparison retains both projections, using the
specified identification of the probe factor. -/
theorem exists_nativeTestIso_of_product
    {C Z : SSet.{v + 1}} [Z.Quasicategory] (hZ : IsInfinityTopos.{v, v + 1} Z)
    (g : C ⟶ Z) (a : Z _⦋0⦌) {P : Z ⟶ Z} {test : C ⟶ Z}
    (hP : IsProductWithFunctor a P) (htest : AreHomotopic test (g ≫ P)) (w : C _⦋0⦌)
    {d k : Z _⦋0⦌} (l : mk d ⟶ mk a) (r : mk d ⟶ mk k)
    (hd : IsLimit (BinaryFan.mk l r)) (b : mk k ≅ mk (g.app (op ⦋0⦌) w)) :
    ∃ (l' : mk (test.app (op ⦋0⦌) w) ⟶ mk a)
      (r' : mk (test.app (op ⦋0⦌) w) ⟶ mk (g.app (op ⦋0⦌) w))
      (i : mk d ≅ mk (test.app (op ⦋0⦌) w)),
      Nonempty (IsLimit (BinaryFan.mk l' r')) ∧ i.hom ≫ l' = l ∧ i.hom ≫ r' = r ≫ b.hom := by
  obtain ⟨l', r', ⟨h⟩⟩ := relativeHomTestProductProjections hZ g a hP htest w
  let hd' := BinaryFan.isLimitCompRightIso (BinaryFan.mk l r) b.hom hd
  let i := hd'.conePointUniqueUpToIso h
  exact ⟨l', r', i, ⟨h⟩,
    hd'.conePointUniqueUpToIso_hom_comp h ⟨WalkingPair.left⟩,
    hd'.conePointUniqueUpToIso_hom_comp h ⟨WalkingPair.right⟩⟩


end

end HigherToposTheory
