module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionFibers
public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionKanEdges
public import HigherToposTheory.Chapter4.PointwiseKanExtensionProduct

import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter2.HFinalContractibility
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter4.FatJoinGeneral
import HigherToposTheory.Chapter4.FiberwiseKanExtension
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.JoinExtensions
import LeanFormalizations.Quasicategories.RightConeSeparatedLabels
import LeanFormalizations.Quasicategories.RightMappingSpaceZeroContraction
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter4.PointedSectionSpaces
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan
import all HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionKanEdges

/-!
# Pointwise limit formula and unit transformation for the plus construction

Formalization of the pointwise limit formula in
[HTT Remark 6.2.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=598) and the
natural transformation `𝟙 ⟶ F†` in
[HTT Remark 6.2.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=599)
(April 9, 2017, printed pp. 580–581):

- `isIso_homMk_of_isLimitDiagram_initial` / `isIso_homMk_of_isColimitDiagram_final`: in any limit
  (resp. colimit) cone over a diagram with an initial (resp. final) object, the edge from the cone
  apex to the initial object (resp. from the final object to the cocone apex) is an equivalence.
- `isIso_prismEdge_of_isLeftKan_toTerminal_final`: in any left Kan extension along `K ⟶ T`
  (`T` terminal) where `K` has a final object `x₀`, the cylinder edge at `x₀` is an equivalence.
- `projectionRightExtensionModel`: an explicit right Kan extension model homotopic to
  `CoveringSievePlus.projectionRightExtension J`, equipped with an explicit cylinder counit
  `projectionRightExtensionModel_counit J`.
- `isLeftKan_projectionRightExtensionModel_fiber` (internal, toward **HTT Remark 6.2.2.10**):
  for every `G ∈ P(C⁺)` and `y ∈ Cov(C)`, the fiber restriction of the cylinder of
  `projectionRightExtensionModel J` at `G` over each strict fiber of the opposite indexing map is a
  left Kan extension to the point in `spaces.{u}.op`. The printed limit formula over the sieve is
  not yet stated publicly.
- `isCofinal_plusFiberToOverPullback` (**HTT Remark 6.2.2.10**, cofinality): the inclusion
  `π⁻¹{y} ⟶ C⁺ ×_{Cov(C)} Cov(C)_{/y}` is cofinal.
- `isIso_projectionRightExtensionModel_counit_maxPlusSection` and
  `areHomotopic_projectionRightExtension_maxSection` (**HTT Remark 6.2.2.13**): the counit
  restricted along `s⁺` exhibits `s^* ∘ π_* ≃ (s⁺)^*`.
- `plusUnit`, `plusUnitAt`, `plusUnit_triangle` (**HTT Remark 6.2.2.13**): a natural
  transformation `𝟙 ⟶ CoveringSievePlus.plus J` in `End(presheaves C)` and its factorization
  through the adjunction unit `η_ρ` of `ρ! ⊣ ρ^*`. It depends on a chosen inverse of
  `e^* ∘ π_* ∘ s^* ≃ 𝟙` and is not canonical; the canonical unit is `CoveringSievePlus.plusUnit`,
  whose inverse comes from `CoveringSievePlus.maximalCoverComparison_isIso`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.CoveringSievePlus
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.LeftKanExtension
open HigherToposTheory.FullInclusionKanExtension (terminalSectionSpaceIso)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev U := SSet.uliftFunctor.{u + 1, u}

/-! ### Section 3: Explicit right Kan extension model `projectionRightExtensionModel J`, counit,
and HTT Remarks 6.2.2.10 & 6.2.2.13 -/

private theorem small_op_unit (K : SSet.{u + 1}) [hK : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} K.op := by
  intro d
  let : Small.{u} (K.obj d) := hK d
  exact small_of_injective (SSet.opObjEquiv (X := K) (n := d)).injective

private theorem exists_colimitDiagram_spaces_op_unit {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (b : K ⟶ spaces.{u}.op) :
    ∃ q : simplicialRightCone K ⟶ spaces.{u}.op,
      simplicialRightConeDiagram.app K ≫ q = b ∧ IsColimitDiagram q := by
  let : FunctorToTypes.Small.{u} K.op := small_op_unit K
  let b' : K.op ⟶ spaces.{u} := opFunctor.map b ≫ (opFunctorCompOpFunctorIso.app spaces.{u}).hom
  obtain ⟨q, hq, _, hlim⟩ := exists_limitDiagram_spaces b'
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  let e : K.op.op ≅ K := opFunctorCompOpFunctorIso.app K
  let q' : simplicialRightCone K ⟶ spaces.{u}.op :=
    simplicialRightConeFunctor.map e.inv ≫ oppositeLimitConeDiagram q
  refine ⟨q', ?_, ?_⟩
  · dsimp only [q']
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality,
      Category.assoc, oppositeLimitConeDiagram, simplicialLeftConeOpIso_inv_diagram_assoc,
      ← Functor.map_comp, hq, Functor.map_comp, ← Category.assoc]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  · exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) _).1
      ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hlim)

private theorem exists_small_leftKanFamily_spaces_op {A B : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} A] [FunctorToTypes.Small.{u} B] (δ : A ⟶ B) :
    ∃ (Q : SSet.{u + 1}) (_ : Q.Quasicategory) (_ : FunctorToTypes.Small.{u} Q)
      (p : Q ⟶ Δ[1]) (k : LeftExtensionCylinder δ ⟶ Q),
      innerAnodyneExtensions k ∧ k ≫ p = LeftExtensionCylinder.projection δ ∧
      ∃ l : (ihom A).obj spaces.{u}.op ⟶ zeroFiberLeftKanDiagrams p spaces.{u}.op,
        l ≫ diagramRestriction p spaces.{u}.op k = 𝟙 _ := by
  let L := LeftExtensionCylinder δ
  let : FunctorToTypes.Small.{u} L := small_cylinder_unit δ
  let S := FunctorToTypes.shrink.{u} L
  let e := simplicialShrinkLiftIso L
  let Q₀ := quasicategoryReplacement.obj S
  let Q := U.obj Q₀
  let k : L ⟶ Q := e.inv ≫ U.map (quasicategoryReplacementUnit.app S)
  have hk : innerAnodyneExtensions k :=
    innerAnodyneExtensions.comp_mem _ _ (innerAnodyneExtensions.of_isIso e.inv)
      (innerAnodyneExtensions_ulift (innerAnodyneExtensions_quasicategoryReplacementUnit S))
  let : Q.Quasicategory := (quasicategory_ulift_iff Q₀).2 inferInstance
  let : FunctorToTypes.Small.{u} Q := fun _ ↦ small_ulift _
  let : (Δ[1] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 1
  let sq : CommSq (LeftExtensionCylinder.projection δ) k
      (terminal.from (Δ[1] : SSet.{u + 1})) (terminal.from Q) := ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty k (terminal.from (Δ[1] : SSet.{u + 1})) :=
    hk _ (mem_innerFibrations _)
  let p : Q ⟶ Δ[1] := sq.lift
  have hkp : k ≫ p = LeftExtensionCylinder.projection δ := sq.fac_left
  let D := spaces.{u}.op
  let : D.Quasicategory := quasicategory_op
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hExt : HasPointwiseExtensions (zeroVertices p) (terminal.from D) (terminal.from Q) := by
    intro F hF
    apply (exists_pointwiseRelativeLeftKanExtension_iff (zeroVertices p) F (terminal.from D)
      (terminal.from Q) ((quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance) hF).2
    intro x
    let : FunctorToTypes.Small.{u} (commaLink (zeroVertices p) x) :=
      small_commaLink_unit (zeroVertices p) x
    obtain ⟨q, hq, hcol⟩ := exists_colimitDiagram_spaces_op_unit
      (linkProjection (fullSubcategory Q (zeroVertices p)).ι (SSet.yonedaEquiv.symm x) ≫ F)
    refine ⟨q, hq, terminal.hom_ext _ _, ?_⟩
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
    exact hcol
  let P := zeroVertices p
  let f := terminal.from D
  let G := terminal.from Q
  let X := pointwiseExtensions P f G
  let j := (fullSubcategory Q P).ι
  let r := sectionSpaceRestriction j f G
  let eQ := terminalSectionSpaceIso (D := D) G
  let e₀ := terminalSectionSpaceIso (D := D) (j ≫ G)
  let q := e₀.hom ≫ (pre (sourceComparison k hkp)).app D
  have hp := (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  have hq : trivialKanFibrations q :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso e₀.hom)
      (trivial_of_innerAnodyne_pre (innerAnodyne_sourceComparison k hkp hk))
  have hr : trivialKanFibrations (X.ι ≫ r) := by
    change trivialKanFibrations ((pointwiseExtensions P f G).ι ≫
      sectionSpaceRestriction (fullSubcategory Q P).ι f G)
    rw [← pointwiseRestriction_ι]
    exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pointwiseRestriction P f G hp)
      (trivialKanFibrations.of_isIso (commaColimitDiagramsIso P f G hExt).hom)
  have hm : trivialKanFibrations ((X.ι ≫ r) ≫ q) :=
    trivialKanFibrations.comp_mem _ _ hr hq
  have hrlp : (monomorphisms SSet.{u + 1}).rlp ((X.ι ≫ r) ≫ q) := by
    change SSet.modelCategoryQuillen.I.rlp _ at hm
    rwa [SSet.rlp_monomorphisms]
  obtain ⟨s, _, hs, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hrlp
  let liftPF : (X : SSet.{u + 1}) ⟶ zeroFiberLeftKanDiagrams p D :=
    Subcomplex.lift (X.ι ≫ eQ.hom) (by
      apply range_le_fullSubcategory_of_vertices
      intro z
      let w := X.ι.app (op ⦋0⦌) z
      have hw := (mem_pointwiseExtensions_vertex P f G w).1 z.property
      change IsLeftKanFromZeroFiber p ((functionSpaceVertexEquiv Q D).symm (eQ.hom.app (op ⦋0⦌) w))
      change IsLeftKanFromZeroFiber p ((functionSpaceVertexEquiv Q D).symm
        ((pullback.fst ((ihom Q).map f) (functionSpaceDiagramPoint G)).app (op ⦋0⦌) w))
      rw [← strictSectionVertex_projection f G, Equiv.symm_apply_apply]
      exact (isLeftKanFromZeroFiber_iff_pointwise p _).2 (hw.prefix_eq.symm ▸ hw))
  refine ⟨Q, inferInstance, inferInstance, p, k, hk, hkp, s ≫ liftPF, ?_⟩
  have hcomp : eQ.hom ≫ (pre k).app D ≫ (pre (LeftExtensionCylinder.sourceIn δ)).app D = r ≫ q := by
    change eQ.hom ≫ _ = r ≫ e₀.hom ≫ _
    rw [← NatTrans.comp_app, ← pre_map, ← sourceComparison_ι k hkp, pre_map, NatTrans.comp_app,
      ← Category.assoc, ← FullInclusionKanExtension.terminalSectionSpaceIso_restriction j G,
      Category.assoc]
  unfold diagramRestriction cylinderFamily liftPF
  simp only [Category.assoc]
  change s ≫ (Subcomplex.lift (X.ι ≫ eQ.hom) _ ≫ (fullSubcategory _ _).ι) ≫
    (pre k).app D ≫ (pre (LeftExtensionCylinder.sourceIn δ)).app D = _
  rw [Subcomplex.lift_ι, Category.assoc X.ι, hcomp, ← Category.assoc X.ι]
  rwa [Category.assoc] at hs

/-- Strict isomorphism `U.obj X.op ≅ (U.obj X).op`. -/
private def uliftOpIso (X : SSet.{u}) : U.obj X.op ≅ (U.obj X).op where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ opObjEquiv.symm (ULift.up (opObjEquiv x.down))
      naturality := fun _ _ _ ↦ by ext x; rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ ULift.up (opObjEquiv.symm (opObjEquiv x).down)
      naturality := fun _ _ _ ↦ by ext x; rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x; rfl
  inv_hom_id := by
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x; rfl

/-- Strict isomorphism `(U.obj X.op).op ≅ U.obj X`. -/
private def uliftOpOpIso (X : SSet.{u}) :
    (U.obj X.op).op ≅ U.obj X :=
  SSet.opFunctor.mapIso (uliftOpIso X) ≪≫ opFunctorCompOpFunctorIso.app (U.obj X)

private theorem uliftOpOpIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    opFunctor.map (U.map (opFunctor.map f)) ≫ (uliftOpOpIso Y).hom =
      (uliftOpOpIso X).hom ≫ U.map f := by
  dsimp only [uliftOpOpIso, Iso.trans_hom, Functor.mapIso_hom]
  have h1 : U.map (opFunctor.map f) ≫ (uliftOpIso Y).hom =
      (uliftOpIso X).hom ≫ opFunctor.map (U.map f) := by
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [← Category.assoc, ← Functor.map_comp, h1, Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (opFunctorCompOpFunctorIso.hom.naturality (U.map f))

/-- The indexing map `δ_π : (U.obj (plusSite J).op).op ⟶ (U.obj (covInfinityCat J).op).op`
for the opposite left Kan extension computing `π_*`. -/
private abbrev projectionOpIndexing {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    (U.obj (plusSite J).op).op ⟶ (U.obj (covInfinityCat J).op).op :=
  opFunctor.map (U.map (opFunctor.map (CoveringSievePlus.projection J)))

private theorem isCocartesianFibration_projectionOpIndexing {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    IsCocartesianFibration (projectionOpIndexing J) := by
  have hPb : IsPullback (uliftOpOpIso (plusSite J)).hom (projectionOpIndexing J)
      (U.map (CoveringSievePlus.projection J)) (uliftOpOpIso (covInfinityCat J)).hom :=
    IsPullback.of_horiz_isIso ⟨(uliftOpOpIso_naturality (CoveringSievePlus.projection J)).symm⟩
  exact isCocartesianFibration_of_isPullback hPb
    (isCocartesianFibration_ulift (isCocartesianFibration_sieveProjection J))

/-- Packaged explicit data for the right Kan extension model of `π_*`. -/
private structure ProjectionRightExtData {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) where
  Q : SSet.{u + 1}
  hQ : Q.Quasicategory
  hQsmall : FunctorToTypes.Small.{u} Q
  p : Q ⟶ Δ[1]
  k : LeftExtensionCylinder (projectionOpIndexing J) ⟶ Q
  hi : innerAnodyneExtensions k
  hk : k ≫ p = LeftExtensionCylinder.projection (projectionOpIndexing J)
  l : (ihom (U.obj (plusSite J).op).op).obj spaces.{u}.op ⟶
      zeroFiberLeftKanDiagrams p spaces.{u}.op
  hl : l ≫ diagramRestriction p spaces.{u}.op k = 𝟙 _

private def projectionRightExtData {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) : ProjectionRightExtData J := by
  let : FunctorToTypes.Small.{u} (U.obj (plusSite J).op) := fun _ ↦ small_ulift _
  let : FunctorToTypes.Small.{u} (U.obj (covInfinityCat J).op) := fun _ ↦ small_ulift _
  let : FunctorToTypes.Small.{u} (U.obj (plusSite J).op).op :=
    small_op_unit (U.obj (plusSite J).op)
  let : FunctorToTypes.Small.{u} (U.obj (covInfinityCat J).op).op :=
    small_op_unit (U.obj (covInfinityCat J).op)
  have h := exists_small_leftKanFamily_spaces_op (projectionOpIndexing J)
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.choose_spec⟩

/-- The opposite left Kan extension functor on `(presheaves (plusSite J)).op` computing `π_*`. -/
private def projectionRightExtensionModelOp {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    (ihom (U.obj (plusSite J).op).op).obj spaces.{u}.op ⟶
      (ihom (U.obj (covInfinityCat J).op).op).obj spaces.{u}.op :=
  let d := projectionRightExtData J
  (d.l ≫ cylinderFamily d.p spaces.{u}.op d.k) ≫
    (pre (LeftExtensionCylinder.targetIn (projectionOpIndexing J))).app spaces.{u}.op

/-- An explicit right Kan extension model `π_*^0 : P(C⁺) ⟶ P(Cov(C))` homotopic to
`CoveringSievePlus.projectionRightExtension J`, equipped with a strict cylinder counit. -/
def projectionRightExtensionModel {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    presheaves (plusSite J) ⟶ presheaves (covInfinityCat J) :=
  let eA := functionSpaceOpIso (U.obj (plusSite J).op) spaces.{u}
  let eB := functionSpaceOpIso (U.obj (covInfinityCat J).op) spaces.{u}
  SSet.opEquivalence.fullyFaithfulFunctor.preimage
    (eA.hom ≫ projectionRightExtensionModelOp J ≫ eB.inv)

theorem projectionRightExtensionModel_isRightAdjoint {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    IsQuasicategoryLeftAdjoint (projectionRestriction J) (projectionRightExtensionModel J) := by
  let d := projectionRightExtData J
  let : d.Q.Quasicategory := d.hQ
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  let : (presheaves (plusSite J)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (presheaves (covInfinityCat J)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (presheaves (plusSite J)).op.Quasicategory := quasicategory_op
  let : (presheaves (covInfinityCat J)).op.Quasicategory := quasicategory_op
  let eA := functionSpaceOpIso (U.obj (plusSite J).op) spaces.{u}
  let eB := functionSpaceOpIso (U.obj (covInfinityCat J).op) spaces.{u}
  have hL : IsQuasicategoryLeftAdjoint (projectionRightExtensionModelOp J)
      ((pre (projectionOpIndexing J)).app spaces.{u}.op) :=
    leftKanExtension_isLeftAdjoint d.hi d.hk d.l d.hl
  have hR : opFunctor.map (projectionRightExtensionModel J) ≫ eB.hom =
      eA.hom ≫ projectionRightExtensionModelOp J := by
    change SSet.opEquivalence.functor.map
      (SSet.opEquivalence.fullyFaithfulFunctor.preimage
        (eA.hom ≫ projectionRightExtensionModelOp J ≫ eB.inv)) ≫ eB.hom = _
    rw [SSet.opEquivalence.fullyFaithfulFunctor.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact isQuasicategoryLeftAdjoint_of_op (hL.of_endpointIso eA eB hR.symm
    (functionSpaceOpIso_pre (U.map (opFunctor.map (CoveringSievePlus.projection J)))).symm)

/-- Uniqueness of right adjoints: `projectionRightExtensionModel J` is homotopic to
`CoveringSievePlus.projectionRightExtension J`. -/
theorem projectionRightExtensionModel_areHomotopic {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    AreHomotopic (projectionRightExtensionModel J) (CoveringSievePlus.projectionRightExtension J) := by
  let : (presheaves (plusSite J)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (presheaves (covInfinityCat J)).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact (projectionRightExtensionModel_isRightAdjoint J).areHomotopic_rightAdjoint
    (projectionRightExtension_isRightAdjoint J)

/-- Strict isomorphism `(A ⊗ B).op ≅ A.op ⊗ B.op`. -/
private def opTensorIso_unit (A B : SSet.{u + 1}) : (A ⊗ B).op ≅ A.op ⊗ B.op where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦
        (opObjEquiv.symm (opObjEquiv x).1, opObjEquiv.symm (opObjEquiv x).2)
      naturality := fun _ _ _ ↦ by ext x; rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦
        opObjEquiv.symm (opObjEquiv x.1, opObjEquiv x.2)
      naturality := fun _ _ _ ↦ by ext x; rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x; rfl
  inv_hom_id := by
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x; rfl

/-- The opposite unit homotopy `𝟙 ⟶ R₀_op ≫ π^*_op` arising directly from `LeftExtensionCylinder.prismIn`. -/
private def projectionRightExtensionModelOp_unit {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    SSet.Homotopy (𝟙 ((ihom (U.obj (plusSite J).op).op).obj spaces.{u}.op))
      (projectionRightExtensionModelOp J ≫ (pre (projectionOpIndexing J)).app spaces.{u}.op) := by
  let A := (U.obj (plusSite J).op).op
  let D := spaces.{u}.op
  let X := (ihom A).obj D
  let d := projectionRightExtData J
  let fam : X ⟶ (ihom (A ⊗ (Δ[1] : SSet.{u + 1}))).obj D :=
    (d.l ≫ cylinderFamily d.p D d.k) ≫ (pre (LeftExtensionCylinder.prismIn (projectionOpIndexing J))).app D
  let perm : A ⊗ (X ⊗ (Δ[1] : SSet.{u + 1})) ⟶ (A ⊗ (Δ[1] : SSet.{u + 1})) ⊗ X :=
    lift (lift (fst A _) (snd A _ ≫ snd X Δ[1])) (snd A _ ≫ fst X Δ[1])
  let h : X ⊗ (Δ[1] : SSet.{u + 1}) ⟶ X := curry (perm ≫ uncurry fam)
  refine simplicialHomotopyOfCylinder h ?_ ?_
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
    have h0 : (A ◁ SSet.ι₀) ≫ perm = (SSet.ι₀ ▷ X) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [perm, SSet.ι₀]
        · simp [perm, SSet.ι₀, SSet.comp_const]
      · simp [perm, SSet.ι₀]
    rw [← Category.assoc, h0]
    change (SSet.ι₀ ▷ X) ≫ uncurry ((d.l ≫ cylinderFamily d.p D d.k) ≫
      (pre (LeftExtensionCylinder.prismIn (projectionOpIndexing J))).app D) = _
    rw [uncurry_pre_app, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      ← LeftExtensionCylinder.sourceIn]
    rw [← uncurry_pre_app (LeftExtensionCylinder.sourceIn (projectionOpIndexing J))]
    change uncurry (d.l ≫ diagramRestriction d.p D d.k) = _
    rw [d.hl, uncurry_id_eq_ev]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have h1 : (A ◁ SSet.ι₁) ≫ perm = (SSet.ι₁ ▷ X) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [perm, SSet.ι₁]
        · simp [perm, SSet.ι₁, SSet.comp_const]
      · simp [perm, SSet.ι₁]
    rw [← Category.assoc, h1]
    change (SSet.ι₁ ▷ X) ≫ uncurry ((d.l ≫ cylinderFamily d.p D d.k) ≫
      (pre (LeftExtensionCylinder.prismIn (projectionOpIndexing J))).app D) = _
    rw [uncurry_pre_app, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      LeftExtensionCylinder.timeOne_prismIn, MonoidalCategory.comp_whiskerRight,
      Category.assoc, ← uncurry_pre_app (LeftExtensionCylinder.targetIn (projectionOpIndexing J)),
      ← uncurry_pre_app (projectionOpIndexing J)]
    rfl

/-- Strict cylinder counit `R₀ ≫ π^* ⟶ 𝟙_{P(C⁺)}` obtained by taking the opposite of
`projectionRightExtensionModelOp_unit J`. -/
def projectionRightExtensionModel_counit {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    SSet.Homotopy (projectionRightExtensionModel J ≫ projectionRestriction J)
      (𝟙 (presheaves (plusSite J))) := by
  let A := U.obj (plusSite J).op
  let P := (ihom A).obj spaces.{u}
  let eA := functionSpaceOpIso A spaces.{u}
  let eB := functionSpaceOpIso (U.obj (covInfinityCat J).op) spaces.{u}
  let η := projectionRightExtensionModelOp_unit J
  let ηh : ((ihom A.op).obj spaces.{u}.op) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      (ihom A.op).obj spaces.{u}.op := η.h
  let swapProd : (P ⊗ (Δ[1] : SSet.{u + 1})).op ≅ P.op ⊗ (Δ[1] : SSet.{u + 1}) :=
    opTensorIso_unit P (Δ[1] : SSet.{u + 1}) ≪≫
      ((Iso.refl P.op) ⊗ᵢ (stdSimplex.opIso.{u + 1} ⦋1⦌))
  let hOp : (P ⊗ (Δ[1] : SSet.{u + 1})).op ⟶ P.op :=
    swapProd.hom ≫ (eA.hom ▷ (Δ[1] : SSet.{u + 1})) ≫ ηh ≫ eA.inv
  let ff : SSet.opFunctor.{u + 1}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  let h : presheaves (plusSite J) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ presheaves (plusSite J) :=
    ff.preimage hOp
  have hι₀ : opFunctor.map (SSet.ι₀ (X := P)) ≫ swapProd.hom = SSet.ι₁ (X := P.op) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x; rfl
    · apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
      apply stdSimplex.ext; intro i; rfl
  have hι₁ : opFunctor.map (SSet.ι₁ (X := P)) ≫ swapProd.hom = SSet.ι₀ (X := P.op) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x; rfl
    · apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
      apply stdSimplex.ext; intro i; rfl
  refine simplicialHomotopyOfCylinder h ?_ ?_
  · apply ff.map_injective
    change opFunctor.map (SSet.ι₀ (X := P) ≫ ff.preimage hOp) = _
    rw [Functor.map_comp, ff.map_preimage]
    have hη1 : SSet.ι₁ ≫ ηh =
        projectionRightExtensionModelOp J ≫ (pre (projectionOpIndexing J)).app spaces.{u}.op :=
      η.h₁
    have hR : opFunctor.map (projectionRightExtensionModel J) =
        eA.hom ≫ projectionRightExtensionModelOp J ≫ eB.inv :=
      ff.map_preimage _
    have hπ : opFunctor.map (projectionRestriction J) =
        eB.hom ≫ (pre (projectionOpIndexing J)).app spaces.{u}.op ≫ eA.inv := by
      have h1 := functionSpaceOpIso_pre (D := spaces.{u})
        (U.map (opFunctor.map (CoveringSievePlus.projection J)))
      change opFunctor.map ((pre (U.map (opFunctor.map (CoveringSievePlus.projection J)))).app spaces.{u}) = _
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact h1
    calc opFunctor.map (SSet.ι₀ (X := P)) ≫ hOp
        = (opFunctor.map (SSet.ι₀ (X := P)) ≫ swapProd.hom) ≫
            (eA.hom ▷ (Δ[1] : SSet.{u + 1})) ≫ ηh ≫ eA.inv := by
          dsimp only [hOp]; simp only [Category.assoc]
      _ = (SSet.ι₁ ≫ (eA.hom ▷ (Δ[1] : SSet.{u + 1}))) ≫ ηh ≫ eA.inv := by
          rw [hι₀]; simp only [Category.assoc]
      _ = eA.hom ≫ (SSet.ι₁ ≫ ηh) ≫ eA.inv := by
          rw [SSet.ι₁_comp]; simp only [Category.assoc]
      _ = eA.hom ≫ (projectionRightExtensionModelOp J ≫
            (pre (projectionOpIndexing J)).app spaces.{u}.op) ≫ eA.inv := by
          rw [hη1]
      _ = opFunctor.map (projectionRightExtensionModel J ≫ projectionRestriction J) := by
          rw [Functor.map_comp, hR, hπ]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · apply ff.map_injective
    change opFunctor.map (SSet.ι₁ (X := P) ≫ ff.preimage hOp) = opFunctor.map (𝟙 P)
    have hmapId : opFunctor.map (𝟙 P) = 𝟙 P.op := opFunctor.map_id P
    have hη0 : SSet.ι₀ ≫ ηh = 𝟙 _ := η.h₀
    rw [Functor.map_comp, ff.map_preimage, hmapId]
    calc opFunctor.map (SSet.ι₁ (X := P)) ≫ hOp
        = (opFunctor.map (SSet.ι₁ (X := P)) ≫ swapProd.hom) ≫
            (eA.hom ▷ (Δ[1] : SSet.{u + 1})) ≫ ηh ≫ eA.inv := by
          dsimp only [hOp]; simp only [Category.assoc]
      _ = (SSet.ι₀ ≫ (eA.hom ▷ (Δ[1] : SSet.{u + 1}))) ≫ ηh ≫ eA.inv := by
          rw [hι₁]; simp only [Category.assoc]
      _ = eA.hom ≫ (SSet.ι₀ ≫ ηh) ≫ eA.inv := by
          rw [SSet.ι₀_comp]; simp only [Category.assoc]
      _ = 𝟙 P.op := by
          rw [hη0, Category.id_comp, Iso.hom_inv_id]

/-- **HTT Remark 6.2.2.10 (pointwise fiber left Kan extension in `spaces.op`).** For every presheaf
`G : (presheaves (plusSite J)) _⦋0⦌`, the cylinder of `projectionRightExtensionModel J` at `G`
restricts on every strict fiber of `projectionOpIndexing J` to a left Kan extension to the point. -/
private theorem isLeftKan_projectionRightExtensionModel_fiber {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (G : (presheaves (plusSite J)) _⦋0⦌) :
    letI : spaces.{u}.op.Quasicategory := quasicategory_op
    let d := projectionRightExtData J
    let A := (U.obj (plusSite J).op).op
    let B := (U.obj (covInfinityCat J).op).op
    let gOp : A ⟶ spaces.{u}.op :=
      (functionSpaceVertexEquiv A spaces.{u}.op).symm
        ((functionSpaceOpIso (U.obj (plusSite J).op) spaces.{u}).hom.app (op ⦋0⦌)
          (opObjEquiv.symm G))
    let H : LeftExtensionCylinder (projectionOpIndexing J) ⟶ spaces.{u}.op :=
      (functionSpaceVertexEquiv _ spaces.{u}.op).symm
        ((d.l ≫ cylinderFamily d.p spaces.{u}.op d.k).app (op ⦋0⦌)
          (functionSpaceVertexEquiv A spaces.{u}.op gOp))
    have hSrc : LeftExtensionCylinder.sourceIn (projectionOpIndexing J) ≫ H = gOp := by
      apply (functionSpaceVertexEquiv A spaces.{u}.op).injective
      rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
      change (d.l ≫ diagramRestriction d.p spaces.{u}.op d.k).app (op ⦋0⦌)
        (functionSpaceVertexEquiv A spaces.{u}.op gOp) = _
      rw [d.hl]; rfl
    ∀ b : B _⦋0⦌,
      (FiberwiseKanMap.restrictExtension (Category.comp_id (projectionOpIndexing J)) b
        (LeftExtension.ofCylinder H hSrc)).IsLeftKan := by
  intro d A B gOp H hSrc b
  let : d.Q.Quasicategory := d.hQ
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  let α : LeftExtension (projectionOpIndexing J) gOp := LeftExtension.ofCylinder H hSrc
  have hα_cyl : α.toCylinder = H := by
    apply (LeftExtensionCylinder.isPushout (projectionOpIndexing J)).hom_ext
    · rw [LeftExtension.prismIn_toCylinder, LeftExtension.ofCylinder_edge,
        Equiv.symm_apply_apply, uncurry_curry]
    · rw [LeftExtension.targetIn_toCylinder, LeftExtension.ofCylinder_target]
  have hα_kan : α.IsLeftKan := by
    change IsLeftKanExtensionAlong α.toCylinder
    rw [hα_cyl]
    let y := d.l.app (op ⦋0⦌) (functionSpaceVertexEquiv A spaces.{u}.op gOp)
    let K := (functionSpaceVertexEquiv d.Q spaces.{u}.op).symm y.val
    have hK : IsLeftKanFromZeroFiber d.p K :=
      (mem_fullSubcategory_obj_zero (zeroFiberLeftKanObjects d.p spaces.{u}.op) y.val).1 y.property
    have hEq : d.k ≫ K = H := by
      apply (functionSpaceVertexEquiv _ spaces.{u}.op).injective
      rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    exact ⟨⟨d.Q, d.hQ, d.p, d.k, d.hi.categoricalEquivalence, d.hk, K, hEq.symm, hK⟩⟩
  have hδ : IsCocartesianFibration (projectionOpIndexing J) :=
    isCocartesianFibration_projectionOpIndexing J
  have hId : IsCocartesianFibration (𝟙 B) :=
    (isCocartesianFibration_iff_shared (𝟙 B)).2
      (cocartesianFibrations_of_leftFibrations (𝟙 B) (leftFibrations.id_mem B))
  have hPres : ∀ e, IsCocartesianEdge (projectionOpIndexing J) e →
      IsCocartesianEdge (𝟙 B) (e ≫ projectionOpIndexing J) := fun e _ ↦
    (isCocartesianEdge_iff_shared (𝟙 B) (e ≫ projectionOpIndexing J)).2
      (isCocartesianEdge_of_leftFibrations (𝟙 B) (leftFibrations.id_mem B)
        (e ≫ projectionOpIndexing J))
  exact (α.isLeftKan_iff_strictFibers (w := Category.comp_id (projectionOpIndexing J))
    hδ hId hPres).1 hα_kan b

/-- Evaluating an opposite presheaf at `op(b)` matches `(functionSpaceOpIso B D).inv ≫ op(evalAtVertex b)`. -/
private theorem functionSpaceOpIso_inv_evalAtVertex {B D : SSet.{u + 1}} (b : B _⦋0⦌) :
    (functionSpaceOpIso B D).inv ≫ opFunctor.map (evalAtVertex b D) =
      evalAtVertex (opObjEquiv.symm b) D.op := by
  let P := (ihom B).obj D
  let e := functionSpaceOpIso B D
  rw [Iso.inv_comp_eq]
  have hUnc := functionSpaceOpIso_uncurry (B := B) (D := D) (𝟙 P)
  have hEvOp : opFunctor.map (evalAtVertex b D) =
      opFunctor.map (lift (SSet.const b) (𝟙 P)) ≫ opFunctor.map ((ihom.ev B).app D) := by
    rw [← Functor.map_comp]; rfl
  rw [hEvOp]
  have hProdEq : CartesianMonoidalCategory.prodComparison opFunctor B P =
      (opTensorIso_unit B P).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext; intro ⟨m⟩; apply ConcreteCategory.hom_ext; intro σ; rfl
    · apply SSet.hom_ext; intro ⟨m⟩; apply ConcreteCategory.hom_ext; intro σ; rfl
  have hLiftOp : opFunctor.map (lift (SSet.const b) (𝟙 P)) =
      lift (SSet.const (opObjEquiv.symm b)) (𝟙 P.op) ≫
        inv (CartesianMonoidalCategory.prodComparison opFunctor B P) := by
    have : IsIso (CartesianMonoidalCategory.prodComparison opFunctor B P) :=
      hProdEq ▸ inferInstance
    rw [IsIso.eq_comp_inv]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
        ← Functor.map_comp, CartesianMonoidalCategory.lift_fst]
      apply SSet.hom_ext; intro ⟨m⟩; apply ConcreteCategory.hom_ext; intro σ; rfl
    · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
        ← Functor.map_comp, CartesianMonoidalCategory.lift_snd]
      exact (opFunctor.map_id P).symm
  have hUnc' : inv (CartesianMonoidalCategory.prodComparison opFunctor B P) ≫
      opFunctor.map ((ihom.ev B).app D) = uncurry e.hom := by
    have hmapId : opFunctor.map (𝟙 P) = 𝟙 P.op := opFunctor.map_id P
    have h1 := hUnc.symm
    change inv (CartesianMonoidalCategory.prodComparison opFunctor B P) ≫
        opFunctor.map (uncurry (𝟙 P)) = uncurry (opFunctor.map (𝟙 P) ≫ e.hom) at h1
    rwa [hmapId, Category.id_comp, uncurry_id_eq_ev] at h1
  rw [hLiftOp, Category.assoc, hUnc', uncurry_eq, ← Category.assoc]
  unfold evalAtVertex PointwiseIsomorphisms.evaluation
  rw [← Category.assoc]
  congr 1

/-- Generic evaluation of `curry (perm ≫ uncurry fam)` at vertex `v` and point `a`. -/
private theorem evalAtVertex_curry_perm {A D : SSet.{u + 1}}
    (fam : (ihom A).obj D ⟶ (ihom (A ⊗ (Δ[1] : SSet.{u + 1}))).obj D)
    (v : ((ihom A).obj D) _⦋0⦌) (a : A _⦋0⦌) (K : A ⊗ (Δ[1] : SSet.{u + 1}) ⟶ D)
    (hK : fam.app (op ⦋0⦌) v = functionSpaceVertexEquiv (A ⊗ (Δ[1] : SSet.{u + 1})) D K) :
    let X := (ihom A).obj D
    let perm : A ⊗ (X ⊗ (Δ[1] : SSet.{u + 1})) ⟶ (A ⊗ (Δ[1] : SSet.{u + 1})) ⊗ X :=
      lift (lift (fst A _) (snd A _ ≫ snd X Δ[1])) (snd A _ ≫ fst X Δ[1])
    lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ curry (perm ≫ uncurry fam) ≫
      evalAtVertex a D =
    lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K := by
  intro X perm
  unfold evalAtVertex PointwiseIsomorphisms.evaluation
  rw [← Category.assoc (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1}))),
    ← Category.assoc (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ curry (perm ≫ uncurry fam)),
    CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
  rw [← Category.id_comp (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ curry (perm ≫ uncurry fam)),
    ← CartesianMonoidalCategory.lift_whiskerLeft (SSet.const a) (𝟙 _) _,
    Category.assoc, ← uncurry_eq, uncurry_natural_left, uncurry_curry]
  have hPerm : lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      (A ◁ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1}))) ≫ perm =
      lift (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1}))) (SSet.const v) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [perm, X]
      · simp [perm, X]
    · simp [perm, X]
  rw [← Category.assoc] at hPerm
  rw [← Category.assoc, ← Category.assoc, hPerm]
  have hv : (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫ fam =
      SSet.const (functionSpaceVertexEquiv (A ⊗ (Δ[1] : SSet.{u + 1})) D K) := by
    rw [SSet.const_comp, hK]
  have hu := congrArg uncurry hv
  rw [uncurry_natural_left] at hu
  have hLiftEq : lift (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1}))) (SSet.const v) =
      lift (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})))
        (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        ((A ⊗ (Δ[1] : SSet.{u + 1})) ◁ (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [X]
    · simp [X]
  rw [hLiftEq, Category.assoc, hu]
  have hUncConst : uncurry (SSet.const (functionSpaceVertexEquiv (A ⊗ (Δ[1] : SSet.{u + 1})) D K) :
      (Δ[0] : SSet.{u + 1}) ⟶ (ihom (A ⊗ (Δ[1] : SSet.{u + 1}))).obj D) =
      fst (A ⊗ (Δ[1] : SSet.{u + 1})) Δ[0] ≫ K := by
    apply curry_injective; rw [curry_uncurry]
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
  rw [hUncConst, ← Category.assoc, CartesianMonoidalCategory.lift_fst]

set_option maxHeartbeats 400000 in
/-- **HTT Remark 6.2.2.13 (componentwise invertibility of `s⁺*(ε₀)`).** For every `G ∈ P(C⁺)`
and `c ∈ C`, evaluating the counit `projectionRightExtensionModel_counit J` at `G` and at the
vertex `s⁺(c) = (id_c, ⊤)` gives an isomorphism in `spaces.{u}.HomotopyCategory`. -/
theorem isIso_projectionRightExtensionModel_counit_maxPlusSection {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (G : (presheaves (plusSite J)) _⦋0⦌) (c : C _⦋0⦌) :
    IsIso (HomotopyCategory.homMk
      ((Edge.ofSimplicialObjectHomotopy
        (projectionRightExtensionModel_counit J).toSimplicialObjectHomotopy G).map
        (evalAtVertex (ULift.up (opObjEquiv.symm ((maxPlusSection J).app (op ⦋0⦌) c))) spaces.{u}))) := by
  let d := projectionRightExtData J
  let A := (U.obj (plusSite J).op).op
  let B := (U.obj (covInfinityCat J).op).op
  let gOp : A ⟶ spaces.{u}.op :=
    (functionSpaceVertexEquiv A spaces.{u}.op).symm
      ((functionSpaceOpIso (U.obj (plusSite J).op) spaces.{u}).hom.app (op ⦋0⦌)
        (opObjEquiv.symm G))
  let H : LeftExtensionCylinder (projectionOpIndexing J) ⟶ spaces.{u}.op :=
    (functionSpaceVertexEquiv _ spaces.{u}.op).symm
      ((d.l ≫ cylinderFamily d.p spaces.{u}.op d.k).app (op ⦋0⦌)
        (functionSpaceVertexEquiv A spaces.{u}.op gOp))
  have hSrc : LeftExtensionCylinder.sourceIn (projectionOpIndexing J) ≫ H = gOp := by
    apply (functionSpaceVertexEquiv A spaces.{u}.op).injective
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    change (d.l ≫ diagramRestriction d.p spaces.{u}.op d.k).app (op ⦋0⦌)
      (functionSpaceVertexEquiv A spaces.{u}.op gOp) = _
    rw [d.hl]; rfl
  let y : (covInfinityCat J) _⦋0⦌ := (maxSection J).app (op ⦋0⦌) c
  let x : (plusSite J) _⦋0⦌ := (maxPlusSection J).app (op ⦋0⦌) c
  let a : A _⦋0⦌ := opObjEquiv.symm (ULift.up (opObjEquiv.symm x))
  let b : B _⦋0⦌ := opObjEquiv.symm (ULift.up (opObjEquiv.symm y))
  have hFibKan := isLeftKan_projectionRightExtensionModel_fiber J G b
  let α : LeftExtension (projectionOpIndexing J) gOp := LeftExtension.ofCylinder H hSrc
  let β := FiberwiseKanMap.restrictExtension (Category.comp_id (projectionOpIndexing J)) b α
  -- Identify `Fiber (projectionOpIndexing J) b` with `U.obj (Fiber (projection J) y)`!
  let : PreservesLimitsOfShape WalkingCospan U := by unfold U SSet.uliftFunctor; infer_instance
  let eB_iso : (uliftOpOpIso (covInfinityCat J)).hom.app (op ⦋0⦌) b = ULift.up y := rfl
  have hConstY : SSet.const b ≫ (uliftOpOpIso (covInfinityCat J)).hom =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ U.map (SSet.const y) := by
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro z
    apply ULift.ext
    dsimp only [uliftOpOpIso, uliftOpIso, uliftStdIso, U, SSet.uliftFunctor,
      opFunctorCompOpFunctorIso, SSet.const]
    rfl
  let pb1 := IsPullback.of_hasPullback (projectionOpIndexing J)
    (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ B)
  let pb2 := (IsPullback.of_hasPullback (CoveringSievePlus.projection J)
    (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J)).map U
  have hPbFib : IsPullback
      (FiberwiseKanMap.fiberIn (projectionOpIndexing J) b ≫ (uliftOpOpIso (plusSite J)).hom)
      (pullback.snd (projectionOpIndexing J) (SSet.const b) ≫ (uliftStdIso.{u, u + 1} ⦋0⦌).inv)
      (U.map (CoveringSievePlus.projection J))
      (U.map (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J)) := by
    have hSq : IsPullback (uliftOpOpIso (plusSite J)).hom (projectionOpIndexing J)
        (U.map (CoveringSievePlus.projection J)) (uliftOpOpIso (covInfinityCat J)).hom :=
      IsPullback.of_horiz_isIso ⟨(uliftOpOpIso_naturality (CoveringSievePlus.projection J)).symm⟩
    have hPaste := pb1.paste_horiz hSq
    refine hPaste.of_iso (Iso.refl _) (Iso.refl _) (uliftStdIso.{u, u + 1} ⦋0⦌).symm (Iso.refl _)
      (by simp) (by simp) (by simp) ?_
    simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, hConstY]
  let fibIso : FiberwiseKanMap.Fiber (projectionOpIndexing J) b ≅
      U.obj (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y) :=
    hPbFib.isoIsPullback _ _ pb2
  -- Show `Fiber (projectionOpIndexing J) b` is a `u`-small quasicategory with final vertex `aFib`!
  let : (plusSite J).Quasicategory := plusSite_quasicategory J
  let : InnerFibration (CoveringSievePlus.projection J) := by
    have hCartOp : IsCartesianFibration (opFunctor.map (CoveringSievePlus.projection J)) :=
      isCartesianFibration_op_of_isCocartesian (isCocartesianFibration_sieveProjection J)
    have hInnerOp : InnerFibration (opFunctor.map (CoveringSievePlus.projection J)) :=
      hCartOp.innerFibration
    exact (innerFibration_iff (CoveringSievePlus.projection J)).2
      ((innerFibrations_iff_op_innerFibrations (CoveringSievePlus.projection J)).2
        (mem_innerFibrations (opFunctor.map (CoveringSievePlus.projection J))))
  let : InnerFibration (pullback.snd (CoveringSievePlus.projection J)
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J)) :=
    ⟨innerFibrations.of_isPullback
      (IsPullback.of_hasPullback (CoveringSievePlus.projection J)
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J))
      (mem_innerFibrations _)⟩
  let : (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (CoveringSievePlus.projection J)
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J))
  let : (U.obj (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : InnerFibration fibIso.hom := ⟨innerFibrations.of_isIso fibIso.hom⟩
  let : (FiberwiseKanMap.Fiber (projectionOpIndexing J) b).Quasicategory :=
    quasicategory_of_innerFibration fibIso.hom
  let : FunctorToTypes.Small.{u} (FiberwiseKanMap.Fiber (projectionOpIndexing J) b) := fun n ↦ by
    let : Small.{u} ((U.obj (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y)).obj n) :=
      small_ulift _
    exact small_of_injective ((mono_iff_injective (fibIso.hom.app n)).1 inferInstance)
  let aFib : (FiberwiseKanMap.Fiber (projectionOpIndexing J) b) _⦋0⦌ :=
    fibIso.inv.app (op ⦋0⦌) (ULift.up (maxPlusSectionFiberVertex J c))
  have haFib_fin : IsFinal (FiberwiseKanMap.Fiber (projectionOpIndexing J) b) aFib := by
    have h1 : IsFinal (U.obj (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y))
        (ULift.up (maxPlusSectionFiberVertex J c)) := by
      intro n f hf
      let ff := fullyFaithfulSSetULift.{u, u + 1}
      let bIso := liftBoundaryIso.{u} (n + 1)
      let dIso := uliftStdIso.{u, u + 1} ⦋n + 1⦌
      let f' := ff.preimage (bIso.hom ≫ f)
      have hv := congrArg (fun m : U.obj (∂Δ[n + 1] : SSet.{u}) ⟶ U.obj _ ↦
        m.app (op ⦋0⦌) (ULift.up (boundaryLastVertex.{u} n))) (ff.map_preimage (bIso.hom ≫ f))
      change ULift.up (f'.app (op ⦋0⦌) (boundaryLastVertex n)) =
        f.app (op ⦋0⦌) (boundaryLastVertex n) at hv
      rw [hf] at hv
      obtain ⟨g, hg⟩ := isFinal_maxPlusSectionFiberVertex J c n f' (ULift.up.inj hv)
      refine ⟨dIso.inv ≫ U.map g, ?_⟩
      apply (cancel_epi bIso.hom).1
      have hi : bIso.hom ≫ (boundary (n + 1)).ι = U.map (boundary (n + 1)).ι ≫ dIso.hom := rfl
      rw [← Category.assoc, hi, Category.assoc, dIso.hom_inv_id_assoc, ← Functor.map_comp, hg]
      exact ff.map_preimage _
    exact h1.map_iso fibIso.symm
  -- Transport `β` to `hT.from _` and apply `isIso_prismEdge_of_isLeftKan_toTerminal_final`!
  have hT : IsTerminal (FiberwiseKanMap.Fiber (𝟙 B) b) :=
    stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd (𝟙 B) (SSet.const b))).symm
  have hFrom : FiberwiseKanMap.fiberMap (Category.comp_id (projectionOpIndexing J)) b = hT.from _ :=
    hT.hom_ext _ _
  let transport : ∀ {X Y Z : SSet.{u + 1}} [Z.Quasicategory] {g₁ g₂ : X ⟶ Y} {F₀ : X ⟶ Z}
      (hg : g₁ = g₂) (e : LeftExtension g₁ F₀), e.IsLeftKan →
      { e' : LeftExtension g₂ F₀ //
        e'.IsLeftKan ∧
        LeftExtensionCylinder.prismIn g₂ ≫ e'.toCylinder =
          LeftExtensionCylinder.prismIn g₁ ≫ e.toCylinder } := by
    intro X Y Z _ g₁ g₂ F₀ hg e he; subst hg; exact ⟨e, he, rfl⟩
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  obtain ⟨β', hβ'Kan, hβ'Prism⟩ := transport hFrom β hFibKan
  have hIsoPrism := isIso_prismEdge_of_isLeftKan_toTerminal_final hT β' hβ'Kan haFib_fin
  -- Identify the prism edge of `β'` at `aFib` with `opEdge` of the counit edge evaluated at `x`!
  have hPrismEq : lift (SSet.const aFib) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      LeftExtensionCylinder.prismIn (hT.from _) ≫ β'.toCylinder =
      lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        LeftExtensionCylinder.prismIn (projectionOpIndexing J) ≫ H := by
    rw [hβ'Prism]
    have hβ_prism : LeftExtensionCylinder.prismIn _ ≫ β.toCylinder =
        (FiberwiseKanMap.fiberIn (projectionOpIndexing J) b ▷ (Δ[1] : SSet.{u + 1})) ≫
          LeftExtensionCylinder.prismIn (projectionOpIndexing J) ≫ α.toCylinder :=
      (FiberwiseKanMap.restrictExtension_prism (Category.comp_id (projectionOpIndexing J)) b α).trans
        (by rw [LeftExtension.prismIn_toCylinder])
    have hα_cyl : α.toCylinder = H := by
      apply (LeftExtensionCylinder.isPushout (projectionOpIndexing J)).hom_ext
      · rw [LeftExtension.prismIn_toCylinder, LeftExtension.ofCylinder_edge,
          Equiv.symm_apply_apply, uncurry_curry]
      · rw [LeftExtension.targetIn_toCylinder, LeftExtension.ofCylinder_target]
    rw [hβ_prism, hα_cyl, ← Category.assoc]
    have haFib_in : (FiberwiseKanMap.fiberIn (projectionOpIndexing J) b).app (op ⦋0⦌) aFib = a := by
      have h1 : fibIso.inv ≫ FiberwiseKanMap.fiberIn (projectionOpIndexing J) b ≫
          (uliftOpOpIso (plusSite J)).hom =
          U.map (FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y) := by
        dsimp only [fibIso]
        exact IsPullback.isoIsPullback_inv_fst _ _ hPbFib pb2
      have h2 := ConcreteCategory.congr_hom (congr_app h1 (op ⦋0⦌))
        (ULift.up (maxPlusSectionFiberVertex J c) :
          (U.obj (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y)) _⦋0⦌)
      simp only [NatTrans.comp_app, types_comp_apply] at h2
      apply ((mono_iff_injective ((uliftOpOpIso (plusSite J)).hom.app (op ⦋0⦌))).1 inferInstance)
      rw [h2]
      apply ULift.ext
      exact maxPlusSectionFiberVertex_fiberIn J c
    have hlift : lift (SSet.const aFib) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        (FiberwiseKanMap.fiberIn (projectionOpIndexing J) b ▷ (Δ[1] : SSet.{u + 1})) =
        lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.const_comp, haFib_in]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    rw [hlift]
  rw [hPrismEq] at hIsoPrism
  -- Now compare `lift (const a) (𝟙 Δ[1]) ≫ prismIn ≫ H` with `opEdge` of the counit edge evaluated at `x`!
  let evX := @evalAtVertex (U.obj (plusSite J).op) (ULift.up (opObjEquiv.symm x)) spaces.{u}
  let counitEdge := (Edge.ofSimplicialObjectHomotopy
    (projectionRightExtensionModel_counit J).toSimplicialObjectHomotopy G).map evX
  have hOpEdge : (opEdge counitEdge).edge = SSet.yonedaEquiv
      (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        LeftExtensionCylinder.prismIn (projectionOpIndexing J) ≫ H) := by
    let cH : presheaves (plusSite J) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ presheaves (plusSite J) :=
      (projectionRightExtensionModel_counit J).h
    have h1 : SSet.yonedaEquiv.symm counitEdge.edge =
        IntervalCorrespondence.intervalEdge G ≫ cH ≫ evX := by
      have h := simplicialHomotopy_component_yoneda (projectionRightExtensionModel_counit J) G
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, ← h,
        Equiv.apply_symm_apply]
      rfl
    have h2 : opEdgeMap (SSet.yonedaEquiv.symm counitEdge.edge) =
        lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
          LeftExtensionCylinder.prismIn (projectionOpIndexing J) ≫ H := by
      rw [h1]
      dsimp only [opEdgeMap]
      rw [Functor.map_comp, Functor.map_comp]
      let A_u := U.obj (plusSite J).op
      let P := (ihom A_u).obj spaces.{u}
      let eA := functionSpaceOpIso A_u spaces.{u}
      let swapProd : (P ⊗ (Δ[1] : SSet.{u + 1})).op ≅ P.op ⊗ (Δ[1] : SSet.{u + 1}) :=
        opTensorIso_unit P (Δ[1] : SSet.{u + 1}) ≪≫
          ((Iso.refl P.op) ⊗ᵢ (stdSimplex.opIso.{u + 1} ⦋1⦌))
      let ηh : ((ihom A).obj spaces.{u}.op) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
          (ihom A).obj spaces.{u}.op := (projectionRightExtensionModelOp_unit J).h
      have hcH_op : opFunctor.map cH =
          swapProd.hom ≫ (eA.hom ▷ (Δ[1] : SSet.{u + 1})) ≫ ηh ≫ eA.inv :=
        SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _
      let G_P : P _⦋0⦌ := G
      have hStep1 : (stdSimplex.opIso.{u + 1} ⦋1⦌).inv ≫
          opFunctor.map (IntervalCorrespondence.intervalEdge G_P) ≫ swapProd.hom =
          lift (SSet.const (opObjEquiv.symm G_P)) (𝟙 (Δ[1] : SSet.{u + 1})) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply SSet.hom_ext; intro ⟨m⟩; apply ConcreteCategory.hom_ext; intro σ; rfl
        · apply SSet.hom_ext; intro ⟨m⟩; apply ConcreteCategory.hom_ext; intro σ
          apply stdSimplex.ext; intro i
          change (stdSimplex.objEquiv (((stdSimplex.opIso.{u + 1} ⦋1⦌).inv ≫
            (stdSimplex.opIso.{u + 1} ⦋1⦌).hom).app (op m) σ)).toOrderHom i = _
          rw [Iso.inv_hom_id]; rfl
      have hStep2 : lift (SSet.const (opObjEquiv.symm G_P)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
          (eA.hom ▷ (Δ[1] : SSet.{u + 1})) =
          lift (SSet.const (functionSpaceVertexEquiv A spaces.{u}.op gOp))
            (𝟙 (Δ[1] : SSet.{u + 1})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
            CartesianMonoidalCategory.lift_fst]
          rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
          congr 1
          exact (Equiv.apply_symm_apply (functionSpaceVertexEquiv A spaces.{u}.op) _).symm
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
            CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
      have hStep3 : eA.inv ≫ opFunctor.map evX = evalAtVertex a spaces.{u}.op :=
        functionSpaceOpIso_inv_evalAtVertex (B := A_u) (D := spaces.{u})
          (ULift.up (opObjEquiv.symm x))
      have hStep4 : (stdSimplex.opIso.{u + 1} ⦋1⦌).inv ≫
          opFunctor.map (IntervalCorrespondence.intervalEdge G_P) ≫
            opFunctor.map cH ≫ opFunctor.map evX =
          lift (SSet.const (functionSpaceVertexEquiv A spaces.{u}.op gOp))
            (𝟙 (Δ[1] : SSet.{u + 1})) ≫ ηh ≫ evalAtVertex a spaces.{u}.op := by
        rw [hcH_op]
        calc (stdSimplex.opIso.{u + 1} ⦋1⦌).inv ≫ opFunctor.map (IntervalCorrespondence.intervalEdge G_P) ≫
              (swapProd.hom ≫ (eA.hom ▷ (Δ[1] : SSet.{u + 1})) ≫ ηh ≫ eA.inv) ≫ opFunctor.map evX
            = ((stdSimplex.opIso.{u + 1} ⦋1⦌).inv ≫ opFunctor.map (IntervalCorrespondence.intervalEdge G_P) ≫
                swapProd.hom) ≫ (eA.hom ▷ (Δ[1] : SSet.{u + 1})) ≫ ηh ≫ (eA.inv ≫ opFunctor.map evX) := by
              simp only [Category.assoc]
          _ = (lift (SSet.const (opObjEquiv.symm G_P)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
                (eA.hom ▷ (Δ[1] : SSet.{u + 1}))) ≫ ηh ≫ evalAtVertex a spaces.{u}.op := by
              rw [hStep1, hStep3]; simp only [Category.assoc]
          _ = lift (SSet.const (functionSpaceVertexEquiv A spaces.{u}.op gOp))
                (𝟙 (Δ[1] : SSet.{u + 1})) ≫ ηh ≫ evalAtVertex a spaces.{u}.op := by
              rw [hStep2]
      rw [hStep4]
      -- Now evaluate `lift (const v) (𝟙 Δ[1]) ≫ ηh ≫ evalAtVertex a spaces.op`!
      let X := (ihom A).obj spaces.{u}.op
      let fam : X ⟶ (ihom (A ⊗ (Δ[1] : SSet.{u + 1}))).obj spaces.{u}.op :=
        (d.l ≫ cylinderFamily d.p spaces.{u}.op d.k) ≫
          (pre (LeftExtensionCylinder.prismIn (projectionOpIndexing J))).app spaces.{u}.op
      let perm : A ⊗ (X ⊗ (Δ[1] : SSet.{u + 1})) ⟶ (A ⊗ (Δ[1] : SSet.{u + 1})) ⊗ X :=
        lift (lift (fst A _) (snd A _ ≫ snd X Δ[1])) (snd A _ ≫ fst X Δ[1])
      have hηh_eq : ηh = curry (perm ≫ uncurry fam) := rfl
      rw [hηh_eq]
      refine evalAtVertex_curry_perm fam (functionSpaceVertexEquiv A spaces.{u}.op gOp) a
        (LeftExtensionCylinder.prismIn (projectionOpIndexing J) ≫ H) ?_
      dsimp only [fam]
      rw [NatTrans.comp_app, types_comp_apply, ← functionSpaceVertexEquiv_pre,
        Equiv.apply_symm_apply]
      simp only [H, gOp, Equiv.apply_symm_apply]
      rfl
    rw [opEdge_edge]
    have h3 := congrArg SSet.yonedaEquiv h2
    rw [opEdgeMap, yonedaEquiv_map_op, Equiv.apply_symm_apply] at h3
    exact h3
  exact (isIso_homMk_opEdge_iff_unit counitEdge).1
    (isIso_homMk_of_edge_eq
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        LeftExtensionCylinder.prismIn (projectionOpIndexing J) ≫ H)))
      (opEdge counitEdge) hOpEdge.symm hIsoPrism)

/-- **HTT Remark 6.2.2.13 (`s^* ∘ π_* ≃ (s⁺)^*` for the explicit model).** Whiskering
`projectionRightExtensionModel_counit J` with `restrict (maxPlusSection J)` gives an isomorphism
in `Fun(P(C⁺), P(C))`. -/
theorem isIso_projectionRightExtensionModel_counit_maxPlusSection_functor
    {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C) :
    let H : presheaves (plusSite J) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ presheaves C :=
      (projectionRightExtensionModel_counit J).h ≫ restrict (maxPlusSection J)
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (curry H)))) := by
  intro H
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine (PointwiseIsomorphisms.isIso_homMk_iff (Edge.mk' (SSet.yonedaEquiv (curry H)))).2 fun G ↦ ?_
  refine (PointwiseIsomorphisms.isIso_homMk_iff _).2 fun v ↦ ?_
  let c : C _⦋0⦌ := opObjEquiv v.down
  have hv : v = ULift.up (opObjEquiv.symm c) := by
    apply ULift.ext; exact (Equiv.symm_apply_apply opObjEquiv v.down).symm
  have hIso := isIso_projectionRightExtensionModel_counit_maxPlusSection J G c
  have hedge : ((Edge.ofSimplicialObjectHomotopy
      (projectionRightExtensionModel_counit J).toSimplicialObjectHomotopy G).map
      (evalAtVertex (ULift.up (opObjEquiv.symm ((maxPlusSection J).app (op ⦋0⦌) c))) spaces.{u})).edge =
      (((Edge.mk' (SSet.yonedaEquiv (curry H))).map
        (PointwiseIsomorphisms.evaluation _ _ G)).map
        (PointwiseIsomorphisms.evaluation _ _ v)).edge := by
    have hev : restrict (maxPlusSection J) ≫ evalAtVertex v spaces.{u} =
        evalAtVertex (ULift.up (opObjEquiv.symm ((maxPlusSection J).app (op ⦋0⦌) c))) spaces.{u} := by
      rw [hv]
      let f := U.map (opFunctor.map (maxPlusSection J))
      change (pre f).app spaces.{u} ≫ lift (SSet.const _) (𝟙 _) ≫ (ihom.ev _).app spaces.{u} =
        lift (SSet.const _) (𝟙 _) ≫ (ihom.ev _).app spaces.{u}
      have h1 : (pre f).app spaces.{u} ≫ lift (SSet.const (ULift.up (opObjEquiv.symm c))) (𝟙 _) =
          lift (SSet.const (ULift.up (opObjEquiv.symm c))) (𝟙 _) ≫
            (U.obj C.op ◁ (pre f).app spaces.{u}) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      have h2 : (U.obj C.op ◁ (pre f).app spaces.{u}) ≫ (ihom.ev (U.obj C.op)).app spaces.{u} =
          (f ▷ ((ihom (U.obj (plusSite J).op)).obj spaces.{u})) ≫
            (ihom.ev (U.obj (plusSite J).op)).app spaces.{u} := by
        rw [← uncurry_eq, ← Category.id_comp ((pre f).app spaces.{u}), uncurry_pre_app,
          uncurry_id_eq_ev]
      rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp,
          CartesianMonoidalCategory.lift_fst]
        congr 1
      · simp
    have hcomp : curry H ≫ PointwiseIsomorphisms.evaluation (presheaves (plusSite J)) (presheaves C) G =
        IntervalCorrespondence.intervalEdge G ≫ H := by
      have hH' : H = (presheaves (plusSite J) ◁ curry H) ≫ (ihom.ev _).app _ := by
        rw [← uncurry_eq, uncurry_curry]
      rw [PointwiseIsomorphisms.evaluation, ← Category.assoc,
        CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id,
        ← Category.id_comp (curry H),
        ← CartesianMonoidalCategory.lift_whiskerLeft (SSet.const G) (𝟙 _) (curry H),
        Category.assoc, ← hH']
    have h1 := simplicialHomotopy_component_yoneda (projectionRightExtensionModel_counit J) G
    have h1' : IntervalCorrespondence.intervalEdge G ≫ (projectionRightExtensionModel_counit J).h =
        SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy
          (projectionRightExtensionModel_counit J).toSimplicialObjectHomotopy G).edge := h1.symm
    have hev2 : curry H ≫ PointwiseIsomorphisms.evaluation (presheaves (plusSite J)) (presheaves C) G ≫
        evalAtVertex v spaces.{u} =
        SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy
          (projectionRightExtensionModel_counit J).toSimplicialObjectHomotopy G).edge ≫
          evalAtVertex (ULift.up (opObjEquiv.symm ((maxPlusSection J).app (op ⦋0⦌) c))) spaces.{u} := by
      rw [← Category.assoc, hcomp]
      dsimp only [H]
      rw [Category.assoc (IntervalCorrespondence.intervalEdge G),
        Category.assoc (projectionRightExtensionModel_counit J).h, hev, ← Category.assoc, h1']
    have hEqYon := congrArg SSet.yonedaEquiv hev2
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hEqYon
    rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, Edge.mk'_edge]
    exact hEqYon.symm
  exact isIso_homMk_of_edge_eq _ _ hedge hIso

/-- **HTT Remark 6.2.2.13 (`s^* ∘ π_* ≃ (s⁺)^*`).** -/
theorem areHomotopic_projectionRightExtension_maxSection {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    AreHomotopic (CoveringSievePlus.projectionRightExtension J ≫ restrict (maxSection J))
      (restrict (maxPlusSection J)) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let H : presheaves (plusSite J) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ presheaves C :=
    (projectionRightExtensionModel_counit J).h ≫ restrict (maxPlusSection J)
  have hIso := isIso_projectionRightExtensionModel_counit_maxPlusSection_functor J
  have h0 : SSet.ι₀ ≫ H = projectionRightExtensionModel J ≫ restrict (maxSection J) := by
    dsimp only [H]
    rw [← Category.assoc, (projectionRightExtensionModel_counit J).h₀, Category.assoc]
    congr 1
    unfold projectionRestriction restrict
    rw [← NatTrans.comp_app, ← pre_map, ← Functor.map_comp, ← Functor.map_comp,
      maxPlusSection_projection]
  have h1 : SSet.ι₁ ≫ H = restrict (maxPlusSection J) := by
    dsimp only [H]
    rw [← Category.assoc, (projectionRightExtensionModel_counit J).h₁, Category.id_comp]
  have hModel : AreHomotopic (projectionRightExtensionModel J ≫ restrict (maxSection J))
      (restrict (maxPlusSection J)) := by
    have hclass : functionSpaceIsoClass (SSet.ι₀ ≫ H) = functionSpaceIsoClass (SSet.ι₁ ≫ H) := by
      apply functionSpaceIsoClass_eq_of_cylinder H
      intro G
      have hG := (PointwiseIsomorphisms.isIso_homMk_iff (Edge.mk' (SSet.yonedaEquiv (curry H)))).1 hIso G
      have hEq : (Edge.mk' (cylinderEdge H G)).edge =
          ((Edge.mk' (SSet.yonedaEquiv (curry H))).map (PointwiseIsomorphisms.evaluation _ _ G)).edge := by
        have hcomp : curry H ≫ PointwiseIsomorphisms.evaluation (presheaves (plusSite J)) (presheaves C) G =
            lift (SSet.const G) (𝟙 _) ≫ H := by
          have hH' : H = (presheaves (plusSite J) ◁ curry H) ≫ (ihom.ev _).app _ := by
            rw [← uncurry_eq, uncurry_curry]
          rw [PointwiseIsomorphisms.evaluation, ← Category.assoc,
            CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id,
            ← Category.id_comp (curry H),
            ← CartesianMonoidalCategory.lift_whiskerLeft (SSet.const G) (𝟙 _) (curry H),
            Category.assoc, ← hH']
        change cylinderEdge H G = (PointwiseIsomorphisms.evaluation _ _ G).app _ (SSet.yonedaEquiv (curry H))
        rw [← SSet.yonedaEquiv_comp, hcomp]
        rfl
      exact (isIso_homMk_iff_nonempty_invStruct _).1
        (isIso_homMk_of_edge_eq _ (Edge.mk' (cylinderEdge H G)) hEq.symm hG)
    rw [h0, h1] at hclass
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hclass
  -- Transfer from `projectionRightExtensionModel J` to `projectionRightExtension J`!
  have hPost : AreHomotopic (CoveringSievePlus.projectionRightExtension J ≫ restrict (maxSection J))
      (projectionRightExtensionModel J ≫ restrict (maxSection J)) := by
    obtain ⟨iso⟩ := (projectionRightExtensionModel_areHomotopic J).symm
    let Q := SSet.mapHomotopyCategory ((ihom (presheaves (plusSite J))).map (restrict (maxSection J)))
    have hIso2 := Q.mapIso iso
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hIso2
    have hV (F : presheaves (plusSite J) ⟶ presheaves (covInfinityCat J)) :
        Q.obj (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F)) =
          HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (F ≫ restrict (maxSection J))) := by
      dsimp only [Q]
      rw [mapHomotopyCategory_obj_mk]
      congr 1
    rw [hV, hV] at hIso2
    exact ⟨hIso2⟩
  exact hPost.trans hModel

/-! ### Section 4: The natural transformation `plusUnit J : 𝟙 ⟶ plus J` (HTT Remark 6.2.2.13) -/

/-- Chosen adjunction unit `η_ρ : 𝟙 ⟶ ρ! ≫ ρ^*` for `forgetLeftExtension_isLeftAdjoint J`. -/
def forgetAdjunctionUnit {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    AdjunctionUnitTransformation (forgetLeftExtension J) (forgetRestriction J) :=
  ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (forgetLeftExtension_isLeftAdjoint J)).choose

theorem forgetAdjunctionUnit_isUnit {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    (forgetAdjunctionUnit J).IsUnit :=
  ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (forgetLeftExtension_isLeftAdjoint J)).choose_spec

/-- The natural transformation `s^* ⟶ ρ!` obtained by postcomposing `η_ρ` with `s^*`. -/
def maxSectionToForgetLeft {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    SSet.Homotopy (restrict (maxSection J)) (forgetLeftExtension J) :=
  simplicialHomotopyOfCylinder ((forgetAdjunctionUnit J).h ≫ restrict (maxSection J))
    (by rw [← Category.assoc, (forgetAdjunctionUnit J).h₀, Category.id_comp])
    (by
      rw [← Category.assoc, (forgetAdjunctionUnit J).h₁, Category.assoc]
      have hcomp : forgetRestriction J ≫ restrict (maxSection J) = 𝟙 (presheaves C) := by
        unfold forgetRestriction restrict presheaves functorSimplicialSet
        rw [← NatTrans.comp_app, ← pre_map, ← Functor.map_comp, ← Functor.map_comp,
          maxSection_covForget]
        have h1 : opFunctor.map (𝟙 C) = 𝟙 C.op := opFunctor.map_id C
        have h2 : SSet.uliftFunctor.map (𝟙 C.op) = 𝟙 (SSet.uliftFunctor.obj C.op) :=
          SSet.uliftFunctor.map_id C.op
        rw [h1, h2, pre_id]; rfl
      rw [hcomp, Category.comp_id])

private theorem restrict_comp_eq {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    restrict g ≫ restrict f = restrict (f ≫ g) := by
  unfold restrict
  rw [← NatTrans.comp_app, ← pre_map, ← Functor.map_comp, ← Functor.map_comp]

private theorem restrict_id_eq (A : SSet.{u}) :
    restrict (𝟙 A) = 𝟙 (presheaves A) := by
  unfold restrict presheaves functorSimplicialSet
  have h1 : opFunctor.map (𝟙 A) = 𝟙 A.op := opFunctor.map_id A
  have h2 : SSet.uliftFunctor.map (𝟙 A.op) = 𝟙 (SSet.uliftFunctor.obj A.op) :=
    SSet.uliftFunctor.map_id A.op
  rw [h1, h2, pre_id]; rfl

/-- The natural equivalence `e^* ∘ π_* ∘ s^* ≃ 𝟙_{P(C)}` in `End(presheaves C)` (HTT Remark 6.2.2.13). -/
theorem areHomotopic_plusComparisonLeft {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    AreHomotopic (sourceRestriction J ≫ CoveringSievePlus.projectionRightExtension J ≫
        restrict (maxSection J))
      (𝟙 (presheaves C)) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨iso⟩ := areHomotopic_projectionRightExtension_maxSection J
  let Q := SSet.mapHomotopyCategory ((pre (sourceRestriction J)).app (presheaves C))
  let isoPre := Q.mapIso iso
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at isoPre
  have hPre (F : presheaves (plusSite J) ⟶ presheaves C) :
      Q.obj (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F)) =
        HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (sourceRestriction J ≫ F)) := by
    dsimp only [Q]
    rw [mapHomotopyCategory_obj_mk, functionSpaceVertexEquiv_pre]
  rw [hPre, hPre] at isoPre
  have hid : sourceRestriction J ≫ restrict (maxPlusSection J) = 𝟙 (presheaves C) := by
    change restrict (CoveringSievePlus.source J) ≫ restrict (maxPlusSection J) = _
    rw [restrict_comp_eq, maxPlusSection_source, restrict_id_eq]
  rw [hid] at isoPre
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨isoPre⟩

/-- Chosen equivalence homotopy `α : e^* ∘ π_* ∘ s^* ⟶ 𝟙_{P(C)}` in `End(presheaves C)`. -/
def plusLeftEquivHomotopy {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    SSet.Homotopy
      (sourceRestriction J ≫ CoveringSievePlus.projectionRightExtension J ≫ restrict (maxSection J))
      (𝟙 (presheaves C)) :=
  letI : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  (areHomotopic_plusComparisonLeft J).exists_homotopy.choose

set_option maxHeartbeats 400000 in
private theorem exists_plusUnit_data {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    ∃ (u : LocalizationUnit (CoveringSievePlus.plus J))
      (α : SSet.Homotopy
        (sourceRestriction J ≫ CoveringSievePlus.projectionRightExtension J ≫ restrict (maxSection J))
        (𝟙 (presheaves C))),
      (∀ F : (presheaves C) _⦋0⦌,
        IsIso (HomotopyCategory.homMk (Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy F))) ∧
      (∀ F : (presheaves C) _⦋0⦌,
        HomotopyCategory.homMk (Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy F) ≫
          HomotopyCategory.homMk (u.app F) =
        HomotopyCategory.homMk (Edge.ofSimplicialObjectHomotopy
          (maxSectionToForgetLeft J).toSimplicialObjectHomotopy
          ((sourceRestriction J ≫ CoveringSievePlus.projectionRightExtension J).app (op ⦋0⦌) F))) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let EndP := (ihom (presheaves C)).obj (presheaves C)
  let : EndP.Quasicategory := functorSimplicialSet_quasicategory _ _
  let mid : presheaves C ⟶ presheaves C :=
    sourceRestriction J ≫ CoveringSievePlus.projectionRightExtension J ≫ restrict (maxSection J)
  obtain ⟨iso⟩ := areHomotopic_plusComparisonLeft J
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at iso
  dsimp only [functorSimplicialSet] at iso
  -- Represent `iso.hom` by an edge `eα : mid ⟶ 𝟙 (presheaves C)` in `EndP`.
  obtain ⟨eα, heα⟩ := exists_edge_of_homotopyCategory_hom iso.hom
  let α : SSet.Homotopy mid (𝟙 (presheaves C)) :=
    simplicialHomotopyOfCylinder (uncurry (SSet.yonedaEquiv.symm eα.edge))
      (by
        have h1 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eα.edge =
            SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (presheaves C) (presheaves C) mid) := by
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact eα.src_eq
        have h4 := congrArg uncurry h1
        rw [uncurry_natural_left] at h4
        have h5 : (presheaves C ◁ stdSimplex.δ (1 : Fin 2)) = fst (presheaves C) Δ[0] ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
        rw [h5, Category.assoc] at h4
        have h6 : uncurry (SSet.yonedaEquiv.symm
            (functionSpaceVertexEquiv (presheaves C) (presheaves C) mid)) =
            fst (presheaves C) Δ[0] ≫ mid := by
          apply curry_injective; rw [curry_uncurry]
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
        rw [h6] at h4
        have h7 := congrArg (lift (𝟙 (presheaves C)) (stdSimplex.isTerminalObj₀.from (presheaves C)) ≫ ·) h4
        simpa [Category.assoc] using h7)
      (by
        have h1 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eα.edge =
            SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (presheaves C) (presheaves C)
              (𝟙 (presheaves C))) := by
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact eα.tgt_eq
        have h4 := congrArg uncurry h1
        rw [uncurry_natural_left] at h4
        have h5 : (presheaves C ◁ stdSimplex.δ (0 : Fin 2)) = fst (presheaves C) Δ[0] ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
        rw [h5, Category.assoc] at h4
        have h6 : uncurry (SSet.yonedaEquiv.symm
            (functionSpaceVertexEquiv (presheaves C) (presheaves C) (𝟙 (presheaves C)))) =
            fst (presheaves C) Δ[0] ≫ 𝟙 (presheaves C) := by
          apply curry_injective; rw [curry_uncurry]
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
        rw [h6] at h4
        have h7 := congrArg (lift (𝟙 (presheaves C)) (stdSimplex.isTerminalObj₀.from (presheaves C)) ≫ ·) h4
        simpa [Category.assoc] using h7)
  -- Form the whiskered edge `eβ : mid ⟶ plus J` in `EndP` from `maxSectionToForgetLeft J`!
  let βH : presheaves C ⊗ (Δ[1] : SSet.{u + 1}) ⟶ presheaves C :=
    ((sourceRestriction J ≫ CoveringSievePlus.projectionRightExtension J) ▷ (Δ[1] : SSet.{u + 1})) ≫
      (maxSectionToForgetLeft J).h
  let kβ : (Δ[1] : SSet.{u + 1}) ⟶ EndP := curry βH
  have hkβ₀ : EndP.δ 1 (SSet.yonedaEquiv kβ) =
      functionSpaceVertexEquiv (presheaves C) (presheaves C) mid := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply (functionSpaceVertexEquiv (presheaves C) (presheaves C)).symm.injective
    rw [Equiv.symm_apply_apply]
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ kβ =
        SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (presheaves C) (presheaves C) mid) := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have h5 : (presheaves C ◁ stdSimplex.δ (1 : Fin 2)) = fst (presheaves C) Δ[0] ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [h5, Category.assoc]
      dsimp only [βH]
      rw [← Category.assoc SSet.ι₀, SSet.ι₀_comp, Category.assoc, (maxSectionToForgetLeft J).h₀]
      apply curry_injective; rw [curry_uncurry]
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
    rw [h1, Equiv.apply_symm_apply]; rfl
  have hkβ₁ : EndP.δ 0 (SSet.yonedaEquiv kβ) =
      functionSpaceVertexEquiv (presheaves C) (presheaves C) (CoveringSievePlus.plus J) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply (functionSpaceVertexEquiv (presheaves C) (presheaves C)).symm.injective
    rw [Equiv.symm_apply_apply]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ kβ =
        SSet.yonedaEquiv.symm
          (functionSpaceVertexEquiv (presheaves C) (presheaves C) (CoveringSievePlus.plus J)) := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have h5 : (presheaves C ◁ stdSimplex.δ (0 : Fin 2)) = fst (presheaves C) Δ[0] ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [h5, Category.assoc]
      dsimp only [βH]
      rw [← Category.assoc SSet.ι₁, SSet.ι₁_comp, Category.assoc, (maxSectionToForgetLeft J).h₁]
      apply curry_injective; rw [curry_uncurry]
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
    rw [h1, Equiv.apply_symm_apply]; rfl
  let eβ : EndP.Edge (functionSpaceVertexEquiv (presheaves C) (presheaves C) mid)
      (functionSpaceVertexEquiv (presheaves C) (presheaves C) (CoveringSievePlus.plus J)) :=
    Edge.mk (SSet.yonedaEquiv kβ) hkβ₀ hkβ₁
  -- Now take an edge `eu : 𝟙 (presheaves C) ⟶ plus J` in `EndP` representing `iso.inv ≫ homMk eβ`!
  obtain ⟨eu, heu⟩ := exists_edge_of_homotopyCategory_hom (iso.inv ≫ HomotopyCategory.homMk eβ)
  let u : LocalizationUnit (CoveringSievePlus.plus J) :=
    simplicialHomotopyOfCylinder (uncurry (SSet.yonedaEquiv.symm eu.edge))
      (by
        have h1 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eu.edge =
            SSet.yonedaEquiv.symm
              (functionSpaceVertexEquiv (presheaves C) (presheaves C) (𝟙 (presheaves C))) := by
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact eu.src_eq
        have h4 := congrArg uncurry h1
        rw [uncurry_natural_left] at h4
        have h5 : (presheaves C ◁ stdSimplex.δ (1 : Fin 2)) = fst (presheaves C) Δ[0] ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
        rw [h5, Category.assoc] at h4
        have h6 : uncurry (SSet.yonedaEquiv.symm
            (functionSpaceVertexEquiv (presheaves C) (presheaves C) (𝟙 (presheaves C)))) =
            fst (presheaves C) Δ[0] ≫ 𝟙 (presheaves C) := by
          apply curry_injective; rw [curry_uncurry]
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
        rw [h6] at h4
        have h7 := congrArg (lift (𝟙 (presheaves C)) (stdSimplex.isTerminalObj₀.from (presheaves C)) ≫ ·) h4
        simpa [Category.assoc] using h7)
      (by
        have h1 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eu.edge =
            SSet.yonedaEquiv.symm
              (functionSpaceVertexEquiv (presheaves C) (presheaves C) (CoveringSievePlus.plus J)) := by
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact eu.tgt_eq
        have h4 := congrArg uncurry h1
        rw [uncurry_natural_left] at h4
        have h5 : (presheaves C ◁ stdSimplex.δ (0 : Fin 2)) = fst (presheaves C) Δ[0] ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
        rw [h5, Category.assoc] at h4
        have h6 : uncurry (SSet.yonedaEquiv.symm
            (functionSpaceVertexEquiv (presheaves C) (presheaves C) (CoveringSievePlus.plus J))) =
            fst (presheaves C) Δ[0] ≫ CoveringSievePlus.plus J := by
          apply curry_injective; rw [curry_uncurry]
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
        rw [h6] at h4
        have h7 := congrArg (lift (𝟙 (presheaves C)) (stdSimplex.isTerminalObj₀.from (presheaves C)) ≫ ·) h4
        simpa [Category.assoc] using h7)
  refine ⟨u, α, ?_, ?_⟩
  · intro F
    have hIsoE : IsIso (HomotopyCategory.homMk eα) := heα ▸ inferInstanceAs (IsIso iso.hom)
    have hEv := (PointwiseIsomorphisms.isIso_homMk_iff eα).1 hIsoE F
    have hedge : (eα.map (PointwiseIsomorphisms.evaluation (presheaves C) (presheaves C) F)).edge =
        (Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy F).edge := by
      have h1 := simplicialHomotopy_component_yoneda α F
      have h2 : SSet.yonedaEquiv.symm eα.edge ≫
          PointwiseIsomorphisms.evaluation (presheaves C) (presheaves C) F =
          IntervalCorrespondence.intervalEdge F ≫ α.h := by
        have hαh : α.h = uncurry (SSet.yonedaEquiv.symm eα.edge) := rfl
        rw [PointwiseIsomorphisms.evaluation, ← Category.assoc,
          CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id,
          ← Category.id_comp (SSet.yonedaEquiv.symm eα.edge),
          ← CartesianMonoidalCategory.lift_whiskerLeft (SSet.const F) (𝟙 _) _,
          Category.assoc, ← uncurry_eq, ← hαh]
      have h3 := congrArg SSet.yonedaEquiv (h2.trans h1.symm)
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3
      exact h3
    exact isIso_homMk_of_edge_eq _ _ hedge hEv
  · intro F
    let evF := PointwiseIsomorphisms.evaluation (presheaves C) (presheaves C) F
    have hComp : HomotopyCategory.homMk eα ≫ HomotopyCategory.homMk eu =
        HomotopyCategory.homMk eβ := by
      rw [heα, heu, Iso.hom_inv_id_assoc]
    have hMap := congrArg (SSet.mapHomotopyCategory evF).map hComp
    rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk] at hMap
    have hEdgeEval : ∀ {f g : presheaves C ⟶ presheaves C} (θ : SSet.Homotopy f g)
        (ed : EndP.Edge (functionSpaceVertexEquiv (presheaves C) (presheaves C) f)
          (functionSpaceVertexEquiv (presheaves C) (presheaves C) g)),
        uncurry (SSet.yonedaEquiv.symm ed.edge) = θ.h →
        (ed.map evF).edge =
          (Edge.ofSimplicialObjectHomotopy θ.toSimplicialObjectHomotopy F).edge := by
      intro f g θ ed hed
      have h1 := simplicialHomotopy_component_yoneda θ F
      have h2 : SSet.yonedaEquiv.symm ed.edge ≫ evF =
          IntervalCorrespondence.intervalEdge F ≫ θ.h := by
        dsimp only [evF]
        rw [PointwiseIsomorphisms.evaluation, ← Category.assoc,
          CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id,
          ← Category.id_comp (SSet.yonedaEquiv.symm ed.edge),
          ← CartesianMonoidalCategory.lift_whiskerLeft (SSet.const F) (𝟙 _) _,
          Category.assoc, ← uncurry_eq, hed]
      have h3 := congrArg SSet.yonedaEquiv (h2.trans h1.symm)
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3
      exact h3
    have hα_ed := hEdgeEval α eα rfl
    have hu_ed := hEdgeEval u eu rfl
    have hβ_ed : (eβ.map evF).edge =
        (Edge.ofSimplicialObjectHomotopy (maxSectionToForgetLeft J).toSimplicialObjectHomotopy
          ((sourceRestriction J ≫ CoveringSievePlus.projectionRightExtension J).app (op ⦋0⦌) F)).edge := by
      let θβ : SSet.Homotopy mid (CoveringSievePlus.plus J) :=
        simplicialHomotopyOfCylinder βH
          (by
            dsimp only [βH, mid]
            rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, (maxSectionToForgetLeft J).h₀,
              Category.assoc])
          (by
            dsimp only [βH]
            rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, (maxSectionToForgetLeft J).h₁,
              Category.assoc]; rfl)
      have h1 := hEdgeEval θβ eβ (by
        change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry βH))) = βH
        rw [Equiv.symm_apply_apply, uncurry_curry])
      rw [h1]
      have h2 := simplicialHomotopy_component_yoneda θβ F
      have h3 := simplicialHomotopy_component_yoneda (maxSectionToForgetLeft J)
        ((sourceRestriction J ≫ CoveringSievePlus.projectionRightExtension J).app (op ⦋0⦌) F)
      apply SSet.yonedaEquiv.symm.injective
      rw [h2, h3]
      have hθβ : θβ.h = βH := rfl
      rw [hθβ]
      dsimp only [βH]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          ← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp,
          CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    have hV (K : presheaves C ⟶ presheaves C) :
        evF.app (op ⦋0⦌) (functionSpaceVertexEquiv (presheaves C) (presheaves C) K) =
          K.app (op ⦋0⦌) F := by
      change (evalAtVertex F (presheaves C)).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (presheaves C) (presheaves C) K) = _
      exact eval_functionSpaceVertex K F
    have haux : ∀ {x y z x' y' z' : (presheaves C) _⦋0⦌}
        (hx : x = x') (hy : y = y') (hz : z = z')
        (a : (presheaves C).Edge x y) (b : (presheaves C).Edge y z) (c : (presheaves C).Edge x z)
        (a' : (presheaves C).Edge x' y') (b' : (presheaves C).Edge y' z')
        (c' : (presheaves C).Edge x' z'),
        a.edge = a'.edge → b.edge = b'.edge → c.edge = c'.edge →
        HomotopyCategory.homMk a ≫ HomotopyCategory.homMk b = HomotopyCategory.homMk c →
        HomotopyCategory.homMk a' ≫ HomotopyCategory.homMk b' = HomotopyCategory.homMk c' := by
      rintro _ _ _ _ _ _ rfl rfl rfl a b c a' b' c' ha hb hc h
      rw [← Edge.ext ha, ← Edge.ext hb, ← Edge.ext hc]; exact h
    let ea' := Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy F
    let eb' := u.app F
    let ec' := Edge.ofSimplicialObjectHomotopy (maxSectionToForgetLeft J).toSimplicialObjectHomotopy
      ((sourceRestriction J ≫ CoveringSievePlus.projectionRightExtension J).app (op ⦋0⦌) F)
    have hx : evF.app (op ⦋0⦌) (functionSpaceVertexEquiv (presheaves C) (presheaves C) mid) =
        mid.app (op ⦋0⦌) F := hV mid
    have hy : evF.app (op ⦋0⦌) (functionSpaceVertexEquiv (presheaves C) (presheaves C) (𝟙 (presheaves C))) =
        F := hV (𝟙 (presheaves C))
    have hz : evF.app (op ⦋0⦌) (functionSpaceVertexEquiv (presheaves C) (presheaves C) (CoveringSievePlus.plus J)) =
        (CoveringSievePlus.plus J).app (op ⦋0⦌) F := hV (CoveringSievePlus.plus J)
    exact haux hx hy hz (eα.map evF) (eu.map evF) (eβ.map evF) ea' eb' ec'
      hα_ed hu_ed hβ_ed hMap

/-- **HTT Remark 6.2.2.13 (`𝟙 ⟶ plus J`).** A natural transformation from the identity
endofunctor of `presheaves C` to `CoveringSievePlus.plus J`, satisfying the defining triangle
`plusUnit_triangle`. It is not canonical: it depends on a chosen inverse of the equivalence
`areHomotopic_plusComparisonLeft`, extracted by choice. The canonical unit, built from the
inverse of the restricted projection comparison (invertible by
`CoveringSievePlus.maximalCoverComparison_isIso`), is `CoveringSievePlus.plusUnit`. -/
def plusUnit {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C) :
    LocalizationUnit (CoveringSievePlus.plus J) :=
  (exists_plusUnit_data J).choose

/-- The equivalence homotopy `α : e^* ∘ π_* ∘ s^* ⟶ 𝟙_{P(C)}` paired with `plusUnit J`. -/
def plusUnitLeftEquiv {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C) :
    SSet.Homotopy
      (sourceRestriction J ≫ CoveringSievePlus.projectionRightExtension J ≫ restrict (maxSection J))
      (𝟙 (presheaves C)) :=
  (exists_plusUnit_data J).choose_spec.choose

/-- At every presheaf `F`, the component `α_F : s^*(π_* e^* F) ⟶ F` is an isomorphism in
`(presheaves C).HomotopyCategory`. -/
theorem isIso_plusUnitLeftEquiv {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (F : (presheaves C) _⦋0⦌) :
    IsIso (HomotopyCategory.homMk
      (Edge.ofSimplicialObjectHomotopy (plusUnitLeftEquiv J).toSimplicialObjectHomotopy F)) :=
  (exists_plusUnit_data J).choose_spec.choose_spec.1 F

/-- **HTT Remark 6.2.2.13 (component arrow `F ⟶ F†`).** -/
@[expose]
def plusUnitAt {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    (F : (presheaves C) _⦋0⦌) : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C :=
  SSet.yonedaEquiv.symm ((plusUnit J).app F).edge

/-- **HTT Remark 6.2.2.13 (defining triangle).** For every presheaf `F`, in
`(presheaves C).HomotopyCategory`, the composite `s^*(π_* e^* F) --(α_F)--> F --(u_F)--> F†`
equals `s^*(η_ρ, π_* e^* F) : s^*(π_* e^* F) ⟶ ρ!(π_* e^* F) = F†`. -/
theorem plusUnit_triangle {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (F : (presheaves C) _⦋0⦌) :
    HomotopyCategory.homMk
        (Edge.ofSimplicialObjectHomotopy (plusUnitLeftEquiv J).toSimplicialObjectHomotopy F) ≫
      HomotopyCategory.homMk ((plusUnit J).app F) =
    HomotopyCategory.homMk
      (Edge.ofSimplicialObjectHomotopy (maxSectionToForgetLeft J).toSimplicialObjectHomotopy
        ((sourceRestriction J ≫ CoveringSievePlus.projectionRightExtension J).app (op ⦋0⦌) F)) :=
  (exists_plusUnit_data J).choose_spec.choose_spec.2 F


/-! ### Cofinality of the fiber inclusion (HTT Remark 6.2.2.10) -/

/-- The identity point of `T_{/t}` lies over `t`. -/
theorem parameterOvercategoryIdentity_projection {T : SSet.{u}} (t : T _⦋0⦌) :
    parameterOvercategoryIdentity t ≫ simplicialOvercategoryProjection (SSet.const t) =
      SSet.const t := by
  rw [simplicialOvercategoryProjection_homEquiv, parameterOvercategoryIdentity_evaluation,
    SSet.comp_const]

/-- The pullback `C⁺ ×_{Cov(C)} Cov(C)_{/y}` of the sieve projection `π` along the overcategory
projection of a vertex `y` of `Cov(C)`. -/
abbrev plusOverPullback {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌) : SSet.{u} :=
  pullback (CoveringSievePlus.projection J)
    (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J))

/-- The inclusion `i : π⁻¹{y} ⟶ C⁺ ×_{Cov(C)} Cov(C)_{/y}` of the strict fiber, sending a vertex
of the fiber to itself paired with the identity of `y`. -/
def plusFiberToOverPullback {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌) :
    FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y ⟶ plusOverPullback J y :=
  pullback.lift (FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y)
    (stdSimplex.isTerminalObj₀.from _ ≫ parameterOvercategoryIdentity y) (by
      rw [Category.assoc, parameterOvercategoryIdentity_projection, SSet.comp_const,
        FiberwiseKanMap.fiberIn, pullback.condition, SSet.comp_const])

@[reassoc (attr := simp)]
theorem plusFiberToOverPullback_fst {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌) :
    plusFiberToOverPullback J y ≫ pullback.fst _ _ =
      FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y :=
  pullback.lift_fst _ _ _

/-- **HTT Remark 6.2.2.10 (cofinality).** For every vertex `y = (C, C⁽⁰⁾_{/C})` of `Cov(C)`, the
inclusion `π⁻¹{y} ⟶ C⁺ ×_{Cov(C)} Cov(C)_{/y}` is cofinal. Together with
`categoricalEquivalences_plusFiberComparison` (`C⁽⁰⁾_{/C} ≃ π⁻¹{y}`) this is the printed inclusion
`C⁽⁰⁾_{/C} ≃ π⁻¹{y} ⊆ C⁺ ×_{Cov(C)} Cov(C)_{/y}`. The proof pulls back the cofinal identity point
`{y} ⟶ Cov(C)_{/y}` along the coCartesian fibration `C⁺ ×_{Cov(C)} Cov(C)_{/y} ⟶ Cov(C)_{/y}`. -/
theorem isCofinal_plusFiberToOverPullback {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌) :
    IsCofinal (plusFiberToOverPullback J y) := by
  let : (covInfinityCat J).Quasicategory := quasicategory_covInfinityCat J
  let σ : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J := SSet.const y
  have hRight : IsPullback (pullback.snd (CoveringSievePlus.projection J)
        (simplicialOvercategoryProjection σ))
      (pullback.fst (CoveringSievePlus.projection J) (simplicialOvercategoryProjection σ))
      (simplicialOvercategoryProjection σ) (CoveringSievePlus.projection J) :=
    (IsPullback.of_hasPullback _ _).flip
  have hBig : IsPullback
      (pullback.snd (CoveringSievePlus.projection J) (FiberwiseKanMap.point y))
      (plusFiberToOverPullback J y ≫ pullback.fst _ _)
      (parameterOvercategoryIdentity y ≫ simplicialOvercategoryProjection σ)
      (CoveringSievePlus.projection J) := by
    rw [plusFiberToOverPullback_fst, parameterOvercategoryIdentity_projection]
    exact (IsPullback.of_hasPullback _ _).flip
  have hTop : IsPullback
      (pullback.snd (CoveringSievePlus.projection J) (FiberwiseKanMap.point y))
      (plusFiberToOverPullback J y) (parameterOvercategoryIdentity y)
      (pullback.snd (CoveringSievePlus.projection J) (simplicialOvercategoryProjection σ)) := by
    refine IsPullback.of_bot hBig ?_ hRight
    unfold plusFiberToOverPullback
    rw [pullback.lift_snd]
    congr 1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hCocart : IsCocartesianFibration
      (pullback.snd (CoveringSievePlus.projection J) (simplicialOvercategoryProjection σ)) :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCocartesianFibration_sieveProjection J)
  exact IsCofinal.of_isPullback_isCocartesianFibration hTop
    (isCofinal_parameterOvercategoryIdentity y) hCocart

end

end HigherToposTheory
