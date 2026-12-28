module

public import HigherToposTheory.Chapter2.FiberFinalSubcomplex
public import HigherToposTheory.Chapter2.RightMappingSpaces
public import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
public import HigherToposTheory.Chapter6.ClassifyingObjectCharacterization.Core
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.SliceGeometricMorphism
public import HigherToposTheory.Chapter7.IndexedArrowPointComma

import HigherToposTheory.Chapter2.BifibrationOpposite
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter5.PresentableRightLimitSections
import HigherToposTheory.Chapter6.ToposSectionLimits
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter6.UniversalArrows
import HigherToposTheory.Chapter6.RelativeHomotopyOriginalSlices
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter5.RightFibrationColimits
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CompactlyGeneratedEquivalence
import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
import HigherToposTheory.Chapter6.ConnectivityLocalization
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.SlicePullbackComparison
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.CellLikeSliceShapeEquivalence
import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
# Total comma of étale-locally-constant compact arrows

An arrow belongs to the class when its object in the target slice is constant with
compact anima values on a small effective-epimorphic cover. The class contains
identities and is stable under pullback. The resulting Cartesian fibration has a
tautological source colimit with the original apex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.SliceClassification (sliceOver sliceOne sliceProj)
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint leftJoinExtensionsProjection sectionSpace sectionSpaceHomEquiv
  functionSpaceDiagramPoint uncurry_functionSpaceDiagramPoint sectionSpacePostcompose)
open HigherToposTheory.PointwiseKanExtension (strictSectionVertexEquiv strictSectionVertexEquiv_parameter
  sectionSpaceParameterFamily sectionSpaceParameterFamily_eq)
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv_comp_postcompose)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Private helpers -/

private theorem mapHomotopyCategory_comp_eq {A B C : SSet.{u + 1}} (f : A ⟶ B) (g : B ⟶ C) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

/-! ### Section 1: Étale-locally-constant compact objects and arrows -/

/-- An object `x` of a quasicategory `Z` is **étale-locally constant with compact anima values**
if there is a small colimit cone `c : simplicialRightCone K ⟶ Z` whose apex admits an effective
epimorphism `e` to a final object `t` of `Z`, such that on every chart `U = c(k)` (`k : K _⦋0⦌`),
the slice pullback `π^*(x)` is isomorphic in `h(Z_{/U})` to `q^*(C)` for a geometric morphism
`q : Z_{/U} ⟶ spaces.{u}` and a compact space `C : spaces.{u} _⦋0⦌`. -/
def IsEtaleLocallyConstantCompact {Z : SSet.{u + 1}} [Z.Quasicategory]
    (x : Z _⦋0⦌) : Prop :=
  ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
    (c : simplicialRightCone K ⟶ Z) (_ : IsColimitDiagram c)
    (t : Z _⦋0⦌) (_ : IsFinal Z t)
    (e : Z.Edge (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) t)
    (_ : IsEffectiveEpimorphism e),
    ∀ k : K _⦋0⦌,
      let U := (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k
      ∃ (π : GeometricMorphism.{u, u + 1} (sliceOver U) Z)
        (_ : IsQuasicategoryLeftAdjoint (sliceProj U) π.inverseImage)
        (q : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u})
        (C : spaces.{u} _⦋0⦌)
        (_ : IsCompactObject.{u + 1, u} C),
        Nonempty ((mapHomotopyCategory π.inverseImage).obj (HomotopyCategory.mk x) ≅
          (mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk C))

/-- The small effective cover and compact constant charts of an étale-locally-constant
compact object in the original slices. -/
theorem isEtaleLocallyConstantCompact_iff {Z : SSet.{u + 1}} [Z.Quasicategory]
    (x : Z _⦋0⦌) :
    IsEtaleLocallyConstantCompact x ↔
      ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
        (c : simplicialRightCone K ⟶ Z) (_ : IsColimitDiagram c)
        (t : Z _⦋0⦌) (_ : IsFinal Z t)
        (e : Z.Edge (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) t)
        (_ : IsEffectiveEpimorphism e),
        ∀ k : K _⦋0⦌,
          let U := (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k
          ∃ (π : GeometricMorphism.{u, u + 1} (sliceOver U) Z)
            (_ : IsQuasicategoryLeftAdjoint (sliceProj U) π.inverseImage)
            (q : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u})
            (C : spaces.{u} _⦋0⦌)
            (_ : IsCompactObject.{u + 1, u} C),
            Nonempty ((mapHomotopyCategory π.inverseImage).obj (HomotopyCategory.mk x) ≅
              (mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk C)) :=
  Iff.rfl

/-- `IsEtaleLocallyConstantCompact` is invariant under isomorphism in the homotopy category. -/
theorem IsEtaleLocallyConstantCompact.of_iso {Z : SSet.{u + 1}} [Z.Quasicategory]
    {x y : Z _⦋0⦌} (hiso : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y))
    (hx : IsEtaleLocallyConstantCompact x) :
    IsEtaleLocallyConstantCompact y := by
  obtain ⟨iso⟩ := hiso
  obtain ⟨K, hK, c, hc, t, ht, e, he, hcharts⟩ := hx
  refine ⟨K, hK, c, hc, t, ht, e, he, fun k ↦ ?_⟩
  obtain ⟨π, hπ, q, C, hC, ⟨isoC⟩⟩ := hcharts k
  exact ⟨π, hπ, q, C, hC, ⟨((mapHomotopyCategory π.inverseImage).mapIso iso).symm ≪≫ isoC⟩⟩

/-- A finite discrete space is compact. -/
theorem isCompactObject_of_finite_discreteKan (A : Type u) [Finite A] :
    IsCompactObject.{u + 1, u} (spaces.ofKan (discreteKan A)) := by
  -- As in the discrete-space witness for the finite retract characterization.
  have : (discreteKan A).obj.HasDimensionLT 1 := ⟨fun n hn ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine Set.eq_univ_of_forall fun a ↦ ?_
    exact (discreteKan A).obj.σ_mem_degenerate (0 : Fin (n + 1)) a⟩
  have : (discreteKan A).obj.Finite := finite_of_hasDimensionLT _ 1 fun n _ ↦ by
    have : Finite ((discreteKan A).obj _⦋n⦌) := inferInstanceAs (Finite A)
    exact Subtype.finite
  exact isCompactObject_spaces_of_finite _ (𝟙 _) (by
    exact simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance)

/-- A constant object with compact value admits the single chart at a final object. -/
theorem IsEtaleLocallyConstantCompact.of_constant {Z : SSet.{u + 1}} [Z.Quasicategory]
    (q : GeometricMorphism.{u, u + 1} Z spaces.{u}) {C : spaces.{u} _⦋0⦌}
    (hC : IsCompactObject.{u + 1, u} C) :
    IsEtaleLocallyConstantCompact (q.inverseImage.app (op ⦋0⦌) C) := by
  obtain ⟨t, ht⟩ := exists_isFinal_of_admitsFiniteColimits_op q.sourceTopos.admitsFiniteColimits_op
  let K : SSet.{u + 1} := Δ[0]
  have hK : FunctorToTypes.Small.{u} K := fun d ↦
    small_of_injective (f := fun s : K.obj d ↦ stdSimplex.asOrderHom s)
      fun _ _ h ↦ stdSimplex.ext _ _ fun i ↦ congrArg (fun φ ↦ φ i) h
  let c : simplicialRightCone K ⟶ Z := SSet.const t
  have hc : IsColimitDiagram c :=
    isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) t
  have hv : c.app (op ⦋0⦌) (simplicialRightConeVertex K) = t := const_app_zero_vertex _ _
  let e := (Edge.id t).ofEq hv.symm rfl
  have he : IsEffectiveEpimorphism e := by
    dsimp [e]
    generalize c.app (op ⦋0⦌) (simplicialRightConeVertex K) = v at hv ⊢
    subst v
    convert isEffectiveEpimorphism_id t using 1
    exact Edge.ext rfl
  refine ⟨K, hK, c, hc, t, ht, e, he, fun k ↦ ?_⟩
  let U := (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k
  obtain ⟨π, hπ, -⟩ := q.sourceTopos.exists_geometricMorphism_slice U
  exact ⟨π, hπ, π.comp q, C, hC, ⟨Iso.refl _⟩⟩

/-- Every final object of an ∞-topos is locally constant with the one-point compact value. -/
theorem IsEtaleLocallyConstantCompact.of_isFinal {Z : SSet.{u + 1}} [Z.Quasicategory]
    (hZ : IsInfinityTopos.{u, u + 1} Z) {t : Z _⦋0⦌} (ht : IsFinal Z t) :
    IsEtaleLocallyConstantCompact t := by
  obtain ⟨q⟩ := hZ.nonempty_geometricMorphism_to_spaces
  let pt : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan PUnit.{u + 1})
  have hpt : IsFinal spaces.{u} pt := isFinal_ofKan_discreteKan PUnit.{u + 1}
  have hq : IsFinal Z (q.inverseImage.app (op ⦋0⦌) pt) :=
    isFinal_of_isLeftExact q.targetTopos.admitsFiniteColimits_op q.leftExact hpt
  obtain ⟨s⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hq).isTerminal_homotopyCategory
  obtain ⟨t'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  exact (of_constant q (isCompactObject_of_finite_discreteKan PUnit.{u + 1})).of_iso
    ⟨s.uniqueUpToIso t'⟩

/-- Inverse image along any geometric morphism of ∞-topoi preserves
`IsEtaleLocallyConstantCompact` (pulling back the small effective-epi cover and slice charts via
`sliceGeometricMorphism` and `isIso_sliceBaseChangeMate`). -/
theorem IsEtaleLocallyConstantCompact.of_geometricMorphism {Z' Z : SSet.{u + 1}}
    [Z'.Quasicategory] [Z.Quasicategory]
    (φ : GeometricMorphism.{u, u + 1} Z' Z) {x : Z _⦋0⦌}
    (hx : IsEtaleLocallyConstantCompact x) :
    IsEtaleLocallyConstantCompact (φ.inverseImage.app (op ⦋0⦌) x) := by
  obtain ⟨K, hK, c, hc, t, ht, e, he, hcharts⟩ := hx
  let c' : simplicialRightCone K ⟶ Z' := c ≫ φ.inverseImage
  have hc' : IsColimitDiagram c' := φ.adjunction.isColimitDiagram_comp c hc
  let t' : Z' _⦋0⦌ := φ.inverseImage.app (op ⦋0⦌) t
  have ht' : IsFinal Z' t' :=
    isFinal_of_isLeftExact φ.targetTopos.admitsFiniteColimits_op φ.leftExact ht
  let e' : Z'.Edge (c'.app (op ⦋0⦌) (simplicialRightConeVertex K)) t' := e.map φ.inverseImage
  have he' : IsEffectiveEpimorphism e' :=
    he.map_of_leftExact_leftAdjoint φ.leftExact φ.adjunction
  refine ⟨K, hK, c', hc', t', ht', e', he', fun k ↦ ?_⟩
  let U := (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k
  let U' := (simplicialRightConeDiagram.app K ≫ c').app (op ⦋0⦌) k
  obtain ⟨π, hπ, q, C, hC, ⟨isoC⟩⟩ := hcharts k
  obtain ⟨π', hπ', -⟩ := φ.sourceTopos.exists_geometricMorphism_slice U'
  let φ_U : GeometricMorphism.{u, u + 1} (sliceOver U') (sliceOver U) :=
    CellLikeSliceShapeEquivalence.sliceGeometricMorphism φ U
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory (SSet.const U)
  have : (sliceOver U').Quasicategory := quasicategory_simplicialOvercategory (SSet.const U')
  obtain ⟨adj_U⟩ := hπ.nonempty_adjunction
  obtain ⟨adj_U'⟩ := hπ'.nonempty_adjunction
  let mate := CellLikeSliceShapeEquivalence.sliceBaseChangeMate φ U adj_U adj_U'
    (HomotopyCategory.mk x)
  have hmateIso : IsIso mate :=
    CellLikeSliceShapeEquivalence.isIso_sliceBaseChangeMate φ U hπ hπ' adj_U adj_U'
      (HomotopyCategory.mk x)
  let q' : GeometricMorphism.{u, u + 1} (sliceOver U') spaces.{u} := φ_U.comp q
  have hq'_obj :
      (mapHomotopyCategory q'.inverseImage).obj (HomotopyCategory.mk C) =
        (mapHomotopyCategory (CellLikeSliceShapeEquivalence.sliceInverseImage φ U)).obj
          ((mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk C)) := by
    change (mapHomotopyCategory (q.inverseImage ≫ φ_U.inverseImage)).obj (HomotopyCategory.mk C) = _
    rw [CellLikeSliceShapeEquivalence.sliceGeometricMorphism_inverseImage,
      mapHomotopyCategory_comp_eq]
    rfl
  refine ⟨π', hπ', q', C, hC, ⟨(asIso mate).symm ≪≫
    (mapHomotopyCategory (CellLikeSliceShapeEquivalence.sliceInverseImage φ U)).mapIso isoC ≪≫
    eqToIso hq'_obj.symm⟩⟩

/-- Categorical equivalences between ∞-topoi preserve and reflect
`IsEtaleLocallyConstantCompact`. -/
theorem IsEtaleLocallyConstantCompact.iff_of_categoricalEquivalences
    {Z Z' : SSet.{u + 1}} [Z.Quasicategory] [Z'.Quasicategory]
    (hZ : IsInfinityTopos.{u, u + 1} Z) (hZ' : IsInfinityTopos.{u, u + 1} Z')
    {u : Z ⟶ Z'} (hu : categoricalEquivalences u) (x : Z _⦋0⦌) :
    IsEtaleLocallyConstantCompact x ↔ IsEtaleLocallyConstantCompact (u.app (op ⦋0⦌) x) := by
  obtain ⟨v, huv, hvu⟩ := PresheafToposCotensors.exists_homotopyInverse hu
  have hv : categoricalEquivalences v :=
    (SSet.categoricalEquivalences_iff_exists_inverse v).2
      ⟨u, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hvu,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 huv⟩
  obtain ⟨φu, hφu, -⟩ := EtaleSliceFibration.isEtaleLeftGeometricMorphism_of_categoricalEquivalences
    hZ hZ' hu
  obtain ⟨φv, hφv, -⟩ := EtaleSliceFibration.isEtaleLeftGeometricMorphism_of_categoricalEquivalences
    hZ' hZ hv
  constructor
  · intro hx
    have h := hx.of_geometricMorphism φu
    rwa [hφu] at h
  · intro hux
    have h := hux.of_geometricMorphism φv
    rw [hφv] at h
    have hiso : Nonempty (HomotopyCategory.mk (v.app (op ⦋0⦌) (u.app (op ⦋0⦌) x)) ≅
        HomotopyCategory.mk x) := by
      exact CompactlyGeneratedEquivalence.homotopyCategory_iso_of_areHomotopic huv x
    exact h.of_iso hiso

attribute [local instance] quasicategory_simplicialOvercategory

/-- The class of arrows whose object in the target slice is étale-locally constant
with compact anima values. -/
def etaleLocallyConstantCompactArrows (Y : SSet.{u + 1}) [Y.Quasicategory] :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ Y) :=
  {f | IsEtaleLocallyConstantCompact (overcategoryVertex (Edge.mk' (SSet.yonedaEquiv f)))}

/-- Membership of a simplex map is tested in the slice over its target. -/
theorem mem_etaleLocallyConstantCompactArrows_iff_overcategoryVertex
    {Y : SSet.{u + 1}} [Y.Quasicategory] (f : (Δ[1] : SSet.{u + 1}) ⟶ Y) :
    f ∈ etaleLocallyConstantCompactArrows Y ↔
      IsEtaleLocallyConstantCompact (overcategoryVertex (Edge.mk' (SSet.yonedaEquiv f))) :=
  Iff.rfl

/-- Membership can be tested on the actual overcategory vertex of a typed edge. -/
theorem mem_etaleLocallyConstantCompactArrows_iff {Y : SSet.{u + 1}} [Y.Quasicategory]
    {A U : Y _⦋0⦌} (e : Edge A U) :
    SSet.yonedaEquiv.symm e.edge ∈ etaleLocallyConstantCompactArrows Y ↔
      IsEtaleLocallyConstantCompact (overcategoryVertex e) := by
  rw [mem_etaleLocallyConstantCompactArrows_iff_overcategoryVertex, Equiv.apply_symm_apply]
  rcases e with ⟨a, ha, hu⟩
  subst A
  subst U
  rfl

/-- Identities belong to the compact class, since they are final objects of their slices. -/
theorem const_mem_etaleLocallyConstantCompactArrows {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (U : Y _⦋0⦌) :
    SSet.const (X := (Δ[1] : SSet.{u + 1})) U ∈ etaleLocallyConstantCompactArrows Y := by
  have h : SSet.yonedaEquiv.symm (Edge.id U).edge = (SSet.const U : Δ[1] ⟶ Y) := by
    rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const]
  rw [← h, mem_etaleLocallyConstantCompactArrows_iff]
  exact IsEtaleLocallyConstantCompact.of_isFinal
    (isInfinityTopos_simplicialOvercategory hY U) (isFinal_overcategoryVertex_id U)

/-- The arrow in `fixedTargetArrowFiber (SSet.const z)` corresponding to a vertex of `sliceOver z`
via `overcategoryToFixedTargetArrowFiber` has underlying arrow `overVertexEdgeStruct z x`. -/
private theorem overcategoryToFixedTargetArrowFiber_app_overcategoryVertex
    {Y : SSet.{u + 1}} {x z : Y _⦋0⦌} (e : Edge x z) :
    (pullback.fst (arrowEndpoint Y 1) (SSet.const z)).app (op ⦋0⦌)
      ((overcategoryToFixedTargetArrowFiber (SSet.const z)).app (op ⦋0⦌)
        (overcategoryVertex e)) =
      (arrowVertexEquiv Y).symm (SSet.yonedaEquiv.symm e.edge) := by
  apply (arrowVertexEquiv Y).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← arrowVertexEdge_edge_eq]
  change (arrowVertexEdge ((overcategoryArrow (SSet.const z)).app (op ⦋0⦌)
    (overcategoryVertex e))).edge = e.edge
  rw [arrowVertexEdge_overcategoryArrow, overVertexEdgeStruct_overcategoryVertex]

/-- Membership of `f` in `etaleLocallyConstantCompactArrows Y` is equivalent to
`IsEtaleLocallyConstantCompact` of the corresponding vertex in `fixedTargetArrowFiber (SSet.const U)`. -/
theorem mem_etaleLocallyConstantCompactArrows_iff_fixedTargetFiber
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    {U : Y _⦋0⦌} (v : (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌) :
    arrowVertexEquiv Y ((pullback.fst (arrowEndpoint Y 1) (SSet.const U)).app (op ⦋0⦌) v) ∈
      etaleLocallyConstantCompactArrows Y ↔
    haveI : (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
      (EtaleSliceFibration.isInfinityTopos_targetEvalFiber hY U).quasicategory_ambient
    IsEtaleLocallyConstantCompact v := by
  let hFib := EtaleSliceFibration.isInfinityTopos_targetEvalFiber hY U
  let : (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    hFib.quasicategory_ambient
  let w := (pullback.fst (arrowEndpoint Y 1) (SSet.const U)).app (op ⦋0⦌) v
  have hw : (arrowEndpoint Y 1).app (op ⦋0⦌) w = U := by
    have h := ConcreteCategory.congr_hom (congr_app
      (pullback.condition (f := arrowEndpoint Y 1)
        (g := (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y))) (op ⦋0⦌)) v
    simpa only [w, NatTrans.comp_app, types_comp_apply, const_app_zero_vertex] using h
  let e := (arrowVertexEdge w).ofEq rfl hw
  have he : SSet.yonedaEquiv.symm e.edge = arrowVertexEquiv Y w := by
    change SSet.yonedaEquiv.symm (arrowVertexEdge w).edge = _
    rw [arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
  have hv : (overcategoryToFixedTargetArrowFiber (SSet.const U)).app (op ⦋0⦌)
      (overcategoryVertex e) = v := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, overcategoryToFixedTargetArrowFiber_app_overcategoryVertex,
        he, Equiv.symm_apply_apply]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← he, mem_etaleLocallyConstantCompactArrows_iff, ← hv]
  exact IsEtaleLocallyConstantCompact.iff_of_categoricalEquivalences
    (isInfinityTopos_simplicialOvercategory hY U) hFib
    (EtaleSliceFibration.categoricalEquivalences_targetEvalFiber_comparison hY U) _

open IntervalCorrespondence (intervalEdge intervalFace)

private theorem intervalEdge_endpoint {K : SSet.{u}} (x : K _⦋0⦌) (i : Fin 2) :
    edgeEndpointPoint (intervalEdge x) i = SSet.const x ≫ intervalFace K i := by
  fin_cases i
  · change edgeEndpointPoint (intervalEdge x) 0 = _
    rw [edgeEndpointPoint_zero]
    apply CartesianMonoidalCategory.hom_ext
    · simp [intervalEdge, intervalFace, SSet.comp_const]
    · simp [intervalEdge, intervalFace, stdSimplex.δ_one_eq_const, SSet.comp_const]
  · change edgeEndpointPoint (intervalEdge x) 1 = _
    rw [edgeEndpointPoint_one]
    apply CartesianMonoidalCategory.hom_ext
    · simp [intervalEdge, intervalFace, SSet.comp_const]
    · simp [intervalEdge, intervalFace, stdSimplex.δ_zero_eq_const, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
/-- **Pullback stability:** in any ∞-topos `Y`, `etaleLocallyConstantCompactArrows Y` is a
pullback-stable class of arrows (`IsPullbackStableArrowClass`). -/
theorem isPullbackStableArrowClass_etaleLocallyConstantCompactArrows
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) :
    IsPullbackStableArrowClass (etaleLocallyConstantCompactArrows Y) := by
  intro e heLim ht
  have hp : IsCartesianFibration (arrowEndpoint Y 1) :=
    EtaleSliceFibration.isCartesianFibration_targetEval hY
  have hc : IsCartesianEdge (arrowEndpoint Y 1) e :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram e).2 heLim
  let f := e ≫ arrowEndpoint Y 1
  obtain ⟨g', G, x, hG, hComp⟩ :=
    exists_arrowPullbackFunctor_with_component hp (f := f) e rfl hc
  obtain ⟨φ', hφ', -⟩ :=
    EtaleSliceFibration.exists_etaleGeometricMorphism_arrowPullback hY f ⟨G, hG⟩
  have hsource : (arrowPullbackCorrespondence f).sourceInclusion ≫
      pullback.fst (arrowEndpoint Y 1) f =
      pullback.fst (arrowEndpoint Y 1) (edgeEndpointPoint f 0) := by
    change (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint Y 1) f 0).inv ≫
      pullback.fst _ _ ≫ pullback.fst (arrowEndpoint Y 1) f = _
    rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
  have ht' : (pullback.fst (arrowEndpoint Y 1) (edgeEndpointPoint f 1)).app (op ⦋0⦌) x =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e) := by
    have h := calc
      stdSimplex.δ (0 : Fin 2) ≫ e =
          SSet.const x ≫ intervalFace _ 1 ≫ G.hom ≫ pullback.fst (arrowEndpoint Y 1) f := by
            have h := congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) hComp.symm
            simpa only [← Category.assoc, ← edgeEndpointPoint_one (intervalEdge x),
              intervalEdge_endpoint] using h
      _ = SSet.const x ≫ pullback.fst (arrowEndpoint Y 1) (edgeEndpointPoint f 1) := by
        have h := congrArg (fun k ↦ SSet.const (X := Δ[0]) x ≫ k ≫ pullback.fst (arrowEndpoint Y 1) f)
          G.atTarget
        exact (by simpa only [Category.assoc] using h :
          SSet.const x ≫ intervalFace _ 1 ≫ G.hom ≫ pullback.fst (arrowEndpoint Y 1) f =
            SSet.const x ≫ (arrowPullbackCorrespondence f).targetInclusion ≫
              pullback.fst (arrowEndpoint Y 1) f).trans
          (congrArg (SSet.const (X := Δ[0]) x ≫ ·) (arrowPullback_target_fst f))
    rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hs' : (pullback.fst (arrowEndpoint Y 1) (edgeEndpointPoint f 0)).app (op ⦋0⦌)
      (g'.app (op ⦋0⦌) x) = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e) := by
    have h := calc
      stdSimplex.δ (1 : Fin 2) ≫ e =
          SSet.const x ≫ intervalFace _ 0 ≫ G.hom ≫ pullback.fst (arrowEndpoint Y 1) f := by
            have h := congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) hComp.symm
            simpa only [← Category.assoc, ← edgeEndpointPoint_zero (intervalEdge x),
              intervalEdge_endpoint] using h
      _ = SSet.const (g'.app (op ⦋0⦌) x) ≫
          pullback.fst (arrowEndpoint Y 1) (edgeEndpointPoint f 0) := by
        have h := congrArg (fun k ↦ SSet.const (X := Δ[0]) x ≫ k ≫ pullback.fst (arrowEndpoint Y 1) f)
          G.atSource
        simpa only [Category.assoc, hsource, ← SSet.const_comp] using h
    rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have := φ'.sourceTopos.quasicategory_ambient
  have := φ'.targetTopos.quasicategory_ambient
  have hx := (mem_etaleLocallyConstantCompactArrows_iff_fixedTargetFiber hY x).1
    (by rw [ht']; exact ht)
  have hg := hx.of_geometricMorphism φ'
  rw [hφ'] at hg
  rw [← hs']
  exact (mem_etaleLocallyConstantCompactArrows_iff_fixedTargetFiber hY _).2 hg

/-! ### Section 2: Specialization of `indexedArrowPointComma` and strict fiber identification -/

/-- The total compact comma simplicial set for `F : Y _⦋0⦌`: pairs `(A ⟶ U, A ⟶ F)` where
`A ⟶ U` is étale-locally constant with compact anima values. -/
abbrev compactArrowPointComma (Y : SSet.{u + 1}) [Y.Quasicategory] (F : Y _⦋0⦌) : SSet.{u + 1} :=
  indexedArrowPointComma (etaleLocallyConstantCompactArrows Y) F

abbrev compactArrowPointCommaArrow (Y : SSet.{u + 1}) [Y.Quasicategory] (F : Y _⦋0⦌) :
    compactArrowPointComma Y F ⟶ arrowClassFullSubcategory (etaleLocallyConstantCompactArrows Y) :=
  indexedArrowPointCommaArrow (etaleLocallyConstantCompactArrows Y) F

abbrev compactArrowPointCommaSlice (Y : SSet.{u + 1}) [Y.Quasicategory] (F : Y _⦋0⦌) :
    compactArrowPointComma Y F ⟶ sliceOver F :=
  indexedArrowPointCommaSlice (etaleLocallyConstantCompactArrows Y) F

abbrev compactArrowPointCommaBase (Y : SSet.{u + 1}) [Y.Quasicategory] (F : Y _⦋0⦌) :
    compactArrowPointComma Y F ⟶ Y :=
  indexedArrowPointCommaBase (etaleLocallyConstantCompactArrows Y) F

abbrev compactArrowPointCommaEval (Y : SSet.{u + 1}) [Y.Quasicategory] (F : Y _⦋0⦌) :
    compactArrowPointComma Y F ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y :=
  indexedArrowPointCommaEval (etaleLocallyConstantCompactArrows Y) F

abbrev compactArrowPointCommaSource (Y : SSet.{u + 1}) [Y.Quasicategory] (F : Y _⦋0⦌) :
    compactArrowPointComma Y F ⟶ Y :=
  indexedArrowPointCommaSource (etaleLocallyConstantCompactArrows Y) F

abbrev compactArrowPointCommaSourceCone (Y : SSet.{u + 1}) [Y.Quasicategory] (F : Y _⦋0⦌) :
    simplicialRightCone (compactArrowPointComma Y F) ⟶ Y :=
  indexedArrowPointCommaSourceCone (etaleLocallyConstantCompactArrows Y) F

/-- The base projection of `compactArrowPointComma Y F` is a Cartesian fibration. -/
theorem isCartesianFibration_compactArrowPointCommaBase {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    IsCartesianFibration (compactArrowPointCommaBase Y F) :=
  isCartesianFibration_indexedArrowPointCommaBase_of_arrowTarget
    (isPullbackStableArrowClass_etaleLocallyConstantCompactArrows hY)
    (EtaleSliceFibration.isCartesianFibration_targetEval hY) F

/-- An edge of `compactArrowPointComma Y F` is Cartesian for `compactArrowPointCommaBase Y F`
if and only if its evaluation in `Fun(Δ¹, Y)` is a pullback square in `Y`. -/
theorem isCartesianEdge_compactArrowPointCommaBase_iff_isPullbackSquare
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌) (e : (Δ[1] : SSet.{u + 1}) ⟶ compactArrowPointComma Y F) :
    IsCartesianEdge (compactArrowPointCommaBase Y F) e ↔
      IsPullbackSquare (uncurry (e ≫ compactArrowPointCommaEval Y F)) :=
  isCartesianEdge_indexedArrowPointCommaBase_iff_isPullbackSquare
    (isPullbackStableArrowClass_etaleLocallyConstantCompactArrows hY)
    (isCartesianFibration_arrowTarget_iff_cospanLimits.1
      (EtaleSliceFibration.isCartesianFibration_targetEval hY)) F e

/-- Evaluation `compactArrowPointCommaEval Y F` sends Cartesian edges to pullback squares. -/
theorem isPullbackSquare_compactArrowPointCommaEval_of_isCartesianEdge
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌) {e : (Δ[1] : SSet.{u + 1}) ⟶ compactArrowPointComma Y F}
    (he : IsCartesianEdge (compactArrowPointCommaBase Y F) e) :
    IsPullbackSquare (uncurry (e ≫ compactArrowPointCommaEval Y F)) :=
  (isCartesianEdge_compactArrowPointCommaBase_iff_isPullbackSquare hY F e).1 he

/-- The slice projection `compactArrowPointCommaSlice Y F : compactArrowPointComma Y F ⟶ sliceOver F`
is cofinal. -/
theorem isCofinal_compactArrowPointCommaSlice {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    IsCofinal (compactArrowPointCommaSlice Y F) :=
  isCofinal_indexedArrowPointCommaSlice (etaleLocallyConstantCompactArrows Y)
    (const_mem_etaleLocallyConstantCompactArrows hY) F

/-- The canonical tautological source cone on `compactArrowPointComma Y F` (with literal apex `F`)
is a colimit diagram. -/
theorem isColimitDiagram_compactArrowPointCommaSourceCone {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    IsColimitDiagram (compactArrowPointCommaSourceCone Y F) :=
  isColimitDiagram_indexedArrowPointCommaSourceCone (etaleLocallyConstantCompactArrows Y)
    (const_mem_etaleLocallyConstantCompactArrows hY) F

/-- Existential form of the total-source colimit theorem specialized to
`etaleLocallyConstantCompactArrows Y`. -/
theorem exists_colimitDiagram_compactArrowPointComma_source {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    ∃ c : simplicialRightCone (compactArrowPointComma Y F) ⟶ Y,
      simplicialRightConeDiagram.app _ ≫ c =
        compactArrowPointCommaSlice Y F ≫ sliceProj F ∧
      c.app (op ⦋0⦌) (simplicialRightConeVertex _) = F ∧ IsColimitDiagram c :=
  exists_colimitDiagram_indexedArrowPointComma_source (etaleLocallyConstantCompactArrows Y)
    (const_mem_etaleLocallyConstantCompactArrows hY) F

/-! #### Strict fiber over `U : Y _⦋0⦌` and representing object `π_U^* F` -/


/-! ### Strict fibers and their representing objects -/

set_option backward.isDefEq.respectTransparency false in
private def indexedArrowPointCommaFiberIsoData {Y : SSet.{u + 1}}
    (L : Set ((Δ[1] : SSet.{u + 1}) ⟶ Y)) (F U : Y _⦋0⦌) :
    {e : pullback (indexedArrowPointCommaBase L F) (SSet.const (X := Δ[0]) U) ≅
      pullback ((arrowClassFixedTargetSlice L (SSet.const U)).ι ≫
        pullback.fst (arrowEndpoint Y 1) (SSet.const U) ≫ arrowEndpoint Y 0) (sliceProj F) //
      e.hom ≫ pullback.snd _ _ = pullback.fst _ _ ≫ indexedArrowPointCommaSlice L F} := by
  let b : (Δ[0] : SSet.{u + 1}) ⟶ Y := SSet.const U
  let d := (arrowClassFullSubcategory L).ι ≫ arrowEndpoint Y 0
  let p := arrowClassTarget L
  let j := arrowClassFixedTargetSlice L b
  let s := j.ι ≫ pullback.fst (arrowEndpoint Y 1) b ≫ arrowEndpoint Y 0
  let I := (arrowClassFullSubcategory L).ι
  let t₀ := arrowEndpoint Y 1
  let a : pullback p b ⟶ pullback t₀ b :=
    pullback.lift (pullback.fst _ _ ≫ I) (pullback.snd _ _) (by
      rw [Category.assoc]; exact pullback.condition)
  have h : IsPullback (pullback.fst p b) a I (pullback.fst t₀ b) :=
    IsPullback.of_bot (by unfold a; rw [pullback.lift_snd]; exact IsPullback.of_hasPullback p b)
      (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback t₀ b)
  -- The same two pullback identifications as in `arrowClassTargetFiberIsoFullSlice`,
  -- with the projection equation retained for the next pasting.
  let j₀ := (arrowClassFullSubcategory L).preimageIsoPullback (pullback.fst t₀ b)
  let e : pullback p b ≅ j := h.flip.isoPullback ≪≫ j₀.symm
  have hpre : j₀.inv ≫ j.ι = pullback.fst (pullback.fst t₀ b) I := by
    rw [← Subcomplex.preimageIsoPullback_hom_fst, Iso.inv_hom_id_assoc]
  have hι : e.hom ≫ j.ι = a := by
    change (h.flip.isoPullback.hom ≫ j₀.inv) ≫ j.ι = a
    rw [Category.assoc, hpre, IsPullback.isoPullback_hom_fst]
  have he : e.hom ≫ s = pullback.fst p b ≫ d := by
    dsimp only [s]
    rw [← Category.assoc, hι, ← Category.assoc, pullback.lift_fst, Category.assoc]
  let A := indexedArrowPointCommaArrow L F
  let t : pullback (A ≫ p) b ⟶ pullback p b :=
    pullback.lift (pullback.fst _ _ ≫ A) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)
  have ht : IsPullback (pullback.fst (A ≫ p) b) t A (pullback.fst p b) :=
    IsPullback.of_bot
      (by rw [show t ≫ pullback.snd p b = pullback.snd (A ≫ p) b from pullback.lift_snd _ _ _]
          exact IsPullback.of_hasPullback (A ≫ p) b)
      (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback p b)
  let hBase := (ht.paste_horiz (IsPullback.of_hasPullback d (sliceProj F)).flip).flip
  let hE := (IsPullback.of_hasPullback (pullback.fst p b ≫ d) (sliceProj F)).of_iso
    (fst' := pullback.fst _ _ ≫ e.hom) (snd' := pullback.snd _ _) (f' := s) (g' := sliceProj F)
    (Iso.refl _) e (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simpa using he.symm) (by simp)
  let base : pullback (indexedArrowPointCommaBase L F) b ≅
      pullback (pullback.fst p b ≫ d) (sliceProj F) := hBase.isoPullback
  let e' : pullback (pullback.fst p b ≫ d) (sliceProj F) ≅ pullback s (sliceProj F) := hE.isoPullback
  refine ⟨base ≪≫ e', ?_⟩
  change (base.hom ≫ e'.hom) ≫ pullback.snd _ _ = _
  rw [Category.assoc, hE.isoPullback_hom_snd]
  exact hBase.isoPullback_hom_snd

/-- Pullback pasting identifies the strict fiber of the total comma with the restriction
of the represented right fibration to the fixed-target arrow class. -/
def indexedArrowPointCommaFiberIso {Y : SSet.{u + 1}}
    (L : Set ((Δ[1] : SSet.{u + 1}) ⟶ Y)) (F U : Y _⦋0⦌) :
    pullback (indexedArrowPointCommaBase L F) (SSet.const (X := Δ[0]) U) ≅
      pullback ((arrowClassFixedTargetSlice L (SSet.const U)).ι ≫
        pullback.fst (arrowEndpoint Y 1) (SSet.const U) ≫ arrowEndpoint Y 0) (sliceProj F) :=
  (indexedArrowPointCommaFiberIsoData L F U).val

/-- Compact-valued étale-locally-constant objects in the original join-model slice. -/
def compactSliceSubcategory {Y : SSet.{u + 1}} [Y.Quasicategory] (U : Y _⦋0⦌) :
    (sliceOver U).Subcomplex :=
  fullSubcategory (sliceOver U)
    (fun x ↦ IsEtaleLocallyConstantCompact (HomotopyCategory.objEquiv x))

/-- The compact slice is the full subcategory on the compact locally constant vertices. -/
theorem compactSliceSubcategory_eq_fullSubcategory {Y : SSet.{u + 1}} [Y.Quasicategory]
    (U : Y _⦋0⦌) :
    compactSliceSubcategory U = fullSubcategory (sliceOver U)
      (fun x ↦ IsEtaleLocallyConstantCompact (HomotopyCategory.objEquiv x)) := by
  rw [compactSliceSubcategory]

theorem mem_compactSliceSubcategory_obj_zero_iff {Y : SSet.{u + 1}} [Y.Quasicategory]
    {U : Y _⦋0⦌} (x : (sliceOver U) _⦋0⦌) :
    x ∈ (compactSliceSubcategory U).obj (op ⦋0⦌) ↔ IsEtaleLocallyConstantCompact x :=
  mem_fullSubcategory_obj_zero _ x

instance compactSliceSubcategory_quasicategory {Y : SSet.{u + 1}} [Y.Quasicategory]
    (U : Y _⦋0⦌) : (compactSliceSubcategory U).toSSet.Quasicategory :=
  fullSubcategory_quasicategory _

/-- The compact comma comparison of the two slice models retains the original map to the
fixed slice over `F`. -/
theorem categoricalEquivalences_compactFiberChartComparison_over_fixedTarget
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (F U : Y _⦋0⦌) :
    ∃ m : pullback ((compactSliceSubcategory U).ι ≫ sliceProj U) (sliceProj F) ⟶
        pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) U),
      categoricalEquivalences m ∧
        m ≫ pullback.fst _ _ ≫ compactArrowPointCommaSlice Y F = pullback.snd _ _ := by
  let b : (Δ[0] : SSet.{u + 1}) ⟶ Y := SSet.const U
  let c := overcategoryToFixedTargetArrowFiber b
  let hFib := EtaleSliceFibration.isInfinityTopos_targetEvalFiber hY U
  have := hFib.quasicategory_ambient
  let P : ObjectProperty (sliceOver U).HomotopyCategory := fun x ↦
    IsEtaleLocallyConstantCompact (HomotopyCategory.objEquiv x)
  let Q : ObjectProperty (fixedTargetArrowFiber b).HomotopyCategory := fun x ↦
    IsEtaleLocallyConstantCompact (HomotopyCategory.objEquiv x)
  have hPQ (x : (sliceOver U) _⦋0⦌) : P (HomotopyCategory.mk x) ↔
      Q (HomotopyCategory.mk (c.app (op ⦋0⦌) x)) :=
    IsEtaleLocallyConstantCompact.iff_of_categoricalEquivalences
      (isInfinityTopos_simplicialOvercategory hY U) hFib
      (EtaleSliceFibration.categoricalEquivalences_targetEvalFiber_comparison hY U) x
  have hR : arrowClassFixedTargetSlice (etaleLocallyConstantCompactArrows Y) b =
      fullSubcategory _ Q := by
    rw [arrowClassFixedTargetSlice_eq_fullSubcategory]
    congr 1
    funext x
    exact propext (mem_etaleLocallyConstantCompactArrows_iff_fixedTargetFiber hY
      (HomotopyCategory.objEquiv x))
  let l : (compactSliceSubcategory U : SSet.{u + 1}) ⟶ (fullSubcategory _ Q : SSet.{u + 1}) :=
    Subcomplex.lift ((fullSubcategory _ P).ι ≫ c)
      (range_le_fullSubcategory_of_vertices Q _ fun x ↦
        (hPQ x.val).1 ((mem_fullSubcategory_obj_zero P x.val).1 x.property))
  have hl : categoricalEquivalences l := by
    apply AccessibleLocalization.categoricalEquivalences_fullSubcategory_of_iff P Q c
      (EtaleSliceFibration.categoricalEquivalences_targetEvalFiber_comparison hY U) hPQ
    intro y z h
    exact ⟨fun hy ↦ IsEtaleLocallyConstantCompact.of_iso h hy,
      fun hz ↦ IsEtaleLocallyConstantCompact.of_iso (h.map Iso.symm) hz⟩
  let R := arrowClassFixedTargetSlice (etaleLocallyConstantCompactArrows Y) b
  let k : (compactSliceSubcategory U : SSet.{u + 1}) ⟶ (R : SSet.{u + 1}) :=
    l ≫ (Subcomplex.eqToIso hR.symm).hom
  have hk : categoricalEquivalences k :=
    categoricalEquivalences.comp_mem _ _ hl (categoricalEquivalences.of_isIso _)
  let d := (compactSliceSubcategory U).ι ≫ sliceProj U
  let e := R.ι ≫ pullback.fst (arrowEndpoint Y 1) b ≫ arrowEndpoint Y 0
  have hcomm : d = k ≫ e := by
    have hl₁ : k ≫ R.ι = (compactSliceSubcategory U).ι ≫ c := by
      dsimp only [k]
      rw [Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
      exact Subcomplex.lift_ι _ _
    dsimp only [e, d]
    rw [← Category.assoc, hl₁, Category.assoc]
    congr 1
    exact (overcategoryToFixedTargetArrowFiber_source b).symm
  let m : pullback d (sliceProj F) ⟶ pullback e (sliceProj F) :=
    pullback.lift (pullback.fst _ _ ≫ k) (pullback.snd _ _)
      (by rw [Category.assoc, ← hcomm, pullback.condition])
  have hf : quasicategoryIsofibrations (sliceProj F) :=
    (isRightFibration_simplicialOvercategoryProjection (SSet.const F)).isCartesianFibration
      |>.quasicategoryIsofibrations
  have : (R : SSet.{u + 1}).Quasicategory := by
    rw [show R = fullSubcategory _ Q from hR]
    exact fullSubcategory_quasicategory Q
  have hm : categoricalEquivalences m := categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _) hf hf
    ((Category.comp_id _).trans hcomm) (by simp) hk
    (categoricalEquivalences.id_mem Y) (categoricalEquivalences.id_mem (sliceOver F))
    (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm)
  let a := indexedArrowPointCommaFiberIso (etaleLocallyConstantCompactArrows Y) F U
  have ha : a.hom ≫ pullback.snd _ _ = pullback.fst _ _ ≫ compactArrowPointCommaSlice Y F :=
    (indexedArrowPointCommaFiberIsoData (etaleLocallyConstantCompactArrows Y) F U).property
  refine ⟨m ≫ a.inv, categoricalEquivalences.comp_mem _ _ hm (categoricalEquivalences.of_isIso _), ?_⟩
  rw [Category.assoc, ← ha, Iso.inv_hom_id_assoc, pullback.lift_snd]

/-- Restricting comparison of the two slice models compares the two compact comma fibers. -/
theorem categoricalEquivalences_compactFiberChartComparison {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F U : Y _⦋0⦌) :
    ∃ m : pullback ((compactSliceSubcategory U).ι ≫ sliceProj U) (sliceProj F) ⟶
        pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) U),
      categoricalEquivalences m := by
  obtain ⟨m, hm, _⟩ := categoricalEquivalences_compactFiberChartComparison_over_fixedTarget hY F U
  exact ⟨m, hm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The counit component at `F` gives a final vertex of the literal pullback over
the actual point `π_U^* F`. -/
theorem exists_final_sliceProjPullback_over_sliceInverseImage
    {Y : SSet.{u + 1}} [Y.Quasicategory] (U F : Y _⦋0⦌)
    (π : GeometricMorphism.{u, u + 1} (sliceOver U) Y)
    (hπ : IsQuasicategoryLeftAdjoint (sliceProj U) π.inverseImage) :
    ∃ w : (pullback (sliceProj U) (sliceProj F)) _⦋0⦌,
      (pullback.fst (sliceProj U) (sliceProj F)).app (op ⦋0⦌) w =
        π.inverseImage.app (op ⦋0⦌) F ∧
      IsFinal _ w := by
  obtain ⟨ε, hε⟩ := hπ.exists_isUniversalArrowTo
  let a := SliceClassification.homEdge ε F
  let g := sliceProj U
  let i := simplicialOvercategoryIsoShared (SSet.const (X := Δ[0]) F)
  let t := leftJoinExtensionsProjection (SSet.const (X := Δ[0]) F)
  let f := sliceProj F
  have hi : i.hom ≫ t = f := simplicialOvercategoryIsoShared_projection _
  have hj : i.inv ≫ f = t := by rw [← hi, Iso.inv_hom_id_assoc]
  let e : arrowsInto g F ≅ pullback g f :=
    pullbackSymmetry _ _ ≪≫
      ((IsPullback.of_hasPullback g t).of_iso
        (fst' := pullback.fst g t) (snd' := pullback.snd g t ≫ i.inv)
        (Iso.refl _) (Iso.refl _) i.symm (Iso.refl _)
        (by simp) (by simp) (by simp) (by simpa using hj.symm)).isoPullback
  have he : e.hom ≫ pullback.fst g f = arrowsIntoProjection g F := by
    dsimp only [e, arrowsIntoProjection, Iso.trans_hom]
    rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullbackSymmetry_hom_comp_fst]
  let v := arrowsIntoVertex g a
  have hv : IsFinal _ v := (isUniversalArrowTo_iff_isFinal g a).1 (hε F)
  refine ⟨e.hom.app (op ⦋0⦌) v, ?_, IsFinal.map_iso hv e⟩
  change (e.hom ≫ pullback.fst g f).app (op ⦋0⦌) v = _
  rw [he, arrowsIntoVertex_projection]
  rfl

/-- Pull back a trivial Kan fibration while keeping the left coordinate. -/
private theorem exists_trivialKanFibration_pullback_comp
    {A B C D : SSet.{u}} (i : A ⟶ D) (f : B ⟶ C) (p : C ⟶ D)
    (hf : trivialKanFibrations f) :
    ∃ k : pullback i (f ≫ p) ⟶ pullback i p, trivialKanFibrations k ∧
      k ≫ pullback.fst i p = pullback.fst i (f ≫ p) := by
  let k : pullback i (f ≫ p) ⟶ pullback i p :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f)
      (by rw [Category.assoc, pullback.condition])
  have hk : k ≫ pullback.fst i p = pullback.fst i (f ≫ p) := pullback.lift_fst _ _ _
  have hk' : k ≫ pullback.snd i p = pullback.snd i (f ≫ p) ≫ f := pullback.lift_snd _ _ _
  have hpb : IsPullback (pullback.snd i (f ≫ p)) k f (pullback.snd i p) :=
    IsPullback.of_bot
      (by rw [hk]; exact (IsPullback.of_hasPullback i (f ≫ p)).flip)
      hk'.symm (IsPullback.of_hasPullback i p).flip
  exact ⟨k, trivialKanFibrations.of_isPullback hpb hf, hk⟩

/-- The right fibration of arrows into `F` on the compact slice is represented there
by restricting the overcategory over `π_U^* F`. Both maps of the span are over the
compact slice and are trivial Kan fibrations. -/
theorem exists_compactSliceFiberRepresentingSpan {Y : SSet.{u + 1}} [Y.Quasicategory]
    (U F : Y _⦋0⦌) (π : GeometricMorphism.{u, u + 1} (sliceOver U) Y)
    (hπ : IsQuasicategoryLeftAdjoint (sliceProj U) π.inverseImage) :
    ∃ (M : SSet.{u + 1})
      (l : M ⟶ pullback ((compactSliceSubcategory U).ι ≫ sliceProj U) (sliceProj F))
      (r : M ⟶ pullback (compactSliceSubcategory U).ι
        (sliceProj (π.inverseImage.app (op ⦋0⦌) F))),
      trivialKanFibrations l ∧ trivialKanFibrations r ∧
      l ≫ pullback.fst _ _ = r ≫ pullback.fst _ _ := by
  obtain ⟨w, hw, hFin⟩ := exists_final_sliceProjPullback_over_sliceInverseImage U F π hπ
  let p := pullback.fst (sliceProj U) (sliceProj F)
  let f := sliceProj w
  let g := RelativeHomotopyBoundary.pointSliceMapTo p hw
  let q := sliceProj (π.inverseImage.app (op ⦋0⦌) F)
  let i := (compactSliceSubcategory U).ι
  have hq : g ≫ q = f ≫ p := RelativeHomotopyBoundary.pointSliceMapTo_projection p hw
  have hRight : IsRightFibration p := (isRightFibration_iff_rightFibrations _).2
    (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (IsPullback.of_hasPullback (sliceProj U) (sliceProj F)).flip
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection (SSet.const F))))
  obtain ⟨l, hl, hlf⟩ := exists_trivialKanFibration_pullback_comp i f p
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection w).1 hFin)
  obtain ⟨r, hr, hrf⟩ := exists_trivialKanFibration_pullback_comp i g q
    (RelativeHomotopyBoundary.pointSliceMapTo_trivialKanFibrations hRight hw)
  let e := pullbackRightPullbackFstIso (sliceProj U) (sliceProj F) i
  let e' := pullback.congrHom (f₂ := i) rfl hq.symm
  have he' : e'.hom ≫ pullback.fst i (g ≫ q) = pullback.fst i (f ≫ p) := by
    dsimp only [e']
    rw [pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
  exact ⟨_, l ≫ e.hom, e'.hom ≫ r,
    trivialKanFibrations.comp_mem _ _ hl (trivialKanFibrations.of_isIso _),
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _) hr, by
      rw [Category.assoc, pullbackRightPullbackFstIso_hom_fst, hlf, Category.assoc, hrf, he']⟩


/-! ### Section 3: Coherent target test section `s_T : U ↦ (T × U ⟶ U)` and external-vs-indexed cocone comparison -/

/-- The unrestricted total arrow-point comma `pullback (arrowEndpoint Y 0) (sliceProj T)`,
whose objects are pairs `(A ⟶ U, A ⟶ T)`. -/
abbrev arrowPointComma {Y : SSet.{u + 1}} (T : Y _⦋0⦌) : SSet.{u + 1} :=
  pullback (arrowEndpoint Y 0) (sliceProj T)

abbrev arrowPointCommaEval {Y : SSet.{u + 1}} (T : Y _⦋0⦌) :
    arrowPointComma T ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y :=
  pullback.fst (arrowEndpoint Y 0) (sliceProj T)

abbrev arrowPointCommaSlice {Y : SSet.{u + 1}} (T : Y _⦋0⦌) :
    arrowPointComma T ⟶ sliceOver T :=
  pullback.snd (arrowEndpoint Y 0) (sliceProj T)

abbrev arrowPointCommaBase {Y : SSet.{u + 1}} (T : Y _⦋0⦌) :
    arrowPointComma T ⟶ Y :=
  arrowPointCommaEval T ≫ arrowEndpoint Y 1

private def arrowSourcePullbackProj {C D : SSet.{u + 1}} (f : C ⟶ D) :
    pullback (arrowEndpoint D 0) f ⟶ D ⊗ C :=
  lift (pullback.fst (arrowEndpoint D 0) f ≫ arrowEndpoint D 1) (pullback.snd (arrowEndpoint D 0) f)

private theorem isPullback_arrowSourcePullbackProj {C D : SSet.{u + 1}} (f : C ⟶ D) :
    IsPullback (pullback.fst (arrowEndpoint D 0) f) (arrowSourcePullbackProj f)
      (lift (arrowEndpoint D 1) (arrowEndpoint D 0)) (𝟙 D ⊗ₘ f) := by
  have comm : pullback.fst (arrowEndpoint D 0) f ≫ lift (arrowEndpoint D 1) (arrowEndpoint D 0) =
      arrowSourcePullbackProj f ≫ (𝟙 D ⊗ₘ f) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, tensorHom_fst, arrowSourcePullbackProj,
        lift_fst_assoc, Category.comp_id]
    · rw [Category.assoc, lift_snd, Category.assoc, tensorHom_snd, arrowSourcePullbackProj,
        lift_snd_assoc, pullback.condition]
  refine IsPullback.of_isLimit' ⟨comm⟩ (PullbackCone.IsLimit.mk comm
    (fun s ↦ pullback.lift s.fst (s.snd ≫ snd D C) ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s m hm₁ hm₂ ↦ ?_))
  · have h := congrArg (· ≫ snd D D) s.condition
    simpa only [Category.assoc, lift_snd, tensorHom_snd] using h
  · exact pullback.lift_fst _ _ _
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [arrowSourcePullbackProj, Category.assoc, lift_fst, pullback.lift_fst_assoc]
      have h := congrArg (· ≫ fst D D) s.condition
      simpa only [Category.assoc, lift_fst, tensorHom_fst, Category.comp_id] using h
    · simp only [arrowSourcePullbackProj, Category.assoc, lift_snd, pullback.lift_snd]
  · apply pullback.hom_ext
    · rw [hm₁, pullback.lift_fst]
    · rw [pullback.lift_snd, ← hm₂, arrowSourcePullbackProj, Category.assoc, lift_snd]

/-- `arrowPointCommaBase T : arrowPointComma T ⟶ Y` is a coCartesian fibration, obtained as the
first leg of the base-changed arrow bifibration `arrowSourcePullbackProj (sliceProj T)`. -/
theorem isCocartesianFibration_arrowPointCommaBase {Y : SSet.{u + 1}} [Y.Quasicategory]
    (T : Y _⦋0⦌) :
    IsCocartesianFibration (arrowPointCommaBase T) := by
  have : (sliceOver T).op.Quasicategory := quasicategory_op
  have hBif : IsBifibration (arrowSourcePullbackProj (sliceProj T)) :=
    (isBifibration_arrowEndpoint Y).of_isPullback (isPullback_arrowSourcePullbackProj (sliceProj T))
  have : Y.op.Quasicategory := quasicategory_op
  have hOp := ((isBifibration_iff_bifibrationOp (arrowSourcePullbackProj (sliceProj T))).1 hBif).isCartesianFibration_snd
  have hfst : arrowSourcePullbackProj (sliceProj T) ≫ fst Y (sliceOver T) = arrowPointCommaBase T :=
    lift_fst _ _
  change IsCartesianFibration (SSet.opFunctor.map (arrowPointCommaBase T))
  rw [← hfst]
  rwa [bifibrationOp_snd] at hOp

/-- `arrowPointCommaEval T : arrowPointComma T ⟶ Fun(Δ¹, Y)` is a right fibration. -/
theorem isRightFibration_arrowPointCommaEval {Y : SSet.{u + 1}} [Y.Quasicategory]
    (T : Y _⦋0⦌) :
    IsRightFibration (arrowPointCommaEval T) := by
  have hslice := isRightFibration_simplicialOvercategoryProjection (SSet.const T : (Δ[0] : SSet.{u + 1}) ⟶ Y)
  have hpb := (IsPullback.of_hasPullback (arrowEndpoint Y 0) (sliceProj T)).flip
  rw [isRightFibration_iff_isCartesianFibration_and_isCartesianEdge] at hslice ⊢
  refine ⟨isCartesianFibration_of_isPullback hpb hslice.1, fun e ↦ ?_⟩
  exact isCartesianEdge_of_isPullback hpb e (hslice.2 (e ≫ arrowPointCommaSlice T))

/-- Every strict fiber of `arrowPointCommaBase T` over `U : Y _⦋0⦌` has a final object
(equivalent to `pullback (sliceProj U) (sliceProj T)`, represented by `π_U^* T`). -/
theorem exists_final_arrowPointCommaBase_fiber {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (T U : Y _⦋0⦌) :
    ∃ a : (pullback (arrowPointCommaBase T) (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌,
      SimplicialMap.IsHFinal a := by
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory (SSet.const U)
  have hFib := EtaleSliceFibration.isInfinityTopos_targetEvalFiber hY U
  have : (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    hFib.quasicategory_ambient
  let b : (Δ[0] : SSet.{u + 1}) ⟶ Y := SSet.const U
  have hLeft : IsPullback
      (pullback.fst (arrowPointCommaBase T) b)
      (pullback.lift (pullback.fst (arrowPointCommaBase T) b ≫ arrowPointCommaEval T)
        (pullback.snd (arrowPointCommaBase T) b)
        (by rw [Category.assoc]; exact pullback.condition))
      (arrowPointCommaEval T) (pullback.fst (arrowEndpoint Y 1) b) :=
    IsPullback.of_bot
      (by rw [pullback.lift_snd]; exact IsPullback.of_hasPullback (arrowPointCommaBase T) b)
      (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback (arrowEndpoint Y 1) b)
  let ePaste : pullback (arrowPointCommaBase T) b ≅
      pullback (pullback.fst (arrowEndpoint Y 1) b ≫ arrowEndpoint Y 0) (sliceProj T) :=
    (hLeft.paste_horiz (IsPullback.of_hasPullback (arrowEndpoint Y 0) (sliceProj T)).flip).flip.isoPullback
  let m : pullback (sliceProj U) (sliceProj T) ⟶
      pullback (pullback.fst (arrowEndpoint Y 1) b ≫ arrowEndpoint Y 0) (sliceProj T) :=
    pullback.map (sliceProj U) (sliceProj T)
      (pullback.fst (arrowEndpoint Y 1) b ≫ arrowEndpoint Y 0) (sliceProj T)
      (overcategoryToFixedTargetArrowFiber b) (𝟙 (sliceOver T)) (𝟙 Y)
      (by rw [Category.comp_id, overcategoryToFixedTargetArrowFiber_source]) (by simp)
  have hIsoFib : quasicategoryIsofibrations (sliceProj T) :=
    (isRightFibration_simplicialOvercategoryProjection (SSet.const T)).isCartesianFibration.quasicategoryIsofibrations
  have hm : categoricalEquivalences m :=
    categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
      hIsoFib hIsoFib
      (by rw [Category.comp_id, overcategoryToFixedTargetArrowFiber_source]) (by simp)
      (EtaleSliceFibration.categoricalEquivalences_targetEvalFiber_comparison hY U)
      (categoricalEquivalences.id_mem Y)
      (categoricalEquivalences.id_mem (sliceOver T))
      (by simp [m]; rfl) (by simp [m])
  have hfCart : IsCartesianFibration (sliceProj T) :=
    (isRightFibration_simplicialOvercategoryProjection (SSet.const T)).isCartesianFibration
  have hInner {X : SSet.{u + 1}} (f : X ⟶ Y) :
      InnerFibration (pullback.fst f (sliceProj T)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback f (sliceProj T)).flip
      hfCart).innerFibration
  have := hInner (sliceProj U)
  have := hInner (pullback.fst (arrowEndpoint Y 1) b ≫ arrowEndpoint Y 0)
  have := quasicategory_of_innerFibration (pullback.fst (sliceProj U) (sliceProj T))
  have := quasicategory_of_innerFibration
    (pullback.fst (pullback.fst (arrowEndpoint Y 1) b ≫ arrowEndpoint Y 0) (sliceProj T))
  have : InnerFibration (arrowPointCommaBase T) :=
    ⟨((isCocartesianFibration_iff_shared _).1 (isCocartesianFibration_arrowPointCommaBase T)).1⟩
  have : InnerFibration (pullback.snd (arrowPointCommaBase T) b) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 inferInstance))
  have : (pullback (arrowPointCommaBase T) b).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (arrowPointCommaBase T) b)
  obtain ⟨π, hπ, -⟩ := hY.exists_geometricMorphism_slice U
  obtain ⟨z, -, hz⟩ := exists_final_sliceProjPullback_over_sliceInverseImage U T π hπ
  let a := (m ≫ ePaste.inv).app (op ⦋0⦌) z
  refine ⟨a, (SimplicialMap.isHFinal_iff_isFinal a).2 ?_⟩
  have hme : categoricalEquivalences (m ≫ ePaste.inv) :=
    categoricalEquivalences.comp_mem _ _ hm (categoricalEquivalences.of_isIso _)
  exact (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hme z).1 hz

/-- The fiber-final subcomplex projection `fiberFinalProjection (arrowPointCommaBase T) ⟶ Y`
is a trivial Kan fibration (dual of HTT Proposition 2.4.4.9(1)). -/
theorem trivialKanFibrations_fiberFinalProjection_arrowPointCommaBase
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (T : Y _⦋0⦌) :
    trivialKanFibrations (fiberFinalProjection (arrowPointCommaBase T)) :=
  (isCocartesianFibration_arrowPointCommaBase T).trivialKanFibrations_fiberFinalProjection
    (exists_final_arrowPointCommaBase_fiber hY T)


/-- A coherent family of the products `T × U ⟶ U` has the fixed-base endpoint and the
companion arrow to `T` in the source slice. The family takes values in the final objects
of the fixed-target fibers of the unrestricted comma. -/
theorem exists_coherentTargetTestSection {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (T : Y _⦋0⦌) :
    ∃ σ : Y ⟶ arrowPointComma T,
      (∀ U : Y _⦋0⦌, IsFiberFinal (arrowPointCommaBase T) (σ.app (op ⦋0⦌) U)) ∧
      (σ ≫ arrowPointCommaEval T) ≫ arrowEndpoint Y 1 = 𝟙 Y ∧
      (σ ≫ arrowPointCommaEval T) ≫ arrowEndpoint Y 0 =
        (σ ≫ arrowPointCommaSlice T) ≫ sliceProj T := by
  obtain ⟨r, hr⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_fiberFinalProjection_arrowPointCommaBase hY T)
  let σ := r ≫ (fiberFinalSubcomplex (arrowPointCommaBase T)).ι
  refine ⟨σ, fun U ↦ ?_, ?_, ?_⟩
  · exact (mem_fiberFinalSubcomplex_zero (arrowPointCommaBase T) _).1
      (r.app (op ⦋0⦌) U).2
  · rw [Category.assoc]
    exact hr
  · simp only [Category.assoc]
    exact congrArg (σ ≫ ·) (pullback.condition (f := arrowEndpoint Y 0) (g := sliceProj T))

private theorem diagramPoint_postcomp {K X Y : SSet.{u}} (a : K ⟶ X) (f : X ⟶ Y) :
    functionSpaceDiagramPoint a ≫ (ihom K).map f = functionSpaceDiagramPoint (a ≫ f) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
    functionSpaceVertexEquiv_post a f

/-- The point in the strict section space determined by a diagram with the prescribed projection. -/
private def sectionOverPoint {K X S : SSet.{u}} (p : X ⟶ S) (b : K ⟶ S)
    (a : K ⟶ X) (h : a ≫ p = b) : (Δ[0] : SSet.{u}) ⟶ sectionSpace p b :=
  pullback.lift (functionSpaceDiagramPoint a) (𝟙 _) (by
    rw [diagramPoint_postcomp, h, Category.id_comp])

private theorem sectionOverPoint_family {K X S : SSet.{u}} (p : X ⟶ S) (b : K ⟶ S)
    (a : K ⟶ X) (h : a ≫ p = b) :
    (sectionSpaceHomEquiv p b Δ[0] (sectionOverPoint p b a h)).val = fst K Δ[0] ≫ a := by
  change uncurry (sectionOverPoint p b a h ≫ pullback.fst _ _) = _
  rw [sectionOverPoint, pullback.lift_fst]
  have h₀ : (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h₀, Category.id_comp] using uncurry_functionSpaceDiagramPoint a Δ[0]

private theorem yonedaEquiv_sectionOverPoint {K X S : SSet.{u}} (p : X ⟶ S) (b : K ⟶ S)
    (a : K ⟶ X) (h : a ≫ p = b) :
    SSet.yonedaEquiv (sectionOverPoint p b a h) = (strictSectionVertexEquiv p b).symm ⟨a, h⟩ := by
  apply (strictSectionVertexEquiv p b).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  let v := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
  have hv : (sectionOverPoint p b a h).app (op ⦋0⦌) v = SSet.yonedaEquiv (sectionOverPoint p b a h) := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
  rw [← hv, strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq, sectionOverPoint_family]
  simp only [braiding_hom_fst_assoc, lift_snd_assoc, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem isFinal_sectionOverPoint {K X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (b : K ⟶ S) (a : K ⟶ X) (h : a ≫ p = b)
    (ha : ∀ k : K _⦋0⦌, IsFiberFinal p (a.app (op ⦋0⦌) k)) :
    IsFinal _ (SSet.yonedaEquiv (sectionOverPoint p b a h)) := by
  let q := pullback.snd p b
  let e := sectionSpaceBaseChangeIso p b
  let w := SSet.yonedaEquiv (sectionOverPoint p b a h)
  let v := e.hom.app (op ⦋0⦌) w
  have hq : IsCocartesianFibration q :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p b) hp
  have hv (k : K _⦋0⦌) :
      IsFinal _ ((strictFiberSectionEvaluation q k).app (op ⦋0⦌) v) := by
    let s := b.app (op ⦋0⦌) k
    have hs : p.app (op ⦋0⦌) (a.app (op ⦋0⦌) k) = s :=
      ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) k
    let j := strictFiberPullbackIso p b k
    have hEval : (sectionOverPoint p b a h) ≫ sectionEvaluation p b k ≫
        pullback.fst p (SSet.const (X := Δ[0]) s) =
          SSet.const (a.app (op ⦋0⦌) k) := by
      rw [comp_sectionEvaluation_fst, sectionOverPoint_family, lift_fst_assoc, SSet.const_comp]
    have hPt : (j.hom.app (op ⦋0⦌)) ((strictFiberSectionEvaluation q k).app (op ⦋0⦌) v) =
        strictFiberVertex p (a.app (op ⦋0⦌) k) hs := by
      have : Mono (SSet.const (X := (Δ[0] : SSet.{u})) s) := stdSimplex.isTerminalObj₀.mono_from _
      apply (mono_iff_injective ((pullback.fst p (SSet.const s)).app (op ⦋0⦌))).1 inferInstance
      rw [strictFiberVertex_fst]
      have heval : e.hom ≫ strictFiberSectionEvaluation q k ≫ j.hom = sectionEvaluation p b k :=
        sectionSpaceBaseChangeIso_hom_strictFiberSectionEvaluation p b k
      change ((e.hom ≫ strictFiberSectionEvaluation q k ≫ j.hom) ≫ pullback.fst _ _).app
        (op ⦋0⦌) w = _
      rw [heval, ← SSet.yonedaEquiv_comp, hEval, SSet.yonedaEquiv_const]
    have hFin := (isFiberFinal_iff p hs).1 (ha k)
    rw [← hPt] at hFin
    have hBack := IsFinal.map_iso hFin j.symm
    change IsFinal _ ((j.hom ≫ j.inv).app (op ⦋0⦌) _) at hBack
    rwa [Iso.hom_inv_id] at hBack
  let c : simplicialLeftCone (⊥_ SSet.{u}) ⟶ sectionSpace q (𝟙 K) := SSet.const v
  have hEmpty : Limits.IsInitial (⊥_ SSet.{u}) := initialIsInitial
  have hLim (k : K _⦋0⦌) : IsLimitDiagram (c ≫ strictFiberSectionEvaluation q k) := by
    apply (isLimitDiagram_iff_isFinal_of_isInitial hEmpty _).2
    simpa only [c, SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_const] using hv k
  have hc : IsLimitDiagram c := (hq.isLimitDiagram_sectionSpace_id_iff c (fun k ↦
    ⟨c ≫ strictFiberSectionEvaluation q k, (Category.assoc _ _ _).symm, hLim k⟩)).2 hLim
  have hFinal := (isLimitDiagram_iff_isFinal_of_isInitial hEmpty c).1 hc
  simp only [c, SSet.comp_const, SSet.yonedaEquiv_const] at hFinal
  have hBack := IsFinal.map_iso hFinal e.symm
  change IsFinal _ ((e.hom ≫ e.inv).app (op ⦋0⦌) w) at hBack
  rwa [Iso.hom_inv_id] at hBack

/-- The space of maps from an arrow diagram to a test section over the same base. -/
def indexedArrowCoconeSpace {Y K : SSet.{u}}
    (ev : K ⟶ (ihom (Δ[1] : SSet.{u})).obj Y)
    (s : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj Y) (hs : s ≫ arrowEndpoint Y 1 = 𝟙 Y) :
    SSet.{u} :=
  let b := ev ≫ arrowEndpoint Y 1
  let ev_b := SSet.yonedaEquiv (sectionOverPoint (arrowEndpoint Y 1) b ev rfl)
  let s_b := SSet.yonedaEquiv
    (sectionOverPoint (arrowEndpoint Y 1) b (b ≫ s)
      (by rw [Category.assoc, hs, Category.comp_id]))
  rightMappingSpace ev_b s_b

/-- The cocone space is the right mapping space from the original arrow diagram to the
restriction of the test section over the same target diagram. -/
theorem indexedArrowCoconeSpace_eq_rightMappingSpace {Y K : SSet.{u}}
    (ev : K ⟶ (ihom (Δ[1] : SSet.{u})).obj Y)
    (s : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj Y) (hs : s ≫ arrowEndpoint Y 1 = 𝟙 Y) :
    let p := arrowEndpoint Y 1
    let b := ev ≫ p
    let E := strictSectionVertexEquiv p b
    indexedArrowCoconeSpace ev s hs =
      rightMappingSpace (E.symm ⟨ev, rfl⟩)
        (E.symm ⟨b ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩) := by
  simp only [indexedArrowCoconeSpace, yonedaEquiv_sectionOverPoint]

set_option backward.isDefEq.respectTransparency false in
/-- Coherent cocones on an arrow diagram with varying base are represented by
maps to the product section over the same base. The span uses the original
external cocone space and the original right mapping space of sections. -/
theorem exists_externalToIndexedCoconeSpan {Y K : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (T : Y _⦋0⦌)
    (ev : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y) :
    let src := ev ≫ arrowEndpoint Y 0
    ∃ σ : Y ⟶ arrowPointComma T,
      (∀ U, IsFiberFinal (arrowPointCommaBase T) (σ.app (op ⦋0⦌) U)) ∧
      let s := σ ≫ arrowPointCommaEval T
      ∃ hs : s ≫ arrowEndpoint Y 1 = 𝟙 Y,
        s ≫ arrowEndpoint Y 0 = (σ ≫ arrowPointCommaSlice T) ≫ sliceProj T ∧
        ∃ (M : SSet.{u + 1}) (l : M ⟶ sectionSpace (sliceProj T) src)
          (r : M ⟶ indexedArrowCoconeSpace ev s hs), trivialKanFibrations l ∧ trivialKanFibrations r := by
  intro src
  let b := ev ≫ arrowEndpoint Y 1
  obtain ⟨σ, hσ, h₁, h₀⟩ := exists_coherentTargetTestSection hY T
  let s := σ ≫ arrowPointCommaEval T
  refine ⟨σ, hσ, h₁, h₀, ?_⟩
  let p := arrowPointCommaBase T
  let q := arrowPointCommaEval T
  let t := arrowEndpoint Y 1
  let d := arrowEndpoint Y 0
  let H := ihom K
  let bp := functionSpaceDiagramPoint b
  let k : sectionSpace p b ⟶ sectionSpace t b := sectionSpacePostcompose p t q rfl b
  have hk₁ : k ≫ pullback.fst (H.map t) bp = pullback.fst (H.map p) bp ≫ H.map q :=
    pullback.lift_fst _ _ _
  have hk₂ : k ≫ pullback.snd (H.map t) bp = pullback.snd (H.map p) bp :=
    pullback.lift_snd _ _ _
  have hSquare : IsPullback (pullback.fst (H.map p) bp) k (H.map q)
      (pullback.fst (H.map t) bp) :=
    IsPullback.of_bot
      (by rw [hk₂, ← Functor.map_comp]; exact IsPullback.of_hasPullback _ _)
      hk₁.symm (IsPullback.of_hasPullback _ _)
  have hkRight : IsRightFibration k := (isRightFibration_iff_rightFibrations _).2
    (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback hSquare
      (rightFibrations_ihom_map K ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_arrowPointCommaEval T))))
  let a := b ≫ σ
  have ha : a ≫ p = b := by
    change (b ≫ σ) ≫ p = _
    rw [Category.assoc, show σ ≫ p = 𝟙 Y by simpa only [s, Category.assoc] using h₁, Category.comp_id]
  let aPt := sectionOverPoint p b a ha
  let w := SSet.yonedaEquiv aPt
  have hw : IsFinal _ w :=
    isFinal_sectionOverPoint (isCocartesianFibration_arrowPointCommaBase T) b a ha
      (fun x ↦ hσ (b.app (op ⦋0⦌) x))
  let evPt := sectionOverPoint t b ev rfl
  let x := SSet.yonedaEquiv evPt
  let zPt := sectionOverPoint t b (b ≫ s) (by rw [Category.assoc, h₁, Category.comp_id])
  let z := SSet.yonedaEquiv zPt
  have hz : k.app (op ⦋0⦌) w = z := by
    change SSet.yonedaEquiv (aPt ≫ k) = SSet.yonedaEquiv zPt
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, hk₁, ← Category.assoc, show aPt ≫ pullback.fst (H.map p) bp =
        functionSpaceDiagramPoint a from pullback.lift_fst _ _ _,
        show zPt ≫ pullback.fst (H.map t) bp = functionSpaceDiagramPoint (b ≫ s)
          from pullback.lift_fst _ _ _, diagramPoint_postcomp, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let l₀ := sliceProj w
  let r₀ := RelativeHomotopyBoundary.pointSliceMapTo k hz
  let i : (Δ[0] : SSet.{u + 1}) ⟶ sectionSpace t b := SSet.const x
  have hi : i = evPt := by
    change SSet.const (SSet.yonedaEquiv evPt) = evPt
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  obtain ⟨l, hl, -⟩ := exists_trivialKanFibration_pullback_comp i l₀ k
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection w).1 hw)
  obtain ⟨r, hr, -⟩ := exists_trivialKanFibration_pullback_comp i r₀ (sliceProj z)
    (RelativeHomotopyBoundary.pointSliceMapTo_trivialKanFibrations hkRight hz)
  let swap := pullbackSymmetry i k
  have hsrc : i ≫ pullback.fst (H.map t) bp ≫ H.map d = functionSpaceDiagramPoint src := by
    rw [hi, ← Category.assoc, show evPt ≫ pullback.fst (H.map t) bp =
      functionSpaceDiagramPoint ev from pullback.lift_fst _ _ _, diagramPoint_postcomp]
  have hExternal := ((IsPullback.of_hasPullback k i).paste_horiz hSquare).paste_horiz
    (H.map_isPullback (IsPullback.of_hasPullback d (sliceProj T))).flip
  have hext : IsPullback
      ((pullback.fst k i ≫ pullback.fst (H.map p) bp) ≫ H.map (arrowPointCommaSlice T))
      (pullback.snd k i) (H.map (sliceProj T)) (functionSpaceDiagramPoint src) := by
    simpa only [hsrc, Category.assoc] using hExternal
  let adjust := pullback.congrHom (f₂ := i) rfl
    (RelativeHomotopyBoundary.pointSliceMapTo_projection k hz).symm
  let eR : pullback i (sliceProj z) ≅ indexedArrowCoconeSpace ev s h₁ :=
    pullbackSymmetry _ _
  exact ⟨_, l ≫ swap.hom ≫ hext.isoPullback.hom, adjust.hom ≫ r ≫ eR.hom,
    trivialKanFibrations.comp_mem _ _ hl (trivialKanFibrations.of_isIso _),
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
      (trivialKanFibrations.comp_mem _ _ hr (trivialKanFibrations.of_isIso _))⟩

/-- External cocones on the compact source diagram and indexed cocones over its
actual base are related by a span of trivial Kan fibrations. -/
theorem exists_compactCommaExternalToIndexedCoconeSpan {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F T : Y _⦋0⦌) :
    ∃ σ : Y ⟶ arrowPointComma T,
      (∀ U, IsFiberFinal (arrowPointCommaBase T) (σ.app (op ⦋0⦌) U)) ∧
      let s := σ ≫ arrowPointCommaEval T
      ∃ hs : s ≫ arrowEndpoint Y 1 = 𝟙 Y,
        s ≫ arrowEndpoint Y 0 = (σ ≫ arrowPointCommaSlice T) ≫ sliceProj T ∧
        ∃ (M : SSet.{u + 1})
          (l : M ⟶ sectionSpace (sliceProj T) (compactArrowPointCommaSource Y F))
          (r : M ⟶ indexedArrowCoconeSpace (compactArrowPointCommaEval Y F) s hs),
          trivialKanFibrations l ∧ trivialKanFibrations r := by
  have h := exists_externalToIndexedCoconeSpan hY T (compactArrowPointCommaEval Y F)
  dsimp only at h
  rwa [indexedArrowPointCommaEval_arrowEndpoint_zero] at h


/-! ### The fixed-target slice at a generalized base diagram -/

private theorem isPullback_sectionPostcompose_fst {B X X' Y : SSet.{u}}
    (p : X ⟶ Y) (q : X' ⟶ Y) (f : X ⟶ X') (hf : f ≫ q = p) (b : B ⟶ Y) :
    IsPullback (pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b))
      (sectionSpacePostcompose p q f hf b) ((ihom B).map f)
      (pullback.fst ((ihom B).map q) (functionSpaceDiagramPoint b)) := by
  apply IsPullback.of_bot
  · rw [show sectionSpacePostcompose p q f hf b ≫ pullback.snd ((ihom B).map q)
          (functionSpaceDiagramPoint b) = pullback.snd _ _ from pullback.lift_snd _ _ _,
        ← Functor.map_comp, hf]
    exact IsPullback.of_hasPullback _ _
  · exact (pullback.lift_fst _ _ _).symm
  · exact IsPullback.of_hasPullback _ _

private theorem isPullback_sectionPostcompose {B W X X' Z S : SSet.{u}}
    {e : W ⟶ X} {a : W ⟶ X'} {f : X ⟶ Z} {g : X' ⟶ Z}
    (h : IsPullback e a f g) (p : Z ⟶ S) (b : B ⟶ S) :
    let w := e ≫ f ≫ p
    IsPullback (sectionSpacePostcompose w (f ≫ p) e rfl b)
      (sectionSpacePostcompose w (g ≫ p) a
        (by rw [← Category.assoc, ← h.w, Category.assoc]) b)
      (sectionSpacePostcompose (f ≫ p) p f rfl b)
      (sectionSpacePostcompose (g ≫ p) p g rfl b) := by
  dsimp only
  have ha : a ≫ g ≫ p = e ≫ f ≫ p := by rw [← Category.assoc, ← h.w, Category.assoc]
  let w := e ≫ f ≫ p
  let m := fun {V : SSet.{u}} (t : V ⟶ S) ↦
    pullback.fst ((ihom B).map t) (functionSpaceDiagramPoint b)
  let E := sectionSpacePostcompose w (f ≫ p) e rfl b
  let A := sectionSpacePostcompose w (g ≫ p) a ha b
  let F := sectionSpacePostcompose (f ≫ p) p f rfl b
  let G := sectionSpacePostcompose (g ≫ p) p g rfl b
  change IsPullback E A F G
  have hE : IsPullback E (m w) (m (f ≫ p)) ((ihom B).map e) :=
    (isPullback_sectionPostcompose_fst w _ e rfl b).flip
  have hA : A ≫ m (g ≫ p) = m w ≫ (ihom B).map a := pullback.lift_fst _ _ _
  have hF : F ≫ m p = m (f ≫ p) ≫ (ihom B).map f := pullback.lift_fst _ _ _
  apply IsPullback.of_bot (by rw [hA, hF]; exact hE.paste_vert ((ihom B).map_isPullback h))
  · apply pullback.hom_ext
    · simp only [Category.assoc, F, G, A, E, sectionSpacePostcompose,
        pullback.lift_fst, pullback.lift_fst_assoc, ← Functor.map_comp, h.w]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact (isPullback_sectionPostcompose_fst (g ≫ p) p g rfl b).flip

/-- Forget the arrow to the fixed object, keeping the based compact family on the
whole probe diagram. -/
def compactCommaSectionProjection {Y B : SSet.{u + 1}} [Y.Quasicategory]
    (F : Y _⦋0⦌) (b : B ⟶ Y) : sectionSpace (compactArrowPointCommaBase Y F) b ⟶
      sectionSpace (arrowClassTarget (etaleLocallyConstantCompactArrows Y)) b :=
  sectionSpacePostcompose _ _ (compactArrowPointCommaArrow Y F) rfl b

theorem compactCommaSectionProjection_eq_postcompose {Y B : SSet.{u + 1}} [Y.Quasicategory]
    (F : Y _⦋0⦌) (b : B ⟶ Y) :
    compactCommaSectionProjection F b =
      sectionSpacePostcompose _ _ (compactArrowPointCommaArrow Y F) rfl b := by
  rw [compactCommaSectionProjection]

/-- The section category of the compact families, mapped into all families with the
same target diagram. -/
def compactSectionInclusion {Y B : SSet.{u + 1}} [Y.Quasicategory] (b : B ⟶ Y) :
    sectionSpace (arrowClassTarget (etaleLocallyConstantCompactArrows Y)) b ⟶
      sectionSpace (arrowEndpoint Y 1) b :=
  sectionSpacePostcompose _ _ (arrowClassFullSubcategory (etaleLocallyConstantCompactArrows Y)).ι rfl b

theorem compactSectionInclusion_eq_postcompose {Y B : SSet.{u + 1}} [Y.Quasicategory]
    (b : B ⟶ Y) :
    compactSectionInclusion b = sectionSpacePostcompose _ _
      (arrowClassFullSubcategory (etaleLocallyConstantCompactArrows Y)).ι rfl b := by
  rw [compactSectionInclusion]

/-- The vertex representing the chosen product family restricted to the base probe. -/
def compactProductSection {Y B : SSet.{u + 1}} [Y.Quasicategory]
    (F : Y _⦋0⦌) (b : B ⟶ Y) (σ : Y ⟶ arrowPointComma F)
    (hσ : σ ≫ arrowPointCommaBase F = 𝟙 Y) :
    (sectionSpace (arrowEndpoint Y 1) b) _⦋0⦌ :=
  SSet.yonedaEquiv (sectionOverPoint (arrowEndpoint Y 1) b (b ≫ σ ≫ arrowPointCommaEval F)
    (by rw [Category.assoc, Category.assoc σ, show arrowPointCommaEval F ≫ arrowEndpoint Y 1 =
      arrowPointCommaBase F from rfl, hσ, Category.comp_id]))

theorem strictSectionVertexEquiv_compactProductSection {Y B : SSet.{u + 1}} [Y.Quasicategory]
    (F : Y _⦋0⦌) (b : B ⟶ Y) (σ : Y ⟶ arrowPointComma F)
    (hσ : σ ≫ arrowPointCommaBase F = 𝟙 Y) :
    (strictSectionVertexEquiv (arrowEndpoint Y 1) b (compactProductSection F b σ hσ)).val =
      b ≫ σ ≫ arrowPointCommaEval F := by
  rw [compactProductSection, yonedaEquiv_sectionOverPoint, Equiv.apply_symm_apply]

/-- The sectionwise slice of the compact families over the restriction of the chosen
product section. Its right-fibration coordinate is the actual arrow to that section. -/
def compactSectionsOverProduct {Y B : SSet.{u + 1}} [Y.Quasicategory]
    (F : Y _⦋0⦌) (b : B ⟶ Y) (σ : Y ⟶ arrowPointComma F)
    (hσ : σ ≫ arrowPointCommaBase F = 𝟙 Y) : SSet.{u + 1} :=
  pullback (compactSectionInclusion b) (sliceProj (compactProductSection F b σ hσ))

theorem compactSectionsOverProduct_eq_pullback {Y B : SSet.{u + 1}} [Y.Quasicategory]
    (F : Y _⦋0⦌) (b : B ⟶ Y) (σ : Y ⟶ arrowPointComma F)
    (hσ : σ ≫ arrowPointCommaBase F = 𝟙 Y) :
    compactSectionsOverProduct F b σ hσ =
      pullback (compactSectionInclusion b) (sliceProj (compactProductSection F b σ hσ)) := by
  rw [compactSectionsOverProduct]

/-- The projection that retains the same compact family in the based slice. -/
def compactSectionsOverProductProjection {Y B : SSet.{u + 1}} [Y.Quasicategory]
    (F : Y _⦋0⦌) (b : B ⟶ Y) (σ : Y ⟶ arrowPointComma F)
    (hσ : σ ≫ arrowPointCommaBase F = 𝟙 Y) : compactSectionsOverProduct F b σ hσ ⟶
      sectionSpace (arrowClassTarget (etaleLocallyConstantCompactArrows Y)) b :=
  pullback.fst _ _

theorem compactSectionsOverProductProjection_eq_fst {Y B : SSet.{u + 1}} [Y.Quasicategory]
    (F : Y _⦋0⦌) (b : B ⟶ Y) (σ : Y ⟶ arrowPointComma F)
    (hσ : σ ≫ arrowPointCommaBase F = 𝟙 Y) :
    compactSectionsOverProductProjection F b σ hσ =
      eqToHom (compactSectionsOverProduct_eq_pullback F b σ hσ) ≫ pullback.fst _ _ := by
  rw [compactSectionsOverProductProjection]
  exact (Category.id_comp _).symm

/-- The arrow from the compact family to the chosen product section in the original slice. -/
def compactSectionsOverProductToSlice {Y B : SSet.{u + 1}} [Y.Quasicategory]
    (F : Y _⦋0⦌) (b : B ⟶ Y) (σ : Y ⟶ arrowPointComma F)
    (hσ : σ ≫ arrowPointCommaBase F = 𝟙 Y) :
    compactSectionsOverProduct F b σ hσ ⟶ sliceOver (compactProductSection F b σ hσ) :=
  pullback.snd _ _

/-- A compact family and an arrow to the product section determine a point of the comparison
space when their underlying family sections agree. -/
theorem isPullback_compactSectionsOverProduct {Y B : SSet.{u + 1}} [Y.Quasicategory]
    (F : Y _⦋0⦌) (b : B ⟶ Y) (σ : Y ⟶ arrowPointComma F)
    (hσ : σ ≫ arrowPointCommaBase F = 𝟙 Y) :
    IsPullback (compactSectionsOverProductProjection F b σ hσ)
      (compactSectionsOverProductToSlice F b σ hσ) (compactSectionInclusion b)
      (sliceProj (compactProductSection F b σ hσ)) :=
  IsPullback.of_hasPullback _ _

set_option backward.isDefEq.respectTransparency false in
/-- Over any base probe, the literal fixed-target compact comma and the restriction
of the slice over the chosen product section have a comparison over the compact
families. The base probe and the fixed arrow to `F` are retained in the construction. -/
theorem exists_compactCommaSectionComparison {Y B : SSet.{u + 1}} [Y.Quasicategory]
    (F : Y _⦋0⦌) (b : B ⟶ Y) (σ : Y ⟶ arrowPointComma F)
    (hσ : σ ≫ arrowPointCommaBase F = 𝟙 Y)
    (hFinal : ∀ U, IsFiberFinal (arrowPointCommaBase F) (σ.app (op ⦋0⦌) U)) :
    ∃ (M : SSet.{u + 1}) (l : M ⟶ sectionSpace (compactArrowPointCommaBase Y F) b)
      (r : M ⟶ compactSectionsOverProduct F b σ hσ),
      trivialKanFibrations l ∧ trivialKanFibrations r ∧
      l ≫ compactCommaSectionProjection F b = r ≫ compactSectionsOverProductProjection F b σ hσ := by
  let L := etaleLocallyConstantCompactArrows Y
  let i := (arrowClassFullSubcategory L).ι
  let d := arrowEndpoint Y 0
  let t := arrowEndpoint Y 1
  let p := arrowPointCommaBase F
  let q := arrowPointCommaEval F
  let e : compactArrowPointComma Y F ⟶ arrowPointComma F :=
    pullback.lift (compactArrowPointCommaEval Y F) (compactArrowPointCommaSlice Y F)
      (by simp only [indexedArrowPointCommaEval_arrowEndpoint_zero])
  have heq : e ≫ q = compactArrowPointCommaEval Y F := pullback.lift_fst _ _ _
  have hes : e ≫ arrowPointCommaSlice F = compactArrowPointCommaSlice Y F :=
    pullback.lift_snd _ _ _
  have hp : IsPullback (compactArrowPointCommaArrow Y F) e i q :=
    IsPullback.of_bot (v₂₁ := arrowPointCommaSlice F) (v₂₂ := d)
      (by rw [hes]; exact IsPullback.of_hasPullback (i ≫ d) (sliceProj F))
      heq.symm (IsPullback.of_hasPullback d (sliceProj F))
  let k := sectionSpacePostcompose p t q rfl b
  let j := sectionSpacePostcompose (compactArrowPointCommaBase Y F) p e
    (by change e ≫ q ≫ t = _; rw [← Category.assoc, heq]; rfl) b
  let I := compactSectionInclusion b
  have hpb : IsPullback (compactCommaSectionProjection F b) j I k :=
    isPullback_sectionPostcompose hp t b
  have hk : IsRightFibration k := (isRightFibration_iff_rightFibrations _).2
    (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (isPullback_sectionPostcompose_fst p t q rfl b)
      (rightFibrations_ihom_map B ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_arrowPointCommaEval F))))
  let a := b ≫ σ
  have ha : a ≫ p = b := by rw [Category.assoc, hσ, Category.comp_id]
  let uPt := sectionOverPoint p b a ha
  let w := SSet.yonedaEquiv uPt
  have hw : IsFinal _ w := isFinal_sectionOverPoint (isCocartesianFibration_arrowPointCommaBase F)
    b a ha (fun x ↦ hFinal (b.app (op ⦋0⦌) x))
  let zPt := sectionOverPoint t b (b ≫ σ ≫ q) (by rw [Category.assoc, Category.assoc σ,
    show q ≫ t = p from rfl, hσ, Category.comp_id])
  let z := SSet.yonedaEquiv zPt
  have hz : k.app (op ⦋0⦌) w = z := by
    change SSet.yonedaEquiv (uPt ≫ k) = SSet.yonedaEquiv zPt
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, show k ≫ pullback.fst ((ihom B).map t) (functionSpaceDiagramPoint b) =
          pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b) ≫ (ihom B).map q
          from pullback.lift_fst _ _ _,
        ← Category.assoc, show uPt ≫ pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b) =
          functionSpaceDiagramPoint a from pullback.lift_fst _ _ _,
        show zPt ≫ pullback.fst ((ihom B).map t) (functionSpaceDiagramPoint b) =
          functionSpaceDiagramPoint (b ≫ σ ≫ q) from pullback.lift_fst _ _ _,
        diagramPoint_postcomp, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let l₀ := sliceProj w
  let r₀ := RelativeHomotopyBoundary.pointSliceMapTo k hz
  have hr₀ : r₀ ≫ sliceProj z = l₀ ≫ k := RelativeHomotopyBoundary.pointSliceMapTo_projection k hz
  obtain ⟨l, hl, hlI⟩ := exists_trivialKanFibration_pullback_comp I l₀ k
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection w).1 hw)
  obtain ⟨r, hr, hrI⟩ := exists_trivialKanFibration_pullback_comp I r₀ (sliceProj z)
    (RelativeHomotopyBoundary.pointSliceMapTo_trivialKanFibrations hk hz)
  let adjust := pullback.congrHom (f₁ := I) rfl hr₀.symm
  refine ⟨_, l ≫ hpb.isoPullback.inv, adjust.hom ≫ r, ?_, ?_, ?_⟩
  · exact trivialKanFibrations.comp_mem _ _ hl (trivialKanFibrations.of_isIso _)
  · exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _) hr
  · change (l ≫ hpb.isoPullback.inv) ≫ compactCommaSectionProjection F b =
        (adjust.hom ≫ r) ≫ pullback.fst I (sliceProj z)
    rw [Category.assoc, Category.assoc, hpb.isoPullback_inv_fst, hlI, hrI]
    simp [adjust, pullback.congrHom_hom]

/-- Cartesian sections of a fibration above a prescribed base probe, using the
original evaluation on every edge of the probe. -/
def cartesianSectionsAlong {B X Y : SSet.{u}} (p : X ⟶ Y) (b : B ⟶ Y) :
    (sectionSpace p b).Subcomplex :=
  fullSubcategory _ fun x ↦ ∀ e : (Δ[1] : SSet.{u}) ⟶ B,
    IsCartesianEdge p (e ≫ (strictSectionVertexEquiv p b (HomotopyCategory.objEquiv x)).val)

/-- Cartesian sections form the full subcategory on sections taking every probe edge
to a Cartesian edge. -/
theorem cartesianSectionsAlong_eq_fullSubcategory {B X Y : SSet.{u}} (p : X ⟶ Y) (b : B ⟶ Y) :
    cartesianSectionsAlong p b = fullSubcategory _ (fun x ↦ ∀ e : (Δ[1] : SSet.{u}) ⟶ B,
      IsCartesianEdge p (e ≫ (strictSectionVertexEquiv p b (HomotopyCategory.objEquiv x)).val)) := by
  rw [cartesianSectionsAlong]

theorem mem_cartesianSectionsAlong_obj_zero_iff {B X Y : SSet.{u}} (p : X ⟶ Y) (b : B ⟶ Y)
    (x : (sectionSpace p b) _⦋0⦌) :
    x ∈ (cartesianSectionsAlong p b).obj (op ⦋0⦌) ↔
      ∀ e : (Δ[1] : SSet.{u}) ⟶ B, IsCartesianEdge p (e ≫ (strictSectionVertexEquiv p b x).val) := by
  simp only [cartesianSectionsAlong_eq_fullSubcategory, mem_fullSubcategory_obj_zero,
    ← HomotopyCategory.objEquiv_symm_apply, Equiv.apply_symm_apply]

private theorem strictSectionVertexEquiv_postcompose {B X X' Y : SSet.{u}}
    (p : X ⟶ Y) (q : X' ⟶ Y) (f : X ⟶ X') (hf : f ≫ q = p) (b : B ⟶ Y)
    (x : (sectionSpace p b) _⦋0⦌) :
    (strictSectionVertexEquiv q b ((sectionSpacePostcompose p q f hf b).app (op ⦋0⦌) x)).val =
      (strictSectionVertexEquiv p b x).val ≫ f := by
  let k := sectionSpacePostcompose p q f hf b
  have hFam : sectionSpaceParameterFamily q b k =
      sectionSpaceParameterFamily p b (𝟙 _) ≫ f := by
    rw [sectionSpaceParameterFamily_eq, sectionSpaceParameterFamily_eq, Category.assoc,
      ← sectionSpaceHomEquiv_comp_postcompose p q f hf b (𝟙 (sectionSpace p b)), Category.id_comp]
  change (strictSectionVertexEquiv q b (k.app (op ⦋0⦌) x)).val = _
  rw [strictSectionVertexEquiv_parameter q b k x, hFam, ← Category.assoc]
  exact congrArg (· ≫ f) (strictSectionVertexEquiv_parameter p b (𝟙 (sectionSpace p b)) x).symm

/-- A section of the fixed-target comma is Cartesian exactly when its compact
family is. In particular restricting the section comparison to Cartesian families
uses the same index and the same projection to the compact families. -/
theorem mem_cartesianSectionsAlong_compactComma_iff {Y B : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) (b : B ⟶ Y)
    (x : (sectionSpace (compactArrowPointCommaBase Y F) b) _⦋0⦌) :
    x ∈ (cartesianSectionsAlong (compactArrowPointCommaBase Y F) b).obj (op ⦋0⦌) ↔
      (compactCommaSectionProjection F b).app (op ⦋0⦌) x ∈
        (cartesianSectionsAlong (arrowClassTarget (etaleLocallyConstantCompactArrows Y)) b).obj (op ⦋0⦌) := by
  simp only [mem_cartesianSectionsAlong_obj_zero_iff]
  let p := compactArrowPointCommaBase Y F
  let q := arrowClassTarget (etaleLocallyConstantCompactArrows Y)
  let k := compactCommaSectionProjection F b
  have hPost : (strictSectionVertexEquiv q b (k.app (op ⦋0⦌) x)).val =
      (strictSectionVertexEquiv p b x).val ≫ compactArrowPointCommaArrow Y F := by
    simpa only [k, compactCommaSectionProjection_eq_postcompose] using
      strictSectionVertexEquiv_postcompose p q (compactArrowPointCommaArrow Y F) rfl b x
  change (∀ e : (Δ[1] : SSet.{u + 1}) ⟶ B,
      IsCartesianEdge p (e ≫ (strictSectionVertexEquiv p b x).val)) ↔
    ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ B,
      IsCartesianEdge q (e ≫ (strictSectionVertexEquiv q b (k.app (op ⦋0⦌) x)).val)
  simp only [hPost, ← Category.assoc]
  exact forall_congr' fun e ↦ isCartesianEdge_indexedArrowPointCommaBase_iff_arrowClassTarget
    (isPullbackStableArrowClass_etaleLocallyConstantCompactArrows hY)
    (isCartesianFibration_arrowTarget_iff_cospanLimits.1
      (EtaleSliceFibration.isCartesianFibration_targetEval hY)) F _

set_option backward.isDefEq.respectTransparency false in
/-- Restricting to the Cartesian family sections gives a model of the internal
fixed-target diagram over each base probe. The comparison remains over the
Cartesian compact families. -/
theorem exists_cartesianCompactCommaSectionComparison {Y B : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) (b : B ⟶ Y) (σ : Y ⟶ arrowPointComma F)
    (hσ : σ ≫ arrowPointCommaBase F = 𝟙 Y)
    (hFinal : ∀ U, IsFiberFinal (arrowPointCommaBase F) (σ.app (op ⦋0⦌) U)) :
    let C := cartesianSectionsAlong (arrowClassTarget (etaleLocallyConstantCompactArrows Y)) b
    let D := cartesianSectionsAlong (compactArrowPointCommaBase Y F) b
    ∃ (M : SSet.{u + 1}) (l : M ⟶ D.toSSet)
      (r : M ⟶ pullback C.ι (compactSectionsOverProductProjection F b σ hσ)),
      trivialKanFibrations l ∧ trivialKanFibrations r ∧
      l ≫ D.ι ≫ compactCommaSectionProjection F b =
        r ≫ pullback.fst _ _ ≫ C.ι := by
  intro C D
  let p := compactCommaSectionProjection F b
  let q := compactSectionsOverProductProjection F b σ hσ
  let i := C.ι
  have hEq : C.preimage p = D := by
    ext n x
    change p.app n x ∈ C.obj n ↔ x ∈ D.obj n
    simp only [C, D, cartesianSectionsAlong_eq_fullSubcategory, mem_fullSubcategory_obj]
    apply forall_congr' _
    intro v
    rw [← NatTrans.naturality_apply p v.op x]
    simpa only [mem_cartesianSectionsAlong_obj_zero_iff, ← HomotopyCategory.objEquiv_symm_apply,
      Equiv.apply_symm_apply] using
      (mem_cartesianSectionsAlong_compactComma_iff hY F b
        ((sectionSpace (compactArrowPointCommaBase Y F) b).map v.op x)).symm
  let t := (C.preimageIsoPullback p).symm ≪≫ Subcomplex.eqToIso hEq
  obtain ⟨M, l, r, hl, hr, h⟩ := exists_compactCommaSectionComparison F b σ hσ hFinal
  obtain ⟨l', hl', hli⟩ := exists_trivialKanFibration_pullback_comp i l p hl
  obtain ⟨r', hr', hri⟩ := exists_trivialKanFibration_pullback_comp i r q hr
  let e := pullback.congrHom (f₁ := i) rfl h
  refine ⟨_, l' ≫ (pullbackSymmetry i p).hom ≫ t.hom, e.hom ≫ r', ?_, ?_, ?_⟩
  · exact trivialKanFibrations.comp_mem _ _ hl' (trivialKanFibrations.of_isIso _)
  · exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _) hr'
  · -- Both composites back to the compact arrow category restrict the same family.
    have hι {S : SSet.{u + 1}} {A B : S.Subcomplex} (h : A = B) :
        (Subcomplex.eqToIso h).hom ≫ B.ι = A.ι := by
      subst h
      rfl
    have ht : t.hom ≫ D.ι = pullback.fst p i := by
      simp only [t, Iso.trans_hom, Iso.symm_hom, Category.assoc, hι]
      rw [← C.preimageIsoPullback_hom_fst p, Iso.inv_hom_id_assoc]
    have he : e.hom ≫ pullback.fst i (r ≫ q) = pullback.fst i (l ≫ p) := by
      dsimp only [e]
      rw [pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
    rw [Category.assoc, Category.assoc, reassoc_of% ht, Category.assoc,
      pullbackSymmetry_hom_comp_fst_assoc, ← pullback.condition, reassoc_of% hli,
      reassoc_of% hri, ← Category.assoc e.hom, he]

/-- Evaluating Cartesian sections over the slice at its final identity vertex
recovers the actual fixed-target fiber, with its original map into the total
compact comma. -/
theorem exists_trivialKanFibration_compactCommaCartesianSliceEvaluation
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (U F : Y _⦋0⦌) :
    let p := compactArrowPointCommaBase Y F
    let b := sliceProj U
    let a := SSet.const (X := (Δ[0] : SSet.{u + 1})) U
    let q := pullback.snd p b
    let v := SSet.const (X := (Δ[0] : SSet.{u + 1})) (sliceOne U)
    ∃ e : (cartesianSections q : SSet.{u + 1}) ⟶ pullback p a,
      trivialKanFibrations e ∧ e ≫ pullback.fst p a =
        cartesianSectionsEvaluation q (sliceOne U) ≫ pullback.fst q v ≫ pullback.fst p b := by
  intro p b a q v
  have hCart : IsCartesianFibration q := isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback p b) (isCartesianFibration_compactArrowPointCommaBase hY F)
  have hv : v ≫ b = a := by
    rw [SSet.const_comp, simplicialOvercategoryProjection_overcategoryVertex]
  have hPb := ((IsPullback.of_hasPullback q v).flip.paste_vert (IsPullback.of_hasPullback p b).flip).flip
  rw [hv] at hPb
  let e := hPb.isoPullback.hom
  let E := cartesianSectionsEvaluation q (sliceOne U)
  have hE : trivialKanFibrations E :=
    trivialKanFibrations_cartesianSectionsEvaluation_of_rightAnodyne q hCart (sliceOne U)
      (isFinal_overcategoryVertex_id U).rightAnodyneExtensions_point
  exact ⟨E ≫ e, trivialKanFibrations.comp_mem _ _ hE (trivialKanFibrations.of_isIso _),
    (Category.assoc _ _ _).trans (congrArg (E ≫ ·) hPb.isoPullback_hom_fst)⟩

/-! ### Extending a diagram with a compact slice colimit -/

section FiberColimits

local instance {Y : SSet.{u + 1}} [Y.Quasicategory] (U : Y _⦋0⦌) : (sliceOver U).Quasicategory :=
  quasicategory_simplicialOvercategory (SSet.const U)

set_option backward.isDefEq.respectTransparency false in

/-- Colimits in the slice give colimits in the actual fixed-target compact
comma as soon as the apex of the slice colimit still belongs to the compact class. -/
theorem exists_compactCommaChartColimit_of_mem_apex {Y K : SSet.{u + 1}} [Y.Quasicategory]
    [FunctorToTypes.Small.{u} K] (hY : IsInfinityTopos.{u, u + 1} Y) (U F : Y _⦋0⦌)
    (d : K ⟶ pullback ((compactSliceSubcategory U).ι ≫ sliceProj U) (sliceProj F))
    (c : simplicialRightCone K ⟶ sliceOver U)
    (hc : simplicialRightConeDiagram.app K ≫ c = d ≫ pullback.fst _ _ ≫ (compactSliceSubcategory U).ι)
    (hCol : IsColimitDiagram c)
    (hMem : IsEtaleLocallyConstantCompact (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) :
    ∃ l : simplicialRightCone K ⟶ pullback ((compactSliceSubcategory U).ι ≫ sliceProj U) (sliceProj F),
      simplicialRightConeDiagram.app K ≫ l = d ∧
      l ≫ pullback.fst _ _ ≫ (compactSliceSubcategory U).ι = c ∧ IsColimitDiagram l := by
  let V := compactSliceSubcategory U
  let v := V.ι ≫ sliceProj U
  let q := sliceProj F
  let P : ObjectProperty (sliceOver U).HomotopyCategory := fun x ↦
    IsEtaleLocallyConstantCompact (HomotopyCategory.objEquiv x)
  have hRange : Subcomplex.range c ≤ V := by
    change Subcomplex.range c ≤ fullSubcategory (sliceOver U) P
    refine simplicialJoin_range_le_fullSubcategory P c ?_ ?_
    · apply range_le_fullSubcategory_of_vertices
      intro k
      change P (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))
      rw [hc]
      exact (mem_fullSubcategory_obj_zero P _).1 ((d ≫ pullback.fst v q).app (op ⦋0⦌) k).property
    · apply range_le_fullSubcategory_of_vertices
      intro k
      have hk : k = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      subst k
      exact hMem
  let c' := Subcomplex.lift c hRange
  have hc'_ι : c' ≫ V.ι = c := Subcomplex.lift_ι _ _
  have hc' : simplicialRightConeDiagram.app K ≫ c' = d ≫ pullback.fst v q := by
    apply (cancel_mono V.ι).1
    rw [Category.assoc, hc'_ι, Category.assoc, hc]
  have hCol' : IsColimitDiagram c' :=
    isColimitDiagram_of_fullSubcategory P c' (hc'_ι.symm ▸ hCol)
  have : V.toSSet.Quasicategory := fullSubcategory_quasicategory P
  have hF := isInfinityTopos_simplicialOvercategory hY F
  obtain ⟨a, ha, haCol⟩ := hF.admitsSmallColimits (d ≫ pullback.snd v q)
  have hqa : IsColimitDiagram (a ≫ q) :=
    preservesSmallColimits_simplicialOvercategoryProjection hY.admitsSmallColimits (SSet.const F) a haCol
  have hv : IsColimitDiagram (c' ≫ v) := by
    change IsColimitDiagram (c' ≫ V.ι ≫ sliceProj U)
    rw [← Category.assoc, hc'_ι]
    exact preservesSmallColimits_simplicialOvercategoryProjection hY.admitsSmallColimits (SSet.const U) c hCol
  have hbase : simplicialRightConeDiagram.app K ≫ c' ≫ v = (simplicialRightConeDiagram.app K ≫ a) ≫ q := by
    rw [← Category.assoc, hc', ha, Category.assoc, Category.assoc, pullback.condition]
  have hq : IsRightFibration q := isRightFibration_simplicialOvercategoryProjection _
  obtain ⟨l, hl, hlq, hlCol⟩ := exists_isColimitDiagram_lift_of_isRightFibration hq haCol hqa hv hbase
  let z := pullback.lift c' l hlq.symm
  have hz₁ : z ≫ pullback.fst v q = c' := pullback.lift_fst _ _ _
  have hz₂ : z ≫ pullback.snd v q = l := pullback.lift_snd _ _ _
  refine ⟨z, ?_, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, hz₁, hc']
    · rw [Category.assoc, hz₂, hl, ha]
  · rw [← Category.assoc, hz₁, hc'_ι]
  · have hproj : IsRightFibration (pullback.fst v q) := (isRightFibration_iff_rightFibrations _).2
      (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback (IsPullback.of_hasPullback v q).flip
        ((isRightFibration_iff_rightFibrations _).1 hq))
    let : InnerFibration q := hq.innerFibration
    let : InnerFibration (pullback.fst v q) := hproj.innerFibration
    have hlRel := (isRelativeColimitDiagram_iff_of_isColimitDiagram_comp (hlq.symm ▸ hv)).2 hlCol
    have hzRel : IsRelativeColimitDiagram (pullback.fst v q) z :=
      isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback v q).flip z (hz₂.symm ▸ hlRel)
    exact (isRelativeColimitDiagram_iff_of_isColimitDiagram_comp (hz₁.symm ▸ hCol')).1 hzRel


/-- If colimits of the given shape in the target slice retain compactness,
every diagram of that shape in the literal fixed-target fiber has a colimit
extending the original diagram. -/
theorem exists_compactCommaFiberColimit_of_closed {Y K : SSet.{u + 1}} [Y.Quasicategory]
    [FunctorToTypes.Small.{u} K] (hY : IsInfinityTopos.{u, u + 1} Y) (U F : Y _⦋0⦌)
    (hClosed : ∀ c : simplicialRightCone K ⟶ sliceOver U, IsColimitDiagram c →
      (∀ k : K _⦋0⦌, IsEtaleLocallyConstantCompact
        ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) →
      IsEtaleLocallyConstantCompact (c.app (op ⦋0⦌) (simplicialRightConeVertex K)))
    (d : K ⟶ pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) U)) :
    ∃ l, simplicialRightConeDiagram.app K ≫ l = d ∧ IsColimitDiagram l := by
  let C := compactSliceSubcategory U
  let p := C.ι ≫ sliceProj U
  let q := sliceProj F
  let : C.toSSet.Quasicategory := fullSubcategory_quasicategory _
  have hRight : IsRightFibration (pullback.fst p q) :=
    (isRightFibration_iff_rightFibrations _).2
      (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
        (IsPullback.of_hasPullback p q).flip
        ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)))
  let : InnerFibration (pullback.fst p q) := hRight.innerFibration
  let : (pullback p q).Quasicategory := quasicategory_of_innerFibration (pullback.fst p q)
  let a := SSet.const (X := Δ[0]) U
  let t := compactArrowPointCommaBase Y F
  let : InnerFibration (pullback.snd t a) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback t a)
      (isCartesianFibration_compactArrowPointCommaBase hY F)).innerFibration
  let : (pullback t a).Quasicategory := quasicategory_of_innerFibration (pullback.snd t a)
  obtain ⟨m, hm⟩ := categoricalEquivalences_compactFiberChartComparison hY F U
  refine exists_colimitDiagram_of_categoricalEquivalences hm (fun e ↦ ?_) d
  let hU := isInfinityTopos_simplicialOvercategory hY U
  obtain ⟨c, hc, hCol⟩ := hU.admitsSmallColimits (e ≫ pullback.fst p q ≫ C.ι)
  have hMem := hClosed c hCol fun k ↦ by
    rw [hc, ← Category.assoc]
    exact (mem_fullSubcategory_obj_zero _ _).1 ((e ≫ pullback.fst p q).app (op ⦋0⦌) k).property
  obtain ⟨l, hl, _, hColL⟩ := exists_compactCommaChartColimit_of_mem_apex hY U F e c hc hCol hMem
  exact ⟨l, hl, hColL⟩

end FiberColimits

/-! An internal compact presentation further requires internal smallness and
internal filteredness of the compact diagram. The external colimit and the
section comparison above establish the cocone comparison on the literal total
diagram. A presheaf-presentation comparison is a separate input to internal
finite-limit preservation. -/

end

end HigherToposTheory
