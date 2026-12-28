module

public import HigherToposTheory.Chapter7.CompactArrowChartLocality
public import HigherToposTheory.Chapter7.CompactArrowUniformRank

import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SphereHomotopyGroups
import HigherToposTheory.Chapter6.SmallColimitDescent
import all HigherToposTheory.Chapter6.SliceTautologicalArrow
import all HigherToposTheory.Chapter7.CompactArrowChartLocality
import all HigherToposTheory.Chapter7.CompactArrowUniformRank

/-!
# Classifying object for compact étale-locally-constant arrows

A pullback chart in an original target slice is the chosen inverse image on the corresponding
iterated slice. Compact local constancy therefore descends along an effective epimorphism.
For an ambient coproduct of arrows, the actual summand squares are pullbacks and the target
summands give a cover. Together with the uniform rank, these two closure properties give the
classifying object.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.SliceClassification (sliceOver sliceProj sliceOne)
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

private theorem chart_of_cartesianSquare {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y)
    {A U V : Y _⦋0⦌} (a : Y.Edge A U) (b : Y.Edge V U)
    (F : (Δ[1] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj Y)
    (hF : IsCartesianEdge (arrowEndpoint Y 1) F)
    (hFBase : F ≫ arrowEndpoint Y 1 = SSet.yonedaEquiv.symm b.edge)
    (hF₁ : arrowVertexEquiv Y (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) =
      SSet.yonedaEquiv.symm a.edge)
    (hF₀ : arrowVertexEquiv Y (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) ∈
      etaleLocallyConstantCompactArrows Y) :
    let v := overcategoryVertex b
    ∃ (π : GeometricMorphism.{u, u + 1} (sliceOver v) (sliceOver U))
      (_ : IsQuasicategoryLeftAdjoint (sliceProj v) π.inverseImage),
      IsEtaleLocallyConstantCompact (π.inverseImage.app (op ⦋0⦌) (overcategoryVertex a)) := by
  let Z := sliceOver U
  let P : Z ⟶ Y := sliceProj U
  let v : Z _⦋0⦌ := overcategoryVertex b
  let x : Z _⦋0⦌ := overcategoryVertex a
  let t : Z _⦋0⦌ := sliceOne U
  let W := sliceOver v
  let p := arrowEndpoint Z 1
  have hZ := isInfinityTopos_simplicialOvercategory hY U
  have ht : IsFinal Z t := isFinal_overcategoryVertex_id U
  obtain ⟨π, hπ, -⟩ := hZ.exists_geometricMorphism_slice v
  obtain ⟨a', ha'⟩ := exists_edge_overcategoryVertex_of_compStruct (Edge.CompStruct.compId a)
  obtain ⟨b', hb'⟩ := exists_edge_overcategoryVertex_of_compStruct (Edge.CompStruct.compId b)
  let r : (Δ[1] : SSet.{u + 1}) ⟶ Z := SSet.yonedaEquiv.symm b'.edge
  let a₁ := (overcategoryArrow (SSet.const t)).app (op ⦋0⦌) (overcategoryVertex a')
  have hr : (SSet.const a₁ : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ p =
      stdSimplex.δ (0 : Fin 2) ≫ r := by
    rw [SSet.const_comp]
    change SSet.const ((overcategoryArrow (SSet.const t) ≫ arrowEndpoint Z 1).app _ _) = _
    rw [sliceArrow_target, const_app_zero_vertex]
    exact (SSet.yonedaEquiv_symm_zero _).symm.trans b'.δ_zero_yonedaEquiv_symm.symm
  obtain ⟨G, hG₁, hGp, hG⟩ := hZ.connectivityAmbient.isCartesianFibration.2 r (SSet.const a₁) hr
  let a₀ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ G)
  have hv : p.app (op ⦋0⦌) a₀ = v := by
    change p.app _ (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ G)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hGp]
    dsimp only [r]
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Edge.src_eq]
  let d := (arrowVertexEdge a₀).ofEq rfl hv
  have hTarget : arrowVertexEquiv Z (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ G)) =
      SSet.yonedaEquiv.symm a'.edge := by
    rw [hG₁, SSet.yonedaEquiv_const, overcategoryArrow_vertex_eq, overVertexEdgeStruct_overcategoryVertex]
  have hSource : arrowVertexEquiv Z a₀ = SSet.yonedaEquiv.symm d.edge := by
    apply SSet.yonedaEquiv.injective
    rw [← arrowVertexEdge_edge_eq, Equiv.apply_symm_apply]
    rfl
  obtain ⟨iZ⟩ := iso_sliceInverseImage_of_cartesianOverFinal hZ ht a' b' d π hπ G hG hGp hTarget hSource
  let M := (ihom (Δ[1] : SSet.{u + 1})).map P
  let Q := G ≫ M
  have hP : IsRightFibration P := isRightFibration_simplicialOvercategoryProjection _
  have hQ := (RelativeHomotopyBoundary.isCartesianEdge_arrowEndpoint_one_iff_comp_of_isRightFibration hP G).1 hG
  have hQBase : Q ≫ arrowEndpoint Y 1 = SSet.yonedaEquiv.symm b.edge := by
    dsimp only [Q, M]
    rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp, ← Category.assoc, hGp]
    exact (SSet.yonedaEquiv_symm_comp b'.edge P).trans (congrArg SSet.yonedaEquiv.symm hb')
  have hQ₁ : arrowVertexEquiv Y (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ Q)) =
      SSet.yonedaEquiv.symm a.edge := by
    dsimp only [Q, M]
    rw [← Category.assoc, SSet.yonedaEquiv_comp, LocalMorphismClasses.arrowVertexEquiv_postcomp, hTarget]
    exact (SSet.yonedaEquiv_symm_comp a'.edge P).trans (congrArg SSet.yonedaEquiv.symm ha')
  have hPV : P.app (op ⦋0⦌) v = V := simplicialOvercategoryProjection_overcategoryVertex b
  let dY := (d.map P).ofEq rfl hPV
  have hQ₀ : arrowVertexEquiv Y (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ Q)) =
      SSet.yonedaEquiv.symm dY.edge := by
    dsimp only [Q, M]
    rw [← Category.assoc, SSet.yonedaEquiv_comp, LocalMorphismClasses.arrowVertexEquiv_postcomp]
    change arrowVertexEquiv Z a₀ ≫ P = _
    rw [hSource]
    exact SSet.yonedaEquiv_symm_comp d.edge P
  let aF := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)
  have hVF : (arrowEndpoint Y 1).app (op ⦋0⦌) aF = V := by
    dsimp only [aF]
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hFBase, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, Edge.src_eq]
  let f := (arrowVertexEdge aF).ofEq rfl hVF
  have hFsource : arrowVertexEquiv Y aF = SSet.yonedaEquiv.symm f.edge := by
    apply SSet.yonedaEquiv.injective
    rw [← arrowVertexEdge_edge_eq, Equiv.apply_symm_apply]
    rfl
  obtain ⟨g, hg⟩ := exists_slicePullbackFunctor hY.connectivityAmbient.isCartesianFibration
    (SSet.yonedaEquiv.symm b.edge)
  obtain ⟨iF⟩ := RelativeHomotopyBoundary.typedSlicePullback_iso_of_cartesianSquare
    hY.connectivityAmbient.isCartesianFibration b a f g hg hF hFBase hF₁ hFsource
  obtain ⟨iQ⟩ := RelativeHomotopyBoundary.typedSlicePullback_iso_of_cartesianSquare
    hY.connectivityAmbient.isCartesianFibration b a dY g hg hQ hQBase hQ₁ hQ₀
  let E : W ⟶ sliceOver V := sliceMapOfEq P v hPV
  have hE : categoricalEquivalences E := by
    have h {V' : Y _⦋0⦌} (hv : P.app (op ⦋0⦌) v = V') :
        categoricalEquivalences (sliceMapOfEq P v hv) := by
      subst V'
      rw [sliceMapOfEq_rfl]
      apply categoricalEquivalence_of_rlp_monomorphisms
      rw [SSet.rlp_monomorphisms]
      exact hP.trivialKanFibrations_pointSliceMap v
    exact h hPV
  have hEd : E.app (op ⦋0⦌) (overcategoryVertex d) = overcategoryVertex dY := by
    have h {V' : Y _⦋0⦌} (hv : P.app (op ⦋0⦌) v = V') :
        (sliceMapOfEq P v hv).app (op ⦋0⦌) (overcategoryVertex d) =
          overcategoryVertex ((d.map P).ofEq rfl hv) := by
      subst V'
      rw [sliceMapOfEq_rfl, pointSliceMap_overcategoryVertex]
      rfl
    exact h hPV
  have hLocalF := (mem_etaleLocallyConstantCompactArrows_iff f).1 (hFsource ▸ hF₀)
  have hLocalD := hLocalF.of_iso ⟨iF ≪≫ iQ.symm⟩
  refine ⟨π, hπ, (IsEtaleLocallyConstantCompact.iff_of_categoricalEquivalences
    π.sourceTopos (isInfinityTopos_simplicialOvercategory hY V) hE _).2 ?_⟩
  have iTarget := (mapHomotopyCategory E).mapIso iZ
  have he : (mapHomotopyCategory E).obj (HomotopyCategory.mk (overcategoryVertex d)) =
      HomotopyCategory.mk (overcategoryVertex dY) := congrArg HomotopyCategory.mk hEd
  exact hLocalD.of_iso ⟨eqToIso he.symm ≪≫ iTarget⟩

/-- The actual compact étale-locally-constant arrow class descends along effective epimorphisms. -/
theorem descendsAlongEffectiveEpimorphisms_etaleLocallyConstantCompactArrows
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) :
    DescendsAlongEffectiveEpimorphisms (etaleLocallyConstantCompactArrows Y) := by
  intro F hCart he hSrc
  let a₁ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)
  let b := Edge.mk' (SSet.yonedaEquiv (F ≫ arrowEndpoint Y 1))
  let V := Y.δ 1 b.edge
  let U := Y.δ 0 b.edge
  have ht : (arrowEndpoint Y 1).app (op ⦋0⦌) a₁ = U := by
    change (arrowEndpoint Y 1).app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) =
      Y.δ 0 (SSet.yonedaEquiv (F ≫ arrowEndpoint Y 1))
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _)).trans (stdSimplex.yonedaEquiv_δ_comp _ _))
  let a := (arrowVertexEdge a₁).ofEq rfl ht
  have ha : arrowVertexEquiv Y a₁ = SSet.yonedaEquiv.symm a.edge := by
    apply SSet.yonedaEquiv.injective
    rw [← arrowVertexEdge_edge_eq, Equiv.apply_symm_apply]
    rfl
  obtain ⟨π, hπ, hChart⟩ := chart_of_cartesianSquare hY a b F
    ((isCartesianEdge_arrowTarget_iff_isLimitDiagram F).2 hCart)
    (Equiv.symm_apply_apply _ _).symm ha hSrc
  let Z := sliceOver U
  let v : Z _⦋0⦌ := overcategoryVertex b
  let t : Z _⦋0⦌ := sliceOne U
  obtain ⟨e, heMap⟩ := exists_edge_overcategoryVertex_of_compStruct (Edge.CompStruct.compId b)
  have he' : IsEffectiveEpimorphism (e.map (sliceProj U)) :=
    effectiveEpi_of_same_edge heMap.symm he
  have heZ : IsEffectiveEpimorphism e :=
    (isEffectiveEpimorphism_iff_map_sliceProjection (SSet.const U)
      hY.connectivityAmbient.exists_isInfinityColimit e).2 he'
  let K : SSet.{u + 1} := Δ[0]
  have : FunctorToTypes.Small.{u} K := fun d ↦
    small_of_injective (f := fun x : K.obj d ↦ stdSimplex.asOrderHom x)
      fun _ _ h ↦ stdSimplex.ext _ _ fun i ↦ congrArg (fun φ ↦ φ i) h
  let c : simplicialRightCone K ⟶ Z := SSet.const v
  have hc : IsColimitDiagram c :=
    isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) v
  have hApex : colimitConeApex c = v := by
    change (SSet.const (X := simplicialRightCone K) v).app (op ⦋0⦌) (simplicialRightConeVertex K) = v
    exact const_app_zero_vertex _ _
  let e' : Z.Edge (colimitConeApex c) t := e.ofEq hApex.symm rfl
  rw [ha, mem_etaleLocallyConstantCompactArrows_iff]
  refine IsEtaleLocallyConstantCompact.of_effectiveEpimorphicCover
    (isInfinityTopos_simplicialOvercategory hY U) c hc (isFinal_overcategoryVertex_id U)
    e' (effectiveEpi_of_same_edge rfl heZ) fun k ↦ ?_
  have hv : (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k = v := by
    dsimp only [c]
    rw [SSet.comp_const, const_app_zero_vertex]
  dsimp only
  rw [hv]
  exact ⟨π, hπ, hChart⟩

private theorem exists_colimit_chartCover {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ Y) (hc : IsColimitDiagram c)
    {U : Y _⦋0⦌} (hTip : simplicialRightConePoint.app K ≫ c = SSet.const U) :
    ∃ D : simplicialRightCone K ⟶ sliceOver U, IsColimitDiagram D ∧
      colimitConeApex D = sliceOne U ∧
      ∀ k : K _⦋0⦌, SSet.yonedaEquiv.symm
        (overVertexEdgeStruct U ((simplicialRightConeDiagram.app K ≫ D).app (op ⦋0⦌) k)).edge =
          rightConeLeg k ≫ c := by
  let Z := sliceOver U
  let e := simplicialOvercategoryHomEquiv (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y) K
  let d := e.symm ⟨c, hTip⟩
  have hd : (e d).val = c := congrArg Subtype.val (Equiv.apply_symm_apply e _)
  let J : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ simplicialJoin Z Δ[0] :=
    simplicialJoinBifunctor.map (d ×ₘ 𝟙 Δ[0])
  let D : simplicialRightCone K ⟶ Z := J ≫ SliceClassification.finalCone U
  have hDP : D ≫ sliceProj U = c := by
    change (J ≫ SliceClassification.finalCone U) ≫ sliceProj U = c
    rw [Category.assoc, SliceClassification.finalCone_projection]
    exact (SliceClassification.homEquiv_eq U d).symm.trans hd
  have hDb : simplicialRightConeDiagram.app K ≫ D = d := by
    change simplicialJoinInl K Δ[0] ≫ J ≫ SliceClassification.finalCone U = d
    dsimp only [J]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      SliceClassification.inl_finalCone, Category.comp_id]
  have hDa : colimitConeApex D = sliceOne U := by
    change SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ J ≫ SliceClassification.finalCone U) = _
    dsimp only [J]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      SliceClassification.inr_finalCone, SSet.yonedaEquiv_const]
  have hDc : IsColimitDiagram D :=
    (isColimitDiagram_comp_simplicialOvercategoryProjection_iff hY.admitsSmallColimits _ D).1
      (hDP.symm ▸ hc)
  refine ⟨D, hDc, hDa, fun k ↦ ?_⟩
  rw [hDb]
  let v := d.app (op ⦋0⦌) k
  have h : SSet.const v = (SSet.const (X := (Δ[0] : SSet.{u + 1})) k) ≫ d := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hDisk : (simplicialOvercategoryVertexEquiv (SSet.const U) v).val =
      simplicialJoinBifunctor.map ((SSet.const (X := (Δ[0] : SSet.{u + 1})) k) ×ₘ 𝟙 Δ[0]) ≫ c := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero, h,
      simplicialOvercategoryHomEquiv_naturality]
    exact congrArg (_ ≫ ·) hd
  have hVert := (congrArg (fun w ↦ (simplicialOvercategoryVertexEquiv (SSet.const U) w).val)
    (overcategoryVertex_overVertexEdgeStruct U v)).trans hDisk
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex] at hVert
  have hDisk' := congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) hVert
  change SSet.yonedaEquiv.symm (overVertexEdgeStruct U v).edge =
    ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 Δ[0])) ≫ c
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  simpa only [Iso.inv_hom_id_assoc] using hDisk'

/-- A coproduct of compact étale-locally-constant arrows in the ambient ∞-topos belongs to
the same class. The targets vary with the summands. -/
theorem isCoproductStableArrowClass_etaleLocallyConstantCompactArrows
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) :
    IsCoproductStableArrowClass.{u + 1, u} (etaleLocallyConstantCompactArrows Y) := by
  intro I _ α hColim hMembers
  let K : SSet.{u + 1} := nerve (Discrete I)
  have : FunctorToTypes.Small.{u} K := small_discreteNerve
  have hCol := (LocalMorphismClasses.isColimitDiagram_arrow_iff hY.admitsSmallColimits α).1 hColim
  let c := α ≫ arrowEndpoint Y 1
  let a₁ := SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ α)
  let U := (arrowEndpoint Y 1).app (op ⦋0⦌) a₁
  let a := arrowVertexEdge a₁
  have ha : arrowVertexEquiv Y a₁ = SSet.yonedaEquiv.symm a.edge := by
    apply SSet.yonedaEquiv.injective
    rw [← arrowVertexEdge_edge_eq, Equiv.apply_symm_apply]
  have hTip : simplicialRightConePoint.app K ≫ c = SSet.const U := by
    apply SSet.yonedaEquiv.injective
    dsimp only [c]
    rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  obtain ⟨D, hD, hApex, hLeg⟩ := exists_colimit_chartCover hY c hCol.2 hTip
  let e := (Edge.id (sliceOne U)).ofEq hApex.symm rfl
  have he : IsEffectiveEpimorphism e :=
    effectiveEpi_of_same_edge rfl (isEffectiveEpimorphism_id _)
  change arrowVertexEquiv Y a₁ ∈ _
  rw [ha, mem_etaleLocallyConstantCompactArrows_iff]
  refine IsEtaleLocallyConstantCompact.of_effectiveEpimorphicCover
    (isInfinityTopos_simplicialOvercategory hY U) D hD (isFinal_overcategoryVertex_id U)
    e he fun k ↦ ?_
  let v := (simplicialRightConeDiagram.app K ≫ D).app (op ⦋0⦌) k
  let b := overVertexEdgeStruct U v
  let F := rightConeLeg k ≫ α
  have hF : IsCartesianEdge (arrowEndpoint Y 1) F :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram F).2 (hY.isLimitDiagram_coproductLeg hCol.1 hCol.2 k)
  have hFbase : F ≫ arrowEndpoint Y 1 = SSet.yonedaEquiv.symm b.edge :=
    (Category.assoc _ _ _).trans (hLeg k).symm
  have hF₁ : arrowVertexEquiv Y (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) =
      SSet.yonedaEquiv.symm a.edge := by
    have h := (joinConeLeg α k).tgt_eq
    change ((ihom (Δ[1] : SSet.{u + 1})).obj Y).δ 0 (SSet.yonedaEquiv F) = a₁ at h
    rw [stdSimplex.yonedaEquiv_δ_comp, h]
    exact ha
  have hF₀ : arrowVertexEquiv Y (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) ∈
      etaleLocallyConstantCompactArrows Y := by
    have h := (joinConeLeg α k).src_eq
    change ((ihom (Δ[1] : SSet.{u + 1})).obj Y).δ 1 (SSet.yonedaEquiv F) =
      (simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) k at h
    rw [stdSimplex.yonedaEquiv_δ_comp, h]
    obtain ⟨i, rfl⟩ := exists_discreteNerve_vertex k
    rw [← SSet.yonedaEquiv_comp]
    exact hMembers i
  obtain ⟨π, hπ, hC⟩ := chart_of_cartesianSquare hY a b F hF hFbase hF₁ hF₀
  let P (w : (sliceOver U) _⦋0⦌) : Prop :=
    ∃ (ρ : GeometricMorphism.{u, u + 1} (sliceOver w) (sliceOver U))
      (_ : IsQuasicategoryLeftAdjoint (sliceProj w) ρ.inverseImage),
      IsEtaleLocallyConstantCompact (ρ.inverseImage.app (op ⦋0⦌) (overcategoryVertex a))
  have hP : P (overcategoryVertex b) := ⟨π, hπ, hC⟩
  exact (congrArg P (overcategoryVertex_overVertexEdgeStruct U v)).mp hP

/-- The actual compact étale-locally-constant arrow class in an ∞-topos admits a
classifying object. -/
theorem exists_classifyingObject_etaleLocallyConstantCompactArrows
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) :
    ∃ z : Y _⦋0⦌, IsClassifyingObject (etaleLocallyConstantCompactArrows Y) z :=
  exists_classifyingObject_etaleLocallyConstantCompactArrows_of_rank_and_descent hY
    (isCoproductStableArrowClass_etaleLocallyConstantCompactArrows hY)
    (descendsAlongEffectiveEpimorphisms_etaleLocallyConstantCompactArrows hY)
    (exists_common_relativeCompactRank_etaleLocallyConstantCompactArrows hY)


end

end HigherToposTheory
