module

import all Examples.HypercoverLocalHornRefinement
import all Examples.VerdierRelativeLifting
import Examples.HypercoverFiniteRefinement
import HigherToposTheory.Chapter4.SingularGroupoidCompletion
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import HigherToposTheory.Chapter7.VerdierLocalHornRefinement
import HigherToposTheory.Chapter7.VerdierMarkedLifts

/-!
# A moving relative horn with a coefficient that is only locally fibrant

The target coefficient takes the standard interval at the upper object and the coherent
interval at the lower object. Its restriction is the forward edge. After common refinement
the strict source lift is accompanied by a homotopy with distinct endpoints and the entire
prescribed side fixed.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.LocalHornLiftingExample

open StrictLocalLifting HypercoverFiniteRefinement BoundedSplitHypercover
open VerdierRelativeLifting
open VerdierRelativeLifting.MovingExample (point interval walk firstVertex forward chosenVertex)

noncomputable section

private abbrev localTargetDiagram := ComposableArrows.mk₁ (forward : interval ⟶ walk)
private abbrev LSource : Siteᵒᵖ ⥤ SSet.{0} := (Functor.const _).obj point
private abbrev LTarget : Siteᵒᵖ ⥤ SSet.{0} := reverse ⋙ localTargetDiagram
private abbrev Upper := representableSSet (1 : Site)

private def localMap : LSource ⟶ LTarget :=
  Functor.whiskerLeft reverse
    (ComposableArrows.homMk₁ (F := (Functor.const (Fin 2)).obj point)
      (G := localTargetDiagram) firstVertex chosenVertex (by
      change 𝟙 point ≫ chosenVertex = firstVertex ≫ forward
      exact edgeSquare))

private def edgeRestriction : (Functor.const Siteᵒᵖ).obj interval ⟶ LTarget :=
  Functor.whiskerLeft reverse
    (ComposableArrows.homMk₁ (F := (Functor.const (Fin 2)).obj interval)
      (G := localTargetDiagram) (𝟙 interval) forward (by
      change 𝟙 interval ≫ forward = 𝟙 interval ≫ forward
      rfl))

private theorem localMap_eq :
    localMap = (Functor.const Siteᵒᵖ).map firstVertex ≫ edgeRestriction := by
  apply NatTrans.ext
  funext T
  obtain ⟨T⟩ := T
  fin_cases T
  · change chosenVertex = firstVertex ≫ forward
    exact (Category.id_comp (chosenVertex : point ⟶ walk)).symm.trans edgeSquare
  · change firstVertex.{0} = firstVertex ≫ 𝟙 interval
    exact (Category.comp_id _).symm

private def intervalFamily : presheafTensor Upper interval ⟶
    (Functor.const Siteᵒᵖ).obj interval where
  app T := snd (Upper.obj T) interval
  naturality T W g := by
    change Upper.map g ▷ interval ≫ snd (Upper.obj W) interval = snd (Upper.obj T) interval ≫ 𝟙 _
    simp

private abbrev localTop := VerdierRelativeLifting.MovingExample.topFamily (1 : Site)
private abbrev localBot := intervalFamily ≫ edgeRestriction

private theorem relativeSquare :
    localTop ≫ localMap = presheafTensorMapRight Upper firstVertex ≫ localBot := by
  change localTop ≫ localMap =
    presheafTensorMapRight Upper firstVertex ≫ (intervalFamily ≫ edgeRestriction)
  rw [localMap_eq, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem localFibrancyFromCover (P : Siteᵒᵖ ⥤ SSet.{0})
    (h : (P.obj (op (0 : Site))).KanComplex) : LocalHornLifts topology (terminal.from P) := by
  let := kanQuillenModelCategory.{0}
  intro n k
  rw [locallyLift_iff]
  intro T a b _
  let g : (0 : Site) ⟶ T := homOfLE (Fin.zero_le T)
  change (LocalModelStructure.generalStrictLiftSieve (terminal.from P) _ a b) g
  let sq : CommSq (a ≫ P.map g.op) (SSet.horn (n + 1) k).ι
      (terminal.from (P.obj (op (0 : Site)))) (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
  have fib : Fibration (terminal.from (P.obj (op (0 : Site)))) := h
  have hl : sq.HasLift :=
    ((SSet.modelCategoryQuillen.fibration_iff _).1 fib _
      (SSet.modelCategoryQuillen.horn_ι_mem_J _ k)).sq_hasLift sq
  let hterm := IsTerminal.isTerminalObj ((evaluation Siteᵒᵖ SSet.{0}).obj (op (0 : Site))) _
    (terminalIsTerminal (C := Siteᵒᵖ ⥤ SSet.{0}))
  exact ⟨sq.lift, sq.fac_left, hterm.hom_ext _ _⟩

/-- The moving coefficient map is strict local acyclic, even though the supplied
edge has no lift at the upper object. -/
theorem movingCoefficient_strictLocalAcyclic : StrictLocalAcyclic topology f := by
  apply (strictLocalAcyclic_iff_isLocalEquivalence_of_localHornLifts topology f localHorns
    (localFibrancyFromCover G coherentIso_kanComplex)).2
  apply LocalModelStructure.diagramWeakEquivalences_le_localEquivalences topology
  intro T
  obtain ⟨T⟩ := T
  fin_cases T
  · exact MorphismProperty.id_mem simplicialGeometricWeakEquivalences walk
  · exact simplicialGeometricWeakEquivalences_of_isWeaklyContractible chosenVertex
      (isWeaklyContractible_stdSimplex ⦋0⦌) coherentIso_isWeaklyContractible

/-- The target at the upper object is the non-Kan standard interval. -/
theorem not_pointwiseKan : ¬ (LTarget.obj (op (1 : Site))).KanComplex :=
  not_kanComplex_stdSimplex_one

/-- The moving coefficient's actual source projection lifts all boundaries locally. -/
theorem movingPathSource_strictLocalAcyclic : StrictLocalAcyclic topology (pathSource localMap) :=
  strictLocalAcyclic_pathSource topology localMap (localFibrancyFromCover LTarget coherentIso_kanComplex)

private theorem noStrictBottomAtCover {W : Siteᵒᵖ ⥤ SSet.{0}} (r : W ⟶ Upper)
    (hr : StrictLocalAcyclic topology r) (l : presheafTensor W interval ⟶ LSource) :
    l ≫ localMap ≠ presheafTensorMapLeft r interval ≫ localBot := by
  let a : (∂Δ[0] : SSet.{0}) ⟶ W.obj (op (0 : Site)) :=
    (SSet.boundary_zero.{0} ▸ SSet.Subcomplex.isInitialBot :
      IsInitial ((∂Δ[0] : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})).to _
  let b : point ⟶ Upper.obj (op (0 : Site)) :=
    SSet.yonedaEquiv.symm (homOfLE (Fin.zero_le (1 : Site)))
  have h := (locallyLift_iff topology _ r).1 (hr 0) 0 a b SSet.boundary.hom_ext₀
  obtain ⟨s, _, _⟩ := h
  let x := SSet.yonedaEquiv s
  let z : interval _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  intro e
  have ev := congrArg (fun m : presheafTensor W interval ⟶ LTarget ↦
    (m.app (op (0 : Site))).app (op ⦋0⦌) (x, z)) e
  change coherentIso.x₀ = forward.app (op ⦋0⦌) z at ev
  have hEnd : stdSimplex.δ (0 : Fin 2) ≫ forward = SSet.const coherentIso.x₁ := by
    simp only [forward, stdSimplex.δ_comp_yonedaEquiv_symm,
      coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]
  have hz : forward.app (op ⦋0⦌) z = coherentIso.x₁ :=
    congrArg (fun m : point ⟶ walk ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hEnd
  exact coherentIso_x₀_ne_x₁ (ev.trans hz)

/-- The common stage refines the original cover and its relative homotopy is genuinely
moving, even though its source along the entire prescribed side is held fixed. -/
theorem moving_relative_horn :
    ∃ (j : Index topology (1 : Site))
      (v : family topology 1 j ⟶ representableSSet (0 : Site))
      (l : presheafTensor (family topology 1 j) interval ⟶ LSource)
      (H : presheafTensor (family topology 1 j) (relativeCylinder firstVertex) ⟶ LTarget),
      v ≫ cover = j.val.aug ∧
      presheafTensorMapRight (family topology 1 j) firstVertex ≫ l =
        presheafTensorMapLeft j.val.aug point ≫ localTop ∧
      presheafTensorMapRight (family topology 1 j) (initialEnd firstVertex) ≫ H = l ≫ localMap ∧
      presheafTensorMapRight (family topology 1 j) (terminalEnd firstVertex) ≫ H =
        presheafTensorMapLeft j.val.aug interval ≫ localBot ∧
      presheafTensorMapRight (family topology 1 j) (fixedSide firstVertex) ≫ H =
        presheafTensorMapLeft j.val.aug point ≫ localTop ≫ localMap ∧
      presheafTensorMapRight (family topology 1 j) (initialEnd firstVertex) ≫ H ≠
        presheafTensorMapRight (family topology 1 j) (terminalEnd firstVertex) ≫ H := by
  let : Mono firstVertex.{0} := inferInstanceAs (Mono (stdSimplex.δ (1 : Fin 2)))
  obtain ⟨j, r, l, H, hr, hl, h₀, h₁, hside, hStages⟩ :=
    exists_common_representative_relativeHornLift topology (𝟙 Upper) StrictLocalAcyclic.id
      localMap
      (localFibrancyFromCover LSource LeanFormalizations.Quasicategories.kanComplex_standardPoint)
      (localFibrancyFromCover LTarget coherentIso_kanComplex)
      firstVertex_anodyne localTop localBot relativeSquare
      (n := 1) (fun _ ↦ representableSSet (0 : Site)) (fun _ ↦ cover) (fun _ ↦ coverAcyclic)
  obtain ⟨v, hv⟩ := hStages 0
  simp only [Category.comp_id] at hr
  subst r
  refine ⟨j, v, l, H, hv, hl, h₀, h₁, hside, ?_⟩
  rw [h₀, h₁]
  exact noStrictBottomAtCover j.val.aug j.property.1.1 l

private theorem localMap_isLocalEquivalence : LocalModelStructure.IsLocalEquivalence topology localMap := by
  apply LocalModelStructure.diagramWeakEquivalences_le_localEquivalences topology
  intro T
  obtain ⟨T⟩ := T
  fin_cases T
  · exact simplicialGeometricWeakEquivalences_of_isWeaklyContractible chosenVertex
      (isWeaklyContractible_stdSimplex ⦋0⦌) coherentIso_isWeaklyContractible
  · exact simplicialGeometricWeakEquivalences_of_isWeaklyContractible firstVertex
      (isWeaklyContractible_stdSimplex ⦋0⦌) (isWeaklyContractible_stdSimplex ⦋1⦌)

private abbrev vertexBoundary : SSet.{0} := ∂Δ[0]
private abbrev vertexInclusion : vertexBoundary ⟶ point := (SSet.boundary 0).ι

private def vertexBoundary_initial : IsInitial vertexBoundary :=
  (SSet.boundary_zero.{0} ▸ SSet.Subcomplex.isInitialBot :
    IsInitial ((∂Δ[0] : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0}))

private abbrev aVertex : presheafTensor Upper vertexBoundary ⟶ LSource :=
  presheafTensorMapRight Upper (stdSimplex.isTerminalObj₀.from vertexBoundary) ≫ localTop

private abbrev bVertex : presheafTensor Upper point ⟶ LTarget :=
  presheafTensorMapRight Upper (stdSimplex.δ (0 : Fin 2)) ≫ localBot

private theorem noStrictVertexLift {W : Siteᵒᵖ ⥤ SSet.{0}} (r : W ⟶ Upper)
    (hr : StrictLocalAcyclic topology r) (l : presheafTensor W point ⟶ LSource) :
    l ≫ localMap ≠ presheafTensorMapLeft r point ≫ bVertex := by
  let a : vertexBoundary ⟶ W.obj (op (0 : Site)) := vertexBoundary_initial.to _
  let b : point ⟶ Upper.obj (op (0 : Site)) :=
    SSet.yonedaEquiv.symm (homOfLE (Fin.zero_le (1 : Site)))
  have h := (locallyLift_iff topology _ r).1 (hr 0) 0 a b SSet.boundary.hom_ext₀
  obtain ⟨s, _, _⟩ := h
  let x := SSet.yonedaEquiv s
  let z : point _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  intro e
  have ev := congrArg (fun m : presheafTensor W point ⟶ LTarget ↦
    (m.app (op (0 : Site))).app (op ⦋0⦌) (x, z)) e
  change coherentIso.x₀ = (stdSimplex.δ (0 : Fin 2) ≫ forward).app (op ⦋0⦌) z at ev
  have hend : stdSimplex.δ (0 : Fin 2) ≫ forward = SSet.const coherentIso.x₁ := by
    simp only [forward, stdSimplex.δ_comp_yonedaEquiv_symm,
      coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]
  rw [hend] at ev
  exact coherentIso_x₀_ne_x₁ ev

/-- An actual boundary-inclusion problem with a locally fibrant, non-pointwise-Kan
coefficient has a split refinement with distinct relative homotopy endpoints. -/
theorem moving_relative_boundary :
    ∃ (W : Siteᵒᵖ ⥤ SSet.{0}) (r : W ⟶ Upper)
      (l : presheafTensor W point ⟶ LSource)
      (H : presheafTensor W (relativeCylinder vertexInclusion) ⟶ LTarget),
      IsSplitHypercover topology r ∧
      presheafTensorMapRight W vertexInclusion ≫ l = presheafTensorMapLeft r vertexBoundary ≫ aVertex ∧
      presheafTensorMapRight W (initialEnd vertexInclusion) ≫ H = l ≫ localMap ∧
      presheafTensorMapRight W (terminalEnd vertexInclusion) ≫ H =
        presheafTensorMapLeft r point ≫ bVertex ∧
      presheafTensorMapRight W (fixedSide vertexInclusion) ≫ H =
        presheafTensorMapLeft r vertexBoundary ≫ aVertex ≫ localMap ∧
      presheafTensorMapRight W (initialEnd vertexInclusion) ≫ H ≠
        presheafTensorMapRight W (terminalEnd vertexInclusion) ≫ H := by
  have w : aVertex ≫ localMap = presheafTensorMapRight Upper vertexInclusion ≫ bVertex := by
    ext T : 2
    exact (vertexBoundary_initial.isInitialObj (tensorLeft (Upper.obj T))).hom_ext _ _
  obtain ⟨W, q, r, l, H, hq, hr, hl, h₀, h₁, hside⟩ :=
    exists_split_refinement_relativeLift_of_locallyFibrant topology (𝟙 Upper)
      StrictLocalAcyclic.id localMap localMap_isLocalEquivalence
      (localFibrancyFromCover LSource LeanFormalizations.Quasicategories.kanComplex_standardPoint)
      (localFibrancyFromCover LTarget coherentIso_kanComplex)
      vertexInclusion aVertex bVertex w
  simp only [Category.comp_id] at hr
  subst q
  refine ⟨W, r, l, H, hq, hl, h₀, h₁, hside, ?_⟩
  rw [h₀, h₁]
  exact noStrictVertexLift r hq.1.1 l

section Marked

open HypercoverIndex VerdierClasses LocalModelStructure

local instance : EnrichedOrdinaryCategory SSet.{0} (Siteᵒᵖ ⥤ SSet.{0}) :=
  diagramSimplicialEnrichment Siteᵒᵖ

private abbrev stage : HypercoverIndex.Index (ObjectClass.split topology (1 : Site)) :=
  ofAugmentation _ (𝟙 Upper)
    (HypercoverFiniteRefinementExample.Split.id_isSplitHypercover (1 : Site) topology)

private abbrev originalMark : Marked stage := marked (𝟙 stage) StrictLocalAcyclic.id

private theorem strictLocalAcyclic_toOriginalMark {b : Marked stage}
    (r : b ⟶ originalMark) : StrictLocalAcyclic topology r.hom.left.hom.left := by
  let q : b.obj.left.obj.left ⟶ Upper := r.hom.left.hom.left
  have h := congrArg (fun f : b.obj.left ⟶ stage => f.hom.left) (Over.w r.hom)
  change q ≫ 𝟙 Upper = (mark b).hom.left at h
  have hq := (Category.comp_id q).symm.trans h
  change StrictLocalAcyclic topology q
  exact hq.symm ▸ b.property

private def sourcePoint : stage.obj.left ⟶ LSource where
  app T := stdSimplex.isTerminalObj₀.from (stage.obj.left.obj T)
  naturality _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _

private abbrev freeVertex : point ⟶ QuotientSphere.{0} 0 :=
  pushout.inl vertexInclusion (stdSimplex.isTerminalObj₀.from vertexBoundary)

private theorem exists_movingSphere :
    ∃ y : SphereMaps 0 (mark originalMark).hom.left (sourcePoint ≫ localMap),
      presheafTensorMapRight Upper freeVertex ≫ y.val = bVertex := by
  let T := (diagramTensorBifunctor Siteᵒᵖ).obj Upper
  let : T.IsLeftAdjoint := ((diagramSimplicialTensorCotensor Siteᵒᵖ).tensorHom.adj Upper).isLeftAdjoint
  let box := (IsPushout.of_hasPushout vertexInclusion
    (stdSimplex.isTerminalObj₀.from vertexBoundary)).map T
  let p := pulledPoint (mark originalMark).hom.left (sourcePoint ≫ localMap)
  have w : T.map vertexInclusion ≫ bVertex =
      T.map (stdSimplex.isTerminalObj₀.from vertexBoundary) ≫ p := by
    ext U : 2
    exact (vertexBoundary_initial.isInitialObj (tensorLeft (Upper.obj U))).hom_ext _ _
  exact ⟨⟨box.desc bVertex p w, box.inr_desc ..⟩, box.inl_desc ..⟩

/-- The original zero-sphere has a marked preimage up to relative homotopy.
Its free vertex differs from every strict postcomposition even after the
chosen refinement, and the target has a non-Kan section. -/
theorem moving_marked_surjectivity :
    ¬ (LTarget.obj (op (1 : Site))).KanComplex ∧
    ∃ (y : SphereMaps 0 (mark originalMark).hom.left (sourcePoint ≫ localMap))
      (b : Marked stage) (r : b ⟶ originalMark)
      (x : SphereClasses 0 (mark b).hom.left sourcePoint),
      (markedReplacement localMap).app (op b) x =
        (markedSource stage 0 (sourcePoint ≫ localMap)).map r.op (Quot.mk _ y) ∧
      ∀ l : presheafTensor b.obj.left.obj.left point ⟶ LSource,
        l ≫ localMap ≠ presheafTensorMapLeft r.hom.left.hom.left point ≫
          presheafTensorMapRight Upper freeVertex ≫ y.val := by
  obtain ⟨y, hy⟩ := exists_movingSphere
  obtain ⟨b, r, x, hx⟩ := markedReplacement_surj_refine_of_locallyFibrant
    localMap_isLocalEquivalence
    (localFibrancyFromCover LSource LeanFormalizations.Quasicategories.kanComplex_standardPoint)
    (localFibrancyFromCover LTarget coherentIso_kanComplex) originalMark (Quot.mk _ y)
  let q : b.obj.left.obj.left ⟶ Upper := r.hom.left.hom.left
  refine ⟨not_pointwiseKan, y, b, r, x, hx, fun l => ?_⟩
  change l ≫ localMap ≠ presheafTensorMapLeft q point ≫ presheafTensorMapRight Upper freeVertex ≫ y.val
  rw [hy]
  exact noStrictVertexLift q (strictLocalAcyclic_toOriginalMark r) l

private def pointDiagramTerminal : IsTerminal LSource :=
  Functor.isTerminalConst _ stdSimplex.isTerminalObj₀

private abbrev collapse : LTarget ⟶ LSource := pointDiagramTerminal.from LTarget

private theorem collapse_isLocalEquivalence : IsLocalEquivalence topology collapse := by
  apply diagramWeakEquivalences_le_localEquivalences topology
  intro T
  obtain ⟨T⟩ := T
  fin_cases T
  · exact simplicialGeometricWeakEquivalences_of_isWeaklyContractible _
      coherentIso_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌)
  · exact simplicialGeometricWeakEquivalences_of_isWeaklyContractible _
      (isWeaklyContractible_stdSimplex ⦋1⦌) (isWeaklyContractible_stdSimplex ⦋0⦌)

/-- The two original zero-spheres become homotopic in the point diagram.
Their lifted fixed-side homotopy has distinct ends even after refinement,
and its coefficient has a non-Kan section. -/
theorem moving_marked_injectivity_boundary :
    ¬ (LTarget.obj (op (1 : Site))).KanComplex ∧
    ∃ (y : SphereMaps 0 (mark originalMark).hom.left (sourcePoint ≫ localMap))
      (b : Marked stage) (r : b ⟶ originalMark),
      let x := constantSphere 0 (mark originalMark).hom.left (sourcePoint ≫ localMap)
      SphereRel (markedPullback r x) (markedPullback r y) ∧
        (markedPullback r x).val ≠ (markedPullback r y).val := by
  obtain ⟨y, hy⟩ := exists_movingSphere
  let x := constantSphere 0 (mark originalMark).hom.left (sourcePoint ≫ localMap)
  have h : SphereRel (postSphere x collapse) (postSphere y collapse) :=
    ⟨pointDiagramTerminal.from _, pointDiagramTerminal.hom_ext _ _,
      pointDiagramTerminal.hom_ext _ _, pointDiagramTerminal.hom_ext _ _⟩
  obtain ⟨b, r, hr⟩ := markedSphereRel_refine_of_locallyFibrant collapse_isLocalEquivalence
    (localFibrancyFromCover LTarget coherentIso_kanComplex)
    (localFibrancyFromCover LSource LeanFormalizations.Quasicategories.kanComplex_standardPoint)
    originalMark x y h
  refine ⟨not_pointwiseKan, y, b, r, hr, fun e => ?_⟩
  let q : b.obj.left.obj.left ⟶ Upper := r.hom.left.hom.left
  let m : Upper ⟶ Upper := (mark originalMark).hom.left
  let p : Upper ⟶ LSource := sourcePoint
  let a := presheafTensorMapRight b.obj.left.obj.left freeVertex
  let t := presheafTensorMapLeft q (QuotientSphere 0)
  let s := presheafTensorFst Upper (QuotientSphere 0)
  let l := a ≫ t ≫ s ≫ m ≫ p
  apply noStrictVertexLift q (strictLocalAcyclic_toOriginalMark r) l
  calc
    l ≫ localMap =
        presheafTensorMapRight b.obj.left.obj.left freeVertex ≫ (markedPullback r x).val := by
      rw [markedPullback_val]
      change l ≫ localMap = a ≫ t ≫ s ≫ m ≫ p ≫ localMap
      simp only [l, Category.assoc]
    _ = presheafTensorMapLeft q point ≫ bVertex := by
      rw [e, markedPullback_val]
      let g : presheafTensor Upper (QuotientSphere 0) ⟶ LTarget := y.val
      have hg : presheafTensorMapRight Upper freeVertex ≫ g = bVertex := hy
      have hnat := ((diagramTensorBifunctor Siteᵒᵖ).map q).naturality freeVertex
      change presheafTensorMapRight b.obj.left.obj.left freeVertex ≫
          presheafTensorMapLeft q (QuotientSphere 0) =
        presheafTensorMapLeft q point ≫ presheafTensorMapRight Upper freeVertex at hnat
      change presheafTensorMapRight b.obj.left.obj.left freeVertex ≫
        presheafTensorMapLeft q (QuotientSphere 0) ≫ g = _
      rw [← Category.assoc, hnat, Category.assoc, hg]

end Marked

end

end HigherToposTheory.LocalHornLiftingExample
