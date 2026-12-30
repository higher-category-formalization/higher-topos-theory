module

import HigherToposTheory.Chapter5.DiagramSliceAdjunctionResult
import HigherToposTheory.Chapter5.DiagramSliceConeComparison
import HigherToposTheory.Chapter5.FatDiagramSliceAdjunction
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# A nonconstant diagram and a nonidentity mate

The indexing shape is the walking arrow. The two diagrams traverse the
walking isomorphism in opposite directions, and the given transformation
swaps the two labels.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

set_option backward.isDefEq.respectTransparency false
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint
  simplicialHomotopyOfCylinder)
open HigherToposTheory.DiagramSliceAdjunction
open HigherToposTheory.IntervalCorrespondence (intervalFace intervalEdge)

namespace DiagramSliceAdjunctionExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev P : SSet.{0} := Δ[0]
private abbrev W := coherentIso.{0}

private instance : W.KanComplex := coherentIso_kanComplex

private abbrev label (i : Fin 2) : P ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm i)

private def transformationCylinder : I ⊗ I ⟶ W :=
  (coherentIso.homEquivVertices _).symm fun z =>
    if stdSimplex.obj₀Equiv z.1 = stdSimplex.obj₀Equiv z.2 then WalkingIso.zero else WalkingIso.one

private def firstDiagram : I ⟶ W := intervalFace I 0 ≫ transformationCylinder

private def secondDiagram : I ⟶ W := intervalFace I 1 ≫ transformationCylinder

private def identityUnit : AdjunctionUnitTransformation (𝟙 W) (𝟙 W) :=
  simplicialHomotopyOfCylinder (fst W I) (SSet.ι₀_fst _) (by simp)

private def supplied : SSet.Homotopy (firstDiagram ≫ 𝟙 W) secondDiagram :=
  simplicialHomotopyOfCylinder transformationCylinder (Category.comp_id _).symm rfl

private theorem first_initial :
    coherentIso.homEquivVertices _ firstDiagram (stdSimplex.obj₀Equiv.symm 0) = WalkingIso.zero := by
  rw [firstDiagram, coherentIso.homEquivVertices_comp_apply, transformationCylinder,
    Equiv.apply_symm_apply]
  rfl

private theorem first_final :
    coherentIso.homEquivVertices _ firstDiagram (stdSimplex.obj₀Equiv.symm 1) = WalkingIso.one := by
  rw [firstDiagram, coherentIso.homEquivVertices_comp_apply, transformationCylinder,
    Equiv.apply_symm_apply]
  rfl

private theorem second_initial :
    coherentIso.homEquivVertices _ secondDiagram (stdSimplex.obj₀Equiv.symm 0) = WalkingIso.one := by
  rw [secondDiagram, coherentIso.homEquivVertices_comp_apply, transformationCylinder,
    Equiv.apply_symm_apply]
  rfl

private theorem second_final :
    coherentIso.homEquivVertices _ secondDiagram (stdSimplex.obj₀Equiv.symm 1) = WalkingIso.zero := by
  rw [secondDiagram, coherentIso.homEquivVertices_comp_apply, transformationCylinder,
    Equiv.apply_symm_apply]
  rfl

private theorem first_edge_nonconstant : label 0 ≫ firstDiagram ≠ label 1 ≫ firstDiagram := by
  intro h
  have ht := congrArg (fun f : P ⟶ W ↦
    coherentIso.homEquivVertices P f (stdSimplex.obj₀Equiv.symm 0)) h
  rw [coherentIso.homEquivVertices_comp_apply, coherentIso.homEquivVertices_comp_apply] at ht
  change coherentIso.homEquivVertices _ firstDiagram (stdSimplex.obj₀Equiv.symm 0) =
    coherentIso.homEquivVertices _ firstDiagram (stdSimplex.obj₀Equiv.symm 1) at ht
  rw [first_initial, first_final] at ht
  exact Bool.noConfusion (congrArg WalkingIso.equivBool ht)

private theorem second_edge_nonconstant : label 0 ≫ secondDiagram ≠ label 1 ≫ secondDiagram := by
  intro h
  have ht := congrArg (fun f : P ⟶ W ↦
    coherentIso.homEquivVertices P f (stdSimplex.obj₀Equiv.symm 0)) h
  rw [coherentIso.homEquivVertices_comp_apply, coherentIso.homEquivVertices_comp_apply] at ht
  change coherentIso.homEquivVertices _ secondDiagram (stdSimplex.obj₀Equiv.symm 0) =
    coherentIso.homEquivVertices _ secondDiagram (stdSimplex.obj₀Equiv.symm 1) at ht
  rw [second_initial, second_final] at ht
  exact Bool.noConfusion (congrArg WalkingIso.equivBool ht)

private theorem mate_eq (m : Mate identityUnit supplied) : m.hom = transformationCylinder := by
  apply (coherentIso.homEquivVertices _).injective
  funext z
  have hz : z.2 = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv z.2) :=
    (Equiv.symm_apply_apply _ _).symm
  suffices ∀ i : Fin 2, (coherentIso.homEquivVertices I) (intervalFace I i ≫ m.hom) z.1 =
      (coherentIso.homEquivVertices I) (intervalFace I i ≫ transformationCylinder) z.1 by
    let i := stdSimplex.obj₀Equiv z.2
    have h : z = (intervalFace I i).app (op ⦋0⦌) z.1 := Prod.ext rfl hz
    rw [h, ← coherentIso.homEquivVertices_comp_apply, ← coherentIso.homEquivVertices_comp_apply]
    exact this i
  intro i
  fin_cases i
  · exact congrFun (congrArg (coherentIso.homEquivVertices I) m.source) _
  · exact congrFun (congrArg (coherentIso.homEquivVertices I)
      (m.target.trans (Category.comp_id _))) _

/-- The specified transformation and its mate are both nonconstant, and both
endpoint diagrams send the indexing arrow to nondegenerate arrows. -/
example : ∃ m : Mate identityUnit supplied,
    m.hom = transformationCylinder ∧
    intervalFace I 0 ≫ m.hom ≠ intervalFace I 1 ≫ m.hom ∧
    label 0 ≫ firstDiagram ≠ label 1 ≫ firstDiagram ∧
    label 0 ≫ secondDiagram ≠ label 1 ≫ secondDiagram := by
  obtain ⟨m⟩ := exists_mate identityUnit supplied
  refine ⟨m, mate_eq m, ?_, first_edge_nonconstant, second_edge_nonconstant⟩
  rw [m.source, m.target, Category.comp_id]
  intro h
  have ht := congrFun (congrArg (coherentIso.homEquivVertices I) h) (stdSimplex.obj₀Equiv.symm 0)
  rw [first_initial, second_initial] at ht
  exact Bool.noConfusion (congrArg WalkingIso.equivBool ht)

private theorem limit_walkIso {K : SSet.{0}}
    (c : simplicialJoin P K ⟶ W) : IsLimitDiagram c := by
  apply (Chapter5.ArrowLimits.isLimitDiagram_iff_trivialKanFibrations_restrict c).2
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B j hj
  let : Mono j := hj
  let k := simplicialJoinInr P K
  let : Mono k := LeanFormalizations.Quasicategories.mono_inr P K
  let S := Functor.PushoutObjObj.ofHasPushout
    (Functor.curry.obj simplicialJoinBifunctor) j k
  have hm : Mono S.ι := HigherToposTheory.mono_of_isPushout_join j k S.isPushout.flip S.inr_ι S.inl_ι
  let p := k ≫ c
  refine ⟨fun {f g} sq ↦ ?_⟩
  let F := simplicialOvercategoryHomEquiv c A f
  let G := simplicialOvercategoryHomEquiv p B g
  have hw : simplicialJoinBifunctor.map (𝟙 A ×ₘ k) ≫ F.val =
      simplicialJoinBifunctor.map (j ×ₘ 𝟙 K) ≫ G.val := by
    have h := congrArg (fun t ↦ (simplicialOvercategoryHomEquiv p A t).val) sq.w
    change (simplicialOvercategoryHomEquiv p A (f ≫ simplicialOvercategoryRestrict k rfl)).val =
      (simplicialOvercategoryHomEquiv p A (j ≫ g)).val at h
    rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_naturality] at h
    exact h
  let top := S.isPushout.flip.desc F.val G.val hw
  let sqW : CommSq top S.ι (terminal.from W) (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((coherentIso.rlp_terminal_from S.ι hm).sq_hasLift sqW).exists_lift
  have hF : simplicialJoinBifunctor.map (j ×ₘ 𝟙 _) ≫ l.l =
      F.val := by
    have he := congrArg (· ≫ l.l) S.inr_ι
    exact he.symm.trans (by rw [Category.assoc, l.fac_left]; exact S.isPushout.flip.inl_desc _ _ _)
  have hG : simplicialJoinBifunctor.map (𝟙 B ×ₘ k) ≫ l.l =
      G.val := by
    have he := congrArg (· ≫ l.l) S.inl_ι
    exact he.symm.trans (by rw [Category.assoc, l.fac_left]; exact S.isPushout.flip.inr_desc _ _ _)
  have hc : simplicialJoinInr B (simplicialJoin P K) ≫ l.l = c := by
    have hn := simplicialJoinInr_naturality j (𝟙 (simplicialJoin P K))
    rw [Category.id_comp] at hn
    rw [← hn, Category.assoc, hF]
    exact F.property
  refine CommSq.HasLift.mk' ⟨(simplicialOvercategoryHomEquiv c B).symm ⟨l.l, hc⟩, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv c A).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hF
  · apply (simplicialOvercategoryHomEquiv p B).injective
    apply Subtype.ext
    change (simplicialOvercategoryHomEquiv p B
      ((simplicialOvercategoryHomEquiv c B).symm ⟨l.l, hc⟩ ≫
        simplicialOvercategoryRestrict k rfl)).val = G.val
    rw [simplicialOvercategoryHomEquiv_restrict, Equiv.apply_symm_apply]
    exact hG

private theorem limits_walkIso (K : SSet.{0}) : HasDiagramLimits K W := by
  intro p
  let k := simplicialJoinInr P K
  let : Mono k := LeanFormalizations.Quasicategories.mono_inr P K
  let sq : CommSq p k (terminal.from W) (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((coherentIso.rlp_terminal_from k (show Mono k from inferInstance)).sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left, limit_walkIso l.l⟩

private theorem pullbacks_walkIso :
    ∀ p : (Λ[2, 2] : SSet.{0}) ⟶ W, ∃ c, IsInfinityLimit p c := by
  intro p
  obtain ⟨c, hc, hl⟩ := limits_walkIso _ p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩, ?_⟩
  subst p
  exact hl

private def retractCone : simplicialJoin P I ⟶ I :=
  (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.σ (0 : Fin 2)

private theorem retractCone_base : simplicialJoinInr P I ≫ retractCone = 𝟙 I := by
  rw [retractCone, ← Category.assoc, simplicialJoinStdIso_inr]
  have h : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ = SimplexCategory.δ (0 : Fin 3) := by
    apply SimplexCategory.Hom.ext _ _
    apply OrderHom.ext
    funext i
    fin_cases i <;> rfl
  rw [h, ← show stdSimplex.δ (0 : Fin 3) = stdSimplex.map (SimplexCategory.δ 0) from rfl]
  exact stdSimplex_δ_zero_comp_σ_zero

private theorem retractCone_apex : simplicialJoinInl P I ≫ retractCone = label 0 := by
  change _ = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
  rw [retractCone, ← Category.assoc, simplicialJoinStdIso_inl, ← stdSimplex.δ_one_eq_const]
  change stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫
    stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
  rw [← Functor.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext _ _
  apply OrderHom.ext
  funext i
  fin_cases i
  rfl

private def chosenLimits (m : Mate identityUnit supplied) : LimitingCylinder m.transformation.h where
  cylinder := (retractCone ▷ I) ≫ m.hom
  diagram := by
    have hb : Chapter5.ArrowLimits.sJoinInr P I ≫ retractCone = 𝟙 I := retractCone_base
    rw [← comp_whiskerRight_assoc, hb, id_whiskerRight, Category.id_comp]
    exact m.transformation_h.symm
  isLimit _ := limit_walkIso _

private theorem chosenLimits_apex (m : Mate identityUnit supplied) :
    (chosenLimits m).apexEdge = intervalEdge (stdSimplex.obj₀Equiv.symm 0) ≫ m.hom := by
  have ha : Chapter5.ArrowLimits.sJoinInl P I ≫ retractCone = label 0 := retractCone_apex
  rw [LimitingCylinder.apexEdge, chosenLimits, ← Category.assoc, lift_whiskerRight,
    Category.assoc, ha, SSet.comp_const]

private theorem chosenLimits_apex_nonconstant (m : Mate identityUnit supplied) :
    label 0 ≫ (chosenLimits m).apexEdge ≠ label 1 ≫ (chosenLimits m).apexEdge := by
  rw [chosenLimits_apex, mate_eq m]
  intro h
  have he := congrArg (fun f : P ⟶ W ↦
    coherentIso.homEquivVertices P f (stdSimplex.obj₀Equiv.symm 0)) h
  simp only [coherentIso.homEquivVertices_comp_apply] at he
  change (coherentIso.homEquivVertices (I ⊗ I) transformationCylinder)
    (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) =
    (coherentIso.homEquivVertices (I ⊗ I) transformationCylinder)
    (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) at he
  rw [transformationCylinder, Equiv.apply_symm_apply] at he
  exact Bool.noConfusion (congrArg WalkingIso.equivBool he)

/-- Postcomposition on the original join slices transports the source limit
cone along the supplied transformation and retains its actual apex. -/
example : ∃ (t : Postcomposition supplied)
    (x : P ⟶ simplicialOvercategory (firstDiagram ≫ 𝟙 W)),
    x ≫ t.functor ≫ simplicialOvercategoryProjection secondDiagram = label 0 ≫ firstDiagram := by
  obtain ⟨t⟩ := exists_postcomposition supplied
  let c := retractCone ≫ firstDiagram
  have hc : simplicialJoinInr P I ≫ c = firstDiagram ≫ 𝟙 W := by
    rw [Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans (by rw [retractCone_base, Category.id_comp])
  let x := (simplicialOvercategoryHomEquiv (firstDiagram ≫ 𝟙 W) P).symm ⟨c, hc⟩
  refine ⟨t, x, ?_⟩
  rw [t.functor_projection, simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  exact (Category.assoc _ _ _).symm.trans (by rw [retractCone_apex])

/-- Pulling back the chosen arrow to the limiting apex gives an actual
limiting cospan cone, in the family on the original diagram slices. -/
example : ∃ (m : Mate identityUnit supplied) (B : PullbackAlong m.transformation)
    (y : (SliceAdjunction.ArrowSlice (label 1 ≫ B.limits.apexEdge)) _⦋0⦌),
    m.hom = transformationCylinder ∧
      label 0 ≫ B.limits.apexEdge ≠ label 1 ≫ B.limits.apexEdge ∧
      IsLimitDiagram (arrowCoherentSquare (intervalEdge y ≫ B.squares.squares)) ∧
      IsCartesianEdge (pullback.snd (arrowEndpoint W 1) B.limits.apexEdge)
        (intervalEdge y ≫ B.apexArrowCylinder) ∧
      B.targetEndpointLift ≫ B.limits.apexSliceComparison ≫ (apexPointArrowIso B.limits.apexEdge).hom ≫
          pullback.fst _ _ = B.targetComparison.functor ≫
        eqToHom (congrArg SliceAdjunction.ArrowSlice (B.limits.endpoint_apex 1).symm) ≫ pullback.fst _ _ := by
  obtain ⟨m⟩ := exists_mate identityUnit supplied
  obtain ⟨B, hB⟩ := (chosenLimits m).exists_pullbackAlong pullbacks_walkIso
  let e := B.limits.apexEdge
  let a : P ⟶ (ihom I).obj W := curry (fst I P ≫ e)
  have ha : a ≫ arrowEndpoint W 1 = label 1 ≫ e := by
    rw [curry_arrowEndpoint]
    rfl
  let z : P ⟶ SliceAdjunction.ArrowSlice (label 1 ≫ e) := pullback.lift a (𝟙 P) (by
    rw [Category.id_comp, ha])
  refine ⟨m, B, SSet.yonedaEquiv z, mate_eq m, ?_, B.squares.isLimit _,
    B.apexArrowCylinder_cartesian pullbacks_walkIso _, B.targetEndpointLift_apex⟩
  rw [hB]
  exact chosenLimits_apex_nonconstant m

private theorem identityUnit_isUnit : identityUnit.IsUnit := by
  intro x y
  have hx : identityUnit.component x = SSet.Edge.id x := by
    apply SSet.Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    rw [identityUnit.component_yoneda]
    rw [show identityUnit.h = fst W I from rfl]
    rw [intervalEdge, lift_fst, Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  unfold AdjunctionUnitTransformation.mappingSpaceComparison
  rw [hx, opEdge_id]
  let : W.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  change IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap (𝟙 W.op) (opObjEquiv.symm y)
        (opObjEquiv.symm x) ≫
      LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
        (opObjEquiv.symm y) (Edge.id (opObjEquiv.symm x))))
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_id, Category.id_comp]
  let h := @rightMappingSpacePostcompose_id_in_homotopyCategory W.op
    (by infer_instance) (opObjEquiv.symm y) (opObjEquiv.symm x)
  exact h.symm ▸ inferInstance

/-- On a genuinely nonconstant diagram the last face keeps the supplied transformation,
and the original long face exhibits the composite on the original thin slices. -/
example :
    ∃ (d : MixedDiagram identityUnit supplied) (t : Postcomposition supplied),
      (label 0 ≫ secondDiagram ≠ label 1 ≫ secondDiagram) ∧
      IsPullback (d.faceSliceMap 0)
        (ParametrizedFatOvercategory.projection _ (d.faceParameter 0) ≫ pullback.snd _ _)
        (ParametrizedFatOvercategory.projection _ d.triangleParameter ≫ pullback.snd _ _)
        (stdSimplex.δ (0 : Fin 3)) ∧
      (d.faceParameter 0 ≫ pullback.fst (mixedProjection (𝟙 W)) (mixedBaseFace 0) =
        supplied.h ≫ (CartesianIntervalCorrespondence.correspondence (𝟙 W)).targetInclusion) ∧
      d.joinCorrespondence.IsAssociatedLeft (simplicialOvercategoryPostcomp firstDiagram (𝟙 W) ≫ t.functor) := by
  obtain ⟨d⟩ := exists_mixedDiagram identityUnit identityUnit_isUnit supplied
  obtain ⟨t⟩ := exists_postcomposition supplied
  exact ⟨d, t, second_edge_nonconstant, d.isPullback_faceSliceMap 0, d.faceParameter_last,
    d.isAssociatedLeft_postcomposition t⟩

/-- The upper triangle on the same nonconstant transformation keeps the
actual mixed long edge and the prescribed mate on its source edge. -/
example : ∃ d : MixedDiagram identityUnit supplied,
    d.mate.hom = transformationCylinder ∧
    (I ◁ stdSimplex.δ (2 : Fin 3)) ≫ d.upperTriangle.triangle =
      transformationCylinder ≫ (CartesianIntervalCorrespondence.correspondence (𝟙 W)).sourceInclusion ∧
    (I ◁ stdSimplex.δ (1 : Fin 3)) ≫ d.upperTriangle.triangle = d.hom := by
  obtain ⟨d⟩ := exists_mixedDiagram identityUnit identityUnit_isUnit supplied
  refine ⟨d, mate_eq d.mate, ?_, d.upperTriangle.long⟩
  rw [d.upperTriangle.first, mate_eq]

/-- Both original functors are associated to the same long relative slice
on a nonconstant pair of diagrams, using the specified nonconstant apex edge. -/
example : ∃ (d : MixedDiagram identityUnit supplied) (t : Postcomposition supplied)
    (B : PullbackAlong d.mate.transformation),
    label 0 ≫ B.limits.apexEdge ≠ label 1 ≫ B.limits.apexEdge ∧
    d.joinCorrespondence.IsAssociatedLeft (simplicialOvercategoryPostcomp firstDiagram (𝟙 W) ≫ t.functor) ∧
    d.joinCorrespondence.IsAssociatedRight (simplicialOvercategoryPostcomp secondDiagram (𝟙 W) ≫ B.functor) := by
  obtain ⟨d⟩ := exists_mixedDiagram identityUnit identityUnit_isUnit supplied
  obtain ⟨t⟩ := exists_postcomposition supplied
  obtain ⟨B, hB⟩ := (chosenLimits d.mate).exists_pullbackAlong pullbacks_walkIso
  refine ⟨d, t, B, ?_, d.isAssociatedLeft_postcomposition t, d.isAssociatedRight_pullback B pullbacks_walkIso⟩
  rw [hB]
  exact chosenLimits_apex_nonconstant d.mate

/-- The adjunction on fat slices for the same nonconstant diagrams. The pullback
is computed at the nonconstant apex edge of the specified limiting cones. -/
example : ∃ (d : MixedDiagram identityUnit supplied) (t : FatPostcomposition supplied)
    (B : FatPullbackAlong d.mate.transformation),
    label 0 ≫ B.thin.limits.apexEdge ≠ label 1 ≫ B.thin.limits.apexEdge ∧
    IsQuasicategoryLeftAdjoint (fatOvercategoryPostcomp firstDiagram (𝟙 W) ≫ t.functor)
      (fatOvercategoryPostcomp secondDiagram (𝟙 W) ≫ B.functor) := by
  obtain ⟨d⟩ := exists_mixedDiagram identityUnit identityUnit_isUnit supplied
  obtain ⟨t⟩ := exists_fatPostcomposition supplied
  obtain ⟨B', hB'⟩ := (chosenLimits d.mate).exists_pullbackAlong pullbacks_walkIso
  obtain ⟨B, rfl⟩ := B'.exists_fatPullbackAlong
  refine ⟨d, t, B, ?_, d.isLeftAdjoint_fatPostcomposition t B pullbacks_walkIso⟩
  rw [hB']
  exact chosenLimits_apex_nonconstant d.mate

/-- Fat cone restriction along the original shape and the apex gives
equivalences for the two endpoints of a nonconstant limiting cylinder. -/
example : ∃ m : Mate identityUnit supplied,
    label 0 ≫ (chosenLimits m).apexEdge ≠ label 1 ≫ (chosenLimits m).apexEdge ∧
    (∀ j : Fin 2,
      let p := intervalFace (simplicialJoin P I) j ≫ (chosenLimits m).cylinder
      categoricalEquivalences (fatOvercategoryChange
        (r := simplicialJoinInr P I ≫ p) p (simplicialJoinInr P I) (𝟙 W) (by rw [Category.comp_id])) ∧
      categoricalEquivalences (fatOvercategoryChange
        (r := simplicialJoinInl P I ≫ p) p (simplicialJoinInl P I) (𝟙 W) (by rw [Category.comp_id]))) := by
  obtain ⟨m⟩ := exists_mate identityUnit supplied
  exact ⟨m, chosenLimits_apex_nonconstant m, fun j ↦
    ⟨(chosenLimits m).categoricalEquivalences_restrictFat_diagram j,
      (chosenLimits m).categoricalEquivalences_restrictFat_apex j⟩⟩

/-- Both comparisons of total relative slices are equivalences on the same
nonconstant transformation and its chosen limiting apex edge. -/
example : ∃ m : Mate identityUnit supplied,
    label 0 ≫ (chosenLimits m).apexEdge ≠ label 1 ≫ (chosenLimits m).apexEdge ∧
    categoricalEquivalences (chosenLimits m).diagramSliceComparison ∧
    categoricalEquivalences (chosenLimits m).apexSliceComparison := by
  obtain ⟨m⟩ := exists_mate identityUnit supplied
  exact ⟨m, chosenLimits_apex_nonconstant m,
    (chosenLimits m).categoricalEquivalences_diagramSliceComparison,
    (chosenLimits m).categoricalEquivalences_apexSliceComparison⟩

/-- The original cone comparison applies to the moving transformation between the two
walking-arrow diagrams. -/
theorem exists_coneComparison_movingDiagrams :
    (label 0 ≫ firstDiagram ≠ label 1 ≫ firstDiagram) ∧
    (label 0 ≫ secondDiagram ≠ label 1 ≫ secondDiagram) ∧
    Nonempty (Over.mk (simplicialOvercategoryProjection firstDiagram) ⟶
      Over.mk (pullback.snd (simplicialOvercategoryProjection secondDiagram) (𝟙 W))) := by
  obtain ⟨t⟩ := exists_postcomposition supplied
  exact ⟨first_edge_nonconstant, second_edge_nonconstant, ⟨t.coneComparison (𝟙 W)⟩⟩

/-- On the moving diagrams, postcomposition changes the cone and preserves its apex. -/
theorem coneComparison_projections_movingDiagrams :
    ∃ t : Postcomposition supplied,
      (t.coneComparison (𝟙 W)).left ≫
          pullback.fst (simplicialOvercategoryProjection secondDiagram) (𝟙 W) =
        simplicialOvercategoryPostcomp firstDiagram (𝟙 W) ≫ t.functor ∧
      (t.coneComparison (𝟙 W)).left ≫
          pullback.snd (simplicialOvercategoryProjection secondDiagram) (𝟙 W) =
        simplicialOvercategoryProjection firstDiagram := by
  obtain ⟨t⟩ := exists_postcomposition supplied
  exact ⟨t, t.coneComparison_left_fst (𝟙 W), Over.w (t.coneComparison (𝟙 W))⟩

end
end DiagramSliceAdjunctionExamples
