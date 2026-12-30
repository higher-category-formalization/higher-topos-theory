module

public import HigherToposTheory.Chapter6.EtalePropositionComplete
public import HigherToposTheory.Chapter7.ToposShape.CofilteredSliceLimitReceiver
public import HigherToposTheory.Chapter7.ToposShape.ShapeFunctorRTop
public import HigherToposTheory.Chapter7.ToposShape.SpacesSliceClassifier
public import HigherToposTheory.Chapter7.ToposShape.PrintedClassifierProSpaceLimit
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.EtaleComposites
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SlicewiseEquivalences
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.GeometricMorphismClasses
import HigherToposTheory.Chapter7.InfinityToposPoints
import all HigherToposTheory.Chapter7.ToposShape.CofilteredSliceLimitReceiver

/-!
# Projections from limits of slice topoi

A single diagram of arrows to the final ∞-topos of spaces records the
compatibility of all structural maps. If its source cone is limiting and
its stage projections are étale, the apex projection is algebraic by
HTT Proposition 6.3.6.4.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

private abbrev R := (rTop.{u} : SSet.{u + 2})

private def arrowsToSpaces : R.{u} ⟶ (ihom Δ[1]).obj R.{u} :=
  rTopOverSpacesSection ≫ overcategoryArrow spacesRTopPoint

private theorem arrowsToSpaces_source : arrowsToSpaces.{u} ≫ arrowEndpoint R.{u} 0 = 𝟙 _ := by
  rw [arrowsToSpaces, Category.assoc, overcategoryArrow_source, rTopOverSpacesSection_projection]

private theorem arrowsToSpaces_target :
    arrowsToSpaces.{u} ≫ arrowEndpoint R.{u} 1 = SSet.const spacesRTopVertex := by
  rw [arrowsToSpaces, Category.assoc]
  change rTopOverSpacesSection ≫ overcategoryToFixedTargetArrowFiber spacesRTopPoint ≫
    pullback.fst (arrowEndpoint R.{u} 1) spacesRTopPoint ≫ arrowEndpoint R.{u} 1 = _
  simp only [pullback.condition, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_arrowsToSpaces {K : SSet.{u + 2}}
    (c : simplicialLeftCone K ⟶ R.{u}) (hc : IsLimitDiagram c) :
    IsLimitDiagram (c ≫ arrowsToSpaces.{u}) := by
  apply isLimitDiagram_functor_of_pointwise
  intro a
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  change IsLimitDiagram ((c ≫ arrowsToSpaces.{u}) ≫ arrowEndpoint R.{u} i)
  fin_cases i
  · exact (Category.assoc c arrowsToSpaces.{u} (arrowEndpoint R.{u} 0)).symm ▸
      (show IsLimitDiagram (c ≫ (arrowsToSpaces.{u} ≫ arrowEndpoint R.{u} 0)) from by
        rw [arrowsToSpaces_source, Category.comp_id]
        exact hc)
  · change IsLimitDiagram ((c ≫ arrowsToSpaces.{u}) ≫ arrowEndpoint R.{u} 1)
    rw [Category.assoc, arrowsToSpaces_target, SSet.comp_const]
    apply isLimitDiagram_of_forall_isFinal
    intro z
    change IsFinal R.{u} (R.{u}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op spacesRTopVertex)
    have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by
      ext j
      fin_cases j
      rfl
    rw [h, op_id, CategoryTheory.Functor.map_id]
    exact isFinal_spaces_rTop.{u}

private theorem algebraic_iff_of_same_base {X : SSet.{u + 1}}
    (p p' : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    p.IsAlgebraic ↔ p'.IsAlgebraic := by
  rw [p.isAlgebraic_iff, p'.isAlgebraic_iff,
    GeometricMorphism.imageObjects_eq_of_areHomotopic (areHomotopic_inverseImage_to_spaces p p')]

private theorem isAlgebraic_iff_of_target_eq {X Y Y' : SSet.{u + 1}} (h : Y = Y')
    (p : GeometricMorphism.{u, u + 1} X Y) :
    (show GeometricMorphism.{u, u + 1} X Y' from h ▸ p).IsAlgebraic ↔ p.IsAlgebraic := by
  subst Y'
  rfl

private theorem mem_algebraicEdges_iff_overSpacesMorphism {x : R.{u} _⦋0⦌}
    (e : Edge x spacesRTopVertex.{u}) :
    SSet.yonedaEquiv.symm e.edge ∈ rTopAlgebraicEdges.{u} ↔ (overSpacesMorphism x).IsAlgebraic := by
  let a := SSet.yonedaEquiv.symm e.edge
  have ha : SSet.yonedaEquiv a = e.edge := Equiv.apply_symm_apply _ _
  obtain ⟨p, hp⟩ := exists_geometricMorphism_edgePushforward (Edge.mk' (SSet.yonedaEquiv a))
  have htarget : vertexCarrier (R.{u}.δ 0 (SSet.yonedaEquiv a)).1 = spaces.{u} := by
    rw [ha, e.tgt_eq, vertexCarrier_spacesRTopVertex]
  let p' : GeometricMorphism.{u, u + 1}
      (vertexCarrier (R.{u}.δ 1 (SSet.yonedaEquiv a)).1) spaces.{u} := htarget ▸ p
  have hp₁ := (isAlgebraic_iff_of_target_eq htarget p).symm
  have hp₂ := algebraic_iff_of_same_base p' (overSpacesMorphism (R.{u}.δ 1 (SSet.yonedaEquiv a)))
  refine (mem_rTopAlgebraicEdges_iff p hp).trans (hp₁.trans (hp₂.trans ?_))
  rw [ha, e.src_eq]

private theorem arrowsToSpaces_vertex {T : SSet.{u + 2}} (c : T ⟶ R.{u}) (x : T _⦋0⦌) :
    edgeOfArrowVertex ((c ≫ arrowsToSpaces.{u}).app (op ⦋0⦌) x) =
      SSet.yonedaEquiv.symm (overVertexEdgeStruct spacesRTopVertex
        ((rTopOverSpacesSection.app (op ⦋0⦌)) (c.app (op ⦋0⦌) x))).edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact arrowVertexEdge_overcategoryArrow _

set_option backward.isDefEq.respectTransparency false in
private theorem isAlgebraic_arrowsToSpaces_vertex_iff {T : SSet.{u + 2}}
    (c : T ⟶ R.{u}) (x : T _⦋0⦌) :
    edgeOfArrowVertex ((c ≫ arrowsToSpaces.{u}).app (op ⦋0⦌) x) ∈ rTopAlgebraicEdges.{u} ↔
      (overSpacesMorphism (c.app (op ⦋0⦌) x)).IsAlgebraic := by
  rw [arrowsToSpaces_vertex]
  have h := mem_algebraicEdges_iff_overSpacesMorphism
    (overVertexEdgeStruct spacesRTopVertex
      (rTopOverSpacesSection.app (op ⦋0⦌) (c.app (op ⦋0⦌) x)))
  have hproj := ConcreteCategory.congr_hom
    (NatTrans.congr_app rTopOverSpacesSection_projection.{u} (op ⦋0⦌)) (c.app (op ⦋0⦌) x)
  change rTopOverSpacesProjection.app (op ⦋0⦌)
      (rTopOverSpacesSection.app (op ⦋0⦌) (c.app (op ⦋0⦌) x)) =
      c.app (op ⦋0⦌) x at hproj
  exact h.trans (congrArg (fun y : R.{u} _⦋0⦌ ↦ (overSpacesMorphism y).IsAlgebraic) hproj).to_iff

set_option backward.isDefEq.respectTransparency false in
/-- A limit of ∞-topoi whose actual structural morphisms to spaces are étale has an
algebraic structural morphism to spaces. The arrow cone is obtained by applying the
coherent projection to spaces to the original limit cone. -/
theorem CofilteredRTopLimitCone.isAlgebraic_overSpacesMorphism_of_isEtale
    {K : SSet.{u + 2}} {D : K ⟶ (rTop.{u} : SSet.{u + 2})} (P : CofilteredRTopLimitCone D)
    (h : ∀ k : K _⦋0⦌, (overSpacesMorphism (D.app (op ⦋0⦌) k)).IsEtale) :
    (overSpacesMorphism P.apex).IsAlgebraic := by
  have hlim := isLimitDiagram_arrowsToSpaces P.cone P.isLimitInRTop
  have hStages (k : K _⦋0⦌) :
      edgeOfArrowVertex ((P.cone ≫ arrowsToSpaces.{u}).app (op ⦋0⦌)
        ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) K).app (op ⦋0⦌) k)) ∈
        rTopAlgebraicEdges.{u} := by
    apply (isAlgebraic_arrowsToSpaces_vertex_iff P.cone _).2
    have hbase := ConcreteCategory.congr_hom (NatTrans.congr_app P.cone_base (op ⦋0⦌)) k
    change P.cone.app (op ⦋0⦌)
        ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) K).app (op ⦋0⦌) k) =
      D.app (op ⦋0⦌) k at hbase
    exact (congrArg (fun x ↦ (overSpacesMorphism x).IsAlgebraic) hbase).mpr (h k).isAlgebraic
  have hLimit := mem_rTopAlgebraicEdges_of_isLimitDiagram (K := K)
    (q := P.cone ≫ arrowsToSpaces.{u}) hlim hStages
  rw [← simplicialLeftConeVertex_eq K] at hLimit
  rw [P.apex_eq_app]
  exact (isAlgebraic_arrowsToSpaces_vertex_iff P.cone _).1 hLimit

private abbrev L := SSet.uliftFunctor.{u + 2, u + 1}

set_option backward.isDefEq.respectTransparency false in
private theorem ofLTop_at_space
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop.app (op ⦋0⦌) (ULift.up K) =
      lTopVertexToRTop (ψ.app (op ⦋0⦌) (opObjEquiv.symm (ULift.up K))) := by
  unfold SuppliedRepresentableSliceFunctor.ofLTop dualizeLTopDiagram
  change opObjEquiv ((ψ ≫ lTopToRTopOp).app (op ⦋0⦌) (opObjEquiv.symm (ULift.up K))) = _
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, lTopToRTopOp_vertex, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem isEtale_overSpacesMorphism_of_sliceClassifier
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
    (K : spaces.{u} _⦋0⦌) :
    (overSpacesMorphism ((SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop.app
      (op ⦋0⦌) (ULift.up K))).IsEtale := by
  rw [ofLTop_at_space]
  let x := lTopVertexToRTop (ψ.app (op ⦋0⦌) (opObjEquiv.symm (ULift.up K)))
  change (overSpacesMorphism x).IsEtale
  obtain ⟨f, hf⟩ := exists_categoricalEquivalence_spacesSliceClassifierVertex ψ hψ K
  have hY := isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces.{u} K
  obtain ⟨p, _, hp⟩ :=
    isEtaleRightGeometricMorphism_of_categoricalEquivalences (isInfinityTopos_of_mem_rTop x) hY hf
  obtain ⟨q, _, hq⟩ := isInfinityTopos_spaces.{u}.exists_isEtale_slice K
  have hcomp : (p.comp q).IsEtale := (GeometricMorphism.isEtale_comp_iff p hq).2 hp
  let : (vertexCarrier x.1).Quasicategory := (isInfinityTopos_of_mem_rTop x).quasicategory
  exact hcomp.of_areHomotopic (areHomotopic_inverseImage_to_spaces (p.comp q) (overSpacesMorphism x))

/-- The actual diagram defining local systems, obtained by composing the pro-space's
left-fibration classifier with the right-adjoint form of a slice classifier. -/
@[expose] def printedLocalSystemsDiagram
    (F : spaces.{u} ⟶ spaces.{u}) (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (pullback pointedSpacesProjection F) ⟶
      (rTop.{u} : SSet.{u + 2}) :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map (proSpaceClassifierProjection F) ≫
    (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop

set_option backward.isDefEq.respectTransparency false in
/-- For any limit of the original local-systems diagram, its geometric projection
to spaces is algebraic. The choice of classifying functor is arbitrary subject to
classifying the literal Cartesian fibration. -/
theorem isAlgebraic_printedLocalSystemsProjection
    (F : spaces.{u} ⟶ spaces.{u})
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
    (P : CofilteredRTopLimitCone (printedLocalSystemsDiagram F ψ)) :
    (overSpacesMorphism P.apex).IsAlgebraic := by
  apply P.isAlgebraic_overSpacesMorphism_of_isEtale
  intro k
  change (overSpacesMorphism ((SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop.app
    (op ⦋0⦌) (ULift.up ((proSpaceClassifierProjection F).app (op ⦋0⦌) k.down)))).IsEtale
  exact isEtale_overSpacesMorphism_of_sliceClassifier ψ hψ
    ((proSpaceClassifierProjection F).app (op ⦋0⦌) k.down)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The actual local-systems diagram of a pro-space admits a limit in `RTop`
preserved in `Cat∞`. The projection from that limit to spaces is algebraic. -/
theorem exists_isAlgebraic_printedLocalSystemsProjection
    {F : spaces.{u} ⟶ spaces.{u}} (hF : IsProSpace F) :
    ∃ (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
      (_ : ClassifiesCartesianFibration (targetEval spaces.{u})
        (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
      (P : CofilteredRTopLimitCone (printedLocalSystemsDiagram F ψ)),
      (overSpacesMorphism P.apex).IsAlgebraic := by
  obtain ⟨ψ, hψ⟩ := exists_spacesSliceLTopClassifier.{u}
  obtain ⟨κ, hκ⟩ := hF.isAccessible
  have hκ' := (isSmallKappaContinuous_iff_isKappaContinuousOfSize F κ).2 hκ
  obtain ⟨I, j, _, hI, _, he, _⟩ := hF.exists_small_limitCone_printedClassifier hκ'
  let e := j ≫ pullback.fst (proSpaceClassifierProjection F)
    (presentableCompactSubcategory spaces.{u} κ).ι
  let T : CofilteredSpaceDiagram.{u} := ⟨I, hI, e ≫ proSpaceClassifierProjection F⟩
  have he' : IsCofinal (opFunctor.map (L.map e)) := by
    have heL : IsCofinal (L.map (opFunctor.map e)) :=
      (isCofinal_cofinalLift_iff (opFunctor.map e)).2 he
    let i (X : SSet.{u + 1}) : (L.obj X).op ≅ L.obj X.op :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)
    have hnat : opFunctor.map (L.map e) =
        (i _).hom ≫ L.map (opFunctor.map e) ≫ (i _).inv := by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      rfl
    rw [hnat]
    exact (isCofinal_of_isIso _).comp (heL.comp (isCofinal_of_isIso _))
  have hlim := FilteredRTopLimits.rTop_admitsLimit_and_preservesLimit_of_op_cofinal
    (t := L.map e) he' (rTop_admitsCofilteredLimits_and_preservesCofilteredLimits T.isFiltered_liftedIndex_op)
  obtain ⟨q, hq, hqLim, hqCat⟩ := hlim.1 (printedLocalSystemsDiagram F ψ)
  let P : CofilteredRTopLimitCone (printedLocalSystemsDiagram F ψ) := ⟨q, hq, hqLim, hqCat⟩
  exact ⟨ψ, hψ, P, isAlgebraic_printedLocalSystemsProjection F ψ hψ P⟩

end

end HigherToposTheory.ToposShape
