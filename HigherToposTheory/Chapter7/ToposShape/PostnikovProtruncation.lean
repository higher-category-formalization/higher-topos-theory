module

public import HigherToposTheory.Chapter7.ToposShape.RepresentableProSpaces
public import HigherToposTheory.Chapter7.ToposShape.HypercompletionTruncatedTests
public import HigherToposTheory.Chapter7.PostnikovTowerShift
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TwoTipConeChart
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter7.SheafStalks
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import all HigherToposTheory.Chapter7.ToposShape.RepresentableProSpaces
import all HigherToposTheory.Chapter7.PostnikovTowerShift

/-!
# Postnikov presentation of a represented pro-space

The finite stages of a coherent Postnikov tower present the restriction of a represented
pro-space to the finitely truncated test spaces in HTT Example 7.1.6.9(3).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.PostnikovTowers (pretowerNerve pretowerIndex pretowerIndexIncl)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

private abbrev Up := SSet.uliftFunctor.{u + 2, u + 1}

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the actual small corepresentable family detects the same precomposition
equivalences as the original represented edge. -/
public theorem isEquivalenceEdge_spacesCorepresentableFamily_eval_iff
    (t : spaces.{u} _⦋0⦌) (f : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
    IsEquivalenceEdge (edgeOp f ≫ spacesCorepresentableFamily ≫ evalAtVertex t spaces.{u}) ↔
      IsEquivalenceEdge (LocalEquivalences.representedEdge t f) := by
  let X := spaces.{u}
  let D := X.op
  let : D.Quasicategory := quasicategory_op
  let j := locallySmallYonedaEmbedding D spacesOp_locallySmall
  let v := opObjEquiv.symm (opObjEquiv.symm t)
  let E := evalAtVertex v X
  let a := edgeOp f ≫ j ≫ E
  have hEval : (pre (opFunctorCompOpFunctorIso.app X).inv).app X ≫ evalAtVertex t X = E :=
    evalAtVertex_pre _ _
  have ha : edgeOp f ≫ spacesCorepresentableFamily ≫ evalAtVertex t X = a := by
    unfold spacesCorepresentableFamily
    rw [Category.assoc, hEval]
  rw [ha]
  have hj := isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding D spacesOp_locallySmall
  have hcomp := ((hj.comp_right (evalAtVertex
    (printedYonedaEvaluationVertex (opObjEquiv.symm t)) spaces.{u + 1})).comp_left
    ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ Up.map (edgeOp f)))
  have hb : AreHomotopic (uliftStdMapEquiv ⦋1⦌ X a ≫ spacesValueUniverseLift.{u})
      (LocalEquivalences.representedEdge t f) := by
    simp only [Category.assoc] at hcomp
    rw [ElementaryToposCartesianClosed.presheavesValueLift_evalAtVertex] at hcomp
    unfold LocalEquivalences.representedEdge LocalEquivalences.representedBy
    simpa only [a, uliftStdMapEquiv_apply, Functor.map_comp, Category.assoc] using hcomp
  rw [← isEquivalenceEdge_iff_of_areHomotopic hb]
  let b := uliftStdMapEquiv ⦋1⦌ X a
  let e := Edge.mk' (SSet.yonedaEquiv b)
  let e' := Edge.mk' (SSet.yonedaEquiv (b ≫ spacesValueUniverseLift.{u}))
  have hmap : e'.edge = (e.map spacesValueUniverseLift.{u}).edge :=
    SSet.yonedaEquiv_comp _ _
  have hIso : IsEquivalenceEdge (b ≫ spacesValueUniverseLift.{u}) ↔ IsEquivalenceEdge b := by
    let F := mapHomotopyCategory spacesValueUniverseLift.{u}
    obtain ⟨hF⟩ := spacesValueUniverseLift_isFullyFaithful.{u}.ordinary
    let : F.ReflectsIsomorphisms := hF.reflectsIsomorphisms
    constructor
    · intro h
      have hi := isIso_homMk_of_edge_eq e' (e.map spacesValueUniverseLift.{u}) hmap h
      rw [← mapHomotopyCategory_map_homMk] at hi
      let : IsIso (F.map (HomotopyCategory.homMk e)) := hi
      exact isIso_of_reflects_iso _ F
    · intro h
      let : IsIso (HomotopyCategory.homMk e) := h
      have hi := F.map_isIso (HomotopyCategory.homMk e)
      rw [mapHomotopyCategory_map_homMk] at hi
      exact isIso_homMk_of_edge_eq _ _ hmap.symm hi
  refine Iff.trans ?_ hIso.symm
  let : (Up.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  exact (isIso_homMk_iff_nonempty_invStruct _).trans
    ((invStruct_ulift_iff.{u + 1, u + 2} _).symm.trans (isIso_homMk_iff_nonempty_invStruct _).symm)

private abbrev rightChart := EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)

/-- The covariant mapping-space cocone of the actual Postnikov tower, with the
unit at infinity as its apex. -/
public def postnikovMappingCocone (F : postnikovIndex.{u + 1} ⟶ spaces.{u}) :
    simplicialRightCone pretowerNerve.{u + 1} ⟶ (ihom spaces.{u}).obj spaces.{u} :=
  rightChart.hom ≫ (opFunctorCompOpFunctorIso.app postnikovNerve.{u + 1}).inv ≫
    opFunctor.map F ≫ spacesCorepresentableFamily

private theorem tailChart (k : ℕ) :
    simplicialJoinBifunctor.map (nerveMap (natShiftFunctor.{u + 1} k) ×ₘ 𝟙 Δ[0]) ≫
      rightChart.hom =
    rightChart.hom ≫ nerveMap (postnikovShiftFunctor.{u + 1} k) := by
  exact EndpointChain.topFlagRightConeChart_naturality (natShift.{u + 1} k)

private theorem postnikovNerveEdge_shift (k : ℕ) {a b : postnikovPoset.{u + 1}} (h : a ≤ b) :
    postnikovNerveEdge h ≫ nerveMap (postnikovShiftFunctor.{u + 1} k) =
      postnikovNerveEdge ((postnikovPosetShift.{u + 1} k).monotone h) := by
  apply SSet.yonedaEquiv.injective
  simp only [postnikovNerveEdge, SSet.yonedaEquiv_comp]
  apply nerve.ext_of_isThin
  funext i
  fin_cases i <;> rfl

private theorem postnikovNerveEdge_op {a b : postnikovPoset.{u + 1}} (h : a ≤ b)
    (F : postnikovIndex.{u + 1} ⟶ spaces.{u}) :
    postnikovNerveEdge h ≫ (opFunctorCompOpFunctorIso.app postnikovNerve.{u + 1}).inv ≫
      opFunctor.map F = edgeOp (postnikovIndexEdge h ≫ F) := by
  change _ = opEdgeMap (opEdgeMap (postnikovNerveEdge h) ≫ F)
  rw [opEdgeMap_comp, ← Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq]
  exact (opEdgeMap_opEdgeMap_hom (postnikovNerveEdge h)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem postnikovMappingEdge_tail {F : postnikovIndex.{u + 1} ⟶ spaces.{u}}
    (hF : IsPostnikovTower F) {t : spaces.{u} _⦋0⦌} {k : ℕ} (ht : IsTruncatedObject (k : ℤ) t)
    {a b : postnikovPoset.{u + 1}} (h : a ≤ b) :
    IsEquivalenceEdge (edgeOp
      (postnikovIndexEdge ((postnikovPosetShift.{u + 1} k).monotone h) ≫ F) ≫
      spacesCorepresentableFamily ≫ evalAtVertex t spaces.{u}) := by
  have seesLocalization {n : ℕ} (hn : k ≤ n) {f : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
      (hf : IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) spaces.{u}) f) :
      IsEquivalenceEdge (edgeOp f ≫ spacesCorepresentableFamily ≫ evalAtVertex t spaces.{u}) :=
    (isEquivalenceEdge_spacesCorepresentableFamily_eval_iff t f).2
      (((isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).1 hf).2 t
        (ht.mono (Int.ofNat_le.2 hn)))
  cases a with
  | none =>
      have hb : b = ⊤ := top_le_iff.mp h
      subst b
      rw [postnikovIndexEdge_refl, SSet.const_comp]
      let x := F.app (op ⦋0⦌) (postnikovIndexVertexOf ⊤)
      have hc : edgeOp (SSet.const x : Δ[1] ⟶ spaces.{u}) =
          SSet.const (opObjEquiv.symm x) := by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro a
        rfl
      change IsEquivalenceEdge (edgeOp (SSet.const x) ≫
        spacesCorepresentableFamily ≫ evalAtVertex t spaces.{u})
      rw [hc, SSet.const_comp]
      exact HigherToposTheory.isEquivalenceEdge_const (C := spaces.{u}) _
  | some a =>
      cases b with
      | none =>
          exact seesLocalization (n := a.down + k) (by omega) (hF (a.down + k))
      | some b =>
          have hab : a.down ≤ b.down := ULift.up_le.1 (WithTop.coe_le_coe.1 h)
          exact seesLocalization (n := a.down + k) (by omega)
            (hF.isLocalizationMorphism_natToNat (Nat.add_le_add_right hab k))

set_option backward.isDefEq.respectTransparency false in
/-- On the cofinal tail starting at a truncation degree of the test space,
evaluation of the Postnikov mapping-space cocone is a colimit. -/
public theorem isColimitDiagram_postnikovMappingCocone_tail
    {F : postnikovIndex.{u + 1} ⟶ spaces.{u}} (hF : IsPostnikovTower F)
    {t : spaces.{u} _⦋0⦌} {k : ℕ} (ht : IsTruncatedObject (k : ℤ) t) :
    IsColimitDiagram
      (simplicialJoinBifunctor.map (nerveMap (natShiftFunctor.{u + 1} k) ×ₘ 𝟙 Δ[0]) ≫
        postnikovMappingCocone F ≫ evalAtVertex t spaces.{u}) := by
  let c := simplicialJoinBifunctor.map (nerveMap (natShiftFunctor.{u + 1} k) ×ₘ 𝟙 Δ[0]) ≫
    postnikovMappingCocone F ≫ evalAtVertex t spaces.{u}
  have allEdges (e : (simplicialRightCone pretowerNerve.{u + 1}) _⦋1⦌) :
      IsEquivalenceEdge (SSet.yonedaEquiv.symm e ≫ c) := by
    let p := SSet.yonedaEquiv (SSet.yonedaEquiv.symm e ≫ rightChart.hom)
    let h : p.obj 0 ≤ p.obj 1 := leOfHom (p.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    have he : SSet.yonedaEquiv.symm e ≫ rightChart.hom = postnikovNerveEdge h := by
      apply SSet.yonedaEquiv.injective
      rw [postnikovNerveEdge, Equiv.apply_symm_apply]
      apply nerve.ext_of_isThin
      funext i
      fin_cases i <;> rfl
    simp only [c, postnikovMappingCocone, Category.assoc]
    rw [reassoc_of% (tailChart k), ← Category.assoc (SSet.yonedaEquiv.symm e) rightChart.hom,
      he, reassoc_of% (postnikovNerveEdge_shift k h), reassoc_of% (postnikovNerveEdge_op _ F)]
    exact postnikovMappingEdge_tail hF ht h
  have allIso (e : (simplicialRightCone pretowerNerve.{u + 1}) _⦋1⦌) :
      IsIso (HomotopyCategory.homMk (Edge.mk' (c.app (op ⦋1⦌) e))) := by
    have he := allEdges e
    rwa [IsEquivalenceEdge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at he
  have hw : IsWeaklyContractible pretowerNerve.{u + 1} :=
    isWeaklyContractible_nerve_of_isFiltered
  apply (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl hw c
    (fun e ↦ allIso ((simplicialRightConeDiagram.app _).app _ e))).2
  exact allIso

/-- The full sequence computes the same evaluated colimit as the tail. -/
public theorem isColimitDiagram_postnikovMappingCocone_eval
    {F : postnikovIndex.{u + 1} ⟶ spaces.{u}} (hF : IsPostnikovTower F)
    {t : spaces.{u} _⦋0⦌} {n : ℤ} (ht : IsTruncatedObject n t) :
    IsColimitDiagram (postnikovMappingCocone F ≫ evalAtVertex t spaces.{u}) := by
  refine (isColimitDiagram_restrict_iff (isCofinal_nerveMap_natShift n.toNat) _).2 ?_
  exact isColimitDiagram_postnikovMappingCocone_tail hF (ht.mono (by omega))

private theorem spacesToProSpaces_restrict {J : SSet.{u + 1}} (j : J ⟶ spaces.{u}) :
    spacesToProSpaces ≫ restrictProSpaceAlong j =
      (opFunctorCompOpFunctorIso.app spaces.{u}).inv ≫
        opFunctor.map (spacesCorepresentableFamily ≫ (pre j).app spaces.{u}) := by
  simp only [spacesToProSpaces, restrictProSpaceAlong, Category.assoc, ← Functor.map_comp,
    spacesCorepresentableProFunctors_ι_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem opposite_postnikovMappingCocone {J : SSet.{u + 1}} (j : J ⟶ spaces.{u})
    (F : postnikovIndex.{u + 1} ⟶ spaces.{u}) :
    oppositeCoconeDiagram (postnikovMappingCocone F ≫ (pre j).app spaces.{u}) =
      towerCone F ≫ spacesToProSpaces ≫ restrictProSpaceAlong j := by
  let e := opFunctorCompOpFunctorIso.{u + 1}
  have he : opFunctor.map (e.app postnikovNerve.{u + 1}).inv =
      (e.app postnikovIndex.{u + 1}).inv := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  have h := e.inv.naturality F
  change F ≫ (e.app spaces.{u}).inv =
    (e.app postnikovIndex.{u + 1}).inv ≫ opFunctor.map (opFunctor.map F) at h
  rw [spacesToProSpaces_restrict, postnikovMappingCocone, oppositeCoconeDiagram, towerCone]
  let c := (oppositeUnderJoinSimplexIso pretowerNerve.{u + 1} ⦋0⦌).inv
  change c ≫ opFunctor.map
      ((rightChart.hom ≫ (e.app postnikovNerve.{u + 1}).inv ≫ opFunctor.map F ≫
        spacesCorepresentableFamily) ≫ (pre j).app spaces.{u}) =
    (c ≫ opFunctor.map rightChart.hom ≫ F) ≫
      (e.app spaces.{u}).inv ≫ opFunctor.map (spacesCorepresentableFamily ≫ (pre j).app spaces.{u})
  simp only [Functor.map_comp, Category.assoc, he]
  rw [← reassoc_of% h]

set_option backward.isDefEq.respectTransparency false in
/-- A Postnikov tower is a limit cone on any collection of finitely truncated tests,
with the cone and all its components induced by the original representable embedding. -/
public theorem isLimitDiagram_restrictProSpaceAlong_towerCone
    {F : postnikovIndex.{u + 1} ⟶ spaces.{u}} (hF : IsPostnikovTower F)
    {J : SSet.{u + 1}} (j : J ⟶ spaces.{u})
    (hj : ∀ t : J _⦋0⦌, ∃ n : ℤ, IsTruncatedObject n (j.app (op ⦋0⦌) t)) :
    IsLimitDiagram (towerCone F ≫ spacesToProSpaces ≫ restrictProSpaceAlong j) := by
  let : FunctorToTypes.Small.{u} pretowerNerve.{u + 1} := small_nerve_uliftNat
  rw [← opposite_postnikovMappingCocone j F]
  apply (isColimitDiagram_iff_isLimitDiagram_opposite _).1
  apply (isColimitDiagram_functorSpaces_iff _).2
  intro t
  rw [Category.assoc, evalAtVertex_pre]
  obtain ⟨n, hn⟩ := hj t
  exact isColimitDiagram_postnikovMappingCocone_eval hF hn

/-- The finite stages and transitions of the original tower in the full subcategory of
finitely truncated spaces. -/
public def postnikovFiniteDiagram {F : postnikovIndex.{u + 1} ⟶ spaces.{u}} (hF : IsPostnikovTower F) :
    pretowerIndex.{u + 1} ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet :=
  Subcomplex.lift (pretowerIndexIncl ≫ F) (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
    let n := PostnikovTowers.pretowerIndexVertexVal v
    have hv : v = PostnikovTowers.pretowerIndexVertex n :=
      PostnikovTowers.pretowerIndexVertexVal_eq_iff.1 rfl
    change ∃ k : ℤ, IsTruncatedObject k (F.app (op ⦋0⦌)
      (pretowerIndexIncl.app (op ⦋0⦌) v))
    rw [hv, PostnikovTowers.pretowerIndexIncl_app_vertex]
    exact ⟨n, hF.isTruncatedObject n⟩)

/-- Forgetting the stage truncation witnesses gives the original finite tower diagram. -/
@[simp, reassoc]
public theorem postnikovFiniteDiagram_ι {F : postnikovIndex.{u + 1} ⟶ spaces.{u}}
    (hF : IsPostnikovTower F) :
    postnikovFiniteDiagram hF ≫ (finitelyTruncatedObjects spaces.{u}).ι = pretowerIndexIncl ≫ F :=
  Subcomplex.lift_ι _ _

/-- The finite-stage index is small in the universe of the spaces. -/
public theorem small_pretowerIndex : FunctorToTypes.Small.{u} pretowerIndex.{u + 1} := by
  let h : FunctorToTypes.Small.{u} pretowerNerve.{u + 1} := small_nerve_uliftNat
  intro d
  change Small.{u} (pretowerNerve.{u + 1}.obj _)
  exact h _

/-- The finite-stage index is cofiltered. -/
public theorem isKappaFiltered_pretowerIndex_op :
    HigherToposTheory.IsKappaFiltered pretowerIndex.{u + 1}.op Cardinal.aleph0.{u} :=
  (HigherToposTheory.isKappaFiltered_iff_of_iso
    (opFunctorCompOpFunctorIso.app pretowerNerve.{u + 1}) _).2
    ((HigherToposTheory.isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun B hB ↦ by
      have hf : B.Finite := (hasCardinalLT_aleph0_iff B).1 hB
      obtain he | ⟨a, ha⟩ := B.eq_empty_or_nonempty
      · exact ⟨ULift.up 0, by simp [he]⟩
      · obtain ⟨b, _, hb⟩ := Set.exists_max_image B id hf ⟨a, ha⟩
        exact ⟨b, hb⟩)

/-- **HTT Example 7.1.6.9(3), represented case.** The restriction of the pro-space of any
space is the limit of the represented finite stages of an actual Postnikov tower. -/
public theorem exists_postnikovProtruncation (a : spaces.{u} _⦋0⦌) :
    ∃ (F : postnikovIndex.{u + 1} ⟶ spaces.{u}) (hF : IsPostnikovTower F),
      F.app (op ⦋0⦌) postnikovTopVertex = a ∧
      simplicialLeftConeDiagram.app pretowerIndex.{u + 1} ≫
          (towerCone F ≫ spacesToProSpaces ≫ restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι) =
        postnikovFiniteDiagram hF ≫ (finitelyTruncatedObjects spaces.{u}).ι ≫
          spacesToProSpaces ≫ restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι ∧
      (towerCone F ≫ spacesToProSpaces ≫
          restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι).app (op ⦋0⦌)
          (simplicialLeftConeVertex pretowerIndex.{u + 1}) =
        (spacesToProSpaces ≫ restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι).app
          (op ⦋0⦌) a ∧
      IsLimitDiagram (towerCone F ≫ spacesToProSpaces ≫
        restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι) := by
  obtain ⟨F, hF, ha⟩ := exists_postnikovTower_of_vertex
    (fun n ↦ isInfinityTopos_spaces.{u}.isReflectiveSubcategory_truncated (n := (n : ℤ)) (by omega)) a
  refine ⟨F, hF, ha, ?_, ?_, isLimitDiagram_restrictProSpaceAlong_towerCone hF _ ?_⟩
  · rw [← Category.assoc, simplicialLeftConeDiagram_towerCone, postnikovFiniteDiagram_ι_assoc,
      Category.assoc]
  · rw [simplicialLeftConeVertex, ← SSet.yonedaEquiv_comp, ← Category.assoc,
      simplicialLeftConePoint_towerCone, SSet.const_comp, SSet.yonedaEquiv_const, ha]
  · intro t
    exact (mem_fullSubcategory_obj_zero _ _).1 t.property

end

end HigherToposTheory.ToposShape
