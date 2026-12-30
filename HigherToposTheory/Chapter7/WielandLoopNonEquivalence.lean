module

public import HigherToposTheory.Chapter2.TruncatedKanComplexes
public import HigherToposTheory.Chapter7.WielandLoopMappingComparison

import HigherToposTheory.Chapter2.KanTruncationCharacterization
import HigherToposTheory.Chapter2.LowKanTruncation
import all HigherToposTheory.Chapter4.LimitConeMorphisms
import HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Detecting equivalences of the Wieland constant-loop edge

In [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=755)
(April 2017, printed p. 737), the inclusion of constant loops fails to be
an equivalence unless the coefficient space is essentially discrete.

For maps from the one-edge simplicial circle to a Kan complex, the fiber
of evaluation at the circle vertex is the corresponding based loop
complex. Evaluation and its section by constants are weak equivalences
precisely for homotopy 0-truncated targets. We transfer this test to each
original period circle and then to the actual presheaf edge. The result
for sheaves applies to any lift with the same underlying simplex. Descent
of the constant presheaf and infinite connectivity of the edge are separate
steps.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.WielandProfiniteSite

noncomputable section

private def circleVertex : simplicialCircle _⦋0⦌ :=
  simplicialCircle_edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)

private theorem edge_endpoints (i : Fin 2) :
    simplicialCircle_edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = circleVertex := by
  fin_cases i
  · rfl
  · have h : stdSimplex.δ (0 : Fin 2) ≫ simplicialCircle_edge =
        stdSimplex.δ (1 : Fin 2) ≫ simplicialCircle_edge := coequalizer.condition _ _
    rw [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    simp only [SSet.yonedaEquiv_const] at h'
    exact h'

private theorem pre_edge_endpoint (X : SSet.{0}) (i : Fin 2) :
    (pre simplicialCircle_edge).app X ≫ arrowEndpoint X i = evalAtVertex circleVertex X := by
  change (pre simplicialCircle_edge).app X ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) X = _
  rw [comp_evalAtVertex, uncurry_pre, ← Category.assoc, lift_whiskerRight, SSet.const_comp,
    edge_endpoints]
  rfl

/-- A family of paths with equal endpoints descends along the edge quotient,
since tensoring by the parameter preserves the coequalizer. -/
private theorem edge_desc {X T : SSet.{0}} (a : T ⟶ (ihom Δ[1]).obj X)
    (ha : a ≫ arrowEndpoint X 0 = a ≫ arrowEndpoint X 1) :
    ∃ b : T ⟶ (ihom simplicialCircle).obj X, b ≫ (pre simplicialCircle_edge).app X = a := by
  let F := tensorRight T
  have he : F.map (stdSimplex.δ (0 : Fin 2)) ≫ uncurry a =
      F.map (stdSimplex.δ (1 : Fin 2)) ≫ uncurry a := by
    have eq (i : Fin 2) :
        F.map (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) =
          snd Δ[0] T ≫ leftCylinderEndpoint i T := by
      change SSet.const _ ▷ T = _
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
    rw [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, eq, eq, Category.assoc,
      Category.assoc, ← curry_arrowEndpoint, ← curry_arrowEndpoint, curry_uncurry, ha]
  refine ⟨curry ((PreservesCoequalizer.iso F _ _).inv ≫ coequalizer.desc (uncurry a) he), ?_⟩
  rw [curry_pre_app]
  exact (congrArg curry (map_π_preserves_coequalizer_inv_desc F _ _ (uncurry a) he)).trans
    (curry_uncurry a)

/-- Evaluation on the circle is the base change of the two path endpoints
along the diagonal. -/
private theorem circle_evaluation_pullback (X : SSet.{0}) :
    IsPullback ((pre simplicialCircle_edge).app X) (evalAtVertex circleVertex X)
      (arrowEndpoints X) (lift (𝟙 X) (𝟙 X)) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply CartesianMonoidalCategory.hom_ext <;> simp [arrowEndpoints, pre_edge_endpoint]
  · intro T a b h _
    have : Epi (simplicialCircle_edge ▷ T) := by
      change Epi ((tensorRight T).map
        (coequalizer.π (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2))))
      infer_instance
    apply uncurry_injective
    apply (cancel_epi (simplicialCircle_edge ▷ T)).1
    rw [← uncurry_pre_app, ← uncurry_pre_app, h]
  · intro T a b h
    have h₀ : a ≫ arrowEndpoint X 0 = b := by
      simpa only [Category.assoc, arrowEndpoints, lift_fst, Category.comp_id] using
        congrArg (· ≫ fst X X) h
    have h₁ : a ≫ arrowEndpoint X 1 = b := by
      simpa only [Category.assoc, arrowEndpoints, lift_snd, Category.comp_id] using
        congrArg (· ≫ snd X X) h
    obtain ⟨c, hc⟩ := edge_desc a (h₀.trans h₁.symm)
    exact ⟨c, hc, by rw [← pre_edge_endpoint X 0, ← Category.assoc, hc, h₀]⟩

private def circleEvaluationFiberIso {X : SSet.{0}} (x : X _⦋0⦌) :
    pullback (evalAtVertex circleVertex X) (SSet.const x : Δ[0] ⟶ X) ≅ cylinderMappingFiber x x := by
  have h := (IsPullback.of_hasPullback (evalAtVertex circleVertex X)
    (SSet.const x : Δ[0] ⟶ X)).paste_horiz (circle_evaluation_pullback X)
  rw [SSet.const_comp] at h
  exact h.isoPullback

/-- A nonempty path complex has the homotopy type of the loop complex at
its source. The empty path complexes already satisfy the required bound. -/
private theorem truncated_iff_loop_fibers (X : SSet.{u}) [X.KanComplex] :
    IsHomotopyTruncated 0 X ↔
      ∀ x : X _⦋0⦌, IsHomotopyTruncated (-2) (cylinderMappingFiber x x) := by
  rw [kan_isHomotopyTruncated_iff_pathComplexes (by decide : (-1 : ℤ) ≤ 0)]
  have (x y : X _⦋0⦌) : (cylinderMappingFiber x y).KanComplex :=
    cylinderMappingFiber_kanComplex x y
  constructor
  · intro h x
    apply isHomotopyTruncated_neg_two_iff.2
    apply (isHomotopyTruncated_neg_one_iff.1 (h x x)).resolve_left
    intro hempty
    exact (nonempty_isInitial_iff_isEmpty.1 hempty).false
      ((cylinderMappingFiberVertexEquiv x x).symm (Edge.id x))
  · intro h x y
    apply isHomotopyTruncated_neg_one_iff.2
    by_cases hxy : IsEmpty ((cylinderMappingFiber x y) _⦋0⦌)
    · exact Or.inl (nonempty_isInitial_iff_isEmpty.2 hxy)
    obtain ⟨v⟩ := not_isEmpty_iff.mp hxy
    let e := (cylinderMappingFiberVertexEquiv x y) v
    let g : (X ⊗ X).Edge (x, x) (x, y) :=
      ⟨((Edge.id x).edge, e.edge), Prod.ext (Edge.id x).src_eq e.src_eq,
        Prod.ext (Edge.id x).tgt_eq e.tgt_eq⟩
    let : Fibration (arrowEndpoints X) := fibration_arrowEndpoints X
    let : Fibration (terminalIsTerminal.from X) :=
      (isFibrant_iff_of_isTerminal _ terminalIsTerminal).1 inferInstance
    let : (X ⊗ X).KanComplex := kanComplex_of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (tensorProductIsBinaryProduct X X) terminalIsTerminal)
    exact Or.inr (isHomotopyTruncated_neg_two_iff.1
      ((isHomotopyTruncated_vertexFiber_of_edge (arrowEndpoints X) g (-2)).1 (h x)))

private local instance : simplicialGeometricWeakEquivalences.{0}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private theorem constant_circle_weak_iff (X : SSet.{0}) [X.KanComplex] :
    simplicialGeometricWeakEquivalences (curry (snd simplicialCircle X)) ↔
      IsHomotopyTruncated 0 X := by
  have h : simplicialGeometricWeakEquivalences
      (curry (snd simplicialCircle X) ≫ evalAtVertex circleVertex X) := by
    rw [comp_evalAtVertex, uncurry_curry, lift_snd]
    exact simplicialGeometricWeakEquivalences.of_isIso _
  have hc : simplicialGeometricWeakEquivalences (curry (snd simplicialCircle X)) ↔
      simplicialGeometricWeakEquivalences (evalAtVertex circleVertex X) :=
    ⟨fun he ↦ simplicialGeometricWeakEquivalences.of_precomp _ _ he h,
      fun he ↦ simplicialGeometricWeakEquivalences.of_postcomp _ _ he h⟩
  have : ((ihom simplicialCircle).obj X).KanComplex :=
    isFibrant_of_fibration (evalAtVertex circleVertex X)
  rw [hc, simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    isIso_toKanHomotopyCategory_map_iff_of_kan, ← isTruncatedKanMap_neg_two_iff,
    isTruncatedKanMap_iff_of_fibration, truncated_iff_loop_fibers]
  exact forall_congr' fun x ↦ isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (circleEvaluationFiberIso x).hom) _

variable (p : ℕ) [Fact p.Prime] (K : CompactlyGeneratedWeakHausdorff.{0})

/-- At any one period, the actual inclusion of constant loops is a geometric
weak equivalence exactly when the singular complex is homotopy discrete. -/
theorem circleLoopConstantSingular_weak_iff (U : (WielandObj p)ᵒᵖ) :
    simplicialGeometricWeakEquivalences ((circleLoopConstantSingular p (cgForgetToTop.obj K)).app U) ↔
      IsHomotopyTruncated 0 (TopCat.toSSet.obj (cgForgetToTop.obj K)) := by
  let X := TopCat.toSSet.obj (cgForgetToTop.obj K)
  have : X.KanComplex := singularSet_kanComplex _
  let f : simplicialCircle ⟶ (wielandSingularCircleFunctor p).obj U.unop :=
    sSetTopAdj.unit.app simplicialCircle ≫
      TopCat.toSSet.map (wielandCircleRealizationIso p U.unop.level).hom
  have hf : simplicialGeometricWeakEquivalences f :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences_unit _)
      (simplicialGeometricWeakEquivalences.of_isIso
        (TopCat.toSSet.mapIso (wielandCircleRealizationIso p U.unop.level)).hom)
  rw [← simplicialGeometricWeakEquivalences.postcomp_iff _ _
    (circleLoopMappingComparison_weak p K U), circleLoopMappingComparison_constant]
  change simplicialGeometricWeakEquivalences (curry (snd _ X)) ↔ IsHomotopyTruncated 0 X
  rw [← simplicialGeometricWeakEquivalences.postcomp_iff _ _
    (simplicialGeometricWeakEquivalences_pre_app X hf), curry_pre_app, whiskerRight_snd]
  exact constant_circle_weak_iff X

open SSet.HomotopyCategory (homMk)

/-- Evaluate the literal cylinder of the strict Kan arrow at an arbitrary
vertex of the lifted opposite nerve. -/
private theorem isIso_constant_component_iff
    (v : ((SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)).op) _⦋0⦌) :
    IsIso (homMk ((circleLoopConstantEdge p (cgForgetToTop.obj K)).map
      (evalAtVertex v spaces.{0}))) ↔
      IsHomotopyTruncated 0 (TopCat.toSSet.obj (cgForgetToTop.obj K)) := by
  let i := (SSet.uliftFunctor.{1,0}.mapIso (nerveOpIso (WielandObj p)).symm).hom
  obtain ⟨U, hU⟩ : ∃ U : (WielandObj p)ᵒᵖ, i.app (op ⦋0⦌) v = liftedNerveVertex U := by
    generalize i.app (op ⦋0⦌) v = w
    obtain ⟨x⟩ := w
    exact ⟨nerveEquiv x, congrArg ULift.up (nerveEquiv.symm_apply_apply x).symm⟩
  let Y := cgForgetToTop.obj K
  let F := circleLoopConstantArrow p Y
  let hF := circleLoopConstantArrow_kan p Y
  let e := circleLoopConstantEdge p Y
  let ev := evalAtVertex v spaces.{0}
  let f := (strictKanDiagram F hF).map (prodIntervalArrow U)
  have he : (e.map ev).edge = (spacesEdgeOfHom f).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← lift_vertex_strictKanArrowDiagram, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    refine (congrArg (· ≫ ev) (Equiv.symm_apply_apply SSet.yonedaEquiv
      (curry (circleLoopConstantCylinder p Y)))).trans ((comp_evalAtVertex _ _).trans ?_)
    rw [uncurry_curry, circleLoopConstantCylinder, ← Category.assoc, lift_whiskerRight,
      SSet.const_comp, hU]
  refine (show IsIso (homMk (e.map ev)) ↔ IsIso (homMk (spacesEdgeOfHom f)) from
    ⟨isIso_homMk_of_edge_eq _ _ he, isIso_homMk_of_edge_eq _ _ he.symm⟩).trans ?_
  rw [LocalModelStructure.isIso_homMk_spacesEdgeOfHom_iff]
  change simplicialGeometricWeakEquivalences ((circleLoopConstantArrow p Y).map
    (prodIntervalArrow U)) ↔ _
  rw [circleLoopConstantArrow_map]
  exact circleLoopConstantSingular_weak_iff p K U

/-- The edge of printed presheaves in HTT Warning 7.2.2.31 is invertible
precisely for essentially discrete coefficients. -/
theorem isIso_circleLoopConstantEdge_iff :
    IsIso (homMk (circleLoopConstantEdge p (cgForgetToTop.obj K))) ↔
      IsHomotopyTruncated 0 (TopCat.toSSet.obj (cgForgetToTop.obj K)) := by
  refine (PointwiseIsomorphisms.isIso_homMk_iff _).trans ?_
  constructor
  · intro h
    let v : ((SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)).op) _⦋0⦌ :=
      ULift.up (opObjEquiv.symm (nerveEquiv.symm (⟨0⟩ : WielandObj p)))
    exact (isIso_constant_component_iff p K v).1 (h v)
  · intro h v
    exact (isIso_constant_component_iff p K v).2 h

/-- The same criterion holds for any lift to the full subcategory of
sheaves with the original underlying simplex. -/
theorem isIso_circleLoopConstantSheafEdge_iff
    {F G : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌} (e : Edge F G)
    (he : e.edge.val = (circleLoopConstantEdge p (cgForgetToTop.obj K)).edge) :
    IsIso (homMk e) ↔ IsHomotopyTruncated 0 (TopCat.toSSet.obj (cgForgetToTop.obj K)) := by
  let ι := (wielandInfinitySheaves p).ι
  let a := circleLoopConstantEdge p (cgForgetToTop.obj K)
  refine Iff.trans ?_ (isIso_circleLoopConstantEdge_iff p K)
  constructor
  · intro h
    apply isIso_homMk_of_edge_eq (e.map ι) a he
    exact (mapHomotopyCategory ι).map_isIso (homMk e)
  · intro h
    apply SliceClassification.isIso_homMk_of_fullSubcategory_ι ⟨_, rfl⟩ e
    exact isIso_homMk_of_edge_eq a (e.map ι) he.symm h

end

end HigherToposTheory.WielandProfiniteSite
