module

public import HigherToposTheory.Chapter5.PrintedYonedaMapping
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.FilteredUniverse
public import LeanFormalizations.Quasicategories.RightFibrationLocalizedTransport

import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.FunctorFactorizationSystem
import all HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import HigherToposTheory.Chapter4.SpacesLimitExistence
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import all HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import all HigherToposTheory.Chapter4.PointedLimitSectionCriterion
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import all LeanFormalizations.Quasicategories.KanFiberEquivalence
import all LeanFormalizations.Quasicategories.RightFibrationTransportClass
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Strong saturation of local equivalences

[HTT Lemma 5.5.4.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=496)
identifies local equivalences as a strongly saturated class of morphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace LocalEquivalences

/-- Evaluate the contravariant representable at its original argument.
The universe lift is the one used by the Book's actual Yoneda map. -/
def representedBy {C : SSet.{u}} (z : C _⦋0⦌) :
    SSet.uliftFunctor.{u + 1, u}.obj C.op ⟶ spaces.{u} :=
  printedYonedaEmbedding C.op ≫ evalAtVertex
    (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm z)) spaces.{u}

/-- The precomposition map on the original two values of the represented
presheaf, read as an edge in the quasicategory of spaces. -/
def representedEdge {C : SSet.{u}} (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map (edgeOp f) ≫
    representedBy z

/-- The original precomposition test, formed by terminal and initial evaluation on
the sections of `C_{/z} → C` over the given edge. -/
@[expose]
def nativePrecomposition {C : SSet.{u}} [C.Quasicategory] (z : C _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    KanHomotopyCategory.rightVertexFiber (leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z))
        (rightFibrations_leftJoinExtensionsProjection _) (stdSimplex.δ 0 ≫ f) ⟶
      KanHomotopyCategory.rightVertexFiber (leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z))
        (rightFibrations_leftJoinExtensionsProjection _) (stdSimplex.δ 1 ≫ f) :=
  KanHomotopyCategory.reverseEdgeTransport (leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z))
    (rightFibrations_leftJoinExtensionsProjection _) f

/-- In the actual pullback over the edge, the localized inclusion of the terminal
fiber is invertible exactly when the native precomposition test is invertible. -/
theorem isIso_nativePrecomposition_iff_terminalInclusion {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsIso (nativePrecomposition z f) ↔
      IsIso (KanHomotopyCategory.localizedEdgeVertexInclusion
        (leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z))
        (rightFibrations_leftJoinExtensionsProjection _) f 0) :=
  (KanHomotopyCategory.isIso_localizedEdgeVertexInclusion_terminal_iff
    (leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z)) (rightFibrations_leftJoinExtensionsProjection _) f).symm

/-- Locality for a class of arrows, tested on the represented edges
into the given object. -/
def IsLocal {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (z : C _⦋0⦌) : Prop :=
  ∀ f ∈ S, IsEquivalenceEdge (representedEdge z f)

/-- An arrow seen as an equivalence by every local object's representable. -/
def IsLocalEquivalence {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C))
    (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  ∀ z, IsLocal S z → IsEquivalenceEdge (representedEdge z f)

private abbrev interval := (Δ[1] : SSet.{v})

private abbrev arrowAt {K C : SSet.{u}} (q : K ⟶ (ihom interval.{u}).obj C)
    (x : K _⦋0⦌) : interval.{u} ⟶ C :=
  edgeOfArrowVertex (q.app (op ⦋0⦌) x)

/-- HTT Definition 5.5.4.5. The closure conditions use the actual pushout
square, cones of degreewise small shapes in the arrow quasicategory, and
all three faces of the same 2-simplex. The smallness universe is independent
of the ambient universe. -/
structure IsStronglySaturated {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) : Prop where
  pushout {s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} :
    IsColimitDiagram (arrowCoherentPushoutSquare s) →
    edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∈ S →
    edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ∈ S
  colimit {K : SSet.{u}} {q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C} :
    FunctorToTypes.Small.{w} K →
    IsColimitDiagram q →
    (∀ x : K _⦋0⦌, edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x) ∈ S) →
    edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S
  twoOfThree (s : (Δ[2] : SSet.{u}) ⟶ C) :
    (stdSimplex.δ 2 ≫ s ∈ S → stdSimplex.δ 0 ≫ s ∈ S → stdSimplex.δ 1 ≫ s ∈ S) ∧
    (stdSimplex.δ 2 ≫ s ∈ S → stdSimplex.δ 1 ≫ s ∈ S → stdSimplex.δ 0 ≫ s ∈ S) ∧
    (stdSimplex.δ 0 ≫ s ∈ S → stdSimplex.δ 1 ≫ s ∈ S → stdSimplex.δ 2 ≫ s ∈ S)

private abbrev Lift := SSet.uliftFunctor.{u + 1, u}

private theorem rightOrthogonal_univ_iff {C : SSet.{v}} [C.Quasicategory]
    (f : interval.{v} ⟶ C) :
    f ∈ rightOrthogonal Set.univ ↔ IsEquivalenceEdge f := by
  let : C.op.Quasicategory := quasicategory_op
  refine ⟨fun hf ↦ (isEquivalenceEdge_op_iff).1 ?_, mem_rightOrthogonal_of_isEquivalenceEdge⟩
  change edgeOp f ∈ Set.ofPred IsEquivalenceEdge
  rw [(trivialFactorizationSystem C.op).left_eq_leftOrthogonal]
  intro g _
  let g' := edgeOp g ≫ (opOpIso C).hom
  have hg : edgeOp g' = g := by
    have hh : edgeOp (edgeOp g ≫ (opOpIso C).hom) =
        edgeOp (edgeOp g) ≫ (opOpIso C.op).hom := by
      rw [edgeOp, Functor.map_comp, ← Category.assoc]
      rfl
    dsimp only [g']
    rw [hh, edgeOp_edgeOp]
  rw [← hg]
  exact (isOrthogonal_op_iff).2 (hf g' (Set.mem_univ _))

private theorem postcomp_arrow_vertex {C D : SSet.{v}} (φ : C ⟶ D)
    (x : ((ihom interval.{v}).obj C) _⦋0⦌) :
    edgeOfArrowVertex (((ihom interval.{v}).map φ).app (op ⦋0⦌) x) =
      edgeOfArrowVertex x ≫ φ := by
  have hx : ∃ f, arrowVertex f = x := ⟨edgeOfArrowVertex x, arrowVertex_edgeOfArrowVertex x⟩
  obtain ⟨f, rfl⟩ := hx
  rw [arrowVertex_map, edgeOfArrowVertex_arrowVertex, edgeOfArrowVertex_arrowVertex]

private theorem representedBy_limit {C K : SSet.{u}} [C.Quasicategory] (z : C _⦋0⦌)
    {q : simplicialLeftCone K ⟶ C.op} (hq : IsLimitDiagram q) :
    IsLimitDiagram ((printedYonedaLiftedConeIso K).inv ≫ Lift.map q ≫ representedBy z) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [← Category.assoc]
  unfold representedBy printedYonedaEmbedding
  rw [Category.assoc]
  exact isLimitDiagram_printedYoneda_evaluation (A := C.op) _
    (isLimitDiagram_printedYonedaLiftedCone q hq) (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm z))

private theorem representedBy_post_limit {C K : SSet.{u}} [C.Quasicategory] (z : C _⦋0⦌)
    {q : simplicialLeftCone (Lift.obj K) ⟶ Lift.obj C.op} (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ representedBy z) := by
  let : C.op.Quasicategory := quasicategory_op
  unfold representedBy printedYonedaEmbedding
  rw [← Category.assoc]
  exact isLimitDiagram_printedYoneda_evaluation (A := C.op) q hq
    (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm z))

private theorem exists_limit_liftedShape_spaces (K : SSet.{u}) (q : Lift.obj K ⟶ spaces.{u}) :
    ∃ c : simplicialLeftCone (Lift.obj K) ⟶ spaces.{u},
      simplicialLeftConeDiagram.app (Lift.obj K) ≫ c = q ∧ IsLimitDiagram c := by
  let : FunctorToTypes.Small.{u} (Lift.obj K) := fun d ↦
    small_of_injective (f := ULift.down) ULift.down_injective
  obtain ⟨c, hc, _, hlim⟩ := exists_limitDiagram_spaces q
  exact ⟨c, hc, hlim⟩

private theorem liftedArrow_atPoint {C : SSet.{u}} (x : ((ihom interval.{u}).obj C) _⦋0⦌) :
    edgeOfArrowVertex ((liftedStdExp.{u, u + 1} ⦋1⦌ C).app (op ⦋0⦌) (ULift.up x)) =
      uliftStdMapEquiv.{u, u + 1} ⦋1⦌ C (edgeOfArrowVertex x) := by
  have hx : ∃ f, arrowVertex f = x := ⟨edgeOfArrowVertex x, arrowVertex_edgeOfArrowVertex x⟩
  obtain ⟨f, rfl⟩ := hx
  rw [liftedStdExp_arrowVertex, edgeOfArrowVertex_arrowVertex, edgeOfArrowVertex_arrowVertex]

private theorem oppositeArrow_atPoint {C : SSet.{u}} (x : ((ihom interval.{u}).obj C) _⦋0⦌) :
    edgeOfArrowVertex ((arrowOpIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm x)) =
      edgeOp (edgeOfArrowVertex x) := by
  have hx : ∃ f, arrowVertex f = x := ⟨edgeOfArrowVertex x, arrowVertex_edgeOfArrowVertex x⟩
  obtain ⟨f, rfl⟩ := hx
  rw [arrowOpIso_hom_arrowVertex, edgeOfArrowVertex_arrowVertex, edgeOfArrowVertex_arrowVertex]

private abbrev testArrow {C : SSet.{u}} (z : C _⦋0⦌) :
    Lift.obj (((ihom interval.{u}).obj C).op) ⟶ (ihom interval.{u + 1}).obj spaces.{u} :=
  Lift.map (arrowOpIso C).hom ≫ liftedStdExp.{u, u + 1} ⦋1⦌ C.op ≫
    (ihom interval.{u + 1}).map (representedBy z)

private theorem testArrow_atPoint {C : SSet.{u}} (z : C _⦋0⦌) (x : ((ihom interval.{u}).obj C) _⦋0⦌) :
    edgeOfArrowVertex ((testArrow z).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm x))) =
      representedEdge z (edgeOfArrowVertex x) := by
  change edgeOfArrowVertex (((ihom interval.{u + 1}).map (representedBy z)).app (op ⦋0⦌)
    ((liftedStdExp.{u, u + 1} ⦋1⦌ C.op).app (op ⦋0⦌)
      (ULift.up ((arrowOpIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm x))))) = _
  rw [postcomp_arrow_vertex, liftedArrow_atPoint, oppositeArrow_atPoint, uliftStdMapEquiv_apply]
  rfl

private theorem liftedArrow_eval {C : SSet.{u}} (i : Fin 2) :
    liftedStdExp.{u, u + 1} ⦋1⦌ C ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm i) (Lift.obj C) =
      Lift.map (LeanFormalizations.Quasicategories.arrowEndpoint C i) := by
  rw [comp_evalAtVertex]
  unfold liftedStdExp simplicialULiftExpComparison
  rw [uncurry_pre_app, uncurry_curry, ← Category.assoc, ← Category.assoc]
  unfold LeanFormalizations.Quasicategories.arrowEndpoint
  rw [Functor.map_comp]
  congr 1
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  change (Functor.LaxMonoidal.μ Lift (Δ[1] : SSet.{u}) ((ihom Δ[1]).obj C)).app d
    ⟨(uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d
      ((SSet.const (stdSimplex.obj₀Equiv.symm i)).app d x), x⟩ = _
  rw [liftProduct_apply]
  rfl

private theorem oppositeCocone_apex {C K : SSet.{u}} (q : simplicialRightCone K ⟶ C) :
    (oppositeCoconeDiagram q).app (op ⦋0⦌) (simplicialLeftConeVertex K.op) =
      SSet.opObjEquiv.symm (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
  have h : simplicialLeftConePoint.app K.op ≫ oppositeCoconeDiagram q =
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (simplicialRightConePoint.app K ≫ q) := by
    let q' : LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C := q
    change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K.op ≫
      ((oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫ opFunctor.map q') =
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
        opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] ≫ q')
    have h₁ := congrArg (· ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv)
      (oppositeUnderJoinSimplexIso_free K ⦋0⦌)
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h₁
    have h₂ := congrArg ((stdSimplex.opIso.{u} ⦋0⦌).inv ≫ ·) h₁
    rw [← Category.assoc, Iso.inv_hom_id_assoc] at h₂
    rw [← Category.assoc, ← h₂, Category.assoc, ← Functor.map_comp]
  have ha := congrArg (SSet.yonedaEquiv : ((Δ[0] : SSet.{u}) ⟶ C.op) → C.op _⦋0⦌) h
  rw [SSet.yonedaEquiv_comp] at ha
  have hc : simplicialRightConePoint.app K ≫ q =
      SSet.const (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  rw [hc, opPointIso_inv_comp_const, SSet.yonedaEquiv_const] at ha
  exact ha

private theorem liftedCone_apex (K : SSet.{u}) :
    (printedYonedaLiftedConeIso K).inv.app (op ⦋0⦌) (simplicialLeftConeVertex (Lift.obj K)) =
      ULift.up (simplicialLeftConeVertex K) := by
  have h : simplicialLeftConePoint.app (Lift.obj K) ≫ (printedYonedaLiftedConeIso K).inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ Lift.map (simplicialLeftConePoint.app K) := by
    apply (Iso.comp_inv_eq _).2
    rw [Category.assoc]
    change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] (Lift.obj K) =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        Lift.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K) ≫
        (uliftStdJoinIso.{u, u + 1} ⦋0⦌ K).hom
    rw [uliftStdJoinIso_inl, Iso.inv_hom_id_assoc]
  have ha := congrArg (SSet.yonedaEquiv : ((Δ[0] : SSet.{u + 1}) ⟶ Lift.obj (simplicialLeftCone K)) →
    (Lift.obj (simplicialLeftCone K)) _⦋0⦌) h
  rw [SSet.yonedaEquiv_comp] at ha
  have hc : simplicialLeftConePoint.app K = SSet.const (simplicialLeftConeVertex K) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  rw [hc, lift_const_zero, SSet.yonedaEquiv_const] at ha
  exact ha

private theorem hasLimits_op_of_hasColimits {C K : SSet.{u}}
    (hC : ∀ p : K ⟶ C, ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q) :
    ∀ (p : K.op ⟶ C.op), ∃ q : simplicialLeftCone K.op ⟶ C.op,
      simplicialLeftConeDiagram.app K.op ≫ q = p ∧ IsLimitDiagram q := by
  intro r
  let p : K ⟶ C := (opOpIso K).inv ≫ SSet.opFunctor.map r ≫ (opOpIso C).hom
  obtain ⟨q, hq, hc⟩ := hC p
  refine ⟨oppositeCoconeDiagram q, ?_, (isColimitDiagram_iff_isLimitDiagram_opposite q).1 hc⟩
  change simplicialJoinInr Δ[0] K.op ≫ oppositeCoconeDiagram q = r
  rw [oppositeCoconeDiagram_restrict]
  change opFunctor.map (simplicialRightConeDiagram.app K ≫ q) = r
  rw [hq]
  rfl

private theorem representedEquivalences_colimit {C K : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌)
    (hC : ∀ p : K ⟶ C, ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q)
    {q : simplicialRightCone K ⟶ (ihom interval.{u}).obj C}
    (hq : IsColimitDiagram q)
    (hBase : ∀ x : K _⦋0⦌, IsEquivalenceEdge
      (representedEdge z (arrowAt (simplicialRightConeDiagram.app K ≫ q) x))) :
    IsEquivalenceEdge (representedEdge z (arrowAt q (simplicialRightConeVertex K))) := by
  let : C.op.Quasicategory := quasicategory_op
  let qOp := oppositeCoconeDiagram q ≫ (arrowOpIso C).hom
  let qTest := (printedYonedaLiftedConeIso K.op).inv ≫
    Lift.map (oppositeCoconeDiagram q) ≫ testArrow z
  have hqOp : IsLimitDiagram qOp :=
    (isLimitDiagram_iff_of_iso_right (arrowOpIso C) (oppositeCoconeDiagram q)).2
      ((isColimitDiagram_iff_isLimitDiagram_opposite q).1 hq)
  have hqTest : IsLimitDiagram qTest := by
    apply limitDiagram_of_pointwise
    intro x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    have hi := isLimitDiagram_eval_of_isLimitDiagram_arrow (hasLimits_op_of_hasColimits hC) hqOp i
    have h := representedBy_limit (K := K.op) z
      (q := qOp ≫ LeanFormalizations.Quasicategories.arrowEndpoint C.op i) hi
    dsimp only [qTest, testArrow]
    simp only [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc
      (liftedStdExp.{u, u + 1} ⦋1⦌ C.op), liftedArrow_eval]
    simpa only [qOp, Functor.map_comp, Category.assoc] using h
  have hlim := mem_rightOrthogonal_of_isLimitDiagram
    (exists_limit_liftedShape_spaces K.op) hqTest (S := Set.univ) (fun x ↦ by
      let t : K _⦋0⦌ := SSet.opObjEquiv x.down
      have hx : x = ULift.up (SSet.opObjEquiv.symm t) := ULift.ext (Equiv.symm_apply_apply _ _).symm
      change arrowAt (simplicialLeftConeDiagram.app (Lift.obj K.op) ≫ qTest) x ∈ rightOrthogonal Set.univ
      rw [rightOrthogonal_univ_iff, hx]
      dsimp only [qTest]
      have hRest : simplicialLeftConeDiagram.app K.op ≫ oppositeCoconeDiagram q =
          opFunctor.map (simplicialRightConeDiagram.app K ≫ q) := oppositeCoconeDiagram_restrict q
      rw [← Category.assoc, ← Category.assoc, printedYonedaLiftedConeIso_diagram,
        ← Functor.map_comp, hRest]
      change IsEquivalenceEdge (edgeOfArrowVertex ((testArrow z).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm
            ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) t)))))
      rw [testArrow_atPoint]
      exact hBase t)
  have hpt : (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Lift.obj K.op)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = simplicialLeftConeVertex (Lift.obj K.op) := by
    change (simplicialLeftConePoint.app (Lift.obj K.op)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = _
    unfold simplicialLeftConeVertex
    rw [← Category.id_comp (simplicialLeftConePoint.app (Lift.obj K.op)), SSet.yonedaEquiv_comp]
    apply congrArg ((simplicialLeftConePoint.app (Lift.obj K.op)).app (op ⦋0⦌))
    apply stdSimplex.obj₀Equiv.injective
    exact Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm
  rw [hpt] at hlim
  rw [rightOrthogonal_univ_iff] at hlim
  dsimp only [qTest, arrowAt] at hlim
  change IsEquivalenceEdge (edgeOfArrowVertex ((testArrow z).app (op ⦋0⦌)
    (ULift.up ((oppositeCoconeDiagram q).app (op ⦋0⦌)
      (((printedYonedaLiftedConeIso K.op).inv.app (op ⦋0⦌)
        (simplicialLeftConeVertex (Lift.obj K.op))).down))))) at hlim
  rw [liftedCone_apex, oppositeCocone_apex, testArrow_atPoint] at hlim
  exact hlim

private def liftedIntervalProduct :
    (interval.{u + 1} ⊗ interval.{u + 1}) ⟶ Lift.obj (interval.{u} ⊗ interval.{u}) :=
  ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ⊗ₘ (uliftStdIso.{u, u + 1} ⦋1⦌).inv) ≫
    Functor.LaxMonoidal.μ Lift interval.{u} interval.{u}

private theorem liftedStandardJoin_triangle :
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (uliftStdIso.{u, u + 1} ⦋1⦌).inv) ≫
      (printedYonedaLiftedConeIso interval.{u}).inv =
        uliftStdMapEquiv.{u, u + 1} ⦋2⦌ _ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv := by
  let e : (Δ[2] : SSet.{u + 1}) ≅ Lift.obj (simplicialLeftCone interval.{u}) :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).symm ≪≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u + 1})).prod
        (uliftStdIso.{u, u + 1} ⦋1⦌).symm) ≪≫ (printedYonedaLiftedConeIso interval.{u}).symm
  let e' : Lift.obj (simplicialLeftCone interval.{u}) ≅ (Δ[2] : SSet.{u + 1}) :=
    Lift.mapIso (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1) ≪≫ uliftStdIso.{u, u + 1} ⦋2⦌
  let a := (e ≪≫ e').hom
  let ff := SSet.stdSimplex.fullyFaithful.{u + 1}
  let f := ff.preimage a
  have hf : SSet.stdSimplex.map f = a := ff.map_preimage _
  let : IsIso (SSet.stdSimplex.map f) := hf.symm ▸ (e ≪≫ e').isIso_hom
  let : IsIso f := isIso_of_reflects_iso f SSet.stdSimplex
  have h : e.hom ≫ e'.hom = 𝟙 _ := hf.symm.trans
    ((congrArg SSet.stdSimplex.map (SimplexCategory.eq_id_of_isIso f)).trans
      (SSet.stdSimplex.map_id ⦋2⦌))
  rw [uliftStdMapEquiv_apply]
  change e.hom = e'.inv
  exact (cancel_mono e'.hom).1 (h.trans e'.inv_hom_id.symm)

private theorem liftedConeIso_natural {K K' : SSet.{u}} (f : K ⟶ K') :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ Lift.map f) ≫
      (printedYonedaLiftedConeIso K').inv =
      (printedYonedaLiftedConeIso K).inv ≫
        Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)) := by
  let e := uliftStdJoinIso.{u, u + 1} ⦋0⦌ K
  let e' := uliftStdJoinIso.{u, u + 1} ⦋0⦌ K'
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ Lift.map f) ≫ e'.inv =
    e.inv ≫ Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f))
  apply (cancel_mono e'.hom).1
  apply (cancel_epi e.hom).1
  simp [Category.assoc]
  dsimp only [e, e']
  simp only [uliftStdJoinIso, Iso.trans_hom, Functor.mapIso_hom]
  have hn := uliftJoinIso_naturality.{u, u + 1} (𝟙 (Δ[0] : SSet.{u})) f
  rw [CategoryTheory.Functor.map_id (SSet.uliftFunctor.{u + 1, u}) (Δ[0] : SSet.{u})] at hn
  rw [← Category.assoc (Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (𝟙 (Δ[0] : SSet.{u}) ×ₘ f))), hn, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  simp

private def liftedCospanCone :
    simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) ≅ Lift.obj (simplicialLeftCone (Λ[2, 2] : SSet.{u})) :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u + 1})).prod
    (uliftHornIso.{u, u + 1} 2 2).symm) ≪≫
    (printedYonedaLiftedConeIso (Λ[2, 2] : SSet.{u})).symm

private theorem liftedCospanTriangle
    (f : interval.{u} ⟶ Λ[2, 2]) (g : interval.{u + 1} ⟶ Λ[2, 2])
    (h : g ≫ (uliftHornIso.{u, u + 1} 2 2).inv =
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Lift.map f) :
    cospanConeTriangle g ≫ liftedCospanCone.{u}.hom =
      uliftStdMapEquiv.{u, u + 1} ⦋2⦌ _ (cospanConeTriangle f) := by
  have hL : cospanConeTriangle g = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ g) := rfl
  rw [hL]
  simp only [liftedCospanCone, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
    Iso.symm_hom, Category.assoc]
  have h₁ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ g) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (uliftHornIso.{u, u + 1} 2 2).inv) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (g ≫ (uliftHornIso.{u, u + 1} 2 2).inv)) := by
    rw [← Functor.map_comp]
    simp
  have h₂ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
      ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Lift.map f)) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (uliftStdIso.{u, u + 1} ⦋1⦌).inv) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ Lift.map f) := by
    rw [← Functor.map_comp]
    simp
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (_ ×ₘ g)),
    h₁, h, h₂, Category.assoc, liftedConeIso_natural, ← Category.assoc]
  have hTri := congrArg (· ≫ Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (𝟙 (Δ[0] : SSet.{u}) ×ₘ f))) liftedStandardJoin_triangle.{u}
  calc
    _ = (uliftStdIso.{u, u + 1} ⦋2⦌).inv ≫
        Lift.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv ≫
        Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)) := by
      simpa only [uliftStdMapEquiv_apply, Category.assoc] using hTri
    _ = _ := by
      rw [← CategoryTheory.Functor.map_comp, uliftStdMapEquiv_apply]
      rfl

private theorem liftedHornLeg
    (f : interval.{u} ⟶ Λ[2, 2]) (g : interval.{u + 1} ⟶ Λ[2, 2]) (i : Fin 3)
    (hf : f ≫ (horn.{u} 2 2).ι = stdSimplex.δ i)
    (hg : g ≫ (horn.{u + 1} 2 2).ι = stdSimplex.δ i) :
    g ≫ (uliftHornIso.{u, u + 1} 2 2).inv =
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Lift.map f := by
  let e := uliftHornIso.{u, u + 1} 2 2
  apply (cancel_mono (e.hom ≫ (horn.{u + 1} 2 2).ι)).1
  change (g ≫ e.inv) ≫ (e.hom ≫ (horn.{u + 1} 2 2).ι) =
    ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Lift.map f) ≫ (e.hom ≫ (horn.{u + 1} 2 2).ι)
  rw [Category.assoc, Iso.inv_hom_id_assoc, hg]
  rw [show e.hom ≫ (horn.{u + 1} 2 2).ι = Lift.map (horn.{u} 2 2).ι ≫
      (uliftStdIso.{u, u + 1} ⦋2⦌).hom from uliftHornIso_ι 2 2]
  rw [Category.assoc, ← Category.assoc (Lift.map f), ← Functor.map_comp, hf, ← Category.assoc]
  have hh := uliftStdIso_inv_natural.{u, u + 1} (SimplexCategory.δ i)
  change (stdSimplex.δ i : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) ≫
    (uliftStdIso.{u, u + 1} ⦋2⦌).inv =
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Lift.map (stdSimplex.δ i) at hh
  rw [← hh, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem liftedSquareTriangle (i : Fin 2) :
    prismSimplex.{u + 1} (m := 1) i ≫ liftedIntervalProduct.{u} =
      uliftStdMapEquiv.{u, u + 1} ⦋2⦌ _ (prismSimplex.{u} (m := 1) i) := by
  rw [uliftStdMapEquiv_apply]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  unfold liftedIntervalProduct
  change (Functor.LaxMonoidal.μ Lift interval.{u} interval.{u}).app (op ⦋2⦌)
    ⟨(uliftStdIso.{u, u + 1} ⦋1⦌).inv.app (op ⦋2⦌)
        (SSet.yonedaEquiv (prismSimplex.{u + 1} (m := 1) i)).1,
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv.app (op ⦋2⦌)
        (SSet.yonedaEquiv (prismSimplex.{u + 1} (m := 1) i)).2⟩ = _
  rw [liftProduct_apply]
  fin_cases i <;> rfl

private theorem liftedCospanSquare :
    cospanConeProductIso.{u + 1}.hom ≫ liftedIntervalProduct.{u} =
      liftedCospanCone.{u}.hom ≫ Lift.map cospanConeProductIso.{u}.hom := by
  apply LeanFormalizations.Quasicategories.isPushout_cospanCone.hom_ext
  · rw [← Category.assoc, cospanConeProductIso_triangleZero, liftedSquareTriangle,
      ← Category.assoc, liftedCospanTriangle _ _ (liftedHornLeg SSet.horn₂₂.ι₀₂ SSet.horn₂₂.ι₀₂ 1
        (horn.ι_ι _ _ _) (horn.ι_ι _ _ _)),
      uliftStdMapEquiv_apply]
    change (uliftStdIso.{u, u + 1} ⦋2⦌).inv ≫ Lift.map (prismSimplex.{u} (m := 1) 0) =
      ((uliftStdIso.{u, u + 1} ⦋2⦌).inv ≫ Lift.map (cospanConeTriangle SSet.horn₂₂.ι₀₂)) ≫
        Lift.map cospanConeProductIso.{u}.hom
    rw [Category.assoc, ← Functor.map_comp, cospanConeProductIso_triangleZero]
  · rw [← Category.assoc, cospanConeProductIso_triangleOne, liftedSquareTriangle,
      ← Category.assoc, liftedCospanTriangle _ _ (liftedHornLeg SSet.horn₂₂.ι₁₂ SSet.horn₂₂.ι₁₂ 0
        (horn.ι_ι _ _ _) (horn.ι_ι _ _ _)),
      uliftStdMapEquiv_apply]
    change (uliftStdIso.{u, u + 1} ⦋2⦌).inv ≫ Lift.map (prismSimplex.{u} (m := 1) 1) =
      ((uliftStdIso.{u, u + 1} ⦋2⦌).inv ≫ Lift.map (cospanConeTriangle SSet.horn₂₂.ι₁₂)) ≫
        Lift.map cospanConeProductIso.{u}.hom
    rw [Category.assoc, ← Functor.map_comp, cospanConeProductIso_triangleOne]

private theorem liftedArrow_square {C : SSet.{u}} (F : interval.{u} ⟶ (ihom interval.{u}).obj C) :
    arrowCoherentSquare (uliftStdMapEquiv.{u, u + 1} ⦋1⦌ _ F ≫ liftedStdExp.{u, u + 1} ⦋1⦌ C) =
      liftedCospanCone.{u}.hom ≫ Lift.map (arrowCoherentSquare F) := by
  have hF : uncurry (uliftStdMapEquiv.{u, u + 1} ⦋1⦌ _ F ≫ liftedStdExp.{u, u + 1} ⦋1⦌ C) =
      liftedIntervalProduct.{u} ≫ Lift.map (uncurry F) := by
    simp only [uliftStdMapEquiv_apply, liftedStdExp, ← Category.assoc]
    rw [uncurry_pre_app, Category.assoc (uliftStdIso.{u, u + 1} ⦋1⦌).inv, uncurry_natural_left,
      uncurry_map_simplicialULiftExpComparison]
    simp only [liftedIntervalProduct, tensorHom_def, Category.assoc]
  rw [arrowCoherentSquare_eq, arrowCoherentSquare_eq, hF]
  change _ = liftedCospanCone.{u}.hom ≫ Lift.map
    (cospanConeProductIso.{u}.hom ≫ (β_ interval.{u} interval.{u}).hom ≫ uncurry F)
  simp only [Functor.map_comp]
  have h : (β_ interval.{u + 1} interval.{u + 1}).hom ≫ liftedIntervalProduct.{u} =
      liftedIntervalProduct.{u} ≫ Lift.map (β_ interval.{u} interval.{u}).hom := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rcases x with ⟨a, b⟩
    change (Functor.LaxMonoidal.μ Lift interval.{u} interval.{u}).app d
      ⟨(uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d b,
        (uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d a⟩ =
      (Lift.map (β_ interval.{u} interval.{u}).hom).app d
        ((Functor.LaxMonoidal.μ Lift interval.{u} interval.{u}).app d
          ⟨(uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d a,
            (uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d b⟩)
    rw [liftProduct_apply, liftProduct_apply]
    rfl
  calc
    _ = cospanConeProductIso.{u + 1}.hom ≫ liftedIntervalProduct.{u} ≫
        Lift.map (β_ interval.{u} interval.{u}).hom ≫ Lift.map (uncurry F) := by
      rw [← Category.assoc (β_ interval.{u + 1} interval.{u + 1}).hom, h, Category.assoc]
    _ = _ := by rw [← Category.assoc, liftedCospanSquare, Category.assoc]

set_option maxHeartbeats 750000 in
private theorem representedEquivalences_pushout {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) {F : interval.{u} ⟶ (ihom interval.{u}).obj C}
    (hF : IsColimitDiagram (arrowCoherentPushoutSquare F))
    (h : IsEquivalenceEdge (representedEdge z (arrowAt F (stdSimplex.obj₀Equiv.symm 0)))) :
    IsEquivalenceEdge (representedEdge z (arrowAt F (stdSimplex.obj₀Equiv.symm 1))) := by
  let : C.op.Quasicategory := quasicategory_op
  let FOp := edgeOp F ≫ (arrowOpIso C).hom
  let G := uliftStdMapEquiv.{u, u + 1} ⦋1⦌ _ FOp ≫ liftedStdExp.{u, u + 1} ⦋1⦌ C.op
  let T := G ≫ (ihom interval.{u + 1}).map (representedBy z)
  have hOp : IsLimitDiagram (arrowCoherentSquare FOp) :=
    (isColimitDiagram_arrowCoherentPushoutSquare_iff_isLimitDiagram_op F).1 hF
  have hT : IsLimitDiagram (arrowCoherentSquare T) := by
    have ht : arrowCoherentSquare T = arrowCoherentSquare G ≫ representedBy z := by
      dsimp only [T]
      rw [arrowCoherentSquare_eq, arrowCoherentSquare_eq, uncurry_natural_right]
      simp only [Category.assoc]
    rw [ht]
    dsimp only [G]
    rw [liftedArrow_square]
    let hom := (uliftHornIso.{u, u + 1} 2 2).symm
    change IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 _ ×ₘ hom.hom) ≫
      (printedYonedaLiftedConeIso _).inv ≫ Lift.map (arrowCoherentSquare FOp) ≫ representedBy z)
    exact (isLimitDiagram_iff_of_iso_left hom _).2
      (representedBy_limit (K := (Λ[2, 2] : SSet.{u})) z hOp)
  have hAt (i : Fin 2) :
      arrowAt T (stdSimplex.obj₀Equiv.symm i) =
        representedEdge z (arrowAt F (stdSimplex.obj₀Equiv.symm (Fin.rev i))) := by
    have hTmap : T = uliftStdMapEquiv.{u, u + 1} ⦋1⦌ _ (edgeOp F) ≫ testArrow z := by
      simp only [T, G, FOp, testArrow, uliftStdMapEquiv_apply, Functor.map_comp, Category.assoc]
    rw [hTmap]
    have hv : (uliftStdMapEquiv.{u, u + 1} ⦋1⦌ _ (edgeOp F)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm i) =
        ULift.up (SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i.rev))) := by
      rw [uliftStdMapEquiv_apply]
      fin_cases i <;> rfl
    change edgeOfArrowVertex ((testArrow z).app (op ⦋0⦌)
      ((uliftStdMapEquiv.{u, u + 1} ⦋1⦌ _ (edgeOp F)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm i))) = _
    rw [hv, testArrow_atPoint]
  have hg : edgeOfArrowVertex (edgeTarget T) ∈ rightOrthogonal Set.univ := by
    rw [rightOrthogonal_univ_iff]
    change IsEquivalenceEdge (arrowAt T (stdSimplex.obj₀Equiv.symm 1))
    rw [hAt 1]
    exact h
  have hs := (rightOrthogonal_univ_iff _).1 (mem_rightOrthogonal_of_isPullback hT hg)
  change IsEquivalenceEdge (arrowAt T (stdSimplex.obj₀Equiv.symm 0)) at hs
  rw [hAt 0] at hs
  exact hs

private theorem equivalentFaces {D : SSet.{v}} [D.Quasicategory] (s : (Δ[2] : SSet.{v}) ⟶ D) :
    (IsEquivalenceEdge (stdSimplex.δ 2 ≫ s) → IsEquivalenceEdge (stdSimplex.δ 0 ≫ s) →
      IsEquivalenceEdge (stdSimplex.δ 1 ≫ s)) ∧
    (IsEquivalenceEdge (stdSimplex.δ 2 ≫ s) → IsEquivalenceEdge (stdSimplex.δ 1 ≫ s) →
      IsEquivalenceEdge (stdSimplex.δ 0 ≫ s)) ∧
    (IsEquivalenceEdge (stdSimplex.δ 0 ≫ s) → IsEquivalenceEdge (stdSimplex.δ 1 ≫ s) →
      IsEquivalenceEdge (stdSimplex.δ 2 ≫ s)) := by
  have hv (i : Fin 3) (j : Fin 2) :
      (Δ[2] : SSet.{v}).δ j (SSet.yonedaEquiv (stdSimplex.δ i)) =
        stdSimplex.obj₀Equiv.symm ((SimplexCategory.δ i).toOrderHom j.rev) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    fin_cases i <;> fin_cases j <;> apply stdSimplex.ext <;>
      intro k <;> fin_cases k <;> rfl
  let e₀₁ : SSet.Edge (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) (stdSimplex.obj₀Equiv.symm 1) :=
    SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2)) (hv 2 1) (hv 2 0)
  let e₁₂ : SSet.Edge (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) (stdSimplex.obj₀Equiv.symm 2) :=
    SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 0)) (hv 0 1) (hv 0 0)
  let e₀₂ : SSet.Edge (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) (stdSimplex.obj₀Equiv.symm 2) :=
    SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 1)) (hv 1 1) (hv 1 0)
  have hδ (i : Fin 3) :
      (Δ[2] : SSet.{v}).δ i (SSet.yonedaEquiv (𝟙 _)) = SSet.yonedaEquiv (stdSimplex.δ i) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]
  let α : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂ :=
    SSet.Edge.CompStruct.mk (SSet.yonedaEquiv (𝟙 (Δ[2] : SSet.{v}))) (hδ 2) (hδ 0) (hδ 1)
  let f := SSet.HomotopyCategory.homMk (e₀₁.map s)
  let g := SSet.HomotopyCategory.homMk (e₁₂.map s)
  let h := SSet.HomotopyCategory.homMk (e₀₂.map s)
  have hcomp : f ≫ g = h := SSet.HomotopyCategory.homMk_comp_homMk (α.map s)
  have hEdge (i : Fin 3) {x y : (Δ[2] : SSet.{v}) _⦋0⦌} (e : SSet.Edge x y)
      (he : e.edge = SSet.yonedaEquiv (stdSimplex.δ i)) :
      IsEquivalenceEdge (stdSimplex.δ i ≫ s) ↔ IsIso (SSet.HomotopyCategory.homMk (e.map s)) := by
    let a := SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ i ≫ s))
    have hh : (e.map s).edge = a.edge := by
      change s.app (op ⦋1⦌) e.edge = SSet.yonedaEquiv (stdSimplex.δ i ≫ s)
      rw [he, SSet.yonedaEquiv_comp]
    exact ⟨isIso_homMk_of_edge_eq a (e.map s) hh.symm, isIso_homMk_of_edge_eq (e.map s) a hh⟩
  rw [hEdge 2 e₀₁ rfl, hEdge 0 e₁₂ rfl, hEdge 1 e₀₂ rfl]
  change (IsIso f → IsIso g → IsIso h) ∧ (IsIso f → IsIso h → IsIso g) ∧
    (IsIso g → IsIso h → IsIso f)
  rw [← hcomp]
  exact ⟨fun _ _ ↦ inferInstance, fun _ _ ↦ IsIso.of_isIso_comp_left f g,
    fun _ _ ↦ IsIso.of_isIso_comp_right f g⟩

private theorem representedTriangle_face {C : SSet.{u}} (z : C _⦋0⦌) (s : (Δ[2] : SSet.{u}) ⟶ C)
    (i : Fin 3) :
    stdSimplex.δ i ≫
      (uliftStdMapEquiv.{u, u + 1} ⦋2⦌ _ ((stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map s) ≫
        representedBy z) =
      representedEdge z (stdSimplex.δ i.rev ≫ s) := by
  rw [← Category.assoc]
  change (SSet.stdSimplex.map (SimplexCategory.δ i) ≫ _) ≫ _ = _
  rw [← uliftStdMapEquiv_pre]
  unfold representedEdge
  simp only [← Category.assoc, ← uliftStdMapEquiv_apply]
  congr 1
  apply congrArg (uliftStdMapEquiv.{u, u + 1} ⦋1⦌ C.op)
  change ((stdSimplex.δ i ≫ (stdSimplex.opIso.{u} ⦋2⦌).inv) ≫ opFunctor.map s) = _
  have h : stdSimplex.δ i ≫ (stdSimplex.opIso.{u} ⦋2⦌).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ (Fin.rev i)) := by
    fin_cases i <;> apply SSet.yonedaEquiv.injective <;> apply stdSimplex.ext <;>
      intro k <;> fin_cases k <;> rfl
  rw [h, Category.assoc, ← Functor.map_comp]
  rfl

/-- Strong saturation of the representable tests in HTT Lemma 5.5.4.11.
Colimit existence is required only for the admitted degreewise small shapes. -/
theorem isStronglySaturated_isLocalEquivalence {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K → ∀ (p : K ⟶ C),
      ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q)
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    IsStronglySaturated.{u, w} {f | IsLocalEquivalence S f} where
  pushout hF hf z hz := representedEquivalences_pushout z hF (hf z hz)
  colimit hK hq hBase z hz := representedEquivalences_colimit z (hC _ hK) hq (fun x ↦ hBase x z hz)
  twoOfThree s := by
    refine ⟨fun hf hg z hz ↦ ?_, fun hf hh z hz ↦ ?_, fun hg hh z hz ↦ ?_⟩
    all_goals
      have ht := equivalentFaces
        (uliftStdMapEquiv.{u, u + 1} ⦋2⦌ _ ((stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map s) ≫
          representedBy z)
      rw [representedTriangle_face z s 0, representedTriangle_face z s 1,
        representedTriangle_face z s 2] at ht
    · exact ht.1 (hg z hz) (hf z hz)
    · exact ht.2.2 (hf z hz) (hh z hz)
    · exact ht.2.1 (hg z hz) (hh z hz)

/-- The represented edge is the postcomposition action of a fixed-source
enriched Hom in the opposite presentation, hence the original
precomposition action in the source. -/
theorem representedEdge_enrichedAction {C : SSet.{u}} (z : C _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    representedEdge z f =
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map (edgeOp f) ≫
        SSet.uliftFunctor.{u + 1, u}.map (topologicalCoherentRealizationAdjunction.unit.app C.op) ≫
        liftedSimplicialNerveMap (printedYonedaEvaluationLabel (SSet.opObjEquiv.symm z)) := by
  unfold representedEdge representedBy
  exact congrArg ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map (edgeOp f) ≫ ·)
    (printedYonedaEmbedding_evaluation (SSet.opObjEquiv.symm z))

/-- An equivalence detected by all original representables is an equivalence
of the original quasicategory. -/
theorem isEquivalenceEdge_of_isLocalEquivalence_empty {C : SSet.{u}} [C.Quasicategory]
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsLocalEquivalence ∅ f) : IsEquivalenceEdge f := by
  let : C.op.Quasicategory := quasicategory_op
  let : (Lift.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  let e := uliftStdMapEquiv.{u, u + 1} ⦋1⦌ C.op (edgeOp f)
  have hE : IsEquivalenceEdge (e ≫ printedYonedaEmbedding C.op) := by
    apply (isEquivalenceEdge_iff_evalVertex _).2
    intro x
    let y : C.op _⦋0⦌ := SSet.opObjEquiv x.down
    let z : C _⦋0⦌ := SSet.opObjEquiv y
    have hy : SSet.opObjEquiv.symm z = y := Equiv.symm_apply_apply _ _
    have hx : x = printedYonedaEvaluationVertex (SSet.opObjEquiv.symm z) := by
      rw [hy]
      exact ULift.ext (Equiv.symm_apply_apply _ _).symm
    rw [hx]
    change IsEquivalenceEdge (representedEdge z f)
    exact hf z (fun g hg ↦ (Set.notMem_empty g hg).elim)
  have he : IsEquivalenceEdge e := by
    obtain ⟨ff⟩ := (printedYonedaEmbedding_isFullyFaithful (A := C.op)).ordinary
    let a := SSet.Edge.mk' (SSet.yonedaEquiv e)
    let b := SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ printedYonedaEmbedding C.op))
    have hb : (a.map (printedYonedaEmbedding C.op)).edge = b.edge := by
      change (printedYonedaEmbedding C.op).app (op ⦋1⦌) (SSet.yonedaEquiv e) =
        SSet.yonedaEquiv (e ≫ printedYonedaEmbedding C.op)
      rw [SSet.yonedaEquiv_comp]
    have hmap : IsIso ((SSet.mapHomotopyCategory (printedYonedaEmbedding C.op)).map
        (SSet.HomotopyCategory.homMk a)) :=
      isIso_homMk_of_edge_eq b (a.map _) hb.symm hE
    let : (SSet.mapHomotopyCategory (printedYonedaEmbedding C.op)).ReflectsIsomorphisms :=
      ff.reflectsIsomorphisms
    let : IsIso ((SSet.mapHomotopyCategory (printedYonedaEmbedding C.op)).map
        (SSet.HomotopyCategory.homMk a)) := hmap
    exact isIso_of_reflects_iso _ (SSet.mapHomotopyCategory (printedYonedaEmbedding C.op))
  exact isEquivalenceEdge_op_iff.1 (isEquivalenceEdge_of_ulift _ he)

section NativeComparison

open MorphismProperty LeanFormalizations.Quasicategories.KanHomotopyCategory

/-!
The test starts with the literal terminal inclusion in the pullback of the
point overcategory. Lift that inclusion, reverse the indexing edge, and
compare the resulting point undercategory to the pointed-spaces pullback of
the original Yoneda evaluation. Each comparison uses the designated coface of the original interval.
-/

private theorem isEquivalenceEdge_iff_overSections {C : SSet.{u}} [C.Quasicategory]
    (f : interval.{u} ⟶ C) :
    IsEquivalenceEdge f ↔
      ∀ z : C _⦋0⦌, HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2))
          (simplicialOvercategoryProjection (SSet.const z : Δ[0] ⟶ C)) f) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [← isEquivalenceEdge_op_iff, isEquivalenceEdge_iff_forall_trivialKanFibrations_cartesianEdgeFiberSquareTop]
  have h (z : C _⦋0⦌) :
      trivialKanFibrations (cartesianEdgeFiberSquareTop (edgeOp f) (SSet.const (opObjEquiv.symm z))) ↔
        HasSimplicialHomotopyInverse
          (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2))
            (simplicialOvercategoryProjection (SSet.const z : Δ[0] ⟶ C)) f) := by
    rw [← coneFiberRestriction_iff_representableSectionRestriction,
      hasSimplicialHomotopyInverse_under_iff_overOp]
    refine ⟨hasSimplicialHomotopyInverse_of_trivialKanFibrations, fun h ↦ ?_⟩
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    let : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap f)
        (SSet.const (opObjEquiv.symm z))).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
    apply rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse _ _ h
    exact (isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) rfl _)
  refine ⟨fun hf z ↦ (h z).1 (hf _), fun hf x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
  rw [SSet.yonedaEquiv_symm_zero, ← Equiv.symm_apply_apply opObjEquiv a]
  exact (h _).2 (hf _)

private theorem geometric_restrict_iff_of_right {X Y A B : SSet.{u}}
    {p : X ⟶ Y} (hp : rightFibrations p) (f : B ⟶ Y) (i : A ⟶ B) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i p f) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p f) := by
  let : (sectionSpace p f).KanComplex := kanComplex_sectionSpace_right hp _
  let : (sectionSpace p (i ≫ f)).KanComplex := kanComplex_sectionSpace_right hp _
  exact hasSimplicialHomotopyInverse_iff_geometric _

private theorem geometric_restrict_iff_of_left {X Y A B : SSet.{u}}
    {p : X ⟶ Y} (hp : leftFibrations p) (f : B ⟶ Y) (i : A ⟶ B) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i p f) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p f) := by
  let : (sectionSpace p f).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p (i ≫ f)).KanComplex := kanComplex_sectionSpace_left hp _
  exact hasSimplicialHomotopyInverse_iff_geometric _

private theorem geometric_restrict_reparametrize {E S A' A B B' : SSet.{u}}
    (p : E ⟶ S) (b : B ⟶ S) (e : B' ≅ B) (a : A' ≅ A)
    (i : A ⟶ B) (i' : A' ⟶ B') (h : i' ≫ e.hom = a.hom ≫ i) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p b) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction i' p (e.hom ≫ b)) := by
  rw [← geometric_sectionSpaceRestriction_iff_of_shapeIso, h]
  let r := sectionSpaceDiagramIso p (i ≫ b) a
  have he := sectionSpaceRestrictTo_comp p i a.hom (rfl : i ≫ b = i ≫ b)
    (rfl : a.hom ≫ (i ≫ b) = a.hom ≫ (i ≫ b))
  rw [sectionSpaceRestrictTo_eq, eqToHom_refl, Category.comp_id] at he
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ r.hom]
  change simplicialGeometricWeakEquivalences
    (sectionSpaceRestriction i p b ≫ sectionSpaceRestrictTo p a.hom rfl) ↔ _
  rw [he, sectionSpaceRestrictTo_eq, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]

private theorem geometric_restrict_of_baseChange {A B P Q X Y : SSet.{u}}
    {p : P ⟶ X} {q : Q ⟶ Y} {k : X ⟶ Y} {f : P ⟶ Q}
    (pb : IsPullback f p q k) (b : B ⟶ X) (i : A ⟶ B) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p b) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction i q (b ≫ k)) := by
  let : IsIso (sectionMap f pb.w b) := (sectionMapIsoOfPullback pb b).isIso_hom
  let : IsIso (sectionMap f pb.w (i ≫ b)) := (sectionMapIsoOfPullback pb (i ≫ b)).isIso_hom
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ (sectionMap f pb.w (i ≫ b)),
    sectionMap_restrict, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]

private theorem geometric_overSections_iff_opUnder {C : SSet.{u}}
    (z : C _⦋0⦌) (f : interval.{u} ⟶ C) :
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2))
        (leftJoinExtensionsProjection (SSet.const z : Δ[0] ⟶ C)) f) ↔
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2))
        (simplicialUndercategoryProjection (SSet.const (opObjEquiv.symm z) : Δ[0] ⟶ C.op))
        (edgeOp f)) := by
  let q := simplicialUndercategoryProjection (SSet.const (opObjEquiv.symm z) : Δ[0] ⟶ C.op)
  let p := leftJoinExtensionsProjection (SSet.const z : Δ[0] ⟶ C)
  let e := pointSliceOppositeIso z ≪≫ simplicialOvercategoryIsoShared (SSet.const z)
  let k := (opFunctorCompOpFunctorIso.app C).hom
  have hw : e.hom ≫ p = opFunctor.map q ≫ k := by
    change (pointSliceOppositeIso z).hom ≫ (simplicialOvercategoryIsoShared _).hom ≫ p = _
    rw [simplicialOvercategoryIsoShared_projection, pointSliceOppositeIso_projection]
  have pb : IsPullback e.hom (opFunctor.map q) p k := IsPullback.of_horiz_isIso ⟨hw⟩
  let a := (stdSimplex.opIso.{u} ⦋0⦌).symm
  let b := (stdSimplex.opIso.{u} ⦋1⦌).symm
  have hδ : stdSimplex.δ (1 : Fin 2) ≫ b.hom =
      a.hom ≫ opFunctor.map (stdSimplex.δ (0 : Fin 2)) := by
    have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
        SimplexCategory.δ (0 : Fin 2) := by decide
    have hn := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (1 : Fin 2))
    rw [hrev] at hn
    exact hn
  have hf : b.hom ≫ opFunctor.map (edgeOp f) ≫ k = f := by
    rw [← Category.assoc]
    exact edgeOp_edgeOp f
  rw [geometric_sectionSpaceRestriction_iff_op q]
  rw [geometric_restrict_reparametrize _ _ b a _ _ hδ, geometric_restrict_of_baseChange pb, Category.assoc, hf]

private theorem isEquivalenceEdge_iff_underSections {C : SSet.{u}} [C.Quasicategory]
    (f : interval.{u} ⟶ C) :
    IsEquivalenceEdge f ↔
      ∀ z : C _⦋0⦌, HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2))
          (simplicialUndercategoryProjection (SSet.const z : Δ[0] ⟶ C)) f) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [← isEquivalenceEdge_op_iff, isEquivalenceEdge_iff_overSections]
  have test (z : C _⦋0⦌) :
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2))
          (simplicialUndercategoryProjection (SSet.const z : Δ[0] ⟶ C)) f) ↔
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2))
          (simplicialOvercategoryProjection (SSet.const (opObjEquiv.symm z) : Δ[0] ⟶ C.op))
          (edgeOp f)) := by
    let p := simplicialUndercategoryProjection (SSet.const z : Δ[0] ⟶ C)
    let q := simplicialOvercategoryProjection (SSet.const (opObjEquiv.symm z) : Δ[0] ⟶ C.op)
    have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryProjection _)
    have hq : rightFibrations q := (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryProjection _)
    have hw : (oppositePointOvercategoryIso z).inv ≫ opFunctor.map p = q := by
      change _ ≫ opFunctor.map (simplicialUndercategoryProjection (SSet.const z)) = _
      rw [← oppositePointOvercategoryIso_projection, Iso.inv_hom_id_assoc]
    rw [geometric_restrict_iff_of_left hp, geometric_restrict_iff_of_right hq,
      geometric_sectionSpaceRestriction_iff_op p,
      geometric_sectionSpaceRestriction_iff_of_targetIso (oppositePointOvercategoryIso z).symm hw]
    let a := (stdSimplex.opIso.{u} ⦋0⦌).symm
    let b := (stdSimplex.opIso.{u} ⦋1⦌).symm
    have hδ : stdSimplex.δ (1 : Fin 2) ≫ b.hom =
        a.hom ≫ opFunctor.map (stdSimplex.δ (0 : Fin 2)) := by
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
          SimplexCategory.δ (0 : Fin 2) := by decide
      have hn := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (1 : Fin 2))
      rw [hrev] at hn
      exact hn
    exact geometric_restrict_reparametrize _ _ b a _ _ hδ
  exact ⟨fun h z ↦ (test z).2 (h _), fun h z ↦ by
    obtain ⟨x, rfl⟩ := (SSet.opObjEquiv (X := C)).symm.surjective z
    exact (test x).1 (h x)⟩

private theorem isEquivalenceEdge_iff_pointedSections (g : interval.{u + 1} ⟶ spaces.{u}) :
    IsEquivalenceEdge g ↔ HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2)) pointedSpacesProjection g) := by
  rw [isEquivalenceEdge_iff_underSections]
  refine ⟨fun h ↦ ?_, fun h z ↦ pointedRestriction_implies_representable g _ h z⟩
  have hp : onePointSpaceVertex.{u} = SSet.const (spaces.ofKan onePointSpace) :=
    (spaces.yonedaEquiv_symm_ofKan onePointSpace).symm
  change HasSimplicialHomotopyInverse
    (sectionSpaceRestriction _ (simplicialUndercategoryProjection onePointSpaceVertex) g)
  rw [hp]
  exact h _

private theorem isIso_reverseEdgeTransport_iff_geometric {X Y : SSet.{u}}
    (p : X ⟶ Y) (hp : rightFibrations p) (f : interval.{u} ⟶ Y) :
    IsIso (reverseEdgeTransport p hp f) ↔
      simplicialGeometricWeakEquivalences (edgeVertexFiberInclusion p f 0) := by
  let A := rightVertexFiber p hp (stdSimplex.δ (0 : Fin 2) ≫ f)
  let T := replacementClassObj A.obj
  let : A.obj.KanComplex := A.isKan
  let h : IsIso (classOf (X := A) (Y := T) (kanReplacementUnit.app A.obj)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_kanReplacementUnit A.obj)
  rw [← isIso_localizedEdgeVertexInclusion_terminal_iff,
    localizedEdgeVertexInclusion_eq_map]
  change IsIso (classOf (X := A) (Y := T) (kanReplacementUnit.app A.obj) ≫
      toKanHomotopyCategory.map (edgeVertexFiberInclusion p f 0)) ↔ _
  rw [isIso_comp_left_iff, simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]

private theorem isIso_reverseEdgeTransport_iff_geometricRestriction {X Y : SSet.{u}}
    (p : X ⟶ Y) (hp : rightFibrations p) (f : interval.{u} ⟶ Y) :
    IsIso (reverseEdgeTransport p hp f) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2)) p f) := by
  let A := rightEdgeSectionObj p hp f
  let B := rightVertexFiber p hp (stdSimplex.δ 1 ≫ f)
  let r := sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2)) p f
  let e := pointSectionSpaceIso p (stdSimplex.δ 1 ≫ f)
  let : (sectionSpace p f).KanComplex := A.isKan
  let : (pullback p (stdSimplex.δ 1 ≫ f)).KanComplex := B.isKan
  let : (sectionSpace p (stdSimplex.δ 1 ≫ f)).KanComplex := kanComplex_of_iso e.hom
  let := isIso_rightEdgeEvaluationClass_terminal p hp f
  rw [reverseEdgeTransport, isIso_comp_left_iff]
  change IsIso (classOf (X := A) (Y := B) (r ≫ e.hom)) ↔ simplicialGeometricWeakEquivalences r
  rw [isIso_classOf_iff_hasSimplicialHomotopyInverse, hasSimplicialHomotopyInverse_iff_geometric,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]

private abbrev liftEdge {Y : SSet.{u}} (f : interval.{u} ⟶ Y) : interval.{u + 1} ⟶ Lift.obj Y :=
  (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Lift.map f

private theorem geometric_edgeInclusion_ulift {X Y : SSet.{u}}
    (p : X ⟶ Y) (f : interval.{u} ⟶ Y) (i : Fin 2) :
    simplicialGeometricWeakEquivalences (edgeVertexFiberInclusion (Lift.map p) (liftEdge f) i) ↔
      simplicialGeometricWeakEquivalences (edgeVertexFiberInclusion p f i) := by
  let F := Lift.{u}
  let a := uliftStdIso.{u, u + 1} ⦋0⦌
  let b := uliftStdIso.{u, u + 1} ⦋1⦌
  let : PreservesLimitsOfShape WalkingCospan F := by unfold F Lift SSet.uliftFunctor; infer_instance
  have hδ : a.hom ≫ stdSimplex.δ i = F.map (stdSimplex.δ i) ≫ b.hom := by
    apply (cancel_epi a.inv).1
    have hn := uliftStdIso_inv_natural.{u, u + 1} (SimplexCategory.δ i)
    change stdSimplex.δ i ≫ b.inv = a.inv ≫ F.map (stdSimplex.δ i) at hn
    rw [Iso.inv_hom_id_assoc, ← Category.assoc a.inv, ← hn, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hb : b.hom ≫ liftEdge f = F.map f := b.hom_inv_id_assoc _
  have ha : a.hom ≫ stdSimplex.δ i ≫ liftEdge f = F.map (stdSimplex.δ i ≫ f) := by
    rw [← Category.assoc, hδ, Category.assoc, hb, Functor.map_comp]
  let pb₁ : IsPullback (F.map (pullback.fst p f)) (F.map (pullback.snd p f) ≫ b.hom)
      (F.map p) (liftEdge f) := ((IsPullback.of_hasPullback p f).map F).of_iso (Iso.refl _) (Iso.refl _)
    b (Iso.refl _) (by simp) (by simp) (by simp) (by simpa using hb.symm)
  let pb₀ : IsPullback (F.map (pullback.fst p (stdSimplex.δ i ≫ f)))
      (F.map (pullback.snd p (stdSimplex.δ i ≫ f)) ≫ a.hom)
      (F.map p) (stdSimplex.δ i ≫ liftEdge f) := ((IsPullback.of_hasPullback p (stdSimplex.δ i ≫ f)).map F).of_iso
    (Iso.refl _) (Iso.refl _) a (Iso.refl _) (by simp) (by simp) (by simp) (by simpa using ha.symm)
  have he : pb₀.isoPullback.hom ≫ edgeVertexFiberInclusion (F.map p) (liftEdge f) i =
      F.map (edgeVertexFiberInclusion p f i) ≫ pb₁.isoPullback.hom := by
    apply pullback.hom_ext
    · simp only [Category.assoc, edgeVertexFiberInclusion_fst, IsPullback.isoPullback_hom_fst]
      rw [← F.map_comp, edgeVertexFiberInclusion_fst]
    · rw [Category.assoc, edgeVertexFiberInclusion_snd, ← Category.assoc,
        pb₀.isoPullback_hom_snd, Category.assoc, hδ, Category.assoc, pb₁.isoPullback_hom_snd,
        ← F.map_comp_assoc, ← F.map_comp_assoc, edgeVertexFiberInclusion_snd]
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso pb₀.isoPullback.hom,
    he, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _

private theorem geometric_restrict_of_pullback {E S B A : SSet.{u}}
    (p : E ⟶ S) (b : B ⟶ S) (i : A ⟶ B) :
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction i (pullback.snd p b) (𝟙 B)) ↔
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p b) := by
  have h := geometric_restrict_of_baseChange (IsPullback.of_hasPullback p b) (𝟙 B) i
  rwa [Category.id_comp] at h

private theorem categorical_underChange_id {K C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (a : K ⟶ C) (a' : K ⟶ D) (k : C ⟶ D)
    (h : a ≫ k = a') (hk : categoricalEquivalences k) :
    categoricalEquivalences
      (simplicialUndercategoryChange (r := a') a (𝟙 K) k ((Category.id_comp _).trans h)) := by
  subst a'
  exact categoricalEquivalences_simplicialUndercategoryChange a k hk

private theorem geometric_restrict_of_leftZigzag {S A B : SSet.{u}}
    {P Q : Over S} (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (e : LeftFibrationCovariantZigzag P Q) (b : B ⟶ S) (i : A ⟶ B) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction i P.hom b) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction i Q.hom b) := by
  rw [← geometric_restrict_iff_of_left hp, ← geometric_restrict_iff_of_left hq]
  exact e.sectionRestriction_iff b i

private theorem geometric_underSections_iff_presentation {C D A B : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [B.Quasicategory]
    (k : C ⟶ D) (hk : SimplicialMap.IsCategoricalEquivalence k)
    (x : C _⦋0⦌) (f : B ⟶ C) (i : A ⟶ B) :
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction i (simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ C)) f) ↔
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction i
        (simplicialUndercategoryProjection (SSet.const (k.app (op ⦋0⦌) x) : Δ[0] ⟶ D)) (f ≫ k)) := by
  let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let a' : (Δ[0] : SSet.{u}) ⟶ D := SSet.const (k.app (op ⦋0⦌) x)
  have ha : a ≫ k = a' := SSet.const_comp _ _
  let p := simplicialUndercategoryProjection a
  let q := simplicialUndercategoryProjection a'
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hq : leftFibrations q := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  let l := simplicialUndercategoryChange (r := a') a (𝟙 _) k ((Category.id_comp _).trans ha)
  have hl : l ≫ q = p ≫ k := simplicialUndercategoryChange_projection _ _ _ _
  have hcat : categoricalEquivalences l := categorical_underChange_id a a' k ha hk.categoricalEquivalences
  let P := pullback.snd p f
  let Q := pullback.snd q (f ≫ k)
  have hP : leftFibrations P := leftFibrations.of_isPullback (IsPullback.of_hasPullback p f) hp
  have hQ : leftFibrations Q := leftFibrations.of_isPullback (IsPullback.of_hasPullback q (f ≫ k)) hq
  let m : Over.mk P ⟶ Over.mk Q := Over.homMk
    (pullback.lift (pullback.fst p f ≫ l) P (by
      rw [Category.assoc, hl, ← Category.assoc, pullback.condition, Category.assoc]))
    (pullback.lift_snd _ _ _)
  have hm : categoricalEquivalences m.left := by
    refine HigherToposTheory.categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback p f).flip (IsPullback.of_hasPullback q (f ≫ k)).flip
      (isofibration_of_leftFibration hp)
      (isofibration_of_leftFibration hq)
      (Category.id_comp _).symm hl.symm (categoricalEquivalences.of_isIso (𝟙 B))
      hk.categoricalEquivalences hcat ?_ ?_
    · exact m.w.trans (Category.comp_id _).symm
    · exact pullback.lift_fst _ _ _
  have he := sectionEquivalence_of_covariantHEquivalences m hP hQ
    (covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence m hm)
  have hs := sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence m he (𝟙 B) i
  change HasSimplicialHomotopyInverse (sectionSpaceRestriction i P (𝟙 B)) ↔
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i Q (𝟙 B)) at hs
  rw [geometric_restrict_iff_of_left hP, geometric_restrict_iff_of_left hQ] at hs
  exact (geometric_restrict_of_pullback p f i).symm.trans
    (hs.trans (geometric_restrict_of_pullback q (f ≫ k) i))

private theorem evaluationPresentation_vertex {A : SSet.{u}} (x : A _⦋0⦌) :
    (evaluationPresentation A).app (op ⦋0⦌) (ULift.up x) =
      coherentCovariantYonedaVertex (op (printedYonedaObject x) :
        NativeCoherentOpposite.O (realizationSingularCategory A)) := by
  let B := realizationSingularCategory A
  let j := topologicalCoherentRealizationAdjunction.unit.app A
  let v := coherentNerveVertexEquiv (coherentYonedaLift (NativeCoherentOpposite.O B))
  let k := (j ≫ simplicialNerveFunctor.map (NativeCoherentOpposite.toOpOpHom B)) ≫
    (reversedNerveIso (NativeCoherentOpposite.O B)).inv
  apply opObjEquiv.injective
  apply v.injective
  change v ((coherentYonedaLiftNerveIso (NativeCoherentOpposite.O B)).hom.app (op ⦋0⦌)
    (ULift.up (opObjEquiv (k.app (op ⦋0⦌) x)))) = v (v.symm _)
  rw [coherentYonedaLiftNerveIso_vertex, Equiv.apply_symm_apply, ← printedYonedaObject_unit x]
  congr 1
  rw [coherentNerveVertexEquiv_eval, coherentNerveVertexEquiv_eval]
  rfl

private theorem geometric_evaluation_sections {A : SSet.{u}} [A.Quasicategory]
    (x : A _⦋0⦌) (g : interval.{u + 1} ⟶ Lift.obj A) :
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2))
        (simplicialUndercategoryProjection (SSet.const (ULift.up x) : Δ[0] ⟶ Lift.obj A)) g) ↔
    IsEquivalenceEdge (g ≫ printedYonedaEmbedding A ≫
      evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}) := by
  let B := NativeCoherentOpposite.O (realizationSingularCategory A)
  let a : B := op (printedYonedaObject x)
  let h : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex := fun b ↦ rsKan A _ b.unop
  let j := evaluationPresentation A
  let D := (simplicialNerveFunctor.obj (coherentYonedaLift B)).op
  have hD : ∀ b c : coherentYonedaLift B, (b ⟶[SSet.{u + 1}] c).KanComplex := fun b c ↦
    (kanComplex_ulift_iff _).2 (rsKan A c.down.unop b.down.unop)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} (coherentYonedaLift B)) _ _ hD
  let : D.Quasicategory := quasicategory_op
  let : (Lift.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let d := stdSimplex.δ.{u + 1} (0 : Fin 2)
  let b := coherentCovariantYonedaDiagram (g ≫ j) a h
  let p := simplicialUndercategoryProjection
    (SSet.const (coherentCovariantYonedaVertex a) : Δ[0] ⟶ D)
  let P := Over.mk (pullback.snd p (g ≫ j))
  let Q := Over.mk (pullback.snd pointedSpacesProjection b)
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hP : leftFibrations P.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p (g ≫ j)) hp
  have hQ : leftFibrations Q.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection b)
      leftFibrations_pointedSpacesProjection
  have e : P ≅ Q := coherentCovariantYonedaDiagramIso (g ≫ j) a h
  have h₀ := geometric_underSections_iff_presentation j
    (evaluationPresentation_isCategoricalEquivalence A) (ULift.up x) g d
  rw [evaluationPresentation_vertex] at h₀
  have hb : g ≫ printedYonedaEmbedding A ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} = b :=
    (congrArg (g ≫ ·) (embedding_evaluation x)).trans (covariantYoneda_precomp g j a h)
  rw [hb, isEquivalenceEdge_iff_pointedSections,
    geometric_restrict_iff_of_left leftFibrations_pointedSpacesProjection]
  apply h₀.trans
  change simplicialGeometricWeakEquivalences (sectionSpaceRestriction d p (g ≫ j)) ↔
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction d pointedSpacesProjection b)
  exact (geometric_restrict_of_pullback p (g ≫ j) d).symm.trans
    ((geometric_restrict_of_leftZigzag hP hQ (LeftFibrationCovariantZigzag.of_iso e hQ) (𝟙 _) d).trans
      (geometric_restrict_of_pullback pointedSpacesProjection b d))

private theorem liftEdge_op {C : SSet.{u}} (f : interval.{u} ⟶ C) :
    edgeOp (liftEdge f) = liftEdge (edgeOp f) := by
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (liftEdge f)) =
    SSet.yonedaEquiv (liftEdge (edgeOp f))
  have h {T : SSet.{u}} (a : interval.{u} ⟶ T) :
      SSet.yonedaEquiv (liftEdge a) = ULift.up (SSet.yonedaEquiv a) := by
    with_unfolding_all rfl
  change SSet.yonedaEquiv ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (liftEdge f)) =
    SSet.yonedaEquiv (liftEdge (edgeOp f))
  rw [yonedaEquiv_map_op, h, h, edgeOp, yonedaEquiv_map_op]
  rfl

/-- The represented edge tests invertibility of the original reverse
transport on the actual right mapping spaces into the supplied object. -/
theorem isIso_nativePrecomposition_iff_representedEdge {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsIso (nativePrecomposition z f) ↔ IsEquivalenceEdge (representedEdge z f) := by
  let p := leftJoinExtensionsProjection (SSet.const z : Δ[0] ⟶ C)
  let q := leftJoinExtensionsProjection
    (SSet.const (ULift.up z) : (Δ[0] : SSet.{u + 1}) ⟶ Lift.obj C)
  have hp : rightFibrations p := rightFibrations_leftJoinExtensionsProjection _
  have hLift : rightFibrations (Lift.map p) := rightFibrations_ulift hp
  let h₀ := isIso_reverseEdgeTransport_iff_geometric p hp f
  let h₁ := geometric_edgeInclusion_ulift p f 0
  let h₂ := (isIso_reverseEdgeTransport_iff_geometric (Lift.map p) hLift (liftEdge f)).symm.trans
    (isIso_reverseEdgeTransport_iff_geometricRestriction (Lift.map p) hLift (liftEdge f))
  have hq : (uliftPointOvercategoryIso.{u, u + 1} z).hom ≫ q = Lift.map p :=
    uliftPointOvercategoryIso_projection z
  have hw : (uliftPointOvercategoryIso.{u, u + 1} z).inv ≫ Lift.map p = q := by
    rw [← hq, Iso.inv_hom_id_assoc]
  have h₃ := geometric_sectionSpaceRestriction_iff_of_targetIso (uliftPointOvercategoryIso.{u, u + 1} z).symm
    hw (liftEdge f) (stdSimplex.δ (1 : Fin 2))
  have h₄ := geometric_overSections_iff_opUnder (ULift.up z) (liftEdge f)
  rw [liftEdge_op] at h₄
  let : C.op.Quasicategory := quasicategory_op
  exact h₀.trans (h₁.symm.trans (h₂.trans (h₃.symm.trans (h₄.trans
    (geometric_evaluation_sections (opObjEquiv.symm z) (liftEdge (edgeOp f)))))))

/-- Locality tests reverse transport on each of the original generators. -/
theorem isLocal_iff_nativePrecomposition {C : SSet.{u}} [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (z : C _⦋0⦌) :
    IsLocal S z ↔ ∀ f ∈ S, IsIso (nativePrecomposition z f) := by
  unfold IsLocal
  simp only [isIso_nativePrecomposition_iff_representedEdge]

/-- Local equivalences are the original maps inverted by all native local tests. -/
theorem isLocalEquivalence_iff_nativePrecomposition {C : SSet.{u}} [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsLocalEquivalence S f ↔
      ∀ z, (∀ g ∈ S, IsIso (nativePrecomposition z g)) → IsIso (nativePrecomposition z f) := by
  unfold IsLocalEquivalence
  simp only [← isIso_nativePrecomposition_iff_representedEdge, isLocal_iff_nativePrecomposition]

/-- **HTT Lemma 5.5.4.11.** For any class of original arrows, the arrows
inverted by precomposition into every local object form a strongly saturated
class. The colimit shapes are small in the supplied independent universe. -/
theorem isStronglySaturated_nativeLocalEquivalences {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K → ∀ (p : K ⟶ C),
      ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q)
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    IsStronglySaturated.{u, w}
      {f | ∀ z, (∀ g ∈ S, IsIso (nativePrecomposition z g)) → IsIso (nativePrecomposition z f)} := by
  simpa only [isLocalEquivalence_iff_nativePrecomposition] using
    isStronglySaturated_isLocalEquivalence hC S

end NativeComparison

end LocalEquivalences

end

end HigherToposTheory
