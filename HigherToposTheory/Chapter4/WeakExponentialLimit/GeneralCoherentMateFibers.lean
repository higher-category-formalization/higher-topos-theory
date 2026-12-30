module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMate
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMate
public import HigherToposTheory.Chapter2.RightFibrationSimplexFiber
public import LeanFormalizations.Quasicategories.TwistedArrowCenteredFibers
import all LeanFormalizations.Quasicategories.TwistedArrowCenteredFibers
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import all LeanFormalizations.Quasicategories.RightMappingSpaces
import all LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import all LeanFormalizations.Quasicategories.LastOuterHornFilling
import LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange

/-!
# The actual unit comparison on strict twisted-arrow fibers

The chosen right mapping-space postcomposition is represented by a cone on the
unit edge in the opposite quasicategory. Its twisted-arrow evaluation is a
single cylinder on the whole mapping space.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

local notation "RMap" => LeanFormalizations.Quasicategories.rightMappingSpace
local notation "RMapEquiv" => LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
local notation "RMapMap" => LeanFormalizations.Quasicategories.rightMappingSpaceMap

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private def homotopy_fromCylinder {U V : SSet.{u}} {f g : U ⟶ V}
    (H : U ⊗ Δ[1] ⟶ V) (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g) :
    SSet.Homotopy f g := by
  refine ⟨H, h₀, h₁, ?_⟩
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨_, h⟩, _⟩
  exact False.elim h

/-- Two lifts over the same edge with the same terminal map have equal
initial maps in the geometric homotopy category of the actual strict fiber. -/
theorem geometricHomotopy_firstFiber_of_cylinders {U V W : SSet.{u}} (p : V ⟶ W)
    (hp : rightFibrations p) (e : (Δ[1] : SSet.{u}) ⟶ W)
    {f g : U ⟶ pullback p (simplexFirstVertex e)}
    (H J : U ⊗ Δ[1] ⟶ V)
    (hH : H ≫ p = snd U Δ[1] ≫ e) (hJ : J ≫ p = snd U Δ[1] ≫ e)
    (h₀ : SSet.ι₀ ≫ H = f ≫ pullback.fst _ _)
    (j₀ : SSet.ι₀ ≫ J = g ≫ pullback.fst _ _)
    (h₁ : SSet.ι₁ ≫ H = SSet.ι₁ ≫ J) :
    toKanHomotopyCategory.map f = toKanHomotopyCategory.map g := by
  let F := toKanHomotopyCategory.{u}
  let i := firstSimplexFiberInclusion p e
  let L := pullback.lift H (snd U Δ[1]) hH
  let M := pullback.lift J (snd U Δ[1]) hJ
  have hInit (K : U ⊗ Δ[1] ⟶ V) (hK : K ≫ p = snd U Δ[1] ≫ e)
      (j : U ⟶ pullback p (simplexFirstVertex e))
      (hj : SSet.ι₀ ≫ K = j ≫ pullback.fst _ _) :
      SSet.ι₀ ≫ pullback.lift K (snd U Δ[1]) hK = j ≫ i := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, pullback.lift_fst, i, firstSimplexFiberInclusion] using hj
    · simp only [Category.assoc, pullback.lift_snd, i, firstSimplexFiberInclusion,
        SSet.ι₀_snd, comp_const]
  have hTerm : SSet.ι₁ ≫ L = SSet.ι₁ ≫ M := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, L, M, pullback.lift_fst] using h₁
    · simp only [Category.assoc, L, M, pullback.lift_snd]
  have eq_of_homotopy {a b : U ⟶ pullback p e} (h : SSet.Homotopy a b) :
      F.map a = F.map b :=
    map_eq_of_homotopy_of_inverts_anodyneExtensions F (fun _ _ _ hi ↦
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (simplicialGeometricWeakEquivalences_of_anodyneExtensions hi)) h
  have hL := eq_of_homotopy (homotopy_fromCylinder L (hInit H hH f h₀) (rfl : SSet.ι₁ ≫ L = _))
  have hM := eq_of_homotopy (homotopy_fromCylinder M (hInit J hJ g j₀) hTerm.symm)
  have : IsIso (F.map i) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (firstSimplexFiberInclusion_geometricWeakEquivalence p hp e)
  apply (cancel_mono (F.map i)).1
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact hL.trans hM.symm

private theorem geometricHomotopy_fiber_of_cylinders {U V W : SSet.{u}} (p : V ⟶ W)
    (hp : rightFibrations p) (e : (Δ[1] : SSet.{u}) ⟶ W)
    {k : (Δ[0] : SSet.{u}) ⟶ W} (hk : k = simplexFirstVertex e)
    {f g : U ⟶ pullback p k}
    (H J : U ⊗ Δ[1] ⟶ V)
    (hH : H ≫ p = snd U Δ[1] ≫ e) (hJ : J ≫ p = snd U Δ[1] ≫ e)
    (h₀ : SSet.ι₀ ≫ H = f ≫ pullback.fst _ _)
    (j₀ : SSet.ι₀ ≫ J = g ≫ pullback.fst _ _)
    (h₁ : SSet.ι₁ ≫ H = SSet.ι₁ ≫ J) :
    toKanHomotopyCategory.map f = toKanHomotopyCategory.map g := by
  subst k
  exact geometricHomotopy_firstFiber_of_cylinders p hp e H J hH hJ h₀ j₀ h₁

variable {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌)
variable {y z : X _⦋0⦌} (e : X.Edge y z)

private abbrev unitEdgeDiagram : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e.edge

private abbrev unitEdgeCone : RMap x y ⟶ leftJoinExtensions (unitEdgeDiagram e) :=
  rightMappingSpaceOverEdgeSection x e ≫ pullback.fst
    (leftJoinExtensionsProjection (unitEdgeDiagram e)) (SSet.const x)

/-- Interpret the chosen edge-cone extension on the actual twisted arrows at
every point of the reversed unit interval. -/
def rightMappingSpacePostcomposeTwistedCylinder :
    RMap x y ⊗ (Δ[1] : SSet.{u}).op ⟶ twistedArrow X :=
  (unitEdgeCone x e ▷ (Δ[1] : SSet.{u}).op) ≫
    leftJoinExtensionsTwistedEvaluation (unitEdgeDiagram e)

@[reassoc]
theorem rightMappingSpacePostcomposeTwistedCylinder_source :
    rightMappingSpacePostcomposeTwistedCylinder x e ≫ twistedArrowSource X = SSet.const x := by
  rw [rightMappingSpacePostcomposeTwistedCylinder, Category.assoc,
    leftJoinExtensionsTwistedEvaluation_source, whiskerRight_fst_assoc]
  dsimp only [unitEdgeCone]
  have h :
      (pullback.fst (leftJoinExtensionsProjection (unitEdgeDiagram e)) (SSet.const x) :
        rightMappingSpaceOverEdge x e ⟶ leftJoinExtensions (unitEdgeDiagram e)) ≫
        leftJoinExtensionsProjection (unitEdgeDiagram e) =
      pullback.snd (leftJoinExtensionsProjection (unitEdgeDiagram e)) (SSet.const x) ≫
        SSet.const x := pullback.condition
  rw [Category.assoc, h]
  simp only [SSet.comp_const]

@[reassoc]
theorem rightMappingSpacePostcomposeTwistedCylinder_target :
    rightMappingSpacePostcomposeTwistedCylinder x e ≫ twistedArrowTarget X =
      snd _ _ ≫ opFunctor.map (SSet.yonedaEquiv.symm e.edge) := by
  rw [rightMappingSpacePostcomposeTwistedCylinder, Category.assoc,
    leftJoinExtensionsTwistedEvaluation_target, whiskerRight_snd_assoc]

omit [X.Quasicategory] in
@[reassoc]
private theorem rightMappingSpaceOverEdgeToSource_cone :
    rightMappingSpaceOverEdgeToSource x e ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ leftJoinExtensionsRestrict (stdSimplex.δ (1 : Fin 2)) (unitEdgeDiagram e) ≫
        eqToHom (congrArg leftJoinExtensions
          (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y))) := by
  rw [rightMappingSpaceOverEdgeToSource, restrictOverVertex, pullback.lift_fst]
  rfl

omit [X.Quasicategory] in
@[reassoc]
private theorem rightMappingSpaceOverEdgeToTarget_cone :
    rightMappingSpaceOverEdgeToTarget x e ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) (unitEdgeDiagram e) ≫
        eqToHom (congrArg leftJoinExtensions
          (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z))) := by
  rw [rightMappingSpaceOverEdgeToTarget, restrictOverVertex, pullback.lift_fst]
  rfl

omit [X.Quasicategory] in
private theorem atOppositePoint_comp {U V : SSet.{u}} (f : U ⟶ V) :
    f ≫ atOppositePoint = atOppositePoint := by
  change f ≫ stdSimplex.isTerminalObj₀.from V ≫ (stdSimplex.opIso ⦋0⦌).inv =
    stdSimplex.isTerminalObj₀.from U ≫ (stdSimplex.opIso ⦋0⦌).inv
  rw [← Category.assoc f,
    stdSimplex.isTerminalObj₀.hom_ext (f ≫ stdSimplex.isTerminalObj₀.from V)
      (stdSimplex.isTerminalObj₀.from U)]

/-- The first endpoint over the original edge is the unmodified input
mapping simplex. -/
theorem rightMappingSpacePostcomposeTwistedCylinder_atSource :
    lift (𝟙 (RMap x y))
      (atOppositePoint ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2))) ≫
        rightMappingSpacePostcomposeTwistedCylinder x e =
      rightMappingSpaceToTwistedArrowFiber x y ≫ twistedArrowFiberInclusion x y := by
  let i := stdSimplex.δ.{u} (1 : Fin 2)
  let f := unitEdgeCone x e
  have h : i ≫ unitEdgeDiagram e = SSet.const y :=
    e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y)
  have hLift :
      lift (𝟙 (RMap x y)) (atOppositePoint ≫ opFunctor.map i) ≫
          (f ▷ (Δ[1] : SSet.{u}).op) =
        f ≫ lift (𝟙 (leftJoinExtensions (unitEdgeDiagram e)))
          (atOppositePoint ≫ opFunctor.map i) := by
    rw [lift_whiskerRight, comp_lift, Category.id_comp, Category.comp_id,
      ← Category.assoc f, atOppositePoint_comp]
  rw [rightMappingSpacePostcomposeTwistedCylinder, ← Category.assoc, hLift, Category.assoc,
    leftJoinExtensionsTwistedEvaluation_at _ i h, rightMappingSpaceToTwistedArrowFiber_inclusion]
  dsimp only [f, unitEdgeCone]
  rw [Category.assoc (rightMappingSpaceOverEdgeSection x e), ← rightMappingSpaceOverEdgeToSource_cone_assoc,
    ← Category.assoc, rightMappingSpaceOverEdgeSection_comp, Category.id_comp]

/-- The last endpoint is exactly the chosen right mapping-space
postcomposition, seen in the strict twisted-arrow fiber. -/
theorem rightMappingSpacePostcomposeTwistedCylinder_atTarget :
    lift (𝟙 (RMap x y))
      (atOppositePoint ≫ opFunctor.map (stdSimplex.δ (0 : Fin 2))) ≫
        rightMappingSpacePostcomposeTwistedCylinder x e =
      rightMappingSpacePostcompose x e ≫
        rightMappingSpaceToTwistedArrowFiber x z ≫ twistedArrowFiberInclusion x z := by
  let i := stdSimplex.δ.{u} (0 : Fin 2)
  let f := unitEdgeCone x e
  have h : i ≫ unitEdgeDiagram e = SSet.const z :=
    e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)
  have hLift :
      lift (𝟙 (RMap x y)) (atOppositePoint ≫ opFunctor.map i) ≫
          (f ▷ (Δ[1] : SSet.{u}).op) =
        f ≫ lift (𝟙 (leftJoinExtensions (unitEdgeDiagram e)))
          (atOppositePoint ≫ opFunctor.map i) := by
    rw [lift_whiskerRight, comp_lift, Category.id_comp, Category.comp_id,
      ← Category.assoc f, atOppositePoint_comp]
  rw [rightMappingSpacePostcomposeTwistedCylinder, ← Category.assoc, hLift, Category.assoc,
    leftJoinExtensionsTwistedEvaluation_at _ i h, rightMappingSpaceToTwistedArrowFiber_inclusion,
    rightMappingSpacePostcompose]
  rw [Category.assoc (rightMappingSpaceOverEdgeSection x e)
    (rightMappingSpaceOverEdgeToTarget x e), rightMappingSpaceOverEdgeToTarget_cone_assoc]
  rfl

omit [X.Quasicategory] in
private theorem rightMappingConeSimplex {d : SimplexCategory}
    (v : (RMap x y).obj (op d)) :
    ((pullback.fst (leftJoinExtensionsProjection (SSet.const y : Δ[0] ⟶ X))
      (SSet.const x)).app (op d) v).right =
      (RMapEquiv (stdSimplex.obj d) x y (SSet.yonedaEquiv.symm v)).val := by
  let K := stdSimplex.obj d
  let p : Under (Δ[0] : SSet.{u}) := Under.mk (SSet.const y)
  let E := (simplicialJoinUnderRightAdjunction Δ[0]).homEquiv K p
  let g : K ⟶ (leftJoinExtensionsArrow Δ[0] ⋙ Arrow.leftFunc).obj p :=
    SSet.yonedaEquiv.symm v ≫ pullback.fst (leftJoinExtensionsProjection p.hom) (SSet.const x)
  let w := E.symm g
  have hw := simplicialJoinUnderRight_homEquiv_app_right w (op d)
    (SSet.yonedaEquiv (𝟙 K))
  rw [show E w = g from E.apply_symm_apply g, ← SSet.yonedaEquiv_comp,
    Category.id_comp, Equiv.symm_apply_apply,
    show Prod.mkHom (𝟙 K) (𝟙 (Δ[0] : SSet.{u})) = 𝟙 (K, Δ[0]) from rfl] at hw
  rw [LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id, Category.id_comp] at hw
  rw [show SSet.yonedaEquiv g =
      (pullback.fst (leftJoinExtensionsProjection p.hom) (SSet.const x)).app (op d) v by
        simp only [g, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl] at hw
  exact hw

omit [X.Quasicategory] in
private theorem rightMappingComparison_simplex {d : SimplexCategory}
    (v : (RMap x y).obj (op d)) :
    ((rightMappingSpaceToTwistedArrowFiber x y ≫ twistedArrowFiberInclusion x y).app (op d) v) =
      SSet.yonedaEquiv (stdSimplex.map (collapseTwistedOrdinal.app d) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso d.len 0).inv ≫
        (RMapEquiv (stdSimplex.obj d) x y (SSet.yonedaEquiv.symm v)).val) := by
  rw [rightMappingSpaceToTwistedArrowFiber_inclusion]
  change collapseOvercategorySimplex d _ = _
  unfold collapseOvercategorySimplex pointOvercategorySimplexMap
  congr 1
  change stdSimplex.map (collapseTwistedOrdinal.app d) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso d.len 0).inv ≫
        ((pullback.fst (leftJoinExtensionsProjection (SSet.const y : Δ[0] ⟶ X))
          (SSet.const x)).app (op d) v).right = _
  rw [rightMappingConeSimplex]

omit [X.Quasicategory] in
/-- The comparison with the full strict twisted-arrow fiber respects the
actual ambient map on every mapping simplex. -/
theorem rightMappingComparison_naturality {Y : SSet.{u}} (f : X ⟶ Y) :
    RMapMap f x y ≫
        rightMappingSpaceToTwistedArrowFiber (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) ≫
        twistedArrowFiberInclusion (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) =
      (rightMappingSpaceToTwistedArrowFiber x y ≫ twistedArrowFiberInclusion x y) ≫
        Functor.whiskerLeft twistedArrowOrdinal.op f := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro v
  change ((rightMappingSpaceToTwistedArrowFiber (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) ≫
      twistedArrowFiberInclusion (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).app (op d)
      ((RMapMap f x y).app (op d) v)) =
    f.app (op (twistedArrowOrdinal.obj d)) ((rightMappingSpaceToTwistedArrowFiber x y ≫
      twistedArrowFiberInclusion x y).app (op d) v)
  rw [rightMappingComparison_simplex, rightMappingComparison_simplex, ← SSet.yonedaEquiv_comp]
  have h : SSet.yonedaEquiv.symm ((RMapMap f x y).app (op d) v) =
      SSet.yonedaEquiv.symm v ≫ RMapMap f x y := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [h, LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
    Category.assoc, Category.assoc]

section OppositePostcomposition

variable {C : SSet.{u}} [C.Quasicategory] {s t : C _⦋0⦌} (e₀ : C.Edge s t)
variable (v : C.op _⦋0⦌)

local instance : C.op.Quasicategory := quasicategory_op

/-- The opposite postcomposition cylinder becomes a source lift in the
original twisted-arrow fibration, while keeping the other endpoint fixed. -/
def oppositePostcompositionSourceCylinder :
    RMap v (opObjEquiv.symm t) ⊗ Δ[1] ⟶ twistedArrow C :=
  (_ ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫
    rightMappingSpacePostcomposeTwistedCylinder v (opEdge e₀) ≫ (twistedArrowOppositeIso C).inv

@[reassoc]
theorem oppositePostcompositionSourceCylinder_source :
    oppositePostcompositionSourceCylinder e₀ v ≫ twistedArrowSource C =
      snd _ _ ≫ SSet.yonedaEquiv.symm e₀.edge := by
  have h : (twistedArrowOppositeIso C).inv ≫ twistedArrowSource C =
      twistedArrowTarget C.op ≫ opFunctorCompOpFunctorIso.hom.app C := by
    rw [← twistedArrowOppositeIso_target, Iso.inv_hom_id_assoc]
  simp only [oppositePostcompositionSourceCylinder, Category.assoc]
  rw [h,
    rightMappingSpacePostcomposeTwistedCylinder_target_assoc, whiskerLeft_snd_assoc]
  have he : SSet.yonedaEquiv.symm (opEdge e₀).edge = opEdgeMap (SSet.yonedaEquiv.symm e₀.edge) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, opEdge_edge]
    symm
    exact (yonedaEquiv_opEdgeMap (SSet.yonedaEquiv.symm e₀.edge)).trans
      (congrArg opObjEquiv.symm (SSet.yonedaEquiv.apply_symm_apply e₀.edge))
  rw [he, ← Category.assoc (stdSimplex.opIso ⦋1⦌).inv, ← opEdgeMap,
    opEdgeMap_opEdgeMap_hom]

@[reassoc]
theorem oppositePostcompositionSourceCylinder_target :
    oppositePostcompositionSourceCylinder e₀ v ≫ twistedArrowTarget C = SSet.const v := by
  have h : (twistedArrowOppositeIso C).inv ≫ twistedArrowTarget C =
      twistedArrowSource C.op := by
    rw [← twistedArrowOppositeIso_source, Iso.inv_hom_id_assoc]
  simp only [oppositePostcompositionSourceCylinder, Category.assoc]
  rw [h,
    rightMappingSpacePostcomposeTwistedCylinder_source, SSet.comp_const]

private theorem endpoint_whisker_opIso (W : SSet.{u}) (i : Fin 2) :
    lift (𝟙 W) (stdSimplex.isTerminalObj₀.from W ≫ stdSimplex.δ i) ≫
        (W ◁ (stdSimplex.opIso ⦋1⦌).inv) =
      lift (𝟙 W) (atOppositePoint ≫ opFunctor.map (stdSimplex.δ i.rev)) := by
  rw [lift_whiskerLeft, Category.assoc (stdSimplex.isTerminalObj₀.from W)]
  have h := opEdgeMap_endpoint (𝟙 (Δ[1] : SSet.{u})) i
  simpa only [opEdgeMap, opVertexMap, opFunctor.map_id, Category.comp_id, atOppositePoint,
    Category.assoc] using congrArg
      (fun k : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}).op ↦
        lift (𝟙 W) (stdSimplex.isTerminalObj₀.from W ≫ k)) h

/-- At the terminal point of the original source lift the input mapping
simplex has not been changed. -/
theorem oppositePostcompositionSourceCylinder_terminal :
    SSet.ι₁ ≫ oppositePostcompositionSourceCylinder e₀ v =
      rightMappingSpaceToTwistedArrowFiber v (opObjEquiv.symm t) ≫
        twistedArrowFiberInclusion v (opObjEquiv.symm t) ≫ (twistedArrowOppositeIso C).inv := by
  have hι : (SSet.ι₁ : RMap v (opObjEquiv.symm t) ⟶ _ ⊗ Δ[1]) =
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2)) := by
    rw [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have hRev : (0 : Fin 2).rev = 1 := rfl
  rw [oppositePostcompositionSourceCylinder, hι, ← Category.assoc, endpoint_whisker_opIso,
    hRev, ← Category.assoc, rightMappingSpacePostcomposeTwistedCylinder_atSource, Category.assoc]

/-- At the initial point the actual chosen right mapping-space
postcomposition is read in the opposite twisted fiber. -/
theorem oppositePostcompositionSourceCylinder_initial :
    SSet.ι₀ ≫ oppositePostcompositionSourceCylinder e₀ v =
      rightMappingSpacePostcompose v (opEdge e₀) ≫
        rightMappingSpaceToTwistedArrowFiber v (opObjEquiv.symm s) ≫
          twistedArrowFiberInclusion v (opObjEquiv.symm s) ≫ (twistedArrowOppositeIso C).inv := by
  have hι : (SSet.ι₀ : RMap v (opObjEquiv.symm t) ⟶ _ ⊗ Δ[1]) =
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2)) := by
    rw [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hRev : (1 : Fin 2).rev = 0 := rfl
  rw [oppositePostcompositionSourceCylinder, hι, ← Category.assoc, endpoint_whisker_opIso,
    hRev, ← Category.assoc, rightMappingSpacePostcomposeTwistedCylinder_atTarget,
    Category.assoc, Category.assoc]

end OppositePostcomposition

section ReflectFiber

open LeanFormalizations.Quasicategories.TwistedArrowCenteredBoundary

variable {C : SSet.{u}} (s t : C _⦋0⦌)

@[reassoc]
private theorem twistedArrowOppositeIso_inv_source :
    (twistedArrowOppositeIso C).inv ≫ twistedArrowSource C =
      twistedArrowTarget C.op ≫ opFunctorCompOpFunctorIso.hom.app C := by
  rw [← twistedArrowOppositeIso_target, Iso.inv_hom_id_assoc]

@[reassoc]
private theorem twistedArrowOppositeIso_inv_target :
    (twistedArrowOppositeIso C).inv ≫ twistedArrowTarget C = twistedArrowSource C.op := by
  rw [← twistedArrowOppositeIso_source, Iso.inv_hom_id_assoc]

/-- Reflection is an isomorphism of the actual strict fibers. -/
def twistedArrowFiberReflection :
    twistedArrowFiber (X := C.op) (opObjEquiv.symm t) (opObjEquiv.symm s) ≅
      twistedArrowFiber s t where
  hom := fiberLift s t (twistedArrowFiberInclusion _ _ ≫ (twistedArrowOppositeIso C).inv)
    (by
      rw [Category.assoc, twistedArrowOppositeIso_inv_source, ← Category.assoc,
        (endpoints (opObjEquiv.symm t) (opObjEquiv.symm s)).2, SSet.const_comp]
      rfl)
    (by
      rw [Category.assoc, twistedArrowOppositeIso_inv_target]
      exact (endpoints _ _).1)
  inv := fiberLift (opObjEquiv.symm t) (opObjEquiv.symm s)
    (twistedArrowFiberInclusion s t ≫ (twistedArrowOppositeIso C).hom)
    (by
      rw [Category.assoc, twistedArrowOppositeIso_source]
      exact (endpoints s t).2)
    (by
      apply (cancel_mono (opFunctorCompOpFunctorIso.hom.app C)).1
      rw [Category.assoc, Category.assoc, twistedArrowOppositeIso_target,
        (endpoints s t).1, SSet.const_comp]
      rfl)
  hom_inv_id := by
    apply fiber_ext
    simp only [fiberLift, twistedArrowFiberInclusion, Category.assoc, pullback.lift_fst,
      Category.id_comp]
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  inv_hom_id := by
    apply fiber_ext
    simp only [fiberLift, twistedArrowFiberInclusion, Category.assoc, pullback.lift_fst,
      Category.id_comp]
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc]
theorem twistedArrowFiberReflection_inclusion :
    (twistedArrowFiberReflection s t).hom ≫ twistedArrowFiberInclusion s t =
      twistedArrowFiberInclusion _ _ ≫ (twistedArrowOppositeIso C).inv :=
  pullback.lift_fst _ _ _

private theorem twistedReflection_naturality {D : SSet.{u}} (f : C ⟶ D) :
    Functor.whiskerLeft twistedArrowOrdinal.op (opFunctor.map f) ≫
        (twistedArrowOppositeIso D).inv =
      (twistedArrowOppositeIso C).inv ≫ Functor.whiskerLeft twistedArrowOrdinal.op f := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro v
  change opObjEquiv ((opFunctor.map f).app (op (twistedArrowOrdinal.obj d)) v) =
    f.app (op (twistedArrowOrdinal.obj d)) (opObjEquiv v)
  rw [SSet.opFunctor_map, Equiv.apply_symm_apply]

end ReflectFiber

section UnitFiber

open MorphismProperty

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
variable {L : C ⟶ D} {R : D ⟶ C} (η : AdjunctionUnitTransformation L R)
variable (z : C _⦋0⦌) (x : D _⦋0⦌)

private abbrev leftVertex : D _⦋0⦌ := L.app (op ⦋0⦌) z
private abbrev rightVertex : C _⦋0⦌ := R.app (op ⦋0⦌) x

private def oppositeMappingFiberComparison {X : SSet.{u}} (a b : X _⦋0⦌) :
    RMap (opObjEquiv.symm b : X.op _⦋0⦌) (opObjEquiv.symm a) ⟶
      twistedArrowFiber a b :=
  rightMappingSpaceToTwistedArrowFiber _ _ ≫ (twistedArrowFiberReflection a b).hom

@[reassoc]
private theorem oppositeMappingFiberComparison_inclusion {X : SSet.{u}} (a b : X _⦋0⦌) :
    oppositeMappingFiberComparison a b ≫ twistedArrowFiberInclusion a b =
      rightMappingSpaceToTwistedArrowFiber _ _ ≫ twistedArrowFiberInclusion
        (opObjEquiv.symm b : X.op _⦋0⦌) (opObjEquiv.symm a) ≫
          (twistedArrowOppositeIso X).inv := by
  rw [oppositeMappingFiberComparison, Category.assoc, twistedArrowFiberReflection_inclusion]

private theorem oppositeMappingFiberComparison_isIso_geometric {X : SSet.{u}} [X.Quasicategory]
    (a b : X _⦋0⦌) : IsIso (toKanHomotopyCategory.map (oppositeMappingFiberComparison a b)) := by
  let : X.op.Quasicategory := quasicategory_op
  have h := hasSimplicialHomotopyInverse_rightMappingSpaceToTwistedArrowFiber
    (X := X.op) (opObjEquiv.symm b) (opObjEquiv.symm a)
  have : IsIso (toKanHomotopyCategory.map
      (rightMappingSpaceToTwistedArrowFiber (X := X.op) (opObjEquiv.symm b) (opObjEquiv.symm a))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_of_homotopyInverse h)
  rw [oppositeMappingFiberComparison, Functor.map_comp]
  infer_instance

/-- The strict-fiber map obtained by a twisted-arrow lift of the actual unit
is an equivalence. The proof compares the whole lift with the cone model
for the unit's chosen mapping-space postcomposition. -/
theorem twistedArrowFiberMate_of_unit (hη : η.IsUnit)
    (f : twistedArrowFiber (L.app (op ⦋0⦌) z) x ⟶
      twistedArrowFiber z (R.app (op ⦋0⦌) x))
    (H : twistedArrowFiber (L.app (op ⦋0⦌) z) x ⊗ Δ[1] ⟶ twistedArrow C)
    (hS : H ≫ twistedArrowSource C = snd _ _ ≫ SSet.yonedaEquiv.symm (η.component z).edge)
    (hT : H ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm (R.app (op ⦋0⦌) x)))
    (h₀ : SSet.ι₀ ≫ H = f ≫ twistedArrowFiberInclusion _ _)
    (h₁ : SSet.ι₁ ≫ H = twistedArrowFiberInclusion _ _ ≫ Functor.whiskerLeft twistedArrowOrdinal.op R) :
    HasSimplicialHomotopyInverse f := by
  let a := L.app (op ⦋0⦌) z
  let b := R.app (op ⦋0⦌) x
  let u := η.component z
  let p := twistedArrowProjection C
  let q := Limits.prod.lift (SSet.yonedaEquiv.symm u.edge) (SSet.const (opObjEquiv.symm b))
  let J₀ := oppositeMappingFiberComparison a x
  let J₁ := oppositeMappingFiberComparison z b
  let Rop : RMap (opObjEquiv.symm x : D.op _⦋0⦌) (opObjEquiv.symm a) ⟶
      RMap (opObjEquiv.symm b : C.op _⦋0⦌) (opObjEquiv.symm ((L ≫ R).app (op ⦋0⦌) z)) :=
    RMapMap (opFunctor.map R) (opObjEquiv.symm x) (opObjEquiv.symm a)
  let ΔH := (J₀ ▷ Δ[1]) ≫ H
  let ΔJ := (Rop ▷ Δ[1]) ≫ oppositePostcompositionSourceCylinder u (opObjEquiv.symm b)
  have hk : (Limits.prod.lift (SSet.const z) (SSet.const (opObjEquiv.symm b)) :
      (Δ[0] : SSet.{u}) ⟶ C ⨯ C.op) = simplexFirstVertex q := by
    apply Limits.prod.hom_ext
    · simp only [Category.assoc, Limits.prod.lift_fst, q]
      rw [← stdSimplex.δ_one_eq_const, u.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    · simp only [Category.assoc, Limits.prod.lift_snd, q, SSet.comp_const]
  have hHH : ΔH ≫ p = snd _ _ ≫ q := by
    apply Limits.prod.hom_ext
    · simp only [ΔH, Category.assoc, p, twistedArrowProjection_fst, hS, q, Limits.prod.lift_fst]
      rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
    · simp only [ΔH, Category.assoc, p, twistedArrowProjection_snd, hT,
        SSet.comp_const, q, Limits.prod.lift_snd]
      rfl
  have hJJ : ΔJ ≫ p = snd _ _ ≫ q := by
    apply Limits.prod.hom_ext
    · simp only [ΔJ, Category.assoc, p, twistedArrowProjection_fst,
        oppositePostcompositionSourceCylinder_source, q, Limits.prod.lift_fst]
      rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
    · simp only [ΔJ, Category.assoc, p, twistedArrowProjection_snd,
        oppositePostcompositionSourceCylinder_target, SSet.comp_const, q, Limits.prod.lift_snd]
  have hF : SSet.ι₀ ≫ ΔH = (J₀ ≫ f) ≫ twistedArrowFiberInclusion _ _ := by
    dsimp only [ΔH]
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, h₀, Category.assoc]
  have hG : SSet.ι₀ ≫ ΔJ =
      (η.mappingSpaceComparison z x ≫ J₁) ≫ twistedArrowFiberInclusion _ _ := by
    dsimp only [ΔJ]
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc,
      oppositePostcompositionSourceCylinder_initial, Category.assoc,
      oppositeMappingFiberComparison_inclusion]
    rfl
  have hLast : SSet.ι₁ ≫ ΔH = SSet.ι₁ ≫ ΔJ := by
    dsimp only [ΔH, ΔJ]
    rw [← Category.assoc, ← Category.assoc, SSet.ι₁_comp, SSet.ι₁_comp,
      Category.assoc, Category.assoc, h₁, oppositePostcompositionSourceCylinder_terminal,
      oppositeMappingFiberComparison_inclusion_assoc]
    dsimp only [Rop]
    rw [← twistedReflection_naturality R]
    have h := (congrArg (fun m ↦ m ≫ (twistedArrowOppositeIso C).inv)
      (rightMappingComparison_naturality (opObjEquiv.symm x)
        (y := opObjEquiv.symm a) (opFunctor.map R))).symm
    simp only [Category.assoc] at h
    with_unfolding_all exact h
  have hEq := geometricHomotopy_fiber_of_cylinders p
    (rightFibrations_twistedArrowProjection C) q hk ΔH ΔJ hHH hJJ hF hG hLast
  have hInv := hη z x
  have hIso : IsIso (toKanHomotopyCategory.map (J₀ ≫ f)) := by
    rw [hEq, Functor.map_comp]
    let := hInv
    let := oppositeMappingFiberComparison_isIso_geometric z b
    infer_instance
  rw [Functor.map_comp] at hIso
  have : IsIso (toKanHomotopyCategory.map f) := by
    let := hIso
    let := oppositeMappingFiberComparison_isIso_geometric a x
    exact (isIso_comp_left_iff (toKanHomotopyCategory.map J₀) _).1 hIso
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (twistedArrowFiber a x).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_twistedArrowProjection D) _
  let : (twistedArrowFiber z b).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_twistedArrowProjection C) _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan f).1 inferInstance

end UnitFiber

end

end HigherToposTheory.WeakExponentialLimit
