module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricExponentialAdjunction
public import HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateFibers
public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndReadback
public import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateFibers
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMate
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateAssembly
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndReadback
import all HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricExponentialAdjunction
import all LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import all LeanFormalizations.Quasicategories.TwistedArrowCenteredFibers
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import LeanFormalizations.Quasicategories.LeftFibrationSmooth

/-!
# The strict-fiber transport in the fixed-target symmetric unit

The coherent interchange transports the full mapping space with its target
fixed. The geometric class of that transport is precomposition by the
actual interchange edge, using the opposite right mapping-space model.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.AdjointFunctorCategories LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private abbrev face (K : SSet.{u}) (x : coherentIso.{u} _⦋0⦌) : K ⟶ K ⊗ coherentIso :=
  lift (𝟙 K) (SSet.const x)

/-- Restrict the coherent path to the specified endpoint. -/
abbrev coherentFiberPoint {Y : SSet.{u}} (g : coherentIso.{u} ⟶ Y) (x : coherentIso.{u} _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ Y :=
  SSet.const x ≫ g

private def coherentFiberInclusion {X Y : SSet.{u}} (p : X ⟶ Y) (g : coherentIso.{u} ⟶ Y)
    (x : coherentIso.{u} _⦋0⦌) : pullback p (coherentFiberPoint g x) ⟶ pullback p g :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ SSet.const x) (by
    rw [Category.assoc, pullback.condition])

private theorem leftAnodyne_coherentFiberInclusion {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (g : coherentIso.{u} ⟶ Y) (x : coherentIso.{u} _⦋0⦌) :
    leftAnodyneExtensions (coherentFiberInclusion p g x) := by
  let i : Over.mk (coherentFiberPoint g x) ⟶ Over.mk g := Over.homMk (SSet.const x) rfl
  let j := ((Over.pullback p).map i).left
  let a := pullbackSymmetry p (coherentFiberPoint g x)
  let b := pullbackSymmetry p g
  have hj : leftAnodyneExtensions j :=
    leftAnodyne_pullback_of_rightFibrations hp i (isLeftAnodyne_iff_leftAnodyneExtensions _ |>.1
      (isLeftAnodyne_const_coherentIso x))
  have he : a.hom ≫ j ≫ b.inv = coherentFiberInclusion p g x := by
    apply pullback.hom_ext
    · simp [a, b, j, i, coherentFiberInclusion]
    · simp [a, b, j, i, coherentFiberInclusion]
  rw [← he]
  exact leftFibrations.llp.comp_mem _ _ (llp_of_isIso _ _)
    (leftFibrations.llp.comp_mem _ _ hj (llp_of_isIso _ _))

/-- An actual lift along a coherent source path compares the complete strict
endpoint fibers by an equivalence. -/
theorem hasSimplicialHomotopyInverse_of_coherentFiberTransport
    {X Y : SSet.{u}} (p : X ⟶ Y) (hp : rightFibrations p) (g : coherentIso.{u} ⟶ Y)
    {v₀ v₁ : (Δ[0] : SSet.{u}) ⟶ Y}
    (hv₀ : v₀ = coherentFiberPoint g coherentIso.x₀)
    (hv₁ : v₁ = coherentFiberPoint g coherentIso.x₁)
    (f : pullback p v₁ ⟶ pullback p v₀)
    (H : pullback p v₁ ⊗ coherentIso ⟶ X)
    (hP : H ≫ p = snd _ _ ≫ g)
    (h₀ : coherentEndpoint _ coherentIso.x₀ ≫ H = f ≫ pullback.fst _ _)
    (h₁ : coherentEndpoint _ coherentIso.x₁ ≫ H = pullback.fst _ _) :
    HasSimplicialHomotopyInverse f := by
  subst v₀
  subst v₁
  let E := pullback p (coherentFiberPoint g coherentIso.x₁)
  let L := pullback.lift H (snd E coherentIso) hP
  let j₀ := coherentFiberInclusion p g coherentIso.x₀
  let j₁ := coherentFiberInclusion p g coherentIso.x₁
  have hInit : face E coherentIso.x₀ ≫ L = f ≫ j₀ := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, L, j₀, coherentFiberInclusion, pullback.lift_fst, face, coherentEndpoint] using h₀
    · simp only [face, Category.assoc, L, j₀, coherentFiberInclusion, pullback.lift_snd,
        lift_snd, SSet.comp_const]
  have hTerm : face E coherentIso.x₁ ≫ L = j₁ := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, L, j₁, coherentFiberInclusion, pullback.lift_fst, face, coherentEndpoint] using h₁
    · simp only [face, Category.assoc, L, j₁, coherentFiberInclusion, pullback.lift_snd,
        lift_snd, SSet.comp_const]
  have he := map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
    (fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi)
    (homotopyOfCoherentCylinder L hInit hTerm)
  have : IsIso (toKanHomotopyCategory.map j₀) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyne_coherentFiberInclusion p hp g _))
  have : IsIso (toKanHomotopyCategory.map j₁) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyne_coherentFiberInclusion p hp g _))
  rw [Functor.map_comp] at he
  have hIso : IsIso (toKanHomotopyCategory.map f) :=
    (isIso_comp_right_iff _ (toKanHomotopyCategory.map j₀)).1 (he.symm ▸ inferInstance)
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : E.KanComplex := kanComplex_pullback_of_rightFibrations p hp _
  let : (pullback p (coherentFiberPoint g coherentIso.x₀)).KanComplex :=
    kanComplex_pullback_of_rightFibrations p hp _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan f).1 hIso

variable {C : SSet.{u}} [C.Quasicategory]

local notation "RMap" => LeanFormalizations.Quasicategories.rightMappingSpace

local instance : C.op.Quasicategory := quasicategory_op

/-- Compare the opposite right mapping space with the original strict
twisted-arrow fiber. -/
def oppositeStrictMappingFiberMap (s t : C _⦋0⦌) :
    RMap (opObjEquiv.symm t : C.op _⦋0⦌) (opObjEquiv.symm s) ⟶ twistedArrowFiber s t :=
  oppositeMappingFiberComparison s t

/-- Every source lift in the actual twisted-arrow fibration has the geometric
class of precomposition by its prescribed edge. -/
theorem twistedArrowFiberTransport_eq_precompose
    {s t : C _⦋0⦌} (e : C.Edge s t) (b : C _⦋0⦌)
    (f : twistedArrowFiber t b ⟶ twistedArrowFiber s b)
    (H : twistedArrowFiber t b ⊗ Δ[1] ⟶ twistedArrow C)
    (hS : H ≫ twistedArrowSource C = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge)
    (hT : H ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm b))
    (h₀ : SSet.ι₀ ≫ H = f ≫ twistedArrowFiberInclusion s b)
    (h₁ : SSet.ι₁ ≫ H = twistedArrowFiberInclusion t b) :
    toKanHomotopyCategory.map (oppositeStrictMappingFiberMap t b ≫ f) =
      toKanHomotopyCategory.map
        (rightMappingSpacePostcompose (opObjEquiv.symm b : C.op _⦋0⦌) (opEdge e) ≫
          oppositeStrictMappingFiberMap s b) := by
  unfold oppositeStrictMappingFiberMap
  let p := twistedArrowProjection C
  let q := Limits.prod.lift (SSet.yonedaEquiv.symm e.edge) (SSet.const (opObjEquiv.symm b))
  let i := oppositeMappingFiberComparison t b
  let F := (i ▷ Δ[1]) ≫ H
  let G := oppositePostcompositionSourceCylinder e (opObjEquiv.symm b)
  have hq : (Limits.prod.lift (SSet.const s) (SSet.const (opObjEquiv.symm b)) :
      (Δ[0] : SSet.{u}) ⟶ C ⨯ C.op) = simplexFirstVertex q := by
    apply Limits.prod.hom_ext
    · simp only [Category.assoc, Limits.prod.lift_fst, q]
      rw [← stdSimplex.δ_one_eq_const, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    · simp only [Category.assoc, Limits.prod.lift_snd, q, SSet.comp_const]
  have hF : F ≫ p = snd _ _ ≫ q := by
    apply Limits.prod.hom_ext
    · simp only [F, p, q, Category.assoc, twistedArrowProjection_fst, hS, Limits.prod.lift_fst,
        CartesianMonoidalCategory.whiskerRight_snd_assoc]
    · simp only [F, p, q, Category.assoc, twistedArrowProjection_snd, hT, Limits.prod.lift_snd,
        SSet.comp_const]
  have hG : G ≫ p = snd _ _ ≫ q := by
    apply Limits.prod.hom_ext
    · simp only [G, p, q, Category.assoc, twistedArrowProjection_fst,
        oppositePostcompositionSourceCylinder_source, Limits.prod.lift_fst]
    · simp only [G, p, q, Category.assoc, twistedArrowProjection_snd,
        oppositePostcompositionSourceCylinder_target, Limits.prod.lift_snd, SSet.comp_const]
  have hF₀ : SSet.ι₀ ≫ F = (i ≫ f) ≫ twistedArrowFiberInclusion s b := by
    dsimp only [F]
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, h₀, Category.assoc]
  have hG₀ : SSet.ι₀ ≫ G =
      (rightMappingSpacePostcompose (opObjEquiv.symm b : C.op _⦋0⦌) (opEdge e) ≫
        oppositeMappingFiberComparison s b) ≫ twistedArrowFiberInclusion s b := by
    dsimp only [G]
    rw [oppositePostcompositionSourceCylinder_initial, Category.assoc, oppositeMappingFiberComparison_inclusion]
  have hLast : SSet.ι₁ ≫ F = SSet.ι₁ ≫ G := by
    dsimp only [F, G]
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, h₁,
      oppositePostcompositionSourceCylinder_terminal, oppositeMappingFiberComparison_inclusion]
  exact geometricHomotopy_fiber_of_cylinders p (rightFibrations_twistedArrowProjection C)
    q hq F G hF hG hF₀ hG₀ hLast

/-- Reverse transport over a coherent source path gives an actual map of
the full strict fibers and computes as precomposition by the forward edge
of that same coherent path. -/
theorem exists_twistedFiberTransport_of_coherentPath (d : coherentIso.{u} ⟶ C)
    (b : C _⦋0⦌) :
    let s := d.app (op ⦋0⦌) coherentIso.x₀
    let t := d.app (op ⦋0⦌) coherentIso.x₁
    let e := coherentIso.hom.map d
    ∃ f : twistedArrowFiber t b ⟶ twistedArrowFiber s b,
      HasSimplicialHomotopyInverse f ∧
      toKanHomotopyCategory.map (oppositeStrictMappingFiberMap t b ≫ f) =
        toKanHomotopyCategory.map
          (rightMappingSpacePostcompose (opObjEquiv.symm b : C.op _⦋0⦌) (opEdge e) ≫
            oppositeStrictMappingFiberMap s b) := by
  let s := d.app (op ⦋0⦌) coherentIso.x₀
  let t := d.app (op ⦋0⦌) coherentIso.x₁
  let e := coherentIso.hom.map d
  let p := twistedArrowProjection C
  let q := Limits.prod.lift d (SSet.const (opObjEquiv.symm b))
  let A := twistedArrowFiber t b
  let F (w : C _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ C ⨯ C.op :=
    Limits.prod.lift (SSet.const w) (SSet.const (opObjEquiv.symm b))
  have hq (w : coherentIso.{u} _⦋0⦌) : coherentFiberPoint q w = F (d.app (op ⦋0⦌) w) := by
    apply Limits.prod.hom_ext
    · change (SSet.const w ≫ q) ≫ Limits.prod.fst = _
      dsimp only [q, F]
      rw [Category.assoc, Limits.prod.lift_fst, SSet.const_comp, Limits.prod.lift_fst]
    · change (SSet.const w ≫ q) ≫ Limits.prod.snd = _
      dsimp only [q, F]
      rw [Category.assoc, Limits.prod.lift_snd, SSet.comp_const, Limits.prod.lift_snd]
  have hR (w : coherentIso.{u} _⦋0⦌) :
      coherentEndpoint A w ≫ snd A coherentIso ≫ q =
        stdSimplex.isTerminalObj₀.from A ≫ F (d.app (op ⦋0⦌) w) := by
    have hConst : (SSet.const (X := A) w) =
        stdSimplex.isTerminalObj₀.from A ≫ (SSet.const (X := Δ[0]) w) := (SSet.comp_const _ _).symm
    rw [← Category.assoc, coherentEndpoint, lift_snd, hConst, Category.assoc]
    exact congrArg (stdSimplex.isTerminalObj₀.from A ≫ ·) (hq w)
  have hp : rightFibrations p := rightFibrations_twistedArrowProjection C
  let sq : CommSq (twistedArrowFiberInclusion t b) (coherentEndpoint A coherentIso.x₁)
      p (snd A coherentIso ≫ q) := ⟨by
    change pullback.fst p (F t) ≫ p = _
    rw [pullback.condition, hR]
    exact congrArg (· ≫ F t) (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have hl := rightAnodyneExtensions_coherentEndpoint A coherentIso.x₁ p hp
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  let H := l.l
  have hP : H ≫ p = snd A coherentIso ≫ q := l.fac_right
  have hEnd : coherentEndpoint A coherentIso.x₁ ≫ H = twistedArrowFiberInclusion t b := l.fac_left
  have hStartP : (coherentEndpoint A coherentIso.x₀ ≫ H) ≫ p =
      stdSimplex.isTerminalObj₀.from A ≫ F s := by
    rw [Category.assoc, hP, hR]
  let f : A ⟶ twistedArrowFiber s b :=
    pullback.lift (coherentEndpoint A coherentIso.x₀ ≫ H) (stdSimplex.isTerminalObj₀.from A) hStartP
  have hStart : f ≫ twistedArrowFiberInclusion s b = coherentEndpoint A coherentIso.x₀ ≫ H :=
    pullback.lift_fst _ _ _
  refine ⟨f, hasSimplicialHomotopyInverse_of_coherentFiberTransport p hp q
    (hq coherentIso.x₀).symm (hq coherentIso.x₁).symm f H hP hStart.symm hEnd, ?_⟩
  let δ : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let J := (A ◁ δ) ≫ H
  have hJ : J ≫ p = snd A Δ[1] ≫ δ ≫ q := by
    dsimp only [J]
    rw [Category.assoc, hP, whiskerLeft_snd_assoc]
  have hJS : J ≫ twistedArrowSource C = snd A Δ[1] ≫ SSet.yonedaEquiv.symm e.edge := by
    rw [← twistedArrowProjection_fst, ← Category.assoc, hJ, Category.assoc, Category.assoc,
      Limits.prod.lift_fst]
    exact congrArg (snd A Δ[1] ≫ ·) (SSet.yonedaEquiv_symm_comp coherentIso.hom.edge d)
  have hJT : J ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm b) := by
    rw [← twistedArrowProjection_snd, ← Category.assoc, hJ, Category.assoc, Category.assoc,
      Limits.prod.lift_snd, SSet.comp_const, SSet.comp_const]
  let h := homotopyOfCoherentCylinder H hStart.symm hEnd
  exact twistedArrowFiberTransport_eq_precompose e b f J hJS hJT h.h₀ h.h₁

/-- The supplied interchange restricted to the given pair, before reading its
forward edge. -/
def CartesianProductInterchange.pathAt {mul : C ⊗ C ⟶ C} (c : CartesianProductInterchange mul)
    (a b : C _⦋0⦌) : coherentIso.{u} ⟶ C :=
  lift (SSet.const (a, b)) (𝟙 coherentIso) ≫ c.hom

omit [C.Quasicategory] in
private theorem CartesianProductInterchange.pathAt_restrict {mul : C ⊗ C ⟶ C}
    (c : CartesianProductInterchange mul) (a b : C _⦋0⦌) (w : coherentIso.{u} _⦋0⦌) :
    (SSet.const w : Δ[0] ⟶ coherentIso) ≫ c.pathAt a b =
      (SSet.const (a, b) : Δ[0] ⟶ C ⊗ C) ≫ coherentEndpoint _ w ≫ c.hom := by
  unfold CartesianProductInterchange.pathAt
  rw [← Category.assoc, ← Category.assoc]
  congr 1

omit [C.Quasicategory] in
theorem CartesianProductInterchange.pathAt_source {mul : C ⊗ C ⟶ C}
    (c : CartesianProductInterchange mul) (a b : C _⦋0⦌) :
    (c.pathAt a b).app (op ⦋0⦌) coherentIso.x₀ = mul.app (op ⦋0⦌) (a, b) := by
  have h := c.pathAt_restrict a b coherentIso.x₀
  have h₀ : coherentEndpoint (C ⊗ C) coherentIso.x₀ ≫ c.hom = mul := c.source
  rw [h₀] at h
  simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using
    congrArg SSet.yonedaEquiv h

omit [C.Quasicategory] in
theorem CartesianProductInterchange.pathAt_target {mul : C ⊗ C ⟶ C}
    (c : CartesianProductInterchange mul) (a b : C _⦋0⦌) :
    (c.pathAt a b).app (op ⦋0⦌) coherentIso.x₁ = mul.app (op ⦋0⦌) (b, a) := by
  have h := c.pathAt_restrict a b coherentIso.x₁
  have h₁ : coherentEndpoint (C ⊗ C) coherentIso.x₁ ≫ c.hom = (β_ C C).hom ≫ mul := c.target
  have hβ : (β_ C C).hom.app (op ⦋0⦌) (a, b) = (b, a) := by
    apply Prod.ext
    · exact congrArg (fun (m : C ⊗ C ⟶ C) ↦ m.app (op ⦋0⦌) (a, b)) (braiding_hom_fst C C)
    · exact congrArg (fun (m : C ⊗ C ⟶ C) ↦ m.app (op ⦋0⦌) (a, b)) (braiding_hom_snd C C)
  rw [h₁] at h
  simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, NatTrans.comp_app,
    ConcreteCategory.comp_apply, hβ] using congrArg SSet.yonedaEquiv h

/-- In arbitrary ambient quasicategories the chosen interchange acts on the
literal fixed-target mapping fibers by the actual coherent edge. -/
theorem CartesianProductInterchange.exists_strictFiberPrecompose {mul : C ⊗ C ⟶ C}
    (c : CartesianProductInterchange mul) (a b x : C _⦋0⦌) :
    let d := c.pathAt a b
    let s := d.app (op ⦋0⦌) coherentIso.x₀
    let t := d.app (op ⦋0⦌) coherentIso.x₁
    ∃ f : twistedArrowFiber t x ⟶ twistedArrowFiber s x,
      HasSimplicialHomotopyInverse f ∧
      toKanHomotopyCategory.map (oppositeStrictMappingFiberMap t x ≫ f) =
        toKanHomotopyCategory.map
          (rightMappingSpacePostcompose (opObjEquiv.symm x : C.op _⦋0⦌)
              (opEdge (coherentIso.hom.map d)) ≫ oppositeStrictMappingFiberMap s x) :=
  exists_twistedFiberTransport_of_coherentPath (c.pathAt a b) x

section ChosenUnit

open scoped Simplicial

local notation "RMapMap" => LeanFormalizations.Quasicategories.rightMappingSpaceMap

variable {D : SSet.{u}} {L : C ⟶ D} {R : D ⟶ C}

/-- The strict twisted-arrow comparison of any prescribed unit cylinder is
the actual mapping-space comparison of that unit. -/
theorem twistedArrowFiberUnitMate_eq_mappingSpaceComparison
    (η : AdjunctionUnitTransformation L R) (a : C _⦋0⦌) (b : D _⦋0⦌)
    (f : twistedArrowFiber (L.app (op ⦋0⦌) a) b ⟶ twistedArrowFiber a (R.app (op ⦋0⦌) b))
    (H : twistedArrowFiber (L.app (op ⦋0⦌) a) b ⊗ Δ[1] ⟶ twistedArrow C)
    (hS : H ≫ twistedArrowSource C = snd _ _ ≫ SSet.yonedaEquiv.symm (η.component a).edge)
    (hT : H ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm (R.app (op ⦋0⦌) b)))
    (h₀ : SSet.ι₀ ≫ H = f ≫ twistedArrowFiberInclusion _ _)
    (h₁ : SSet.ι₁ ≫ H = twistedArrowFiberInclusion _ _ ≫
      Functor.whiskerLeft twistedArrowOrdinal.op R) :
    toKanHomotopyCategory.map (oppositeStrictMappingFiberMap (L.app (op ⦋0⦌) a) b ≫ f) =
      toKanHomotopyCategory.map
        (η.mappingSpaceComparison a b ≫ oppositeStrictMappingFiberMap a (R.app (op ⦋0⦌) b)) := by
  unfold oppositeStrictMappingFiberMap
  let a₁ := L.app (op ⦋0⦌) a
  let b₁ := R.app (op ⦋0⦌) b
  let e := η.component a
  let p := twistedArrowProjection C
  let q := Limits.prod.lift (SSet.yonedaEquiv.symm e.edge) (SSet.const (opObjEquiv.symm b₁))
  let i := oppositeMappingFiberComparison a₁ b
  let Rop : RMap (opObjEquiv.symm b : D.op _⦋0⦌) (opObjEquiv.symm a₁) ⟶
      RMap (opObjEquiv.symm b₁ : C.op _⦋0⦌) (opObjEquiv.symm ((L ≫ R).app (op ⦋0⦌) a)) :=
    RMapMap (opFunctor.map R) (opObjEquiv.symm b) (opObjEquiv.symm a₁)
  let F := (i ▷ Δ[1]) ≫ H
  let G := (Rop ▷ Δ[1]) ≫ oppositePostcompositionSourceCylinder e (opObjEquiv.symm b₁)
  have hk : (Limits.prod.lift (SSet.const a) (SSet.const (opObjEquiv.symm b₁)) :
      (Δ[0] : SSet.{u}) ⟶ C ⨯ C.op) = simplexFirstVertex q := by
    apply Limits.prod.hom_ext
    · simp only [Category.assoc, Limits.prod.lift_fst, q]
      rw [← stdSimplex.δ_one_eq_const, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    · simp only [Category.assoc, Limits.prod.lift_snd, q, SSet.comp_const]
  have hF : F ≫ p = snd _ _ ≫ q := by
    apply Limits.prod.hom_ext
    · simp only [F, p, q, Category.assoc, twistedArrowProjection_fst, hS, Limits.prod.lift_fst]
      rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
    · simp only [F, p, q, Category.assoc, twistedArrowProjection_snd, hT, Limits.prod.lift_snd,
        SSet.comp_const]
      rfl
  have hG : G ≫ p = snd _ _ ≫ q := by
    apply Limits.prod.hom_ext
    · simp only [G, p, q, Category.assoc, twistedArrowProjection_fst,
        oppositePostcompositionSourceCylinder_source, Limits.prod.lift_fst,
        CartesianMonoidalCategory.whiskerRight_snd_assoc]
    · simp only [G, p, q, Category.assoc, twistedArrowProjection_snd,
        oppositePostcompositionSourceCylinder_target, Limits.prod.lift_snd, SSet.comp_const]
  have hF₀ : SSet.ι₀ ≫ F = (i ≫ f) ≫ twistedArrowFiberInclusion _ _ := by
    dsimp only [F]
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, h₀, Category.assoc]
  have hG₀ : SSet.ι₀ ≫ G =
      (η.mappingSpaceComparison a b ≫ oppositeMappingFiberComparison a b₁) ≫
        twistedArrowFiberInclusion _ _ := by
    dsimp only [G]
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc,
      oppositePostcompositionSourceCylinder_initial, Category.assoc,
      oppositeMappingFiberComparison_inclusion]
    rfl
  have hLast : SSet.ι₁ ≫ F = SSet.ι₁ ≫ G := by
    dsimp only [F, G]
    rw [← Category.assoc, ← Category.assoc, SSet.ι₁_comp, SSet.ι₁_comp,
      Category.assoc, Category.assoc, h₁, oppositePostcompositionSourceCylinder_terminal,
      oppositeMappingFiberComparison_inclusion_assoc]
    dsimp only [Rop]
    rw [← twistedReflection_naturality R]
    have h := (congrArg (fun m ↦ m ≫ (twistedArrowOppositeIso C).inv)
      (rightMappingComparison_naturality (opObjEquiv.symm b)
        (y := opObjEquiv.symm a₁) (opFunctor.map R))).symm
    simp only [Category.assoc] at h
    with_unfolding_all exact h
  exact geometricHomotopy_fiber_of_cylinders p (rightFibrations_twistedArrowProjection C)
    q hk F G hF hG hF₀ hG₀ hLast

/-- The actual full strict-fiber map and the chosen unit comparison detect
one another's equivalence at every pair of vertices. -/
theorem twistedArrowFiberUnitMate_equivalence_iff [D.Quasicategory]
    (η : AdjunctionUnitTransformation L R) (a : C _⦋0⦌) (b : D _⦋0⦌)
    (f : twistedArrowFiber (L.app (op ⦋0⦌) a) b ⟶ twistedArrowFiber a (R.app (op ⦋0⦌) b))
    (H : twistedArrowFiber (L.app (op ⦋0⦌) a) b ⊗ Δ[1] ⟶ twistedArrow C)
    (hS : H ≫ twistedArrowSource C = snd _ _ ≫ SSet.yonedaEquiv.symm (η.component a).edge)
    (hT : H ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm (R.app (op ⦋0⦌) b)))
    (h₀ : SSet.ι₀ ≫ H = f ≫ twistedArrowFiberInclusion _ _)
    (h₁ : SSet.ι₁ ≫ H = twistedArrowFiberInclusion _ _ ≫
      Functor.whiskerLeft twistedArrowOrdinal.op R) :
    HasSimplicialHomotopyInverse f ↔ IsIso (toKanHomotopyCategory.map (η.mappingSpaceComparison a b)) := by
  let i := oppositeStrictMappingFiberMap (L.app (op ⦋0⦌) a) b
  let j := oppositeStrictMappingFiberMap a (R.app (op ⦋0⦌) b)
  have : IsIso (toKanHomotopyCategory.map i) :=
    oppositeMappingFiberComparison_isIso_geometric _ _
  have : IsIso (toKanHomotopyCategory.map j) :=
    oppositeMappingFiberComparison_isIso_geometric _ _
  have hEq := twistedArrowFiberUnitMate_eq_mappingSpaceComparison η a b f H hS hT h₀ h₁
  rw [Functor.map_comp, Functor.map_comp] at hEq
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (twistedArrowFiber (L.app (op ⦋0⦌) a) b).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_twistedArrowProjection D) _
  let : (twistedArrowFiber a (R.app (op ⦋0⦌) b)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_twistedArrowProjection C) _
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan f, ← isIso_comp_left_iff (toKanHomotopyCategory.map i),
    hEq, isIso_comp_right_iff _ (toKanHomotopyCategory.map j)]

end ChosenUnit

section UnitReadback

open AugmentedSimplexCategory MonoidalClosed

private abbrev intervalAppend {d : SimplexCategory} (f : d ⟶ ⦋1⦌) : suffixPointOrdinal.obj d ⟶ ⦋1⦌ :=
  tensorHomOf f (𝟙 ⦋0⦌) ≫ SimplexCategory.σ (1 : Fin 2)

private def terminalTwistedInterval : (Δ[1] : SSet.{u}) ⟶ twistedArrow Δ[1] where
  app d := ↾fun a ↦ stdSimplex.objEquiv.symm
    (collapseTwistedOrdinal.app d.unop ≫ intervalAppend (stdSimplex.objEquiv a))
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro a
    change stdSimplex.objEquiv.symm
        (collapseTwistedOrdinal.app e.unop ≫ intervalAppend (f.unop ≫ stdSimplex.objEquiv a)) =
      stdSimplex.objEquiv.symm
        (twistedArrowOrdinal.map f.unop ≫ collapseTwistedOrdinal.app d.unop ≫
          intervalAppend (stdSimplex.objEquiv a))
    congr 1
    rw [← Category.assoc (twistedArrowOrdinal.map f.unop), collapseTwistedOrdinal.naturality]
    simp only [intervalAppend, Category.assoc]
    have he : suffixPointOrdinal.map f.unop ≫ tensorHomOf (stdSimplex.objEquiv a) (𝟙 ⦋0⦌) =
        tensorHomOf (f.unop ≫ stdSimplex.objEquiv a) (𝟙 ⦋0⦌) := by
      change tensorHomOf f.unop (𝟙 ⦋0⦌) ≫ tensorHomOf (stdSimplex.objEquiv a) (𝟙 ⦋0⦌) = _
      rw [tensorHomOf_comp, Category.id_comp]
    rw [← Category.assoc (suffixPointOrdinal.map f.unop), he]

private theorem terminalTwistedInterval_source :
    terminalTwistedInterval ≫ twistedArrowSource Δ[1] = 𝟙 _ := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro a
  change stdSimplex.objEquiv.symm
    (inl' d d ≫ collapseTwistedOrdinal.app d ≫ intervalAppend (stdSimplex.objEquiv a)) = a
  apply stdSimplex.objEquiv.injective
  rw [Equiv.apply_symm_apply]
  simp only [collapseTwistedOrdinal, intervalAppend]
  rw [← Category.assoc (inl' d d), inl_comp_tensorHomOf, Category.id_comp,
    ← Category.assoc (inl' d ⦋0⦌), inl_comp_tensorHomOf]
  rw [Category.assoc, show inl' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ by decide,
    Category.comp_id]

private abbrev intervalLast : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private theorem terminalTwistedInterval_target :
    terminalTwistedInterval ≫ twistedArrowTarget Δ[1] = SSet.const (opObjEquiv.symm intervalLast) := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro a
  apply opObjEquiv.injective
  change stdSimplex.objEquiv.symm
      (inr' d d ≫ collapseTwistedOrdinal.app d ≫ intervalAppend (stdSimplex.objEquiv a)) =
    stdSimplex.objEquiv.symm ((SimplexCategory.const d ⦋0⦌ 0) ≫ SimplexCategory.δ (0 : Fin 2))
  congr 1
  simp only [collapseTwistedOrdinal, intervalAppend, collapseToPoint]
  rw [← Category.assoc (inr' d d), inr_comp_tensorHomOf, Category.assoc, ← Category.assoc (inr' d ⦋0⦌),
    inr_comp_tensorHomOf, Category.id_comp]
  rw [show inr' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) by decide]

private theorem terminalTwistedInterval_initial :
    stdSimplex.δ (1 : Fin 2) ≫ terminalTwistedInterval =
      SSet.const (SSet.yonedaEquiv (X := (Δ[1] : SSet.{u})) (n := ⦋1⦌) (𝟙 _)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
  change stdSimplex.objEquiv.symm
    (collapseTwistedOrdinal.app ⦋0⦌ ≫ intervalAppend (SimplexCategory.δ (1 : Fin 2))) =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  congr 1
  decide

private theorem terminalTwistedInterval_terminal :
    stdSimplex.δ (0 : Fin 2) ≫ terminalTwistedInterval.{u} =
      SSet.const (SSet.Edge.id intervalLast.{u}).edge := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
  rw [SSet.Edge.id_edge]
  change stdSimplex.objEquiv.symm
    (collapseTwistedOrdinal.app ⦋0⦌ ≫ intervalAppend (SimplexCategory.δ (0 : Fin 2))) =
      (Δ[1] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op intervalLast
  rw [stdSimplex.map_apply]
  have h : stdSimplex.objEquiv (intervalLast : (Δ[1] : SSet.{u}) _⦋0⦌) =
      SimplexCategory.δ (0 : Fin 2) := by
    apply stdSimplex.objEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    have h := congrArg SSet.yonedaEquiv (stdSimplex.δ_zero_eq_const.{u})
    exact (h.trans (SSet.yonedaEquiv_const _)).symm
  rw [h]
  congr 1
  decide


private abbrev intervalFirst : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

variable {L : C ⟶ C} {R : C ⟶ C}

/-- Apply the unit homotopy on the literal twisted-arrow index using the
forward interval edge in the second variable. -/
def twistedUnitEvaluation (η : AdjunctionUnitTransformation L R) : twistedArrow C ⟶ twistedArrow C :=
  lift (𝟙 _) (SSet.const (SSet.yonedaEquiv (X := (Δ[1] : SSet.{u})) (n := ⦋1⦌) (𝟙 _))) ≫
    twistedPair C Δ[1] ≫ twistedMap η.h

private theorem terminalTag_at₀ (U : SSet.{u}) :
    (SSet.ι₀ : U ⟶ U ⊗ Δ[1]) ≫ snd U Δ[1] ≫ terminalTwistedInterval =
      SSet.const (SSet.yonedaEquiv (X := (Δ[1] : SSet.{u})) (n := ⦋1⦌) (𝟙 _)) := by
  rw [← Category.assoc, SSet.ι₀_snd]
  have h := congrArg (stdSimplex.isTerminalObj₀.from U ≫ ·) terminalTwistedInterval_initial
  rw [stdSimplex.δ_one_eq_const, ← Category.assoc, SSet.comp_const, SSet.comp_const] at h
  exact h

private theorem terminalTag_at₁ (U : SSet.{u}) :
    (SSet.ι₁ : U ⟶ U ⊗ Δ[1]) ≫ snd U Δ[1] ≫ terminalTwistedInterval =
      SSet.const (SSet.Edge.id intervalLast).edge := by
  rw [← Category.assoc, SSet.ι₁_snd]
  have h := congrArg (stdSimplex.isTerminalObj₀.from U ≫ ·) terminalTwistedInterval_terminal
  rw [stdSimplex.δ_zero_eq_const, ← Category.assoc, SSet.comp_const, SSet.comp_const] at h
  exact h

omit [C.Quasicategory] in
/-- On a full strict twisted-arrow fiber the unit's end evaluation is the
initial face of a cylinder with the actual unit source and the actual
composite functor on its terminal face. -/
theorem twistedUnitEvaluation_cylinder (η : AdjunctionUnitTransformation L R) (a b : C _⦋0⦌) :
    let U := twistedArrowFiber a b
    ∃ H : U ⊗ Δ[1] ⟶ twistedArrow C,
      SSet.ι₀ ≫ H = twistedArrowFiberInclusion a b ≫ twistedUnitEvaluation η ∧
      SSet.ι₁ ≫ H = twistedArrowFiberInclusion a b ≫ Functor.whiskerLeft twistedArrowOrdinal.op (L ≫ R) ∧
      H ≫ twistedArrowSource C = snd _ _ ≫ SSet.yonedaEquiv.symm (η.component a).edge ∧
      H ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm ((L ≫ R).app (op ⦋0⦌) b)) := by
  let U := twistedArrowFiber a b
  let k := twistedArrowFiberInclusion a b
  let p := lift (fst U Δ[1] ≫ k) (snd U Δ[1] ≫ terminalTwistedInterval) ≫ twistedPair C Δ[1]
  let H := p ≫ twistedMap η.h
  have hkS : k ≫ twistedArrowSource C = SSet.const a := (TwistedArrowCenteredBoundary.endpoints a b).1
  have hkT : k ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm b) := (TwistedArrowCenteredBoundary.endpoints a b).2
  have h₀ : SSet.ι₀ ≫ H = k ≫ twistedUnitEvaluation η := by
    unfold twistedUnitEvaluation
    dsimp only [H, p]
    rw [← Category.assoc, ← Category.assoc, comp_lift, SSet.ι₀_fst_assoc, terminalTag_at₀]
    have hl : k ≫ lift (𝟙 (twistedArrow C)) (SSet.const (Y := twistedArrow Δ[1])
        (SSet.yonedaEquiv (X := (Δ[1] : SSet.{u})) (n := ⦋1⦌) (𝟙 _))) =
      lift k (SSet.const (Y := twistedArrow Δ[1]) (SSet.yonedaEquiv (X := (Δ[1] : SSet.{u})) (n := ⦋1⦌) (𝟙 _))) := by
      rw [comp_lift, Category.comp_id, SSet.comp_const]
    simp only [Category.assoc]
    rw [reassoc_of% hl]
  have h₁ : SSet.ι₁ ≫ H = k ≫ twistedMap (L ≫ R) := by
    dsimp only [H, p]
    rw [← Category.assoc, ← Category.assoc, comp_lift, SSet.ι₁_fst_assoc, terminalTag_at₁]
    have hp := twistedMap_atConstPoint (B := C) intervalLast k
    have hc : stdSimplex.isTerminalObj₀.from U ≫
        OrderedEvaluationParameters.identityParameter intervalLast =
      SSet.const (SSet.Edge.id intervalLast).edge := rfl
    rw [hc] at hp
    rw [← hp, Category.assoc]
    change k ≫ twistedMap (atPoint C (SSet.const intervalLast)) ≫ twistedMap η.h = _
    rw [← twistedMap_comp]
    congr 1
    exact congrArg twistedMap η.h₁
  have hS : H ≫ twistedArrowSource C = snd U Δ[1] ≫ SSet.yonedaEquiv.symm (η.component a).edge := by
    dsimp only [H, p]
    simp only [Category.assoc, twistedMap_source, twistedPair_source_assoc,
      terminalTwistedInterval_source, Category.comp_id]
    rw [hkS, SSet.comp_const, η.component_yoneda,
      IntervalCorrespondence.intervalEdge, ← Category.assoc (snd U Δ[1]), comp_lift,
      Category.comp_id, SSet.comp_const]
  let j := CartesianMonoidalCategory.prodComparison opFunctor C (Δ[1] : SSet.{u})
  have hpc : p ≫ twistedArrowTarget (C ⊗ Δ[1]) ≫ j =
      lift (SSet.const (opObjEquiv.symm b)) (SSet.const (opObjEquiv.symm intervalLast)) := by
    dsimp only [p, j]
    simp only [Category.assoc, twistedPair_target, terminalTwistedInterval_target, SSet.comp_const]
    rw [hkT, SSet.comp_const]
  have hT' : p ≫ twistedArrowTarget (C ⊗ Δ[1]) =
      fst U Δ[1] ≫ SSet.ι₁ ≫ p ≫ twistedArrowTarget (C ⊗ Δ[1]) := by
    apply (cancel_mono j).1
    simp only [Category.assoc, hpc]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc, lift_fst, lift_snd, SSet.comp_const]
  have hT : H ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm ((L ≫ R).app (op ⦋0⦌) b)) := by
    have he : H ≫ twistedArrowTarget C = fst U Δ[1] ≫ SSet.ι₁ ≫ H ≫ twistedArrowTarget C := by
      dsimp only [H]
      simp only [Category.assoc, twistedMap_target]
      simpa only [Category.assoc] using congrArg (· ≫ opFunctor.map η.h) hT'
    rw [he, reassoc_of% h₁]
    simp only [twistedMap_target, reassoc_of% hkT, SSet.comp_const, SSet.const_comp,
      SSet.opFunctor_map, opObjEquiv.apply_symm_apply]
  exact ⟨H, h₀, h₁, hS, hT⟩


/-- Remove the terminal simplex parameter of a point of the mapping end
to recover the original lifted diagram over the indexing simplicial set. -/
def mappingEndDiagram {B W : SSet.{u}} {F : B ⟶ W} {G : B ⟶ W.op}
    (s : (Δ[0] : SSet.{u}) ⟶ MappingEnd F G) : B ⟶ twistedArrow W :=
  lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫
    (sectionSpaceHomEquiv (twistedArrowProjection W) (Limits.prod.lift F G) Δ[0] s).val

/-- A homotopy of points of the end compares the whole lifted diagrams
over their original endpoint labels. -/
theorem mappingEndDiagram_homotopy {B W : SSet.{u}} {F : B ⟶ W} {G : B ⟶ W.op}
    {s t : (Δ[0] : SSet.{u}) ⟶ MappingEnd F G} (h : SSet.Homotopy s t) :
    ∃ H : SSet.Homotopy (mappingEndDiagram s) (mappingEndDiagram t),
      H.h ≫ twistedArrowProjection W = fst B Δ[1] ≫ Limits.prod.lift F G := by
  let p := twistedArrowProjection W
  let q := Limits.prod.lift F G
  let g := pointInterval ≫ h.h
  let H := (sectionSpaceHomEquiv p q Δ[1] g).val
  have hFace (i : Fin 2) :
      IntervalCorrespondence.intervalFace B i.rev ≫ H =
        mappingEndDiagram (stdSimplex.δ i ≫ g) := by
    unfold mappingEndDiagram
    rw [sectionSpaceHomEquiv_comp_parameter, ← Category.assoc,
      whisker_face, ← Category.assoc, lift_fst, Category.id_comp]
  have h₀ : SSet.ι₀ ≫ H = mappingEndDiagram s := by
    have hu : stdSimplex.δ (1 : Fin 2) ≫ g = s := by
      dsimp only [g]
      rw [← Category.assoc, pointInterval_face₀]
      exact h.h₀
    exact (hFace 1).trans (congrArg mappingEndDiagram hu)
  have h₁ : SSet.ι₁ ≫ H = mappingEndDiagram t := by
    have hu : stdSimplex.δ (0 : Fin 2) ≫ g = t := by
      dsimp only [g]
      rw [← Category.assoc, pointInterval_face₁]
      exact h.h₁
    exact (hFace 0).trans (congrArg mappingEndDiagram hu)
  exact ⟨homotopy_fromCylinder H h₀ h₁, (sectionSpaceHomEquiv p q Δ[1] g).property⟩

omit [C.Quasicategory] in
/-- On the canonical map from the right mapping space, the entire end diagram
is the actual twisted evaluation of the natural transformation. -/
theorem mappingEndDiagram_rightTransformationsToEnd
    (s : (Δ[0] : SSet.{u}) ⟶ RightTransformations (𝟙 C) (L ≫ R))
    (η : AdjunctionUnitTransformation L R)
    (hη : η.h = uncurry (SSet.yonedaEquiv.symm
      ((rightMappingSpaceVertexEquiv (diagramVertex (𝟙 C)) (diagramVertex (L ≫ R)))
        (SSet.yonedaEquiv s)).edge)) :
    mappingEndDiagram (s ≫ rightTransformationsToEnd (𝟙 C) (L ≫ R)) =
      twistedUnitEvaluation η := by
  let e := (rightMappingSpaceVertexEquiv (diagramVertex (𝟙 C)) (diagramVertex (L ≫ R)))
    (SSet.yonedaEquiv s)
  let f := SSet.yonedaEquiv.symm e.edge
  let v : twistedArrow C ⟶ twistedArrow (Δ[1] : SSet.{u}) :=
    SSet.const (SSet.yonedaEquiv (X := (Δ[1] : SSet.{u})) (n := ⦋1⦌) (𝟙 _))
  have hs : s ≫ transformationArrows (𝟙 C) (L ≫ R) = SSet.const e.edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact rightMappingSpaceToTwistedArrowFiber_vertex _ _ _
  have hv : v ≫ twistedMap f = SSet.const e.edge := by
    dsimp only [v]
    rw [SSet.const_comp]
    congr 1
    change f.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = _
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, show f = SSet.yonedaEquiv.symm e.edge from rfl,
      Equiv.apply_symm_apply]
  have hPair : lift (𝟙 _) v ≫ twistedPair C Δ[1] ≫ twistedMap (C ◁ f) =
      lift (𝟙 _) (v ≫ twistedMap f) ≫ twistedPair C ((ihom C).obj C) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro _
    rfl
  have hTw : twistedMap η.h = twistedMap (C ◁ f) ≫ twistedMap ((ihom.ev C).app C) := by
    rw [hη, uncurry_eq, twistedMap_comp]
  have hEval : mappingEndDiagram (s ≫ rightTransformationsToEnd (𝟙 C) (L ≫ R)) =
      lift (𝟙 _) (SSet.const e.edge) ≫ twistedPair C ((ihom C).obj C) ≫
        twistedMap ((ihom.ev C).app C) := by
    rw [mappingEndDiagram, rightTransformationEndFamily_of_test, rightTransformationEndFamily]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    rw [lift_whiskerLeft]
    have hLift : lift (𝟙 (twistedArrow C)) (stdSimplex.isTerminalObj₀.from _ ≫ s) ≫
        lift (fst _ _) (snd _ _ ≫ transformationArrows (𝟙 C) (L ≫ R)) =
        lift (𝟙 (twistedArrow C)) (SSet.const e.edge) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst]
      · simp only [Category.assoc, lift_snd]
        rw [← Category.assoc, lift_snd, Category.assoc, hs, SSet.comp_const]
    rw [hLift, Category.assoc]
    rfl
  rw [hEval, twistedUnitEvaluation, hTw]
  change _ = lift (𝟙 (twistedArrow C)) v ≫ twistedPair C Δ[1] ≫
    twistedMap (C ◁ f) ≫ twistedMap ((ihom.ev C).app C)
  rw [reassoc_of% hPair, hv]

end UnitReadback

section OppositeFamily

open MonoidalClosed

/-- The opposite of the original right family, with its original parameter
now covariant and its argument in the opposite quasicategory. -/
def opposedRightFamily (r : C ⟶ (FunRight C C : SSet).op) : C.op ⊗ C ⟶ C.op :=
  (C.op ◁ opFunctorCompOpFunctorIso.inv.app C) ≫
    inv (CartesianMonoidalCategory.prodComparison opFunctor C C.op) ≫
    opFunctor.map (rightFamily r)

omit [C.Quasicategory] in
/-- At a point the covariant opposite family is the opposite of the exact
right adjoint in the original paired family. -/
theorem opposedRightFamily_at (r : C ⟶ (FunRight C C : SSet).op) (a : (Δ[0] : SSet.{u}) ⟶ C) :
    atPoint C.op a ≫ opposedRightFamily r = opFunctor.map (rightAt r a) := by
  unfold opposedRightFamily rightAt
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  let p := CartesianMonoidalCategory.prodComparison opFunctor C C.op
  apply (cancel_mono p).1
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, atPoint_whisker]
  have hF : p ≫ fst (opFunctor.obj C) (opFunctor.obj C.op) = opFunctor.map (fst C C.op) :=
    CartesianMonoidalCategory.prodComparison_fst _ _ _
  have hS : p ≫ snd (opFunctor.obj C) (opFunctor.obj C.op) = opFunctor.map (snd C C.op) :=
    CartesianMonoidalCategory.prodComparison_snd _ _ _
  apply CartesianMonoidalCategory.hom_ext
  · change atPoint C.op (a ≫ opFunctorCompOpFunctorIso.inv.app C) ≫
        fst (opFunctor.obj C) (opFunctor.obj C.op) =
      opFunctor.map (atPoint C (opPoint ≫ opFunctor.map a)) ≫ p ≫
        fst (opFunctor.obj C) (opFunctor.obj C.op)
    have hL : atPoint C.op (a ≫ opFunctorCompOpFunctorIso.inv.app C) ≫
        fst (opFunctor.obj C) (opFunctor.obj C.op) = 𝟙 _ := atPoint_fst _ _
    rw [hL, hF, ← Functor.map_comp, atPoint_fst]
    exact (opFunctor.map_id C).symm
  · change atPoint C.op (a ≫ opFunctorCompOpFunctorIso.inv.app C) ≫
        snd (opFunctor.obj C) (opFunctor.obj C.op) =
      opFunctor.map (atPoint C (opPoint ≫ opFunctor.map a)) ≫ p ≫
        snd (opFunctor.obj C) (opFunctor.obj C.op)
    rw [atPoint, lift_snd, hS, ← Functor.map_comp, atPoint, lift_snd,
      Functor.map_comp, Functor.map_comp]
    have ha : a ≫ opFunctorCompOpFunctorIso.inv.app C =
        opFunctorCompOpFunctorIso.inv.app Δ[0] ≫ opFunctor.map (opFunctor.map a) :=
      opFunctorCompOpFunctorIso.inv.naturality a
    rw [ha, ← Category.assoc (stdSimplex.isTerminalObj₀.from C.op)]
    have h : stdSimplex.isTerminalObj₀.from C.op ≫ opFunctorCompOpFunctorIso.inv.app Δ[0] =
        opFunctor.map (stdSimplex.isTerminalObj₀.from C) ≫ opFunctor.map opPoint :=
      ((stdSimplex.isTerminalObj₀.isTerminalObj opFunctor).isTerminalObj opFunctor).hom_ext _ _
    rw [h, Category.assoc]

private theorem curry_vertex_at {D K E : SSet.{u}} (g : D ⊗ K ⟶ E) (a : K _⦋0⦌) :
    functorSimplicialSetVertexEquiv D E ((curry g).app (op ⦋0⦌) a) =
      atPoint D (SSet.const a) ≫ g := by
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso (isTerminalTensorUnit (C := SSet.{u}))
  let p := (Iso.refl D ⊗ᵢ e) ≪≫ ρ_ D
  change (p.inv ≫ uncurry (SSet.yonedaEquiv.symm (((curry g).app (op ⦋0⦌)) a))) ≫ 𝟙 _ = _
  rw [Category.comp_id, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry,
    ← Category.assoc, atPoint]
  congr 1

variable {mul : C ⊗ C ⟶ C} (P : ProductAdjointFamily mul)

/-- At each fixed parameter the opposite original left adjoint is the right
adjoint of the specified opposed family. -/
theorem ProductAdjointFamily.opposedRightFamilyAt_adjunction (a : (Δ[0] : SSet.{u}) ⟶ C) :
    IsQuasicategoryLeftAdjoint
      (atPoint C.op a ≫ opposedRightFamily (P.paired ≫ rightEndpoint C C))
      (opFunctor.map (atPoint C a ≫ mul)) := by
  obtain ⟨η, _, hη⟩ := P.unitAt a
  have hr : IsQuasicategoryLeftAdjoint (atPoint C a ≫ mul)
      (rightAt (P.paired ≫ rightEndpoint C C) a) :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, hη⟩
  rw [opposedRightFamily_at]
  exact hr.op

/-- Adjoin a coherent right family to the prescribed opposite of the original
right family. The left endpoint is fixed on the entire original parameter. -/
theorem ProductAdjointFamily.exists_oppositePairedProduct :
    ∃ q : C ⟶ Paired C.op C.op,
      leftFamily (q ≫ leftEndpoint C.op C.op) =
        opposedRightFamily (P.paired ≫ rightEndpoint C C) := by
  let r := P.paired ≫ rightEndpoint C C
  let f := opposedRightFamily r
  let obj : ObjectProperty ((ihom C.op).obj C.op).HomotopyCategory := fun x ↦
    ∃ g : C.op ⟶ C.op, IsQuasicategoryLeftAdjoint
      (functorSimplicialSetVertexEquiv C.op C.op (HomotopyCategory.objEquiv x)) g
  let l : C ⟶ (FunLeft C.op C.op : SSet) := Subcomplex.lift (curry f)
    (range_le_fullSubcategory_of_vertices obj _ fun a ↦ by
      change ∃ g : C.op ⟶ C.op, IsQuasicategoryLeftAdjoint
        (functorSimplicialSetVertexEquiv C.op C.op ((curry f).app (op ⦋0⦌) a)) g
      rw [curry_vertex_at]
      exact ⟨_, P.opposedRightFamilyAt_adjunction (SSet.const a)⟩)
  have hl : l ≫ (FunLeft C.op C.op).ι = curry f := Subcomplex.lift_ι _ _
  let i := initial.to C
  let s : CommSq (initial.to (Paired C.op C.op)) i (leftEndpoint C.op C.op) l :=
    ⟨initial.hom_ext _ _⟩
  have := (TwistedAttachment.endpointFibrations (C := C.op) (D := C.op)).1 i (inferInstance : Mono i)
  refine ⟨s.lift, ?_⟩
  rw [leftFamily, s.fac_right]
  exact (congrArg MonoidalClosed.uncurry hl).trans (uncurry_curry f)


end OppositeFamily

section SymmetricLimit

/-- A strict-fiber equivalence realized by each actual unit cylinder gives
the limit on the literal opposite of the given colimit cocone. -/
theorem ProductAdjointFamily.isLimitDiagram_oppositeCocone_of_unitCylinders
    {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul) (x : C _⦋0⦌)
    (η : AdjunctionUnitTransformation (oppositeExponential (F.exponential x)) (F.exponential x))
    (h : ∀ (a : C _⦋0⦌) (b : C.op _⦋0⦌),
      let r := F.exponential x
      let l := oppositeExponential r
      ∃ (f : twistedArrowFiber (l.app (op ⦋0⦌) a) b ⟶ twistedArrowFiber a (r.app (op ⦋0⦌) b))
        (H : twistedArrowFiber (l.app (op ⦋0⦌) a) b ⊗ Δ[1] ⟶ twistedArrow C),
        HasSimplicialHomotopyInverse f ∧
        H ≫ twistedArrowSource C = snd _ _ ≫ SSet.yonedaEquiv.symm (η.component a).edge ∧
        H ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm (r.app (op ⦋0⦌) b)) ∧
        SSet.ι₀ ≫ H = f ≫ twistedArrowFiberInclusion _ _ ∧
        SSet.ι₁ ≫ H = twistedArrowFiberInclusion _ _ ≫
          Functor.whiskerLeft twistedArrowOrdinal.op r)
    {K : SSet.{u}} (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hq : IsColimitDiagram q) : IsLimitDiagram (oppositeCoconeDiagram q ≫ F.exponential x) := by
  have hη : η.IsUnit := by
    intro a b
    obtain ⟨f, H, hf, hS, hT, h₀, h₁⟩ := h a b
    exact (twistedArrowFiberUnitMate_equivalence_iff η a b f H hS hT h₀ h₁).1 hf
  have hAdj : IsQuasicategoryLeftAdjoint (oppositeExponential (F.exponential x)) (F.exponential x) :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, hη⟩
  exact isLimitDiagram_exponential_of_isColimit q hq (F.exponential x) hAdj

end SymmetricLimit

end

end HigherToposTheory.WeakExponentialLimit
