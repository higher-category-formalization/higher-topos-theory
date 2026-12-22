module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
public import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
import all HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories
import HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria

/-!
# Cartesian structure, fibers, and edge transport of the ambient universal projection

For `ambientUniversalProjection.{u} : Over ambientOppositeCatInfinity.{u}` (HTT §3.3.2):
1. `ambientMarkedEvaluation.{u}` is projectively fibrant because its values are naturally marked
   quasicategories, so by HTT Proposition 3.2.1.11
   (`coherentMarkedStraightening_map_projectiveTrivialCofibration`) and
   `rlp_markedAnodyne_toSharp_iff_eq_natural`, `ambientUniversalProjection.{u}.hom` is a Cartesian
   fibration and `ambientMarkedUniversalProjection.{u}.left` carries its natural marking.
2. Pulling back along a vertex `x : Δ[0] ⟶ ambientOppositeCatInfinity.{u}` representing a small
   quasicategory `C` yields `markedPointUnstraighteningFunctor.obj (C↑♮)`, which receives a
   canonical categorical equivalence `ambientUniversalFiberComparison x` from `C↑` via HTT
   Lemma 3.2.3.1.
3. Pulling back along an edge `e : Δ[1] ⟶ ambientOppositeCatInfinity.{u}` representing a functor
   `F : D ⟶ C` yields a Cartesian cylinder over `Δ[1]` whose associated pullback functor agrees up
   to homotopy across `ambientUniversalFiberComparison` with `F↑ : D↑ ⟶ C↑`.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Cartesian fibrancy and natural marking of `ambientUniversalProjection` -/

private def constMarkedDiagram (B : SmallSimplicialCategory.{u}) (M : MarkedSSet.{u}) :
    MarkedSimplicialPresheafDiagram B where
  diagram := ⟨SimplicialPresheaf.const B M.obj⟩
  marked _ := M.marked
  const_mem _ := M.const_mem
  action_mem {x y} g {e} he := by
    change (SimplicialPresheaf.const B M.obj).translateSimplex (x := x) (y := y) g e ∈ M.marked
    have h : (SimplicialPresheaf.const B M.obj).translateSimplex g e = e :=
      (SimplicialPresheaf.translateSimplex_eq _ g e).trans
        ((congrArg (lift g e ≫ ·) (SimplicialPresheaf.const_action _ _ x y)).trans (lift_snd _ _))
    exact h.symm ▸ he

private def toTerminalMarkedDiagram {B : SmallSimplicialCategory.{u}}
    (F : MarkedSimplicialPresheafDiagram B) :
    F ⟶ constMarkedDiagram B (MarkedSSet.sharp.obj (Δ[0] : SSet.{u})) := by
  let T := MarkedSSet.sharp.obj (Δ[0] : SSet.{u})
  let comp (x : B) : F.diagram.presheaf.value x ⟶ T.obj :=
    stdSimplex.isTerminalObj₀.from _
  have ha (x y : B) : F.diagram.presheaf.action x y ≫ comp x =
      (x ⟶[SSet.{u}] y) ◁ comp y ≫ (SimplicialPresheaf.const B T.obj).action x y :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨SimplicialPresheaf.Transformation.ofAction comp ha, ?_⟩
  intro x e _
  exact trivial

private theorem toTerminalMarkedDiagram_component {B : SmallSimplicialCategory.{u}}
    (F : MarkedSimplicialPresheafDiagram B) (x : B) :
    MarkedSimplicialPresheafDiagram.component (toTerminalMarkedDiagram F) x =
      MarkedSSet.isTerminalSharpPoint.from (F.value x) :=
  MarkedSSet.isTerminalSharpPoint.hom_ext _ _

private def isTerminalConstSharpPoint (B : SmallSimplicialCategory.{u}) :
    IsTerminal (constMarkedDiagram B (MarkedSSet.sharp.obj (Δ[0] : SSet.{u}))) :=
  IsTerminal.ofUniqueHom toTerminalMarkedDiagram fun F f ↦ by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem mem_naturalOverPoint_iff (C : SSet.{u}) [C.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ C) :
    e ∈ (MarkedSSet.naturalOverPoint C).left.marked ↔
      Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  let a := Edge.mk' (SSet.yonedaEquiv e)
  have ha : SSet.yonedaEquiv.symm a.edge = e := SSet.yonedaEquiv.symm_apply_apply e
  change IsCartesianEdge (stdSimplex.isTerminalObj₀.from C) e ↔ Nonempty a.InvStruct
  conv_lhs => rw [← ha]
  rw [isCartesianEdge_iff_isIso_homMk_of_isTerminal (stdSimplex.isTerminalObj₀.from C)
    stdSimplex.isTerminalObj₀ a]
  exact isIso_homMk_iff_nonempty_invStruct a

private theorem naturalOverPoint_rlp_trivialCofib (C : SSet.{u}) [C.Quasicategory] :
    (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp
      (MarkedSSet.isTerminalSharpPoint.from (MarkedSSet.naturalOverPoint C).left) := by
  obtain ⟨M, _, hW, hF, hFib, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  let _ : ModelCategory MarkedSSet.{u} := M
  let A : MarkedSSet.{u} := (MarkedSSet.naturalOverPoint C).left
  have hA : IsFibrant A := (hFib A).2 ⟨by change C.Quasicategory; infer_instance,
    mem_naturalOverPoint_iff C⟩
  have hFibr : (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences).rlp
      (terminal.from A) := by
    rw [← hF]
    exact (fibration_iff _).1 ((isFibrant_iff A).1 hA)
  let e : ⊤_ MarkedSSet.{u} ≅ MarkedSSet.sharp.obj (Δ[0] : SSet.{u}) :=
    terminalIsTerminal.uniqueUpToIso MarkedSSet.isTerminalSharpPoint
  have hEq : MarkedSSet.isTerminalSharpPoint.from A = terminal.from A ≫ e.hom :=
    MarkedSSet.isTerminalSharpPoint.hom_ext _ _
  rw [hEq]
  intro X Y f ⟨hfW, hfC⟩
  have : HasLiftingProperty f (terminal.from A) := hFibr f ⟨hfC, hfW⟩
  infer_instance

private theorem ambientMarkedEvaluation_projectiveFibrant :
    MarkedSimplicialPresheafDiagram.projectiveFibrations ambientOppositeQuasicategories.{u}
      (toTerminalMarkedDiagram ambientMarkedEvaluation.{u}) := by
  intro x
  rw [toTerminalMarkedDiagram_component]
  let C : SmallQuasicategory.{u} := (show SmallQuasicategory.{u}ᵒᵖ from x).unop
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.1
  have : K.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  exact naturalOverPoint_rlp_trivialCofib K

/-- The marked universal projection lifts against every marked anodyne map. -/
theorem rlp_markedAnodyne_ambientMarkedUniversalProjection :
    MarkedSSet.markedAnodyne.rlp ambientMarkedUniversalProjection.{u}.hom := by
  let S := ambientOppositeCatInfinity.{u}
  let B := ambientOppositeQuasicategories.{u}
  let ψ := coherentRealizationAdjunction.counit.app B
  let T := constMarkedDiagram B (MarkedSSet.sharp.obj (Δ[0] : SSet.{u + 1}))
  let p := toTerminalMarkedDiagram ambientMarkedEvaluation.{u}
  have hp : MarkedSimplicialPresheafDiagram.projectiveFibrations B p :=
    ambientMarkedEvaluation_projectiveFibrant
  let U := coherentMarkedUnstraighteningFunctor ψ
  have hAdj := coherentMarkedStraighteningAdjunction ψ
  have hT : IsTerminal (U.obj T) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ hAdj.homEquiv X T ((isTerminalConstSharpPoint B).from _))
      (fun X f ↦ by
        apply (hAdj.homEquiv X T).symm.injective
        rw [Equiv.symm_apply_apply]
        exact (isTerminalConstSharpPoint B).hom_ext _ _)
  have hS : IsTerminal (Over.mk (𝟙 (MarkedSSet.sharp.obj S))) :=
    Over.mkIdTerminal
  let eT : U.obj T ≅ Over.mk (𝟙 (MarkedSSet.sharp.obj S)) := hT.uniqueUpToIso hS
  intro A C i hi
  constructor
  intro a b sq
  let i' : Over.mk (i ≫ b) ⟶ Over.mk b := Over.homMk i rfl
  have hTriv := coherentMarkedStraightening_map_projectiveTrivialCofibration ψ i' hi
  have hL : HasLiftingProperty i' (U.map p) :=
    (hAdj.hasLiftingProperty_iff i' p).1 (hTriv p hp)
  have hLe : HasLiftingProperty i' (U.map p ≫ eT.hom) := inferInstance
  let a' : Over.mk (i ≫ b) ⟶ ambientMarkedUniversalProjection.{u} := Over.homMk a sq.w
  let b' : Over.mk b ⟶ Over.mk (𝟙 (MarkedSSet.sharp.obj S)) :=
    Over.homMk b (Category.comp_id b)
  have hsq : CommSq a' i' (U.map p ≫ eT.hom) b' := ⟨hS.hom_ext _ _⟩
  let _ := hLe
  exact CommSq.HasLift.mk'
    ⟨hsq.lift.left, congrArg Over.Hom.left hsq.fac_left, Over.w hsq.lift⟩

/-- The ambient universal projection `ambientUniversalProjection.{u}` of HTT §3.3.2 is a
Cartesian fibration. -/
theorem isCartesianFibration_ambientUniversalProjection :
    IsCartesianFibration ambientUniversalProjection.{u}.hom :=
  ((MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1
    rlp_markedAnodyne_ambientMarkedUniversalProjection).1

/-- `ambientMarkedUniversalProjection.{u}` carries the natural Cartesian marking of
`ambientUniversalProjection.{u}`. -/
theorem ambientMarkedUniversalProjection_eq_natural :
    ambientMarkedUniversalProjection.{u}.left =
      MarkedSSet.natural ambientUniversalProjection.{u}.hom
        isCartesianFibration_ambientUniversalProjection :=
  ((MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1
    rlp_markedAnodyne_ambientMarkedUniversalProjection).2

/-! ### Section 2: Point unstraightening unit comparison -/

/-- Canonical marked map `M ⟶ markedPointUnstraighteningFunctor.obj M` adjoint to the
maximum-projection comparison `markedPointStraighteningComparison M : St_*(M) ⟶ M`. -/
def markedPointUnitComparison (M : MarkedSSet.{u}) :
    M ⟶ markedPointUnstraighteningFunctor.obj M :=
  markedPointStraighteningAdjunction.homEquiv M M (markedPointStraighteningComparisonNat.app M)

theorem markedPointUnitComparison_naturality {M N : MarkedSSet.{u}} (f : M ⟶ N) :
    f ≫ markedPointUnitComparison N =
      markedPointUnitComparison M ≫ markedPointUnstraighteningFunctor.map f := by
  unfold markedPointUnitComparison
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
  congr 1
  exact markedPointStraighteningComparisonNat.naturality f

/-- For every naturally marked quasicategory `M`, `markedPointUnitComparison M` is an
absolute Cartesian equivalence. -/
theorem absoluteCartesianEquivalences_markedPointUnitComparison (C : SSet.{u}) [C.Quasicategory] :
    MarkedSSet.absoluteCartesianEquivalences
      (markedPointUnitComparison (MarkedSSet.naturalOverPoint C).left) := by
  obtain ⟨M, hC, hW, _, hFib, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  let _ : ModelCategory MarkedSSet.{u} := M
  let hQ : IsQuillenAdjunction markedPointStraighteningAdjunction.{u} :=
    isQuillenAdjunction_markedPointStraightening hC hW
  have : hQ.leftDerived.IsEquivalence :=
    Functor.isEquivalence_of_iso (markedPointStraightening_leftDerivedIso hC hW).symm
  have hCrit : hQ.WeakEquivalenceCriterion := hQ.left_isEquivalence_iff_criterion.1 inferInstance
  let A : MarkedSSet.{u} := (MarkedSSet.naturalOverPoint C).left
  have : IsFibrant A := (hFib A).2 ⟨by change C.Quasicategory; infer_instance,
    mem_naturalOverPoint_iff C⟩
  have : IsCofibrant A := by
    rw [isCofibrant_iff, cofibration_iff, hC]
    apply (MarkedSSet.cofibrations_iff _).2
    let e := PreservesInitial.iso MarkedSSet.forget.{u}
    have hEq : (initial.to A).hom = e.hom ≫ initial.to A.obj :=
      (isColimitOfHasInitialOfPreservesColimit MarkedSSet.forget.{u}).hom_ext _ _
    rw [hEq]
    have hMonoInit : Mono (initial.to A.obj) := NatTrans.mono_of_mono_app _
    exact mono_comp e.hom (initial.to A.obj)
  have hWcmp : WeakEquivalence (markedPointStraighteningComparisonNat.app A) := by
    rw [weakEquivalence_iff, hW]
    exact markedPointStraighteningComparison_cartesianEquivalence A
  have hWunit : WeakEquivalence (markedPointUnitComparison A) := by
    apply (hCrit A A (markedPointUnitComparison A)).2
    unfold markedPointUnitComparison
    rw [Equiv.symm_apply_apply]
    exact hWcmp
  rw [← hW]
  exact (weakEquivalence_iff _).1 hWunit

private theorem markedSSet_eq_of_marked_eq {M N : MarkedSSet.{u}} (hobj : M.obj = N.obj)
    (hmarked : ∀ e : (Δ[1] : SSet.{u}) ⟶ M.obj,
      e ∈ M.marked ↔ e ≫ eqToHom hobj ∈ N.marked) : M = N := by
  cases M with
  | mk objM markedM constM =>
    cases N with
    | mk objN markedN constN =>
      dsimp only at hobj
      subst hobj
      have hm : markedM = markedN := by
        ext e
        simpa only [eqToHom_refl, Category.comp_id] using hmarked e
      subst hm
      rfl

/-- The underlying simplicial map of `markedPointUnitComparison` on a naturally marked
quasicategory is a categorical equivalence. -/
theorem categoricalEquivalences_markedPointUnitComparison_hom (C : SSet.{u}) [C.Quasicategory] :
    SSet.categoricalEquivalences
      (markedPointUnitComparison (MarkedSSet.naturalOverPoint C).left).hom := by
  let A := (MarkedSSet.naturalOverPoint C).left
  let U := markedPointUnstraighteningFunctor.{u}.obj A
  have hEq := absoluteCartesianEquivalences_markedPointUnitComparison C
  obtain ⟨M, hC, hW, hF, hFib, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  let _ : ModelCategory MarkedSSet.{u} := M
  let hQ := isQuillenAdjunction_markedPointStraightening hC hW
  have hAfib : IsFibrant A := (hFib A).2 ⟨by change C.Quasicategory; infer_instance,
    mem_naturalOverPoint_iff C⟩
  have hUfib : IsFibrant U := by
    rw [isFibrant_iff, fibration_iff, hF]
    let p : U ⟶ markedPointUnstraighteningFunctor.obj (⊤_ MarkedSSet.{u}) :=
      markedPointUnstraighteningFunctor.map (terminal.from A)
    have hp : (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences).rlp p := by
      intro X Y i ⟨hiC, hiW⟩
      apply (markedPointStraighteningAdjunction.hasLiftingProperty_iff i (terminal.from A)).1
      have hTriv : trivialCofibrations MarkedSSet.{u} i := by
        rw [mem_trivialCofibrations_iff, cofibration_iff, weakEquivalence_iff, hC, hW]
        exact ⟨hiC, hiW⟩
      have hSTriv := hQ.map_trivialCofibration i hTriv
      have hTermFib : (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences).rlp
          (terminal.from A) := by
        rw [← hF]
        exact (fibration_iff _).1 ((isFibrant_iff A).1 hAfib)
      rw [mem_trivialCofibrations_iff, cofibration_iff, weakEquivalence_iff, hC, hW] at hSTriv
      exact hTermFib _ hSTriv
    have hTU : IsTerminal (markedPointUnstraighteningFunctor.obj (⊤_ MarkedSSet.{u})) :=
      IsTerminal.ofUniqueHom
        (fun X ↦ markedPointStraighteningAdjunction.homEquiv X _ (terminal.from _))
        (fun X f ↦ by
          apply (markedPointStraighteningAdjunction.homEquiv X _).symm.injective
          rw [Equiv.symm_apply_apply]
          exact terminal.hom_ext _ _)
    let eTU : markedPointUnstraighteningFunctor.obj (⊤_ MarkedSSet.{u}) ≅ ⊤_ MarkedSSet.{u} :=
      hTU.uniqueUpToIso terminalIsTerminal
    have hEqTerm : terminal.from U = p ≫ eTU.hom := terminal.hom_ext _ _
    rw [hEqTerm]
    intro X Y i hi
    have : HasLiftingProperty i p := hp i hi
    infer_instance
  have hUdesc := (hFib U).1 hUfib
  have : U.obj.Quasicategory := hUdesc.1
  have hpC : IsCartesianFibration (stdSimplex.isTerminalObj₀.from C) :=
    MarkedSSet.isCartesianFibration_toPoint C
  have hpU : IsCartesianFibration (stdSimplex.isTerminalObj₀.from U.obj) :=
    MarkedSSet.isCartesianFibration_toPoint U.obj
  have hUeq : U = MarkedSSet.natural (stdSimplex.isTerminalObj₀.from U.obj) hpU := by
    refine markedSSet_eq_of_marked_eq (M := U)
      (N := MarkedSSet.natural (stdSimplex.isTerminalObj₀.from U.obj) hpU) rfl ?_
    intro e
    change e ∈ U.marked ↔ e ≫ 𝟙 U.obj ∈ (MarkedSSet.naturalOverPoint U.obj).left.marked
    rw [Category.comp_id]
    exact (hUdesc.2 e).trans (mem_naturalOverPoint_iff U.obj e).symm
  have hfCart : ∀ e : (Δ[1] : SSet.{u}) ⟶ C,
      IsCartesianEdge (stdSimplex.isTerminalObj₀.from C) e →
        IsCartesianEdge (stdSimplex.isTerminalObj₀.from U.obj)
          (e ≫ (markedPointUnitComparison A).hom) := by
    intro e he
    have hmem : e ≫ (markedPointUnitComparison A).hom ∈ U.marked :=
      (markedPointUnitComparison A).map_mem he
    exact (hUdesc.2 _).1 hmem |> (mem_naturalOverPoint_iff U.obj _).2
  have hCart : MarkedSSet.IsCartesianEquivalence
      ((MarkedSSet.naturalOverHomEquiv hpC hpU).symm
        ⟨Over.homMk (markedPointUnitComparison A).hom (stdSimplex.isTerminalObj₀.hom_ext _ _),
          hfCart⟩) := by
    have h0 : MarkedSSet.IsCartesianEquivalence
        (MarkedSSet.overPointFunctor.map (markedPointUnitComparison A)) := hEq
    have h1 : MarkedSSet.overPointFunctor.obj U =
        MarkedSSetOver.mk (MarkedSSet.natural (stdSimplex.isTerminalObj₀.from U.obj) hpU)
          (stdSimplex.isTerminalObj₀.from U.obj) := by
      change Over.mk (MarkedSSet.isTerminalSharpPoint.from U) =
        Over.mk (MarkedSSet.isTerminalSharpPoint.from
          (MarkedSSet.natural (stdSimplex.isTerminalObj₀.from U.obj) hpU))
      exact congrArg (fun Z ↦ Over.mk (MarkedSSet.isTerminalSharpPoint.from Z)) hUeq
    let eObj : MarkedSSet.overPointFunctor.obj U ≅
        MarkedSSetOver.mk (MarkedSSet.natural (stdSimplex.isTerminalObj₀.from U.obj) hpU)
          (stdSimplex.isTerminalObj₀.from U.obj) := eqToIso h1
    have hEqMap : (MarkedSSet.naturalOverHomEquiv hpC hpU).symm
        ⟨Over.homMk (markedPointUnitComparison A).hom (stdSimplex.isTerminalObj₀.hom_ext _ _),
          hfCart⟩ =
        MarkedSSet.overPointFunctor.map (markedPointUnitComparison A) ≫ eObj.hom := by
      apply Over.OverMorphism.ext
      apply MarkedSSet.hom_ext
      change (markedPointUnitComparison A).hom =
        (markedPointUnitComparison A).hom ≫ (eObj.hom.left.hom)
      have he : eObj.hom.left.hom = 𝟙 U.obj := by
        have hEqObj : ∀ {X Y : MarkedSSet.{u}} (h : X = Y),
            (eqToIso (congrArg (fun Z ↦ Over.mk (MarkedSSet.isTerminalSharpPoint.from Z)) h)).hom.left.hom =
              eqToHom (congrArg MarkedSSet.obj h) := by
          rintro X _ rfl; rfl
        exact (hEqObj hUeq).trans (eqToHom_refl U.obj _)
      exact (Category.comp_id _).symm.trans (congrArg ((markedPointUnitComparison A).hom ≫ ·) he.symm)
    rw [hEqMap]
    exact (MarkedSSet.cartesianEquivalences (Δ[0] : SSet.{u})).comp_mem _ _ h0
      (MarkedSSet.isCartesianEquivalence_of_isIso eObj.hom)
  exact SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
    (((cartesianFibrationEquivalence_tfae hpC hpU (markedPointUnitComparison A).hom
      (stdSimplex.isTerminalObj₀.hom_ext _ _) hfCart).out 3 1).1 hCart)

/-! ### Section 3: Strict vertex fibers of `ambientUniversalProjection` -/

/-- The forgetful functor `MarkedSSet.forgetOver` commutes with pulling back along a sharply
marked base map. -/
private def forgetMarkedPullbackIso {T S : SSet.{u}} (p : T ⟶ S) (M : MarkedSSetOver S) :
    (MarkedSSet.forgetOver T).obj ((Over.pullback (MarkedSSet.sharp.map p)).obj M) ≅
      (Over.pullback p).obj ((MarkedSSet.forgetOver S).obj M) := by
  let h := (IsPullback.of_hasPullback M.hom (MarkedSSet.sharp.map p)).map MarkedSSet.forget
  exact Over.isoMk h.isoPullback h.isoPullback_hom_snd

set_option backward.isDefEq.respectTransparency false in
/-- Any marked diagram over `C[Δ[0]]` is canonically isomorphic to the constant marked diagram
at its value on the unique point `straighteningPointObject`. -/
private def pointDiagramIsoConst (F : MarkedSimplicialPresheafDiagram
    (coherentRealization.obj (straighteningBasePoint : SSet.{u}))) :
    F ≅ markedPointConstantDiagram (F.value straighteningPointObject) := by
  let f : F ⟶ markedPointConstantDiagram (F.value straighteningPointObject) :=
    pointEvaluationAssemble (𝟙 (F.value straighteningPointObject))
  have comp_f (x : coherentRealization.obj (straighteningBasePoint : SSet.{u})) :
      SimplicialPresheafDiagram.component f.hom x =
        (eqToHom (congrArg F.value (pointObject_unique x))).hom := by
    refine (pointEvaluationAssemble_component (𝟙 (F.value straighteningPointObject)) x).trans ?_
    simp [pointEvaluationMap]
  let compInv (x : coherentRealization.obj (straighteningBasePoint : SSet.{u})) :
      (markedPointConstantDiagram (F.value straighteningPointObject)).diagram.presheaf.value x ⟶
        F.diagram.presheaf.value x :=
    (eqToHom (congrArg F.value (pointObject_unique x)).symm).hom
  have haInv (x y : coherentRealization.obj (straighteningBasePoint : SSet.{u})) :
      (markedPointConstantDiagram (F.value straighteningPointObject)).diagram.presheaf.action x y ≫
          compInv x =
        (x ⟶[SSet.{u}] y) ◁ compInv y ≫ F.diagram.presheaf.action x y := by
    have hx := pointObject_unique x
    have hy := pointObject_unique y
    subst x; subst y
    change (SimplicialPresheaf.const _ _).action _ _ ≫ 𝟙 _ =
      _ ◁ 𝟙 _ ≫ F.diagram.presheaf.action _ _
    rw [SimplicialPresheaf.const_action, pointAction_eq_snd, Category.comp_id, whiskerLeft_id,
      Category.id_comp]
    rfl
  let g : markedPointConstantDiagram (F.value straighteningPointObject) ⟶ F :=
    ⟨SimplicialPresheaf.Transformation.ofAction compInv haInv, fun x e he ↦ by
      have hx := pointObject_unique x
      subst x
      have h : SimplicialPresheafDiagram.component
          (SimplicialPresheaf.Transformation.ofAction compInv haInv) straighteningPointObject =
          compInv straighteningPointObject :=
        SimplicialPresheaf.Transformation.mapValue_ofAction compInv haInv straighteningPointObject
      change e ≫ SimplicialPresheafDiagram.component
        (SimplicialPresheaf.Transformation.ofAction compInv haInv) _ ∈ _
      rw [h]
      exact (Category.comp_id e).symm ▸ he⟩
  have comp_g (x : coherentRealization.obj (straighteningBasePoint : SSet.{u})) :
      SimplicialPresheafDiagram.component g.hom x = compInv x :=
    SimplicialPresheaf.Transformation.mapValue_ofAction compInv haInv x
  refine ⟨f, g, ?_, ?_⟩
  · apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheafDiagram.component (f.hom ≫ g.hom) x =
      SimplicialPresheafDiagram.component (𝟙 F.diagram) x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id,
      comp_f, comp_g]
    have hx := pointObject_unique x
    subst x
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.comp_id _
  · apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheafDiagram.component (g.hom ≫ f.hom) x =
      SimplicialPresheafDiagram.component
        (𝟙 (markedPointConstantDiagram (F.value straighteningPointObject)).diagram) x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id,
      comp_f, comp_g]
    have hx := pointObject_unique x
    subst x
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.comp_id _

private theorem label_point_obj {B : SmallSimplicialCategory.{u}}
    (x : (Δ[0] : SSet.{u}) ⟶ simplicialNerveFunctor.obj B) :
    (coherentRealization.map x ≫ coherentRealizationAdjunction.counit.app B).obj
        straighteningPointObject =
      coherentNerveVertexEquiv B (SSet.yonedaEquiv x) := by
  rw [coherentNerveVertexEquiv_apply]
  change (coherentRealizationAdjunction.counit.app B).obj
    ((coherentRealization.map x).obj straighteningPointObject) = _
  congr 1
  have hNat := ConcreteCategory.congr_hom
    (coherentRealizationObjectsIso.inv.naturality x) (stdSimplex.obj₀Equiv.symm 0)
  have h0 : (coherentRealizationObjectsIso.inv.app (Δ[0] : SSet.{u}))
      (stdSimplex.obj₀Equiv.symm 0) = straighteningPointObject :=
    pointObject_unique _
  rw [← h0]
  refine hNat.symm.trans (congrArg
    (coherentRealizationObjectsIso.inv.app (simplicialNerveFunctor.obj B)) ?_)
  change x.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = SSet.yonedaEquiv x
  have hId : stdSimplex.obj₀Equiv.symm (0 : Fin 1) = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
    apply SSet.stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext i; fin_cases i; rfl
  rw [hId]
  rfl

/-- Marked isomorphism identifying the strict pullback of `ambientMarkedUniversalProjection.{u}`
along a vertex `x : Δ[0] ⟶ ambientOppositeCatInfinity.{u}` with the point unstraightening of
the naturally marked quasicategory `ambientMarkedValue x₀`. -/
def ambientMarkedUniversalFiberIso
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    ((Over.pullback (MarkedSSet.sharp.map x)).obj ambientMarkedUniversalProjection.{u}).left ≅
      markedPointUnstraighteningFunctor.obj
        (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
          (SSet.yonedaEquiv x))) := by
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u}
  let label := coherentRealization.map x ≫ ψ
  let F := (MarkedSimplicialPresheafDiagram.restrict label).obj ambientMarkedEvaluation.{u}
  let e1 := (Over.forget _).mapIso
    ((coherentMarkedUnstraighteningPullbackIso x label straighteningPointIdentity ψ
      (Category.id_comp label).symm).app ambientMarkedEvaluation.{u})
  let e2 := (Over.forget _).mapIso
    ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).mapIso
      (pointDiagramIsoConst F))
  have hVal : F.value straighteningPointObject =
      ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (SSet.yonedaEquiv x)) := by
    change ambientMarkedValue (label.obj straighteningPointObject) = _
    rw [label_point_obj x]
  exact e1 ≪≫ e2 ≪≫ markedPointUnstraighteningFunctor.mapIso (eqToIso hVal)

/-- Simplicial isomorphism identifying the strict fiber of `ambientUniversalProjection.{u}` over
a vertex `x : Δ[0] ⟶ ambientOppositeCatInfinity.{u}` with the underlying simplicial set of
`markedPointUnstraighteningFunctor.obj (ambientMarkedValue x₀)`. -/
def ambientUniversalFiberIso
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    pullback ambientUniversalProjection.{u}.hom x ≅
      (markedPointUnstraighteningFunctor.obj
        (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
          (SSet.yonedaEquiv x)))).obj :=
  ((Over.forget _).mapIso (forgetMarkedPullbackIso x ambientMarkedUniversalProjection.{u})).symm ≪≫
    MarkedSSet.forget.mapIso (ambientMarkedUniversalFiberIso x)

/-- Canonical categorical equivalence from the lifted small quasicategory represented by `x` to
the strict vertex fiber of `ambientUniversalProjection.{u}` over `x`. -/
def ambientUniversalFiberComparison
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (SSet.yonedaEquiv x))).obj ⟶
      pullback ambientUniversalProjection.{u}.hom x :=
  (markedPointUnitComparison (ambientMarkedValue (coherentNerveVertexEquiv
    ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)))).hom ≫
      (ambientUniversalFiberIso x).inv

/-- `ambientUniversalFiberComparison x` is a categorical equivalence. -/
theorem categoricalEquivalences_ambientUniversalFiberComparison
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    SSet.categoricalEquivalences (ambientUniversalFiberComparison x) := by
  let C : SmallQuasicategory.{u} :=
    (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)).unop
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.1
  have : K.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  exact SSet.categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_markedPointUnitComparison_hom K)
    (SSet.categoricalEquivalences.of_isIso _)

/-! ### Section 4: Edge pullback functors of `ambientUniversalProjection` -/

/-- The source quasicategory of an edge `e : Δ[1] ⟶ ambientOppositeCatInfinity.{u}` (i.e. the
value at `0 ∈ Δ[1]`, which is the target of the represented functor). -/
abbrev ambientOppositeEdgeSource
    (e : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) : SmallQuasicategory.{u} :=
  (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
    (SSet.yonedaEquiv (edgeEndpointPoint e 0))).unop

/-- The target quasicategory of an edge `e : Δ[1] ⟶ ambientOppositeCatInfinity.{u}` (i.e. the
value at `1 ∈ Δ[1]`, which is the source of the represented functor). -/
abbrev ambientOppositeEdgeTarget
    (e : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) : SmallQuasicategory.{u} :=
  (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
    (SSet.yonedaEquiv (edgeEndpointPoint e 1))).unop

private def ambientOppositeEdgeAsNerveEdge
    (e : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    CoherentNerveEdge (C := ambientOppositeQuasicategories.{u})
      (op (ambientOppositeEdgeSource e)) (op (ambientOppositeEdgeTarget e)) :=
  ⟨e, by
    constructor
    · change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) = _
      rw [← edgeEndpointPoint_zero e]; rfl
    · change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) = _
      rw [← edgeEndpointPoint_one e]; rfl⟩

/-- The functor `D ⟶ C` represented by an edge `e : Δ[1] ⟶ ambientOppositeCatInfinity.{u}` from
`op C` to `op D`. -/
def ambientOppositeEdgeFunctor
    (e : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    (ambientOppositeEdgeTarget e).1 ⟶ (ambientOppositeEdgeSource e).1 :=
  catInfinity.homVertexEquiv (ambientOppositeEdgeTarget e) (ambientOppositeEdgeSource e)
    (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u})
      (op (ambientOppositeEdgeSource e)) (op (ambientOppositeEdgeTarget e))
      (ambientOppositeEdgeAsNerveEdge e))

/-- Any functor between quasicategories defines a marked map between their `naturalOverPoint`
markings, because functors preserve invertible edges. -/
private def naturalOverPointMap {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (F : A ⟶ B) :
    (MarkedSSet.naturalOverPoint A).left ⟶ (MarkedSSet.naturalOverPoint B).left where
  hom := F
  map_mem {e} he := by
    have h1 := (mem_naturalOverPoint_iff A e).1 he
    apply (mem_naturalOverPoint_iff B (e ≫ F)).2
    obtain ⟨I⟩ := h1
    refine ⟨(I.map F).ofEq ?_⟩
    exact (SSet.yonedaEquiv_comp e F).symm

private theorem eqToHom_markedSSet_hom {A B : MarkedSSet.{u}} (h : A = B) :
    (eqToHom h).hom = eqToHom (congrArg MarkedSSet.obj h) := by
  subst h; rfl

private theorem label_edge_eq_thickening {B : SmallSimplicialCategory.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj B) :
    (coherentRealizationStdSimplexIso.inv.app ⦋1⦌) ≫
        (coherentRealization.map e ≫ coherentRealizationAdjunction.counit.app B) =
      SSet.yonedaEquiv e := by
  have hGen := coherentRealizationAdjunction_generator
    (X := simplicialNerveFunctor.obj B) (C := B)
    (coherentRealizationAdjunction.counit.app B) e
  have hId : coherentRealizationAdjunction.homEquiv (simplicialNerveFunctor.obj B) B
      (coherentRealizationAdjunction.counit.app B) = 𝟙 (simplicialNerveFunctor.obj B) := by
    rw [Adjunction.homEquiv_apply]
    exact coherentRealizationAdjunction.right_triangle_components B
  rw [hId] at hGen
  exact hGen.symm

set_option backward.isDefEq.respectTransparency false in
/-- On `cosimplicialThickening.obj ⦋1⦌`, construct the canonical diagram morphism from the constant
marked diagram at `ambientMarkedValue (op D)` to the restricted evaluation diagram of an edge `e`. -/
private def edgeThickeningDiagramHom
    (e : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    let E : cosimplicialThickening.{u + 1}.obj ⦋1⦌ ⟶ ambientOppositeQuasicategories.{u} :=
      SSet.yonedaEquiv e
    constMarkedDiagram (cosimplicialThickening.{u + 1}.obj ⦋1⦌)
      (ambientMarkedValue (op (ambientOppositeEdgeTarget e))) ⟶
      (MarkedSimplicialPresheafDiagram.restrict E).obj ambientMarkedEvaluation.{u} := by
  intro E
  let I₁ := cosimplicialThickening.{u + 1}.obj ⦋1⦌
  let C := ambientOppositeEdgeSource e
  let D := ambientOppositeEdgeTarget e
  let M₀ := ambientMarkedValue (op C)
  let M₁ := ambientMarkedValue (op D)
  let F := ambientOppositeEdgeFunctor e
  have : M₀.obj.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  have : M₁.obj.Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  let Fmark : M₁ ⟶ M₀ := naturalOverPointMap ((SSet.uliftFunctor.{u + 1, u}).map F)
  have hE0 : E.obj coherentIntervalSource = op C := by
    have h := coherentNerveEdge_source (C := ambientOppositeQuasicategories.{u}) e
    refine h.symm.trans ?_
    change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) = _
    rw [← edgeEndpointPoint_zero e]; rfl
  have hE1 : E.obj coherentIntervalTarget = op D := by
    have h := coherentNerveEdge_target (C := ambientOppositeQuasicategories.{u}) e
    refine h.symm.trans ?_
    change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) = _
    rw [← edgeEndpointPoint_one e]; rfl
  let G := (MarkedSimplicialPresheafDiagram.restrict E).obj ambientMarkedEvaluation.{u}
  have hVal (z : I₁) : G.value z = ambientMarkedValue (E.obj z) :=
    MarkedSimplicialPresheafDiagram.restrict_value E ambientMarkedEvaluation.{u} z
  let compM (z : I₁) : M₁ ⟶ G.value z :=
    if hz : z.as.down = 0 then
      have hz0 : z = coherentIntervalSource := by
        cases z with | mk a => cases a with | up d => subst hz; rfl
      Fmark ≫ eqToHom ((hVal z).symm ▸ (by rw [hz0, hE0] : M₀ = ambientMarkedValue (E.obj z)))
    else
      have hz1 : z = coherentIntervalTarget := by
        cases z with
        | mk a =>
          cases a with
          | up d =>
            fin_cases d
            · exact (hz rfl).elim
            · rfl
      eqToHom ((hVal z).symm ▸ (by rw [hz1, hE1] : M₁ = ambientMarkedValue (E.obj z)))
  let comp (z : I₁) : (constMarkedDiagram I₁ M₁).diagram.presheaf.value z ⟶
      G.diagram.presheaf.value z := (compM z).hom
  have ha (x y : I₁) :
      (constMarkedDiagram I₁ M₁).diagram.presheaf.action x y ≫ comp x =
        (x ⟶[SSet.{u + 1}] y) ◁ comp y ≫ G.diagram.presheaf.action x y := by
    rcases intervalMarkedShape.{u + 1}.cover x with rfl | rfl <;>
      rcases intervalMarkedShape.{u + 1}.cover y with rfl | rfl
    · -- (0, 0): endo hom is subsingleton
      have hSub : ∀ d : SimplexCategoryᵒᵖ, Subsingleton ((coherentIntervalSource ⟶[SSet.{u + 1}]
          coherentIntervalSource).obj d) := fun ⟨⟨d⟩⟩ ↦ intervalMarkedShape.endo coherentIntervalSource d
      have hGid : G.diagram.presheaf.action coherentIntervalSource coherentIntervalSource =
          snd _ _ := by
        let iG := (λ_ (G.diagram.presheaf.value coherentIntervalSource)).inv ≫
          eId SSet.{u + 1} coherentIntervalSource ▷ (G.diagram.presheaf.value coherentIntervalSource)
        have hiG : snd _ _ ≫ iG = 𝟙 _ := by
          apply CartesianMonoidalCategory.hom_ext
          · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
            exact (hSub d).elim _ _
          · simp [iG]
        rw [← Category.id_comp (G.diagram.presheaf.action _ _), ← hiG, Category.assoc]
        exact (congrArg (snd _ _ ≫ ·) (G.diagram.presheaf.action_id _)).trans (Category.comp_id _)
      rw [hGid]
      change (SimplicialPresheaf.const I₁ M₁.obj).action _ _ ≫ comp _ = _
      rw [SimplicialPresheaf.const_action, whiskerLeft_snd]
      rfl
    · -- (0, 1): forward hom is 𝟙_ SSet via `coherentIntervalPathIso`
      let p01 := coherentIntervalPathIso.{u + 1}
      have hVal0 : M₀ = G.value coherentIntervalSource :=
        (by rw [hE0] : M₀ = ambientMarkedValue (E.obj coherentIntervalSource)).trans (hVal _).symm
      have hVal1 : M₁ = G.value coherentIntervalTarget :=
        (by rw [hE1] : M₁ = ambientMarkedValue (E.obj coherentIntervalTarget)).trans (hVal _).symm
      have hComp0 : comp coherentIntervalSource =
          ((SSet.uliftFunctor.{u + 1, u}).map F) ≫ (eqToHom hVal0).hom := by
        dsimp only [comp, compM]
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
        rfl
      have hComp1 : comp coherentIntervalTarget = (eqToHom hVal1).hom := by
        dsimp only [comp, compM]
        rw [dite_eq_right_of_eq_false (eq_false (by decide))]
      have hEval : (λ_ M₁.obj).inv ≫ (p01.hom ▷ M₁.obj) ≫
          ((coherentIntervalSource ⟶[SSet.{u + 1}] coherentIntervalTarget) ◁ comp coherentIntervalTarget) ≫
            G.diagram.presheaf.action coherentIntervalSource coherentIntervalTarget =
          comp coherentIntervalSource := by
        have hEdgePt : p01.hom ≫ homMap E hE0 hE1 =
            catInfinity.homPointEquiv D C F := by
          have h := coherentNerveEdgeEquiv_apply (C := ambientOppositeQuasicategories.{u})
            (ambientOppositeEdgeAsNerveEdge e)
          apply (SSet.unitHomEquiv _).injective
          change SSet.unitHomEquiv _ (coherentIntervalPathIso.hom ≫ homMap E hE0 hE1) =
            SSet.unitHomEquiv _ (catInfinity.homPointEquiv D C F)
          have h1 : SSet.unitHomEquiv _ (catInfinity.homPointEquiv D C F) =
              (catInfinity.homVertexEquiv D C).symm F := rfl
          rw [h1]
          dsimp only [F, ambientOppositeEdgeFunctor]
          rw [Equiv.symm_apply_apply]
          exact h.symm
        have hGact : G.diagram.presheaf.action coherentIntervalSource coherentIntervalTarget =
            (E.map coherentIntervalSource coherentIntervalTarget ▷ _) ≫
              eval (E.obj coherentIntervalSource) (E.obj coherentIntervalTarget) := by
          change ((SimplicialPresheafDiagram.restrict E).obj
            ambientMarkedEvaluation.{u}.diagram).presheaf.action _ _ = _
          rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction]
          have hAct : ambientMarkedEvaluation.{u}.diagram.presheaf.action
              (E.obj coherentIntervalSource) (E.obj coherentIntervalTarget) =
              eval (E.obj coherentIntervalSource) (E.obj coherentIntervalTarget) :=
            SimplicialPresheaf.ofAction_action (fun x ↦ (ambientMarkedValue x).obj) eval
              eval_id eval_comp (E.obj coherentIntervalSource) (E.obj coherentIntervalTarget)
          rw [hAct]
          rfl
        rw [hGact]
        have hPush : (p01.hom ▷ M₁.obj) ≫
            ((coherentIntervalSource ⟶[SSet.{u + 1}] coherentIntervalTarget) ◁
              comp coherentIntervalTarget) ≫
            (E.map coherentIntervalSource coherentIntervalTarget ▷
              (ambientMarkedValue (E.obj coherentIntervalTarget)).obj) ≫
              eval (E.obj coherentIntervalSource) (E.obj coherentIntervalTarget) =
            ((p01.hom ≫ homMap E hE0 hE1) ▷ M₁.obj) ≫ eval (op C) (op D) ≫
              (eqToHom hVal0).hom := by
          have hStep : ∀ {a0 a1 : ambientOppositeQuasicategories.{u}}
              (ha0 : a0 = op C) (ha1 : a1 = op D)
              (hv0 : M₀.obj = (ambientMarkedValue a0).obj)
              (hv1 : M₁.obj = (ambientMarkedValue a1).obj)
              (m : (coherentIntervalSource ⟶[SSet.{u + 1}] coherentIntervalTarget) ⟶
                (a0 ⟶[SSet.{u + 1}] a1)),
              (p01.hom ▷ M₁.obj) ≫
                ((coherentIntervalSource ⟶[SSet.{u + 1}] coherentIntervalTarget) ◁ eqToHom hv1) ≫
                (m ▷ (ambientMarkedValue a1).obj) ≫ eval a0 a1 =
              ((p01.hom ≫ m ≫ eqToHom (by rw [ha0, ha1])) ▷ M₁.obj) ≫
                eval (op C) (op D) ≫ eqToHom hv0 := by
            rintro _ _ rfl rfl hv0 hv1 m
            simp only [eqToHom_refl, Category.comp_id, whiskerLeft_id, Category.id_comp,
              comp_whiskerRight, Category.assoc]
            rfl
          have he1 : comp coherentIntervalTarget =
              eqToHom (congrArg MarkedSSet.obj hVal1) :=
            hComp1.trans (eqToHom_markedSSet_hom hVal1)
          have he0 : (eqToHom hVal0).hom =
              eqToHom (congrArg MarkedSSet.obj hVal0) :=
            eqToHom_markedSSet_hom hVal0
          rw [he1, he0]
          exact hStep hE0 hE1 (congrArg MarkedSSet.obj hVal0) (congrArg MarkedSSet.obj hVal1)
            (E.map coherentIntervalSource coherentIntervalTarget)
        rw [hPush, hEdgePt, hComp0, ← Category.assoc, ← Category.assoc]
        congr 1
        rw [eval_eq, Category.assoc (λ_ M₁.obj).inv]
        have hInc : catInfinity.homPointEquiv D C F ≫ J (op C) (op D) =
            curry' ((SSet.uliftFunctor.{u + 1, u}).map F) :=
          catInfinity.homPointEquiv_homInclusion F
        rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, hInc]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro v
        rfl
      change (SimplicialPresheaf.const I₁ M₁.obj).action _ _ ≫ comp coherentIntervalSource = _
      rw [SimplicialPresheaf.const_action]
      change snd (coherentIntervalSource ⟶[SSet.{u + 1}] coherentIntervalTarget) M₁.obj ≫
        comp coherentIntervalSource = _
      have hSnd : snd (coherentIntervalSource ⟶[SSet.{u + 1}] coherentIntervalTarget) M₁.obj =
          (p01.inv ▷ M₁.obj) ≫ (λ_ M₁.obj).hom := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
        rfl
      have hLeft : (p01.inv ▷ M₁.obj) ≫ (λ_ M₁.obj).hom ≫
          ((λ_ M₁.obj).inv ≫ (p01.hom ▷ M₁.obj) ≫
            ((coherentIntervalSource ⟶[SSet.{u + 1}] coherentIntervalTarget) ◁ comp coherentIntervalTarget) ≫
              G.diagram.presheaf.action coherentIntervalSource coherentIntervalTarget) =
          (coherentIntervalSource ⟶[SSet.{u + 1}] coherentIntervalTarget) ◁ comp coherentIntervalTarget ≫
            G.diagram.presheaf.action coherentIntervalSource coherentIntervalTarget := by
        simp only [← Category.assoc]
        rw [Category.assoc (p01.inv ▷ M₁.obj) (λ_ M₁.obj).hom (λ_ M₁.obj).inv,
          Iso.hom_inv_id, Category.comp_id, ← comp_whiskerRight, Iso.inv_hom_id,
          id_whiskerRight, Category.id_comp]
      rw [hSnd, Category.assoc, ← hEval]
      exact hLeft
    · -- (1, 0): back hom is empty
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, _⟩
      exact ((intervalMarkedShape.{u + 1}.back d.unop.len).false a).elim
    · -- (1, 1): endo hom is subsingleton
      have hSub : ∀ d : SimplexCategoryᵒᵖ, Subsingleton ((coherentIntervalTarget ⟶[SSet.{u + 1}]
          coherentIntervalTarget).obj d) := fun ⟨⟨d⟩⟩ ↦ intervalMarkedShape.endo coherentIntervalTarget d
      have hGid : G.diagram.presheaf.action coherentIntervalTarget coherentIntervalTarget =
          snd _ _ := by
        let iG := (λ_ (G.diagram.presheaf.value coherentIntervalTarget)).inv ≫
          eId SSet.{u + 1} coherentIntervalTarget ▷ (G.diagram.presheaf.value coherentIntervalTarget)
        have hiG : snd _ _ ≫ iG = 𝟙 _ := by
          apply CartesianMonoidalCategory.hom_ext
          · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
            exact (hSub d).elim _ _
          · simp [iG]
        rw [← Category.id_comp (G.diagram.presheaf.action _ _), ← hiG, Category.assoc]
        exact (congrArg (snd _ _ ≫ ·) (G.diagram.presheaf.action_id _)).trans (Category.comp_id _)
      rw [hGid]
      change (SimplicialPresheaf.const I₁ M₁.obj).action _ _ ≫ comp _ = _
      rw [SimplicialPresheaf.const_action, whiskerLeft_snd]
      rfl
  refine ⟨SimplicialPresheaf.Transformation.ofAction comp ha, fun x g hg ↦ ?_⟩
  have hcomp : SimplicialPresheafDiagram.component
      (SimplicialPresheaf.Transformation.ofAction comp ha) x = (compM x).hom :=
    SimplicialPresheaf.Transformation.mapValue_ofAction comp ha x
  change g ≫ SimplicialPresheafDiagram.component
    (SimplicialPresheaf.Transformation.ofAction comp ha) x ∈ G.marked x
  rw [hcomp]
  exact (compM x).map_mem hg

set_option backward.isDefEq.respectTransparency false in
private theorem edgeThickeningDiagramHom_component_source
    (e : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    let E : cosimplicialThickening.{u + 1}.obj ⦋1⦌ ⟶ ambientOppositeQuasicategories.{u} :=
      SSet.yonedaEquiv e
    let C := ambientOppositeEdgeSource e
    let D := ambientOppositeEdgeTarget e
    haveI : (ambientMarkedValue (op C)).obj.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
    haveI : (ambientMarkedValue (op D)).obj.Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
    MarkedSimplicialPresheafDiagram.component (edgeThickeningDiagramHom e) coherentIntervalSource =
      naturalOverPointMap ((SSet.uliftFunctor.{u + 1, u}).map (ambientOppositeEdgeFunctor e)) ≫
        eqToHom (show ambientMarkedValue (op C) =
            ((MarkedSimplicialPresheafDiagram.restrict E).obj ambientMarkedEvaluation.{u}).value
              coherentIntervalSource from by
          rw [MarkedSimplicialPresheafDiagram.restrict_value]
          have h := coherentNerveEdge_source (C := ambientOppositeQuasicategories.{u}) e
          rw [← h]
          change ambientMarkedValue (op C) =
            ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
              (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)))
          rw [← edgeEndpointPoint_zero e]) := by
  intro E C D
  apply MarkedSSet.hom_ext
  dsimp only [edgeThickeningDiagramHom, MarkedSimplicialPresheafDiagram.component,
    MarkedSimplicialPresheafDiagram.forget, SimplicialPresheafDiagram.component]
  rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true rfl)]

set_option backward.isDefEq.respectTransparency false in
private theorem edgeThickeningDiagramHom_component_target
    (e : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    let E : cosimplicialThickening.{u + 1}.obj ⦋1⦌ ⟶ ambientOppositeQuasicategories.{u} :=
      SSet.yonedaEquiv e
    MarkedSimplicialPresheafDiagram.component (edgeThickeningDiagramHom e) coherentIntervalTarget =
      eqToHom (show ambientMarkedValue (op (ambientOppositeEdgeTarget e)) =
          ((MarkedSimplicialPresheafDiagram.restrict E).obj ambientMarkedEvaluation.{u}).value
            coherentIntervalTarget from by
        rw [MarkedSimplicialPresheafDiagram.restrict_value]
        have h := coherentNerveEdge_target (C := ambientOppositeQuasicategories.{u}) e
        rw [← h]
        change ambientMarkedValue (op (ambientOppositeEdgeTarget e)) =
          ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
            (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)))
        rw [← edgeEndpointPoint_one e]) := by
  intro E
  apply MarkedSSet.hom_ext
  dsimp only [edgeThickeningDiagramHom, MarkedSimplicialPresheafDiagram.component,
    MarkedSimplicialPresheafDiagram.forget, SimplicialPresheafDiagram.component]
  rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false (by decide))]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Along any edge `e : Δ[1] ⟶ ambientOppositeCatInfinity.{u}`, the pullback functor associated to
`IntervalCorrespondence.ofEdge ambientUniversalProjection.{u}.hom e` agrees up to homotopy, across
canonical categorical equivalences on the two fibers, with the universe lift of
`ambientOppositeEdgeFunctor e`. -/
theorem ambientUniversalEdgePullback_areHomotopic
    (e : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    (g : pullback ambientUniversalProjection.{u}.hom (edgeEndpointPoint e 1) ⟶
      pullback ambientUniversalProjection.{u}.hom (edgeEndpointPoint e 0))
    (hg : (IntervalCorrespondence.ofEdge ambientUniversalProjection.{u}.hom e).IsAssociatedRight g) :
    ∃ (u₁ : (ambientMarkedValue (op (ambientOppositeEdgeTarget e))).obj ⟶
        pullback ambientUniversalProjection.{u}.hom (edgeEndpointPoint e 1))
      (u₀ : (ambientMarkedValue (op (ambientOppositeEdgeSource e))).obj ⟶
        pullback ambientUniversalProjection.{u}.hom (edgeEndpointPoint e 0)),
      SSet.categoricalEquivalences u₁ ∧ SSet.categoricalEquivalences u₀ ∧
        AreHomotopic (u₁ ≫ g)
          ((SSet.uliftFunctor.{u + 1, u}).map (ambientOppositeEdgeFunctor e) ≫ u₀) := by
  let S := ambientOppositeCatInfinity.{u}
  let B := ambientOppositeQuasicategories.{u}
  let ψ := coherentRealizationAdjunction.counit.app B
  let B₁ := coherentRealization.obj (Δ[1] : SSet.{u + 1})
  let B₀ := coherentRealization.obj (straighteningBasePoint : SSet.{u + 1})
  let I₁ := cosimplicialThickening.{u + 1}.obj ⦋1⦌
  let eI : B₁ ≅ I₁ := coherentRealizationStdSimplexIso.app ⦋1⦌
  let label_e := coherentRealization.map e ≫ ψ
  let E : I₁ ⟶ B := SSet.yonedaEquiv e
  have hLabelE : eI.hom ≫ E = label_e := by
    have h0 := label_edge_eq_thickening e
    change eI.inv ≫ label_e = E at h0
    rw [← h0, ← Category.assoc, eI.hom_inv_id, Category.id_comp]
  let C := ambientOppositeEdgeSource e
  let D := ambientOppositeEdgeTarget e
  let M₀ := ambientMarkedValue (op C)
  let M₁ := ambientMarkedValue (op D)
  let F := ambientOppositeEdgeFunctor e
  have : M₀.obj.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  have : M₁.obj.Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  let Fmark : M₁ ⟶ M₀ := naturalOverPointMap ((SSet.uliftFunctor.{u + 1, u}).map F)
  let G := (MarkedSimplicialPresheafDiagram.restrict label_e).obj ambientMarkedEvaluation.{u}
  have hResEq : (MarkedSimplicialPresheafDiagram.restrict eI.hom).obj
      ((MarkedSimplicialPresheafDiagram.restrict E).obj ambientMarkedEvaluation.{u}) = G := by
    change (MarkedSimplicialPresheafDiagram.restrict (eI.hom ≫ E)).obj ambientMarkedEvaluation.{u} = G
    rw [hLabelE]
  let β : constMarkedDiagram B₁ M₁ ⟶ G :=
    ((MarkedSimplicialPresheafDiagram.restrict eI.hom).map (edgeThickeningDiagramHom e)) ≫
      eqToHom hResEq
  let t : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.from _
  let eConstNat := coherentMarkedUnstraighteningPullbackIso t (coherentRealization.map t) (𝟙 B₁)
    straighteningPointIdentity (Category.id_comp _).symm
  let eConst : (Over.pullback (MarkedSSet.sharp.map t)).obj
      ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
        (markedPointConstantDiagram M₁)) ≅
      (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).obj (constMarkedDiagram B₁ M₁) :=
    eConstNat.app (markedPointConstantDiagram M₁)
  let UM₁ := (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
    (markedPointConstantDiagram M₁)
  let prodToPb (M : MarkedSSet.{u + 1}) :
      MarkedSSetOver.mk (M ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 1})) (snd _ _) ⟶
        (Over.pullback (MarkedSSet.sharp.map t)).obj
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
            (markedPointConstantDiagram M)) :=
    Over.homMk
      (pullback.lift (fst _ _ ≫ markedPointUnitComparison M) (snd _ _)
        (MarkedSSet.isTerminalSharpPoint.hom_ext _ _))
      (pullback.lift_snd _ _ _)
  let ePull : (Over.pullback (MarkedSSet.sharp.map e)).obj ambientMarkedUniversalProjection.{u} ≅
      (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).obj G :=
    (coherentMarkedUnstraighteningPullbackIso e label_e (𝟙 B₁) ψ
      (Category.id_comp label_e).symm).app ambientMarkedEvaluation.{u}
  let H_marked : MarkedSSetOver.mk (M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 1})) (snd _ _) ⟶
      (Over.pullback (MarkedSSet.sharp.map e)).obj ambientMarkedUniversalProjection.{u} :=
    prodToPb M₁ ≫ eConst.hom ≫ (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β ≫ ePull.inv
  let eForget := forgetMarkedPullbackIso e ambientMarkedUniversalProjection.{u}
  let H : M₁.obj ⊗ (Δ[1] : SSet.{u + 1}) ⟶ pullback ambientUniversalProjection.{u}.hom e :=
    H_marked.left.hom ≫ eForget.hom.left
  have hHover : H ≫ pullback.snd ambientUniversalProjection.{u}.hom e = snd M₁.obj (Δ[1] : SSet.{u + 1}) := by
    dsimp only [H]
    rw [Category.assoc]
    have hw1 : eForget.hom.left ≫ pullback.snd ambientUniversalProjection.{u}.hom e =
        ((Over.pullback (MarkedSSet.sharp.map e)).obj ambientMarkedUniversalProjection.{u}).hom.hom :=
      Over.w eForget.hom
    rw [hw1]
    exact congrArg MarkedSSet.Hom.hom (Over.w H_marked)
  have hp_e : IsCartesianFibration (pullback.snd ambientUniversalProjection.{u}.hom e) :=
    isCartesianFibration_of_isPullback
      (IsPullback.of_hasPullback ambientUniversalProjection.{u}.hom e)
      isCartesianFibration_ambientUniversalProjection
  have hHcart : ∀ x : M₁.obj _⦋0⦌,
      IsCartesianEdge (pullback.snd ambientUniversalProjection.{u}.hom e)
        (IntervalCorrespondence.intervalEdge x ≫ H) := by
    intro x
    let ix : MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 1}) ⟶ M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 1}) :=
      { hom := IntervalCorrespondence.intervalEdge x
        map_mem := fun {a} _ ↦ by
          change (a ≫ IntervalCorrespondence.intervalEdge x ≫ fst _ _ ∈ M₁.marked) ∧ True
          refine ⟨?_, trivial⟩
          have hf : IntervalCorrespondence.intervalEdge x ≫ fst M₁.obj (Δ[1] : SSet.{u + 1}) =
              SSet.const x := lift_fst _ _
          rw [hf, SSet.comp_const]
          exact M₁.const_mem x }
    have hMark : IntervalCorrespondence.intervalEdge x ≫ H_marked.left.hom ∈
        ((Over.pullback (MarkedSSet.sharp.map e)).obj ambientMarkedUniversalProjection.{u}).left.marked := by
      simpa only [Category.id_comp, MarkedSSet.comp_hom] using
        (ix ≫ H_marked.left).map_mem (e := 𝟙 (Δ[1] : SSet.{u + 1})) trivial
    have hMarkAmb : (IntervalCorrespondence.intervalEdge x ≫ H) ≫
        pullback.fst ambientUniversalProjection.{u}.hom e ∈
          ambientMarkedUniversalProjection.{u}.left.marked := by
      have hfst : eForget.hom.left ≫ pullback.fst ambientUniversalProjection.{u}.hom e =
          (pullback.fst ambientMarkedUniversalProjection.{u}.hom (MarkedSSet.sharp.map e)).hom :=
        IsPullback.isoPullback_hom_fst _
      dsimp only [H]
      rw [Category.assoc, Category.assoc, hfst, ← Category.assoc]
      exact (pullback.fst ambientMarkedUniversalProjection.{u}.hom
        (MarkedSSet.sharp.map e)).map_mem hMark
    have hMarkNat : (IntervalCorrespondence.intervalEdge x ≫ H) ≫
        pullback.fst ambientUniversalProjection.{u}.hom e ∈
          (MarkedSSet.natural ambientUniversalProjection.{u}.hom
            isCartesianFibration_ambientUniversalProjection).marked := by
      have hEq : ambientMarkedUniversalProjection.{u}.left =
          MarkedSSet.natural ambientUniversalProjection.{u}.hom
            isCartesianFibration_ambientUniversalProjection :=
        ambientMarkedUniversalProjection_eq_natural.{u}
      have hMem : ∀ {M N : MarkedSSet.{u + 1}} (h : M = N)
          {k : (Δ[1] : SSet.{u + 1}) ⟶ M.obj},
          k ∈ M.marked → k ≫ eqToHom (congrArg MarkedSSet.obj h) ∈ N.marked := by
        rintro M _ rfl k hk; simpa only [eqToHom_refl, Category.comp_id] using hk
      simpa only [eqToHom_refl, Category.comp_id] using hMem hEq hMarkAmb
    exact isCartesianEdge_of_isPullback
      (IsPullback.of_hasPullback ambientUniversalProjection.{u}.hom e) _ hMarkNat
  let e1 := SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u}.hom e 1
  let e0 := SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u}.hom e 0
  let u₁ : M₁.obj ⟶ pullback ambientUniversalProjection.{u}.hom (edgeEndpointPoint e 1) :=
    pullback.lift (IntervalCorrespondence.intervalFace M₁.obj 1 ≫ H)
      (stdSimplex.isTerminalObj₀.from M₁.obj)
      (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e1.hom
  let w₀ : M₁.obj ⟶ pullback ambientUniversalProjection.{u}.hom (edgeEndpointPoint e 0) :=
    pullback.lift (IntervalCorrespondence.intervalFace M₁.obj 0 ≫ H)
      (stdSimplex.isTerminalObj₀.from M₁.obj)
      (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e0.hom
  obtain ⟨G', hG'⟩ := hg
  let H' : M₁.obj ⊗ (Δ[1] : SSet.{u + 1}) ⟶ pullback ambientUniversalProjection.{u}.hom e :=
    (u₁ ▷ (Δ[1] : SSet.{u + 1})) ≫ G'.hom
  have hOver' : H' ≫ pullback.snd ambientUniversalProjection.{u}.hom e = snd M₁.obj (Δ[1] : SSet.{u + 1}) := by
    dsimp only [H']
    rw [Category.assoc]
    exact (congrArg ((u₁ ▷ (Δ[1] : SSet.{u + 1})) ≫ ·) G'.over).trans (whiskerRight_snd _ _)
  have hTarget : IntervalCorrespondence.intervalFace M₁.obj 1 ≫ H =
      IntervalCorrespondence.intervalFace M₁.obj 1 ≫ H' := by
    have hFace : IntervalCorrespondence.intervalFace M₁.obj 1 ≫ (u₁ ▷ (Δ[1] : SSet.{u + 1})) =
        u₁ ≫ IntervalCorrespondence.intervalFace _ 1 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    have hRHS : IntervalCorrespondence.intervalFace M₁.obj 1 ≫ H' =
        u₁ ≫ (IntervalCorrespondence.ofEdge ambientUniversalProjection.{u}.hom e).targetInclusion := by
      dsimp only [H']
      rw [← Category.assoc, hFace, Category.assoc]
      exact congrArg (u₁ ≫ ·) G'.atTarget
    rw [hRHS]
    dsimp only [u₁]
    rw [Category.assoc]
    change _ = pullback.lift (IntervalCorrespondence.intervalFace M₁.obj 1 ≫ H) _ _ ≫
      e1.hom ≫ e1.inv ≫ pullback.fst _ _
    rw [e1.hom_inv_id_assoc, pullback.lift_fst]
  have hCart' : ∀ x : M₁.obj _⦋0⦌,
      IsCartesianEdge (pullback.snd ambientUniversalProjection.{u}.hom e)
        (IntervalCorrespondence.intervalEdge x ≫ H') := by
    intro x
    dsimp only [H']
    have hEdge : IntervalCorrespondence.intervalEdge x ≫ (u₁ ▷ (Δ[1] : SSet.{u + 1})) =
        IntervalCorrespondence.intervalEdge (u₁.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
    rw [← Category.assoc, hEdge]
    exact hG' (u₁.app (op ⦋0⦌) x)
  have hFib := areHomotopic_of_cartesian_cylinders hp_e H H' hHover hOver' hTarget hHcart hCart'
  have hEqH' : pullback.lift (IntervalCorrespondence.intervalFace M₁.obj 0 ≫ H')
      (stdSimplex.isTerminalObj₀.from M₁.obj)
      (by rw [Category.assoc, hOver', lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e0.hom =
      u₁ ≫ g := by
    have hFace0 : IntervalCorrespondence.intervalFace M₁.obj 0 ≫ H' =
        u₁ ≫ g ≫ (IntervalCorrespondence.ofEdge ambientUniversalProjection.{u}.hom e).sourceInclusion := by
      dsimp only [H']
      have hFace : IntervalCorrespondence.intervalFace M₁.obj 0 ≫ (u₁ ▷ (Δ[1] : SSet.{u + 1})) =
          u₁ ≫ IntervalCorrespondence.intervalFace _ 0 := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [← Category.assoc, hFace, Category.assoc]
      exact congrArg (u₁ ≫ ·) G'.atSource
    have hL : pullback.lift (IntervalCorrespondence.intervalFace M₁.obj 0 ≫ H')
        (stdSimplex.isTerminalObj₀.from M₁.obj)
        (by rw [Category.assoc, hOver', lift_snd]; exact (SSet.comp_const _ _).symm) =
        u₁ ≫ g ≫ e0.inv := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, hFace0]; rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hL]
    simp only [Category.assoc, e0.inv_hom_id, Category.comp_id]
  have hHomU1g : AreHomotopic (u₁ ≫ g) w₀ :=
    hEqH' ▸ (hFib.comp_right e0.hom).symm
  -- Helper: pull back any marked cylinder `prodToPb M ≫ eConstNat.app _ ≫ U_{B₁}(γ) ≫ ePull.inv`
  -- along `pt i := SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]`.
  let pt (i : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) :=
    SSet.const (stdSimplex.obj₀Equiv.symm i)
  let pb (i : Fin 2) := Over.pullback (MarkedSSet.sharp.map (pt i))
  let ePtUnstr (i : Fin 2) :=
    coherentMarkedUnstraighteningPullbackIso (pt i) (coherentRealization.map (pt i))
      straighteningPointIdentity (𝟙 B₁) (Category.id_comp _).symm
  -- Natural isomorphism `Φ i : markedPointUnstraighteningFunctor ≅ markedPointUnstraighteningFunctor`
  -- measuring the base-change composition `pt i ≫ t = 𝟙 Δ[0]`.
  let eCompPtT (i : Fin 2) :
      Over.pullback (MarkedSSet.sharp.map t) ⋙ pb i ≅ 𝟭 (MarkedSSetOver (Δ[0] : SSet.{u + 1})) :=
    NatIso.ofComponents
      (fun X ↦ Over.isoMk
        { hom := pullback.fst _ _ ≫ pullback.fst _ _
          inv := pullback.lift
            (pullback.lift (𝟙 X.left) (X.hom ≫ MarkedSSet.sharp.map (pt i))
              (MarkedSSet.isTerminalSharpPoint.hom_ext _ _))
            X.hom (pullback.lift_snd _ _ _)
          hom_inv_id := by
            apply pullback.hom_ext
            · apply pullback.hom_ext
              · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
                exact congrArg (pullback.fst _ _ ≫ ·) (Category.comp_id _)
              · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
                  Category.id_comp]
                rw [← Category.assoc (pullback.fst _ _), ← Category.assoc _ X.hom,
                  MarkedSSet.isTerminalSharpPoint.hom_ext
                    ((pullback.fst _ _ ≫ pullback.fst _ _) ≫ X.hom) (pullback.snd _ _)]
                exact pullback.condition.symm
            · exact MarkedSSet.isTerminalSharpPoint.hom_ext _ _
          inv_hom_id := by simp }
        (MarkedSSet.isTerminalSharpPoint.hom_ext _ _))
      (fun {X Y} f ↦ by
        apply Over.OverMorphism.ext
        simp [pb, Over.pullback_map_left, Category.assoc])
  have hResConstEq (i : Fin 2) (M : MarkedSSet.{u + 1}) :
      (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).obj
        (constMarkedDiagram B₁ M) = markedPointConstantDiagram M := by
    have h : coherentRealization.map (pt i) ≫ coherentRealization.map t = 𝟙 B₀ := by
      rw [← coherentRealization.map_comp,
        show pt i ≫ t = 𝟙 (Δ[0] : SSet.{u + 1}) from stdSimplex.isTerminalObj₀.hom_ext _ _,
        coherentRealization.map_id]
    have hComp : (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).obj
        ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map t)).obj
          (markedPointConstantDiagram M)) =
        (MarkedSimplicialPresheafDiagram.restrict
          (coherentRealization.map (pt i) ≫ coherentRealization.map t)).obj
          (markedPointConstantDiagram M) := rfl
    change (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).obj
        ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map t)).obj
          (markedPointConstantDiagram M)) = markedPointConstantDiagram M
    rw [hComp, h]
    rfl
  let resConstIso (i : Fin 2) (M : MarkedSSet.{u + 1}) :
      (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).obj
        (constMarkedDiagram B₁ M) ≅ markedPointConstantDiagram M :=
    eqToIso (hResConstEq i M)
  let Φ (i : Fin 2) (M : MarkedSSet.{u + 1}) :
      markedPointUnstraighteningFunctor.obj M ≅ markedPointUnstraighteningFunctor.obj M :=
    (Over.forget _).mapIso
      (((eCompPtT i).symm.app ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
          (markedPointConstantDiagram M))) ≪≫
        (pb i).mapIso (eConstNat.app (markedPointConstantDiagram M)) ≪≫
        (ePtUnstr i).app (constMarkedDiagram B₁ M) ≪≫
        (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).mapIso
          (resConstIso i M))
  have hΦnat (i : Fin 2) {M N : MarkedSSet.{u + 1}} (f : M ⟶ N) :
      (Φ i M).hom ≫ markedPointUnstraighteningFunctor.map f =
        markedPointUnstraighteningFunctor.map f ≫ (Φ i N).hom := by
    let UM := (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
      (markedPointConstantDiagram M)
    let UN := (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
      (markedPointConstantDiagram N)
    let fDiag := markedPointConstantDiagramMap f
    let Uf := (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map fDiag
    let fConst := (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map t)).map fDiag
    have h1 := ((eCompPtT i).symm.hom.naturality Uf).symm
    have h2 := congrArg ((pb i).map ·) (eConstNat.hom.naturality fDiag).symm
    have h3 := ((ePtUnstr i).hom.naturality fConst).symm
    have h4 : (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map
        fConst ≫ (resConstIso i N).hom = (resConstIso i M).hom ≫ fDiag := by
      apply MarkedSimplicialPresheafDiagram.Hom.ext
      apply SimplicialPresheafDiagram.hom_ext
      intro x
      change SimplicialPresheafDiagram.component
        (((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map fConst).hom ≫
          (resConstIso i N).hom.hom) x =
        SimplicialPresheafDiagram.component ((resConstIso i M).hom.hom ≫ fDiag.hom) x
      rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp]
      have hL : SimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map fConst).hom x =
          f.hom := by
        change SimplicialPresheafDiagram.component fDiag.hom _ = f.hom
        exact pointConstantMap_component f _
      have hR : SimplicialPresheafDiagram.component fDiag.hom x = f.hom :=
        pointConstantMap_component f x
      have hCompEq (Z : MarkedSSet.{u + 1}) :
          SimplicialPresheafDiagram.component (resConstIso i Z).hom.hom x = 𝟙 Z.obj := by
        dsimp only [resConstIso]
        have hEqComp : ∀ {P Q : MarkedSimplicialPresheafDiagram B₀} (h : P = Q)
            (hP : P.diagram.presheaf.value x = Z.obj) (hQ : Q.diagram.presheaf.value x = Z.obj),
            SimplicialPresheafDiagram.component (eqToHom h).hom x = eqToHom (hP.trans hQ.symm) := by
          rintro P _ rfl _ _
          simp only [eqToHom_refl]
          exact SimplicialPresheafDiagram.component_id P.diagram x
        exact (hEqComp (hResConstEq i Z) rfl rfl).trans (eqToHom_refl Z.obj _)
      rw [hL, hR, hCompEq M, hCompEq N]
      exact (Category.comp_id f.hom).trans (Category.id_comp f.hom).symm
    have hTot :
        (((eCompPtT i).symm.app UM).hom ≫
          (pb i).map (eConstNat.app (markedPointConstantDiagram M)).hom ≫
          ((ePtUnstr i).app (constMarkedDiagram B₁ M)).hom ≫
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M).hom) ≫
            Uf =
        Uf ≫
          (((eCompPtT i).symm.app UN).hom ≫
            (pb i).map (eConstNat.app (markedPointConstantDiagram N)).hom ≫
            ((ePtUnstr i).app (constMarkedDiagram B₁ N)).hom ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i N).hom) := by
      have hStep4 :
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M).hom ≫ Uf =
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
              ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map fConst) ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i N).hom := by
        rw [← Functor.map_comp, ← Functor.map_comp, h4]
      have hStep3 :
          ((ePtUnstr i).app (constMarkedDiagram B₁ M)).hom ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
              ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map fConst) =
          (pb i).map ((coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map fConst) ≫
            ((ePtUnstr i).app (constMarkedDiagram B₁ N)).hom :=
        ((ePtUnstr i).hom.naturality fConst).symm
      have hStep2 :
          (pb i).map (eConstNat.app (markedPointConstantDiagram M)).hom ≫
            (pb i).map ((coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map fConst) =
          (pb i).map ((Over.pullback (MarkedSSet.sharp.map t)).map Uf) ≫
            (pb i).map (eConstNat.app (markedPointConstantDiagram N)).hom := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg ((pb i).map ·) (eConstNat.hom.naturality fDiag).symm
      have hStep1 :
          ((eCompPtT i).symm.app UM).hom ≫
            (pb i).map ((Over.pullback (MarkedSSet.sharp.map t)).map Uf) =
          Uf ≫ ((eCompPtT i).symm.app UN).hom :=
        ((eCompPtT i).symm.hom.naturality Uf).symm
      calc
        _ = ((eCompPtT i).symm.app UM).hom ≫
              (pb i).map (eConstNat.app (markedPointConstantDiagram M)).hom ≫
              ((ePtUnstr i).app (constMarkedDiagram B₁ M)).hom ≫
              ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M).hom ≫ Uf) := by
            simp only [Category.assoc]
        _ = ((eCompPtT i).symm.app UM).hom ≫
              (pb i).map (eConstNat.app (markedPointConstantDiagram M)).hom ≫
              (((ePtUnstr i).app (constMarkedDiagram B₁ M)).hom ≫
                (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
                  ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map fConst)) ≫
              (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i N).hom := by
            rw [hStep4]; simp only [Category.assoc]
        _ = ((eCompPtT i).symm.app UM).hom ≫
              ((pb i).map (eConstNat.app (markedPointConstantDiagram M)).hom ≫
                (pb i).map ((coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map fConst)) ≫
              ((ePtUnstr i).app (constMarkedDiagram B₁ N)).hom ≫
              (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i N).hom := by
            rw [hStep3]; simp only [Category.assoc]
        _ = (((eCompPtT i).symm.app UM).hom ≫
              (pb i).map ((Over.pullback (MarkedSSet.sharp.map t)).map Uf)) ≫
              (pb i).map (eConstNat.app (markedPointConstantDiagram N)).hom ≫
              ((ePtUnstr i).app (constMarkedDiagram B₁ N)).hom ≫
              (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i N).hom := by
            rw [hStep2]; simp only [Category.assoc]
        _ = _ := by
            rw [hStep1]; simp only [Category.assoc]
    exact congrArg Over.Hom.left hTot
  -- Now compare the fiber map extracted from `H` at vertex `i : Fin 2` with the diagram morphism
  -- `restrict (C[pt i]) β` via `Over.pullback (sharp.map (pt i))`!
  let resFiberIso (i : Fin 2) :
      pullback ambientUniversalProjection.{u}.hom (edgeEndpointPoint e i) ≅
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
          ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).obj G)).left.obj := by
    let eA : pullback ambientUniversalProjection.{u}.hom (edgeEndpointPoint e i) ≅
        pullback (pullback.snd ambientUniversalProjection.{u}.hom e) (pt i) :=
      (SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u}.hom e i).symm
    let eB : Over.mk (pullback.snd (pullback.snd ambientUniversalProjection.{u}.hom e) (pt i)) ≅
        (MarkedSSet.forgetOver _).obj
          ((pb i).obj ((Over.pullback (MarkedSSet.sharp.map e)).obj
            ambientMarkedUniversalProjection.{u})) :=
      (Over.pullback (pt i)).mapIso eForget.symm ≪≫
        (forgetMarkedPullbackIso (pt i)
          ((Over.pullback (MarkedSSet.sharp.map e)).obj ambientMarkedUniversalProjection.{u})).symm
    let eC : (pb i).obj ((Over.pullback (MarkedSSet.sharp.map e)).obj
          ambientMarkedUniversalProjection.{u}) ≅
        (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
          ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).obj G) :=
      (pb i).mapIso ePull ≪≫ (ePtUnstr i).app G
    exact eA ≪≫ (Over.forget _).mapIso eB ≪≫
      MarkedSSet.forget.mapIso ((Over.forget _).mapIso eC)
  -- Key naturality equation at `i : Fin 2`:
  -- pulling back `H` at `i` and applying `resFiberIso i` equals
  -- `(markedPointUnitComparison M₁).hom ≫ (Φ i M₁).hom ≫ U_{B₀}(restrict (pt i) β)`.
  have hEndpoint (i : Fin 2) :
      (pullback.lift (IntervalCorrespondence.intervalFace M₁.obj i ≫ H)
        (stdSimplex.isTerminalObj₀.from M₁.obj)
        (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫
        (SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u}.hom e i).hom) ≫
          (resFiberIso i).hom =
        (markedPointUnitComparison M₁).hom ≫ (Φ i M₁).hom.hom ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((resConstIso i M₁).inv ≫
              (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β)).left.hom := by
    -- Pull back `H_marked` in `MarkedSSetOver Δ[1]` along `sharp.map (pt i)`.
    let faceM : MarkedSSetOver.mk M₁ (stdSimplex.isTerminalObj₀.from M₁.obj) ⟶
        (pb i).obj (MarkedSSetOver.mk (M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 1})) (snd _ _)) :=
      Over.homMk
        (pullback.lift
          (lift (𝟙 M₁) (MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i)))
          (MarkedSSet.isTerminalSharpPoint.from M₁)
          (lift_snd _ _))
        (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
    have hLeft :
        faceM ≫ (pb i).map (prodToPb M₁) ≫
          ((eCompPtT i).hom.app ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
            (markedPointConstantDiagram M₁))) =
        Over.homMk (markedPointUnitComparison M₁) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _) := by
      apply Over.OverMorphism.ext
      -- Unfold `(eCompPtT i).hom` as the pullback projection onto `UM₁`.
      have hCompPrj :
          ((eCompPtT i).hom.app UM₁).left =
            pullback.fst _ _ ≫ pullback.fst _ _ := rfl
      change faceM.left ≫ ((pb i).map (prodToPb M₁)).left ≫ ((eCompPtT i).hom.app UM₁).left =
        markedPointUnitComparison M₁
      rw [hCompPrj]
      simp only [faceM, pb, prodToPb, Over.homMk_left, Over.pullback_map_left]
      erw [pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst,
        lift_fst_assoc, Category.id_comp]
    have hPulled :
        faceM ≫ (pb i).map H_marked ≫ (pb i).map ePull.hom ≫ ((ePtUnstr i).app G).hom =
        Over.homMk (markedPointUnitComparison M₁) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _) ≫
          ((eCompPtT i).symm.app UM₁).hom ≫
          (pb i).map eConst.hom ≫
          ((ePtUnstr i).app (constMarkedDiagram B₁ M₁)).hom ≫
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β) := by
      have hNatβ : ((pb i).map ((coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β)) ≫
          ((ePtUnstr i).app G).hom =
          ((ePtUnstr i).app (constMarkedDiagram B₁ M₁)).hom ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
              ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β) :=
        (ePtUnstr i).hom.naturality β
      have hPullCancel : (pb i).map ePull.inv ≫ (pb i).map ePull.hom = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      have hCompCancel : ((eCompPtT i).hom.app UM₁) ≫ ((eCompPtT i).symm.app UM₁).hom = 𝟙 _ :=
        (eCompPtT i).hom_inv_id_app UM₁
      calc
        _ = faceM ≫ (pb i).map (prodToPb M₁) ≫ (pb i).map eConst.hom ≫
              (pb i).map ((coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β) ≫
              ((pb i).map ePull.inv ≫ (pb i).map ePull.hom) ≫ ((ePtUnstr i).app G).hom := by
            simp only [H_marked, CategoryTheory.Functor.map_comp, Category.assoc]
        _ = faceM ≫ (pb i).map (prodToPb M₁) ≫ (pb i).map eConst.hom ≫
              (pb i).map ((coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β) ≫
              ((ePtUnstr i).app G).hom := by
            rw [hPullCancel, Category.id_comp]
        _ = (faceM ≫ (pb i).map (prodToPb M₁) ≫ ((eCompPtT i).hom.app UM₁)) ≫
              ((eCompPtT i).symm.app UM₁).hom ≫ (pb i).map eConst.hom ≫
              ((ePtUnstr i).app (constMarkedDiagram B₁ M₁)).hom ≫
              (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
                ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β) := by
            rw [hNatβ]
            simp only [Category.assoc]
            rw [← Category.assoc ((eCompPtT i).hom.app UM₁) ((eCompPtT i).symm.app UM₁).hom,
              hCompCancel, Category.id_comp]
        _ = _ := by rw [hLeft]
    -- Compare the underlying simplicial map of `faceM ≫ (pb i).map H_marked` with the lift of `H`.
    have hFaceCond : (IntervalCorrespondence.intervalFace M₁.obj i ≫ H) ≫
        ((Over.pullback e).obj ((MarkedSSet.forgetOver ambientOppositeCatInfinity.{u}).obj
          ambientMarkedUniversalProjection.{u})).hom =
        stdSimplex.isTerminalObj₀.from M₁.obj ≫ pt i := by
      rw [Category.assoc]
      change IntervalCorrespondence.intervalFace M₁.obj i ≫ H ≫
        pullback.snd ambientUniversalProjection.{u}.hom e = _
      rw [hHover, lift_snd]
      exact (SSet.comp_const _ _).symm
    have hLiftEq :
        pullback.lift (IntervalCorrespondence.intervalFace M₁.obj i ≫ H)
          (stdSimplex.isTerminalObj₀.from M₁.obj) hFaceCond ≫
          ((Over.pullback (pt i)).map eForget.inv).left ≫
          ((forgetMarkedPullbackIso (pt i)
            ((Over.pullback (MarkedSSet.sharp.map e)).obj
              ambientMarkedUniversalProjection.{u})).inv).left =
        (faceM ≫ (pb i).map H_marked).left.hom := by
      let qE := ((Over.pullback (MarkedSSet.sharp.map e)).obj
        ambientMarkedUniversalProjection.{u}).hom
      apply ((IsPullback.of_hasPullback qE (MarkedSSet.sharp.map (pt i))).map
        MarkedSSet.forget).hom_ext
      · change _ ≫ (pullback.fst qE (MarkedSSet.sharp.map (pt i))).hom =
          (faceM.left ≫ ((pb i).map H_marked).left).hom ≫
            (pullback.fst qE (MarkedSSet.sharp.map (pt i))).hom
        have h1 : ((forgetMarkedPullbackIso (pt i) _).inv).left ≫
            (pullback.fst qE (MarkedSSet.sharp.map (pt i))).hom =
            pullback.fst ((MarkedSSet.forgetOver (Δ[1] : SSet.{u + 1})).obj
              ((Over.pullback (MarkedSSet.sharp.map e)).obj ambientMarkedUniversalProjection.{u})).hom
              (pt i) := IsPullback.isoPullback_inv_fst _
        have h2 : ((Over.pullback (pt i)).map eForget.inv).left ≫
            pullback.fst ((MarkedSSet.forgetOver (Δ[1] : SSet.{u + 1})).obj
              ((Over.pullback (MarkedSSet.sharp.map e)).obj ambientMarkedUniversalProjection.{u})).hom
              (pt i) =
            pullback.fst ((Over.pullback e).obj
              ((MarkedSSet.forgetOver ambientOppositeCatInfinity.{u}).obj
                ambientMarkedUniversalProjection.{u})).hom (pt i) ≫ eForget.inv.left :=
          pullback.lift_fst _ _ _
        rw [Category.assoc, Category.assoc, h1, h2, pullback.lift_fst_assoc]
        dsimp only [H]
        rw [Category.assoc, Category.assoc, show eForget.hom.left ≫ eForget.inv.left = 𝟙 _ from
          congrArg Over.Hom.left eForget.hom_inv_id]
        erw [Category.comp_id]
        have hR : (faceM.left ≫ ((pb i).map H_marked).left) ≫
            pullback.fst qE (MarkedSSet.sharp.map (pt i)) =
            lift (𝟙 M₁) (MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i)) ≫
              H_marked.left := by
          simp only [faceM, pb, Over.homMk_left, Over.pullback_map_left, Category.assoc]
          erw [pullback.lift_fst, pullback.lift_fst_assoc]
        have hFaceEq : IntervalCorrespondence.intervalFace M₁.obj i =
            (lift (𝟙 M₁) (MarkedSSet.isTerminalSharpPoint.from M₁ ≫
              MarkedSSet.sharp.map (pt i))).hom := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [IntervalCorrespondence.intervalFace]
          · simp [IntervalCorrespondence.intervalFace, SSet.comp_const, pt]
        refine (congrArg (· ≫ H_marked.left.hom) hFaceEq).trans ?_
        exact (MarkedSSet.comp_hom _ _).symm.trans ((congrArg MarkedSSet.Hom.hom hR).symm.trans
          (MarkedSSet.comp_hom _ _))
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    dsimp only [resFiberIso]
    simp only [Iso.trans_hom, Iso.symm_hom, Over.forget_map, MarkedSSet.forget_map,
      Functor.mapIso_hom, Over.comp_left, MarkedSSet.comp_hom, Category.assoc, Iso.hom_inv_id_assoc]
    have hL1 :
        pullback.lift (IntervalCorrespondence.intervalFace M₁.obj i ≫ H)
            (stdSimplex.isTerminalObj₀.from M₁.obj) hFaceCond ≫
          ((Over.pullback (pt i)).map eForget.inv).left ≫
          ((forgetMarkedPullbackIso (pt i)
            ((Over.pullback (MarkedSSet.sharp.map e)).obj
              ambientMarkedUniversalProjection.{u})).inv).left ≫
          ((pb i).map ePull.hom).left.hom ≫ (((ePtUnstr i).app G).hom).left.hom =
        (faceM ≫ (pb i).map H_marked).left.hom ≫
          ((pb i).map ePull.hom).left.hom ≫ (((ePtUnstr i).app G).hom).left.hom := by
      simpa only [Category.assoc] using congrArg
        (· ≫ ((pb i).map ePull.hom).left.hom ≫ (((ePtUnstr i).app G).hom).left.hom) hLiftEq
    refine hL1.trans ?_
    have hPulledHom := congrArg (fun m ↦ m.left.hom) hPulled
    simp only [Over.comp_left, MarkedSSet.comp_hom, Over.homMk_left] at hPulledHom
    rw [Over.comp_left, MarkedSSet.comp_hom, Category.assoc, hPulledHom]
    have hResCancel :
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M₁).hom).left.hom ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M₁).inv).left.hom =
          𝟙 _ := by
      have h0 : (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M₁).hom ≫
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M₁).inv = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
      exact congrArg (fun m ↦ m.left.hom) h0
    simp only [Φ, Iso.trans_hom, Over.forget_map, Functor.mapIso_hom, Over.comp_left,
      MarkedSSet.comp_hom, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← Category.assoc ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
      (resConstIso i M₁).hom).left.hom, hResCancel, Category.id_comp]
  -- Compute `restrict (C[pt i]) β` on the unique point `b₀` of `B₀` for `i = 1` and `i = 0`!
  have hPtObj (i : Fin 2) :
      (eI.hom.obj ((coherentRealization.map (pt i)).obj straighteningPointObject)) =
        if i = 0 then coherentIntervalSource else coherentIntervalTarget := by
    have hj : (eI.hom.obj ((coherentRealization.map (pt i)).obj straighteningPointObject)).as.down = i := by
      have hObj := coherentRealizationObjectsIso_stdSimplex ⦋1⦌
        ((coherentRealization.map (pt i)).obj straighteningPointObject)
      have h0 : (coherentRealizationObjectsIso.inv.app (Δ[0] : SSet.{u + 1}))
          (stdSimplex.obj₀Equiv.symm 0) = straighteningPointObject :=
        pointObject_unique _
      have hPtV : (coherentRealizationObjectsIso.hom.app (Δ[1] : SSet.{u + 1}))
          ((coherentRealization.map (pt i)).obj straighteningPointObject) =
          stdSimplex.obj₀Equiv.symm i := by
        rw [← h0]
        change (coherentRealizationObjectsIso.inv.app (Δ[0] : SSet.{u + 1}) ≫
          (coherentRealization ⋙ simplicialCategoryObjects).map (pt i) ≫
          coherentRealizationObjectsIso.hom.app (Δ[1] : SSet.{u + 1})) _ = _
        rw [← Category.assoc, ← coherentRealizationObjectsIso.inv.naturality (pt i),
          Category.assoc, coherentRealizationObjectsIso.inv_hom_id_app]
        rfl
      rw [hPtV] at hObj
      exact SimplexCategory.congr_toOrderHom_apply (stdSimplex.objEquiv.symm.injective hObj.symm) 0
    generalize eI.hom.obj ((coherentRealization.map (pt i)).obj straighteningPointObject) = j at hj ⊢
    cases j with
    | mk a =>
      cases a with
      | up d =>
        dsimp only at hj; subst hj
        fin_cases d <;> rfl
  -- At `i = 1`: `restrict (C[pt 1]) β` is an isomorphism `markedPointConstantDiagram M₁ ≅ ...`
  let β₁ : markedPointConstantDiagram M₁ ⟶
      (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 1))).obj G :=
    (resConstIso 1 M₁).inv ≫
      (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 1))).map β
  have hβ₁Iso : IsIso β₁ := by
    let F₁ := (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 1))).obj G
    have h1 : eI.hom.obj ((coherentRealization.map (pt 1)).obj straighteningPointObject) =
        coherentIntervalTarget := by
      rw [hPtObj 1]
      rfl
    have hValF₁ : M₁ = F₁.value straighteningPointObject := by
      rw [MarkedSimplicialPresheafDiagram.restrict_value,
        MarkedSimplicialPresheafDiagram.restrict_value]
      have hlab : label_e.obj ((coherentRealization.map (pt 1)).obj straighteningPointObject) = op D := by
        rw [← hLabelE]
        change E.obj (eI.hom.obj ((coherentRealization.map (pt 1)).obj straighteningPointObject)) = op D
        rw [h1]
        have ht := coherentNerveEdge_target (C := ambientOppositeQuasicategories.{u}) e
        refine ht.symm.trans ?_
        change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
          (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) = _
        rw [← edgeEndpointPoint_one e]; rfl
      rw [hlab]
      exact markedSSet_eq_of_marked_eq rfl (fun _ ↦ by rw [eqToHom_refl, Category.comp_id]; rfl)
    have hcomp1 : MarkedSimplicialPresheafDiagram.component β₁ straighteningPointObject =
        eqToHom hValF₁ := by
      apply MarkedSSet.hom_ext
      dsimp only [β₁, β]
      rw [Functor.map_comp]
      change SimplicialPresheafDiagram.component
        ((resConstIso 1 M₁).inv.hom ≫
          ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 1))).map
            ((MarkedSimplicialPresheafDiagram.restrict eI.hom).map (edgeThickeningDiagramHom e))).hom ≫
          ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 1))).map
            (eqToHom hResEq)).hom) straighteningPointObject = _
      rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp]
      have hStep := edgeThickeningDiagramHom_component_target e
      have hCompRes : SimplicialPresheafDiagram.component (resConstIso 1 M₁).inv.hom
          straighteningPointObject = 𝟙 M₁.obj := by
        dsimp only [resConstIso]
        have hEq : ∀ {P Q : MarkedSimplicialPresheafDiagram B₀} (h : P = Q)
            (hP : P.diagram.presheaf.value straighteningPointObject = M₁.obj)
            (hQ : Q.diagram.presheaf.value straighteningPointObject = M₁.obj),
            SimplicialPresheafDiagram.component (eqToHom h).hom straighteningPointObject =
              eqToHom (hP.trans hQ.symm) := by
          rintro P _ rfl _ _
          simp only [eqToHom_refl]
          exact SimplicialPresheafDiagram.component_id P.diagram straighteningPointObject
        exact (hEq (hResConstEq 1 M₁).symm rfl rfl).trans (eqToHom_refl M₁.obj _)
      rw [hCompRes]
      erw [Category.id_comp]
      have hTgt : SimplicialPresheafDiagram.component
          (((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 1))).map
            ((MarkedSimplicialPresheafDiagram.restrict eI.hom).map
              (edgeThickeningDiagramHom e))).hom) straighteningPointObject =
          eqToHom (by
            change M₁.obj = (ambientMarkedValue (E.obj (eI.hom.obj
              ((coherentRealization.map (pt 1)).obj straighteningPointObject)))).obj
            rw [h1]
            have ht := coherentNerveEdge_target (C := ambientOppositeQuasicategories.{u}) e
            rw [← ht]
            change M₁.obj = (ambientMarkedValue (coherentNerveVertexEquiv
              ambientOppositeQuasicategories.{u}
              (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)))).obj
            rw [← edgeEndpointPoint_one e]) := by
        change SimplicialPresheafDiagram.component (edgeThickeningDiagramHom e).hom
          (eI.hom.obj ((coherentRealization.map (pt 1)).obj straighteningPointObject)) = _
        have hGen : ∀ (z : I₁) (hz : z = coherentIntervalTarget),
            SimplicialPresheafDiagram.component (edgeThickeningDiagramHom e).hom z =
              eqToHom (by
                rw [hz]
                change M₁.obj = (ambientMarkedValue (E.obj coherentIntervalTarget)).obj
                have ht := coherentNerveEdge_target (C := ambientOppositeQuasicategories.{u}) e
                rw [← ht]
                change M₁.obj = (ambientMarkedValue (coherentNerveVertexEquiv
                  ambientOppositeQuasicategories.{u}
                  (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)))).obj
                rw [← edgeEndpointPoint_one e]) := by
          rintro _ rfl
          exact (congrArg MarkedSSet.Hom.hom hStep).trans (eqToHom_markedSSet_hom _)
        exact hGen _ h1
      rw [hTgt]
      have hResComp : ∀ {P Q : MarkedSimplicialPresheafDiagram B₁} (h : P = Q)
          (z : B₀),
          SimplicialPresheafDiagram.component
            ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 1))).map
              (eqToHom h)).hom z =
            eqToHom (congrArg (fun R : MarkedSimplicialPresheafDiagram B₁ ↦
              R.diagram.presheaf.value ((coherentRealization.map (pt 1)).obj z)) h) := by
        rintro P _ rfl z
        simp only [eqToHom_refl]
        exact SimplicialPresheafDiagram.component_id _ z
      rw [hResComp hResEq straighteningPointObject, eqToHom_trans, eqToHom_markedSSet_hom]
    have hEq1 : β₁ ≫ (pointDiagramIsoConst F₁).hom =
        markedPointConstantDiagramMap (eqToHom hValF₁) := by
      apply (pointEvaluationEquiv _ _).symm.injective
      apply MarkedSSet.hom_ext
      change SimplicialPresheafDiagram.component (β₁.hom ≫ (pointDiagramIsoConst F₁).hom.hom)
          straighteningPointObject =
        SimplicialPresheafDiagram.component (markedPointConstantDiagramMap _).hom
          straighteningPointObject
      rw [SimplicialPresheafDiagram.component_comp, pointConstantMap_component]
      have hP : SimplicialPresheafDiagram.component (pointDiagramIsoConst F₁).hom.hom
          straighteningPointObject = 𝟙 _ := by
        change SimplicialPresheafDiagram.component
          (pointEvaluationAssemble (𝟙 (F₁.value straighteningPointObject))).hom
          straighteningPointObject = 𝟙 _
        rw [pointEvaluationAssemble_component]
        simp [pointEvaluationMap]
        rfl
      rw [hP, Category.comp_id]
      exact congrArg MarkedSSet.Hom.hom hcomp1
    have : IsIso (β₁ ≫ (pointDiagramIsoConst F₁).hom) := by
      rw [hEq1]
      exact Functor.map_isIso pointConstant (eqToHom hValF₁)
    exact IsIso.of_isIso_comp_right β₁ (pointDiagramIsoConst F₁).hom
  -- At `i = 0`: `restrict (C[pt 0]) β` factors as `markedPointConstantDiagramMap Fmark ≫ β₀Iso`!
  let F₀ := (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 0))).obj G
  have h0pt : eI.hom.obj ((coherentRealization.map (pt 0)).obj straighteningPointObject) =
      coherentIntervalSource := by
    rw [hPtObj 0]
    rfl
  have hValF₀ : M₀ = F₀.value straighteningPointObject := by
    rw [MarkedSimplicialPresheafDiagram.restrict_value,
      MarkedSimplicialPresheafDiagram.restrict_value]
    have hlab : label_e.obj ((coherentRealization.map (pt 0)).obj straighteningPointObject) = op C := by
      rw [← hLabelE]
      change E.obj (eI.hom.obj ((coherentRealization.map (pt 0)).obj straighteningPointObject)) = op C
      rw [h0pt]
      have hs := coherentNerveEdge_source (C := ambientOppositeQuasicategories.{u}) e
      refine hs.symm.trans ?_
      change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) = _
      rw [← edgeEndpointPoint_zero e]; rfl
    rw [hlab]
    exact markedSSet_eq_of_marked_eq rfl (fun _ ↦ by rw [eqToHom_refl, Category.comp_id]; rfl)
  let β₀Iso : markedPointConstantDiagram M₀ ≅ F₀ :=
    pointConstant.mapIso (eqToIso hValF₀) ≪≫ (pointDiagramIsoConst F₀).symm
  let β₀ : markedPointConstantDiagram M₁ ⟶ F₀ :=
    (resConstIso 0 M₁).inv ≫
      (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 0))).map β
  have hβ₀Fac : β₀ = markedPointConstantDiagramMap Fmark ≫ β₀Iso.hom := by
    have hGoal : β₀ ≫ (pointDiagramIsoConst F₀).hom =
        markedPointConstantDiagramMap (Fmark ≫ eqToHom hValF₀) := by
      apply (pointEvaluationEquiv _ _).symm.injective
      apply MarkedSSet.hom_ext
      change SimplicialPresheafDiagram.component (β₀.hom ≫ (pointDiagramIsoConst F₀).hom.hom)
          straighteningPointObject =
        SimplicialPresheafDiagram.component (markedPointConstantDiagramMap _).hom
          straighteningPointObject
      rw [SimplicialPresheafDiagram.component_comp, pointConstantMap_component]
      have hP : SimplicialPresheafDiagram.component (pointDiagramIsoConst F₀).hom.hom
          straighteningPointObject = 𝟙 _ := by
        change SimplicialPresheafDiagram.component
          (pointEvaluationAssemble (𝟙 (F₀.value straighteningPointObject))).hom
          straighteningPointObject = 𝟙 _
        rw [pointEvaluationAssemble_component]
        simp [pointEvaluationMap]
        rfl
      rw [hP, Category.comp_id]
      dsimp only [β₀, β]
      rw [Functor.map_comp]
      change SimplicialPresheafDiagram.component
        ((resConstIso 0 M₁).inv.hom ≫
          ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 0))).map
            ((MarkedSimplicialPresheafDiagram.restrict eI.hom).map (edgeThickeningDiagramHom e))).hom ≫
          ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 0))).map
            (eqToHom hResEq)).hom) straighteningPointObject = _
      rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp]
      have hCompRes : SimplicialPresheafDiagram.component (resConstIso 0 M₁).inv.hom
          straighteningPointObject = 𝟙 M₁.obj := by
        dsimp only [resConstIso]
        have hEq : ∀ {P Q : MarkedSimplicialPresheafDiagram B₀} (h : P = Q)
            (hP : P.diagram.presheaf.value straighteningPointObject = M₁.obj)
            (hQ : Q.diagram.presheaf.value straighteningPointObject = M₁.obj),
            SimplicialPresheafDiagram.component (eqToHom h).hom straighteningPointObject =
              eqToHom (hP.trans hQ.symm) := by
          rintro P _ rfl _ _
          simp only [eqToHom_refl]
          exact SimplicialPresheafDiagram.component_id P.diagram straighteningPointObject
        exact (hEq (hResConstEq 0 M₁).symm rfl rfl).trans (eqToHom_refl M₁.obj _)
      rw [hCompRes]
      erw [Category.id_comp]
      have hStep := edgeThickeningDiagramHom_component_source e
      have hSrc : SimplicialPresheafDiagram.component
          (((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 0))).map
            ((MarkedSimplicialPresheafDiagram.restrict eI.hom).map
              (edgeThickeningDiagramHom e))).hom) straighteningPointObject =
          Fmark.hom ≫ eqToHom (by
            change M₀.obj = (ambientMarkedValue (E.obj (eI.hom.obj
              ((coherentRealization.map (pt 0)).obj straighteningPointObject)))).obj
            rw [h0pt]
            have hs := coherentNerveEdge_source (C := ambientOppositeQuasicategories.{u}) e
            rw [← hs]
            change M₀.obj = (ambientMarkedValue (coherentNerveVertexEquiv
              ambientOppositeQuasicategories.{u}
              (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)))).obj
            rw [← edgeEndpointPoint_zero e]) := by
        change SimplicialPresheafDiagram.component (edgeThickeningDiagramHom e).hom
          (eI.hom.obj ((coherentRealization.map (pt 0)).obj straighteningPointObject)) = _
        have hGen : ∀ (z : I₁) (hz : z = coherentIntervalSource),
            SimplicialPresheafDiagram.component (edgeThickeningDiagramHom e).hom z =
              Fmark.hom ≫ eqToHom (by
                rw [hz]
                change M₀.obj = (ambientMarkedValue (E.obj coherentIntervalSource)).obj
                have hs := coherentNerveEdge_source (C := ambientOppositeQuasicategories.{u}) e
                rw [← hs]
                change M₀.obj = (ambientMarkedValue (coherentNerveVertexEquiv
                  ambientOppositeQuasicategories.{u}
                  (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)))).obj
                rw [← edgeEndpointPoint_zero e]) := by
          rintro _ rfl
          exact (congrArg MarkedSSet.Hom.hom hStep).trans
            (by rw [MarkedSSet.comp_hom, eqToHom_markedSSet_hom])
        exact hGen _ h0pt
      rw [hSrc]
      have hResComp : ∀ {P Q : MarkedSimplicialPresheafDiagram B₁} (h : P = Q)
          (z : B₀),
          SimplicialPresheafDiagram.component
            ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 0))).map
              (eqToHom h)).hom z =
            eqToHom (congrArg (fun R : MarkedSimplicialPresheafDiagram B₁ ↦
              R.diagram.presheaf.value ((coherentRealization.map (pt 0)).obj z)) h) := by
        rintro P _ rfl z
        simp only [eqToHom_refl]
        exact SimplicialPresheafDiagram.component_id _ z
      rw [hResComp hResEq straighteningPointObject, Category.assoc, eqToHom_trans,
        MarkedSSet.comp_hom, eqToHom_markedSSet_hom]
    calc
      β₀ = β₀ ≫ (pointDiagramIsoConst F₀).hom ≫ (pointDiagramIsoConst F₀).inv := by
          rw [Iso.hom_inv_id, Category.comp_id]
      _ = (β₀ ≫ (pointDiagramIsoConst F₀).hom) ≫ (pointDiagramIsoConst F₀).inv := by
          simp only [Category.assoc]
      _ = markedPointConstantDiagramMap (Fmark ≫ eqToHom hValF₀) ≫ (pointDiagramIsoConst F₀).inv := by
          rw [hGoal]
      _ = markedPointConstantDiagramMap Fmark ≫ β₀Iso.hom := by
          dsimp only [β₀Iso]
          change pointConstant.map (Fmark ≫ eqToHom hValF₀) ≫ _ = _
          rw [Functor.map_comp, Category.assoc]
          rfl
  -- Deduce `SSet.categoricalEquivalences u₁`!
  have hu₁Cat : SSet.categoricalEquivalences u₁ := by
    have hU1 := hEndpoint 1
    have hEq1 : u₁ = (markedPointUnitComparison M₁).hom ≫ (Φ 1 M₁).hom.hom ≫
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map β₁).left.hom ≫
        (resFiberIso 1).inv := by
      have h1 := congrArg (· ≫ (resFiberIso 1).inv) hU1
      simpa only [u₁, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h1
    rw [hEq1]
    have : IsIso (Φ 1 M₁).hom.hom := inferInstanceAs (IsIso (MarkedSSet.forget.map (Φ 1 M₁).hom))
    have : IsIso ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map β₁).left.hom :=
      inferInstanceAs (IsIso (MarkedSSet.forget.map ((Over.forget _).map
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map β₁))))
    exact SSet.categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_markedPointUnitComparison_hom M₁.obj)
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _
          (SSet.categoricalEquivalences.of_isIso _)
          (SSet.categoricalEquivalences.of_isIso _)))
  -- Define `u₀` and verify `w₀ = F↑ ≫ u₀` and `SSet.categoricalEquivalences u₀`!
  let u₀ : M₀.obj ⟶ pullback ambientUniversalProjection.{u}.hom (edgeEndpointPoint e 0) :=
    (markedPointUnitComparison M₀).hom ≫ (Φ 0 M₀).hom.hom ≫
      ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map β₀Iso.hom).left.hom ≫
      (resFiberIso 0).inv
  have hu₀Cat : SSet.categoricalEquivalences u₀ := by
    have : IsIso (Φ 0 M₀).hom.hom := inferInstanceAs (IsIso (MarkedSSet.forget.map (Φ 0 M₀).hom))
    have : IsIso ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map β₀Iso.hom).left.hom :=
      inferInstanceAs (IsIso (MarkedSSet.forget.map ((Over.forget _).map
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map β₀Iso.hom))))
    exact SSet.categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_markedPointUnitComparison_hom M₀.obj)
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _
          (SSet.categoricalEquivalences.of_isIso _)
          (SSet.categoricalEquivalences.of_isIso _)))
  have hw₀Eq : w₀ = (SSet.uliftFunctor.{u + 1, u}).map F ≫ u₀ := by
    have hU0 := congrArg (· ≫ (resFiberIso 0).inv) (hEndpoint 0)
    have h0 : w₀ = (markedPointUnitComparison M₁).hom ≫ (Φ 0 M₁).hom.hom ≫
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map β₀).left.hom ≫
        (resFiberIso 0).inv := by
      simpa only [w₀, Category.assoc, Iso.hom_inv_id, Category.comp_id] using hU0
    rw [h0, hβ₀Fac, Functor.map_comp]
    dsimp only [u₀]
    have hNatΦ : (Φ 0 M₁).hom.hom ≫ (markedPointUnstraighteningFunctor.map Fmark).hom =
        (markedPointUnstraighteningFunctor.map Fmark).hom ≫ (Φ 0 M₀).hom.hom := by
      simpa only [MarkedSSet.comp_hom] using congrArg MarkedSSet.Hom.hom (hΦnat 0 Fmark)
    have hNatUnit : Fmark.hom ≫ (markedPointUnitComparison M₀).hom =
        (markedPointUnitComparison M₁).hom ≫ (markedPointUnstraighteningFunctor.map Fmark).hom := by
      simpa only [MarkedSSet.comp_hom] using congrArg MarkedSSet.Hom.hom (markedPointUnitComparison_naturality Fmark)
    have hUF : (markedPointUnstraighteningFunctor.map Fmark).hom =
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
          (markedPointConstantDiagramMap Fmark)).left.hom := rfl
    calc
      (markedPointUnitComparison M₁).hom ≫ (Φ 0 M₁).hom.hom ≫
        (((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
          (markedPointConstantDiagramMap Fmark)).left.hom ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map β₀Iso.hom).left.hom) ≫
        (resFiberIso 0).inv
        = ((markedPointUnitComparison M₁).hom ≫
            ((Φ 0 M₁).hom.hom ≫ (markedPointUnstraighteningFunctor.map Fmark).hom)) ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map β₀Iso.hom).left.hom ≫
          (resFiberIso 0).inv := by
            rw [← hUF]; simp only [Category.assoc]
      _ = (((markedPointUnitComparison M₁).hom ≫ (markedPointUnstraighteningFunctor.map Fmark).hom) ≫
            (Φ 0 M₀).hom.hom) ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map β₀Iso.hom).left.hom ≫
          (resFiberIso 0).inv := by
            rw [hNatΦ]; simp only [Category.assoc]
      _ = (SSet.uliftFunctor.{u + 1, u}).map F ≫ u₀ := by
            rw [← hNatUnit]; simp only [Category.assoc, u₀, Fmark, naturalOverPointMap]
  refine ⟨u₁, u₀, hu₁Cat, hu₀Cat, ?_⟩
  rw [← hw₀Eq]
  exact hHomU1g

end

end HigherToposTheory
