module

public import HigherToposTheory.Chapter3.EquivalentCartesianFibrations
public import HigherToposTheory.Chapter3.MarkedLabelCategory
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
public import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
public import HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import all HigherToposTheory.Chapter6.UniversalColimitsUnconditional
import HigherToposTheory.Chapter3.MarkedStraighteningIdentityLabelEquivalence
import HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories
import HigherToposTheory.Chapter3.MarkedCartesianMaps
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria

/-!
# Marked diagrams with equivalent unstraightenings

The marked unstraightening functor is a right Quillen equivalence. So if the unstraightenings of
some diagrams of quasicategories are equivalent to one Cartesian fibration `p`, then there is one
diagram that maps to all of them by pointwise categorical equivalences, and whose unstraightening
is again equivalent to `p` (`exists_common_diagram`). It is a fibrant replacement of the
straightening of `p`. The fibers of the unstraightening of a diagram are equivalent to its values
(`exists_unstraightening_fiber_equivalence`).
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory HomotopicalAlgebra Limits
  MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace MarkedSSet

variable {S X : SSet.{u}}

/-- For a marked object over `S` that lifts against marked anodyne maps, the Cartesian equivalences
from a naturally marked Cartesian fibration are the equivalences of underlying Cartesian
fibrations. -/
theorem exists_isCartesianEquivalence_iff {p : X ⟶ S} (hp : IsCartesianFibration p)
    (N : MarkedSSetOver S) (hN : markedAnodyne.rlp N.hom) :
    (∃ u : MarkedSSetOver.mk (natural p hp) p ⟶ N, IsCartesianEquivalence u) ↔
      CartesianFibrationsEquivalent p N.hom.hom := by
  obtain ⟨Y, q, hq, rfl⟩ : ∃ (Y : SSet.{u}) (q : Y ⟶ S) (hq : IsCartesianFibration q),
      N = MarkedSSetOver.mk (natural q hq) q := by
    obtain ⟨L, ⟨⟨⟩⟩, h⟩ := N
    obtain ⟨hq, hL⟩ := (rlp_markedAnodyne_toSharp_iff_eq_natural L h.hom).1 hN
    obtain ⟨Y, m, c⟩ := L
    obtain ⟨h, h'⟩ := h
    simp only [natural, MarkedSSet.mk.injEq, heq_eq_eq, true_and] at hL
    change Y ⟶ S at h
    change IsCartesianFibration h at hq
    subst hL
    exact ⟨Y, h, hq, rfl⟩
  constructor
  · rintro ⟨w, hw⟩
    let w' := naturalOverHomEquiv hp hq w
    refine ⟨w'.val.left, Over.w w'.val, w'.property, ?_⟩
    apply ((cartesianFibrationEquivalence_tfae hp hq w'.val.left (Over.w w'.val)
      w'.property).out 1 3).2
    convert hw
    exact (naturalOverHomEquiv hp hq).symm_apply_apply w
  · rintro ⟨f, hf, hfe, hfc⟩
    exact ⟨_, ((cartesianFibrationEquivalence_tfae hp hq f hf hfe).out 1 3).1 hfc⟩

/-- An absolute Cartesian equivalence between naturally marked quasicategories is a categorical
equivalence. -/
theorem isCategoricalEquivalence_of_isNaturallyMarked {M N : MarkedSSet.{u}}
    (hM : M.IsNaturallyMarked) (hN : N.IsNaturallyMarked) (m : M ⟶ N)
    (hm : absoluteCartesianEquivalences m) : SimplicialMap.IsCategoricalEquivalence m.hom := by
  obtain ⟨C, hC, rfl⟩ := hM
  obtain ⟨D, hD, rfl⟩ := hN
  let e (E : SSet.{u}) [E.Quasicategory] :
      naturalOverPoint E ≅ overPointFunctor.obj (naturalOverPoint E).left :=
    Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)
  let w : naturalOverPoint C ⟶ naturalOverPoint D :=
    (e C).hom ≫ overPointFunctor.map m ≫ (e D).inv
  have hw : IsCartesianEquivalence w := by
    refine (cartesianEquivalences _).comp_mem _ _ (isCartesianEquivalence_of_isIso _)
      ((cartesianEquivalences _).comp_mem _ _ hm (isCartesianEquivalence_of_isIso _))
  have hwm : w.left.hom = m.hom := by
    change 𝟙 _ ≫ m.hom ≫ 𝟙 _ = m.hom
    rw [Category.id_comp, Category.comp_id]
  let w' := naturalOverHomEquiv (isCartesianFibration_toPoint C) (isCartesianFibration_toPoint D) w
  have h := ((cartesianFibrationEquivalence_tfae (isCartesianFibration_toPoint C)
    (isCartesianFibration_toPoint D) w'.val.left (Over.w w'.val) w'.property).out 1 3).2 (by
      convert hw
      exact (naturalOverHomEquiv _ _).symm_apply_apply w)
  exact hwm ▸ h

end MarkedSSet

/-! ### Unstraightening diagrams of naturally marked quasicategories -/

section Diagrams

variable {S X : SSet.{u}} {B : SmallSimplicialCategory.{u}}

/-- A diagram whose values are naturally marked quasicategories is projectively fibrant. -/
private theorem projectiveFibrations_toTerminal (F : MarkedSimplicialPresheafDiagram B)
    (hF : ∀ b, (F.value b).IsNaturallyMarked) :
    MarkedSimplicialPresheafDiagram.projectiveFibrations B (toTerminalMarkedDiagram F) := by
  intro b
  rw [toTerminalMarkedDiagram_component]
  obtain ⟨C, hC, h⟩ := hF b
  rw [h]
  exact naturalOverPoint_rlp_trivialCofib C

/-- The unstraightening of a diagram of naturally marked quasicategories lifts against marked
anodyne maps. -/
theorem rlp_markedAnodyne_unstraightening (φ : coherentRealization.obj S ⟶ B)
    (F : MarkedSimplicialPresheafDiagram B) (hF : ∀ b, (F.value b).IsNaturallyMarked) :
    MarkedSSet.markedAnodyne.rlp ((coherentMarkedUnstraighteningFunctor φ).obj F).hom := by
  let T := constMarkedDiagram B (MarkedSSet.sharp.obj (Δ[0] : SSet.{u}))
  let p := toTerminalMarkedDiagram F
  let U := coherentMarkedUnstraighteningFunctor φ
  have hAdj := coherentMarkedStraighteningAdjunction φ
  have hT : IsTerminal (U.obj T) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ hAdj.homEquiv X T ((isTerminalConstSharpPoint B).from _))
      (fun X f ↦ by
        apply (hAdj.homEquiv X T).symm.injective
        rw [Equiv.symm_apply_apply]
        exact (isTerminalConstSharpPoint B).hom_ext _ _)
  have hS : IsTerminal (Over.mk (𝟙 (MarkedSSet.sharp.obj S))) := Over.mkIdTerminal
  let eT : U.obj T ≅ Over.mk (𝟙 (MarkedSSet.sharp.obj S)) := hT.uniqueUpToIso hS
  intro A C i hi
  constructor
  intro a b sq
  let i' : Over.mk (i ≫ b) ⟶ Over.mk b := Over.homMk i rfl
  have hTriv := coherentMarkedStraightening_map_projectiveTrivialCofibration φ i' hi
  have hL : HasLiftingProperty i' (U.map p) :=
    (hAdj.hasLiftingProperty_iff i' p).1 (hTriv p (projectiveFibrations_toTerminal F hF))
  have hLe : HasLiftingProperty i' (U.map p ≫ eT.hom) := inferInstance
  let a' : Over.mk (i ≫ b) ⟶ U.obj F := Over.homMk a sq.w
  let b' : Over.mk b ⟶ Over.mk (𝟙 (MarkedSSet.sharp.obj S)) := Over.homMk b (Category.comp_id b)
  have hsq : CommSq a' i' (U.map p ≫ eT.hom) b' := ⟨hS.hom_ext _ _⟩
  let _ := hLe
  exact CommSq.HasLift.mk'
    ⟨hsq.lift.left, congrArg Over.Hom.left hsq.fac_left, Over.w hsq.lift⟩

/-- The underlying projection of the unstraightening of a marked diagram. -/
abbrev unstraighteningProjection (φ : coherentRealization.obj S ⟶ B)
    (F : MarkedSimplicialPresheafDiagram B) :
    ((coherentMarkedUnstraighteningFunctor φ).obj F).left.obj ⟶ S :=
  ((coherentMarkedUnstraighteningFunctor φ).obj F).hom.hom

/-- The unstraightening of a diagram of naturally marked quasicategories is a Cartesian
fibration. -/
theorem isCartesianFibration_unstraightening (φ : coherentRealization.obj S ⟶ B)
    (F : MarkedSimplicialPresheafDiagram B) (hF : ∀ b, (F.value b).IsNaturallyMarked) :
    IsCartesianFibration (unstraighteningProjection φ F) :=
  ((MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1
    (rlp_markedAnodyne_unstraightening φ F hF)).1

/-- A Cartesian fibration is the unstraightening of a diagram of naturally marked quasicategories,
which maps by pointwise categorical equivalences to each member of a given family of diagrams
with an equivalent unstraightening. -/
theorem exists_common_diagram {p : X ⟶ S} (hp : IsCartesianFibration p) {ι : Type*}
    (P : ι → MarkedSimplicialPresheafDiagram (coherentRealization.obj S))
    (hP : ∀ i b, ((P i).value b).IsNaturallyMarked)
    (h : ∀ i, CartesianFibrationsEquivalent p (unstraighteningProjection (𝟙 _) (P i))) :
    ∃ R : MarkedSimplicialPresheafDiagram (coherentRealization.obj S),
      (∀ b, (R.value b).IsNaturallyMarked) ∧
      CartesianFibrationsEquivalent p (unstraighteningProjection (𝟙 _) R) ∧
      ∀ i, ∃ a : R ⟶ P i, ∀ b, SimplicialMap.IsCategoricalEquivalence
        (MarkedSimplicialPresheafDiagram.component a b).hom := by
  let B := coherentRealization.obj S
  obtain ⟨slice, projective, quillen, _, hSW, hAllCof, _, hPW, hPF, _, hCrit⟩ :=
    exists_originalMarkedStraighteningIdentityLabelEquivalence.{u}
  let : ModelCategory (MarkedSSetOver S) := slice S
  let : ModelCategory (MarkedSimplicialPresheafDiagram B) := projective B
  have fibrant_of (F : MarkedSimplicialPresheafDiagram B)
      (hF : ∀ b, (F.value b).IsNaturallyMarked) : IsFibrant F := by
    rw [isFibrant_iff, fibration_iff]
    let eT : constMarkedDiagram B (MarkedSSet.sharp.obj (Δ[0] : SSet.{u})) ≅
        ⊤_ (MarkedSimplicialPresheafDiagram B) :=
      (isTerminalConstSharpPoint B).uniqueUpToIso terminalIsTerminal
    have hEq : terminal.from F = toTerminalMarkedDiagram F ≫ eT.hom := terminal.hom_ext _ _
    rw [hEq]
    refine (fibrations _).comp_mem _ _ ?_ (MorphismProperty.of_isIso _ eT.hom)
    rw [hPF]
    exact projectiveFibrations_toTerminal F hF
  let M : MarkedSSetOver S := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
  let : IsCofibrant M := hAllCof S M
  let adj := coherentMarkedStraighteningAdjunction (𝟙 B)
  let fac := factorizationData (trivialCofibrations (MarkedSimplicialPresheafDiagram B))
    (fibrations (MarkedSimplicialPresheafDiagram B))
    (terminal.from ((coherentMarkedStraighteningFunctor (𝟙 B)).obj M))
  let R : MarkedSimplicialPresheafDiagram B := fac.Z
  let η : (coherentMarkedStraighteningFunctor (𝟙 B)).obj M ⟶ R := fac.i
  have hηt := (mem_trivialCofibrations_iff η).1 fac.hi
  let : Cofibration η := hηt.1
  let : WeakEquivalence η := hηt.2
  have hRf : IsFibrant R := by
    rw [isFibrant_iff, fibration_iff]
    have hTerm : terminal.from R = fac.p := terminal.hom_ext _ _
    rw [hTerm]
    exact fac.hp
  have hR (b : B) : (R.value b).IsNaturallyMarked := by
    obtain ⟨hQ, hM⟩ := markedValues_of_projectiveFibrant (hPF B) R
    let : (R.value b).obj.Quasicategory := hQ b
    refine ⟨(R.value b).obj, hQ b, markedSSet_eq_of_marked_eq rfl fun e ↦ ?_⟩
    change e ∈ _ ↔ e ≫ 𝟙 (R.value b).obj ∈ _
    rw [Category.comp_id, mem_naturalOverPoint_iff]
    exact hM b e
  have hUn (F : MarkedSimplicialPresheafDiagram B) (hF : ∀ b, (F.value b).IsNaturallyMarked) :=
    MarkedSSet.exists_isCartesianEquivalence_iff hp _ (rlp_markedAnodyne_unstraightening (𝟙 B) F hF)
  refine ⟨R, hR, (hUn R hR).1 ⟨adj.homEquiv M R η, ?_⟩, fun i ↦ ?_⟩
  · have huW : WeakEquivalence (adj.homEquiv M R η) := by
      apply (hCrit S M R _).2
      rw [Equiv.symm_apply_apply]
      infer_instance
    have h := (weakEquivalence_iff _).1 huW
    rw [hSW S] at h
    exact h
  · have hPi := fibrant_of (P i) (hP i)
    obtain ⟨u, hu⟩ := (hUn (P i) (hP i)).2 (h i)
    have huW : WeakEquivalence u := by
      rw [weakEquivalence_iff, hSW S]
      exact hu
    let v := (adj.homEquiv M (P i)).symm u
    have hv : WeakEquivalence v := (hCrit S M (P i) u).1 huW
    let sq : CommSq v η (terminal.from (P i)) (terminal.from R) := ⟨terminal.hom_ext _ _⟩
    refine ⟨sq.lift, fun b ↦ ?_⟩
    have ha : WeakEquivalence sq.lift := by
      have : WeakEquivalence (η ≫ sq.lift) := by rwa [sq.fac_left]
      exact weakEquivalence_of_precomp η sq.lift
    rw [weakEquivalence_iff, hPW] at ha
    exact MarkedSSet.isCategoricalEquivalence_of_isNaturallyMarked (hR b) (hP i b) _ (ha b)

/-- The object of the realization of `S` at a vertex of `S`. -/
abbrev realizationVertex (s : (Δ[0] : SSet.{u}) ⟶ S) : coherentRealization.obj S :=
  (coherentRealization.map s).obj straighteningPointObject

/-- The fiber of the unstraightening of a diagram of naturally marked quasicategories over a
vertex is equivalent to the value of the diagram there. -/
theorem exists_unstraightening_fiber_equivalence
    (R : MarkedSimplicialPresheafDiagram (coherentRealization.obj S))
    (hR : ∀ b, (R.value b).IsNaturallyMarked) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    ∃ f : (R.value (realizationVertex s)).obj ⟶ pullback (unstraighteningProjection (𝟙 _) R) s,
      SimplicialMap.IsCategoricalEquivalence f := by
  let label := coherentRealization.map s
  let F := (MarkedSimplicialPresheafDiagram.restrict label).obj R
  let e1 := (Over.forget _).mapIso
    ((coherentMarkedUnstraighteningPullbackIso s label straighteningPointIdentity (𝟙 _)
      ((Category.comp_id label).trans (Category.id_comp label).symm)).app R)
  let e2 := (Over.forget _).mapIso
    ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).mapIso
      (pointDiagramIsoConst F))
  let e : pullback (unstraighteningProjection (𝟙 _) R) s ≅
      (markedPointUnstraighteningFunctor.obj (R.value (realizationVertex s))).obj :=
    ((Over.forget _).mapIso (forgetMarkedPullbackIso s
      ((coherentMarkedUnstraighteningFunctor (𝟙 _)).obj R))).symm ≪≫
      MarkedSSet.forget.mapIso (e1 ≪≫ e2)
  have h : SSet.categoricalEquivalences
      (markedPointUnitComparison (R.value (realizationVertex s))).hom := by
    obtain ⟨C, hC, h⟩ := hR (realizationVertex s)
    rw [h]
    exact categoricalEquivalences_markedPointUnitComparison_hom C
  exact ⟨(markedPointUnitComparison _).hom ≫ e.inv, .of_categoricalEquivalences _
    (categoricalEquivalences.comp_mem _ _ h (categoricalEquivalences.of_isIso _))⟩

end Diagrams

end

end HigherToposTheory
