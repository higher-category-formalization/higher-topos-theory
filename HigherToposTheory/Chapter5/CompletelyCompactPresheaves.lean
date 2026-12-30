module

public import HigherToposTheory.Chapter5.IndAmbientCones
public import HigherToposTheory.Chapter5.PresheafAmbient
public import Mathlib.CategoryTheory.Retract

import HigherToposTheory.Chapter5.ColimitConeRetracts
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.IndAmbientArrows
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import LeanFormalizations.Quasicategories.PointUndercategoryEquivalence

/-!
# Completely compact presheaves

[HTT Lemma 5.1.6.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=347)
and [Proposition 5.1.6.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=349).
We test complete compactness on the original colimit cones via the
left fibration of arrows with fixed source.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe s u

namespace HigherToposTheory

noncomputable section

/-- The fixed-source mapping-space functor preserves colimits of degreewise
`s`-small shape. The geometric condition uses its actual left fibration. -/
@[expose] def IsCompletelyCompact {C : SSet.{u}} (x : C _⦋0⦌) : Prop :=
  ∀ {K : SSet.{u}} [FunctorToTypes.Small.{s} K] (c : simplicialRightCone K ⟶ C),
    IsColimitDiagram c → simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (fixedSourceArrowsTarget x) c)
        (simplicialRightConeDiagram.app K))

private theorem fixedSource_zigzag_pointUnder {C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk (fixedSourceArrowsTarget x))
      (Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))) := by
  let f : Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)) ⟶
      Over.mk (fixedSourceArrowsTarget x) :=
    Over.homMk (undercategoryToFixedSource rfl) (undercategoryToFixedSource_projection rfl)
  have hf : categoricalEquivalences f.left := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso (simplicialUndercategoryIsoShared
      (SSet.const (X := Δ[0]) x)).hom)
    (categoricalEquivalences_pointUndercategoryToFixedSourceArrows x)
  have hp := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))
  have hq := leftFibrations_fixedSourceArrowsTarget x
  exact Relation.EqvGen.symm _ _
    (LeftFibrationCovariantZigzag.of_vertexFibres f hp hq fun v ↦
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        (core_fiber_comparison_homotopyEquivalence hp hq f.left f.w v hf))

private theorem fixedSource_comp_colimit_iff {C : SSet.{u+1}} [C.Quasicategory]
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (c : simplicialRightCone K ⟶ C)
    (x : C _⦋0⦌) (f : C ⟶ spaces.{u})
    (hf : LeftFibrationCovariantZigzag (Over.mk (fixedSourceArrowsTarget x))
      (Over.mk (pullback.snd pointedSpacesProjection f))) :
    IsColimitDiagram (c ≫ f) ↔ simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (fixedSourceArrowsTarget x) c)
        (simplicialRightConeDiagram.app K)) := by
  let T := Over.mk pointedSpacesProjection.{u}
  have h : LeftFibrationCovariantZigzag ((Over.pullback c).obj (Over.mk (fixedSourceArrowsTarget x)))
      ((Over.pullback (c ≫ f)).obj T) :=
    Relation.EqvGen.trans _ _ _ (zigzag_pullback c hf)
    (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp c f).app T).symm
      (leftFibration_pullback leftFibrations_pointedSpacesProjection (c ≫ f)))
  have h' := h.geometric_restriction_iff (simplicialRightConeDiagram.app K)
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at h'
  exact (isColimitDiagram_iff_geometric_pointedBaseInclusion (c ≫ f)).trans h'.symm

open IndAmbient (liftCone liftFixedSourceIso liftFixedSourceIso_target small_lift)

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_fixedSource_liftCone_iff {K C : SSet.{u}}
    (x : C _⦋0⦌) (c : simplicialRightCone K ⟶ C) :
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (fixedSourceArrowsTarget (ULift.up x))
        (liftCone.{u,u+1} c)) (simplicialRightConeDiagram.app _)) ↔
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (fixedSourceArrowsTarget x) c)
        (simplicialRightConeDiagram.app K)) := by
  let F := SSet.uliftFunctor.{u+1,u}
  let p := fixedSourceArrowsTarget x
  let p' := fixedSourceArrowsTarget (X := F.obj C) (ULift.up x)
  let j := simplicialRightConeDiagram.app K
  let j' := simplicialRightConeDiagram.app (F.obj K)
  let a := uliftJoinStdIso.{u,u+1} K ⦋0⦌
  let q := liftCone.{u,u+1} c
  let e := liftFixedSourceIso.{u,u+1} x
  let : PreservesLimitsOfShape WalkingCospan F := by
    unfold F SSet.uliftFunctor
    infer_instance
  let h₀ := ((IsPullback.of_hasPullback p c).map F).of_iso
    (Iso.refl _) e a (Iso.refl (F.obj C)) (Category.id_comp _).symm (Category.id_comp _).symm
    ((Category.comp_id _).trans (liftFixedSourceIso_target x).symm)
    (show F.map c ≫ 𝟙 _ = a.hom ≫ q by
      dsimp only [q, liftCone]
      rw [Category.comp_id, Iso.hom_inv_id_assoc])
  have hs : F.map (pullback.snd p c) ≫ a.hom = h₀.isoPullback.hom ≫ pullback.snd p' q :=
    h₀.isoPullback_hom_snd.symm
  have hj : F.map j ≫ a.hom = (Iso.refl (F.obj K)).hom ≫ j' :=
    (uliftJoinStdIso_inl K ⦋0⦌).trans (Category.id_comp j').symm
  let h₁ := ((IsPullback.of_hasPullback (pullback.snd p c) j).map F).of_iso
    (Iso.refl _) h₀.isoPullback (Iso.refl (F.obj K)) a (Category.id_comp _).symm
    (Category.id_comp _).symm hs hj
  calc
    _ ↔ simplicialGeometricWeakEquivalences
        (h₁.isoPullback.hom ≫ pullback.fst (pullback.snd p' q) j') :=
      (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso _ _).symm
    _ ↔ simplicialGeometricWeakEquivalences (F.map (pullback.fst (pullback.snd p c) j)) := by
      rw [h₁.isoPullback_hom_fst, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
    _ ↔ _ := simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _

private theorem fixedSource_classifiedBy_covariantYoneda {C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk (fixedSourceArrowsTarget (X := SSet.uliftFunctor.{u+1,u}.obj C) (ULift.up x)))
      (Over.mk (pullback.snd pointedSpacesProjection (printedCovariantYonedaRestriction x))) := by
  let B := SSet.uliftFunctor.{u+1,u}.obj C
  let a : B _⦋0⦌ := ULift.up x
  let P := Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) a))
  let i := realizationSingularCovariantPresentation C
  let : B.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let D := coherentYonedaLift (realizationSingularCategory C.op)
  let : (simplicialNerveFunctor.obj D).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u+1} D) _ _
      (fun a b ↦ (kanComplex_ulift_iff _).2 (realizationSingularCategory_kan C.op a.down b.down))
  let : (simplicialNerveFunctor.obj (coherentYonedaLift (realizationSingularCategory C.op))).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  have h := pointUnderComparison_pullback_zigzag i a (𝟙 B) (fun z ↦
    geometric_rightMap_of_categorical i
      (realizationSingularCovariantPresentation_isCategoricalEquivalence C).categoricalEquivalences a z)
  have h' := castZigzagPullbackTarget (Category.id_comp i) ((Over.pullback (𝟙 B)).obj P)
    (Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) (i.app (op ⦋0⦌) a)))) h
  have hp := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) a))
  exact Relation.EqvGen.trans _ _ _ (fixedSource_zigzag_pointUnder a)
    (Relation.EqvGen.trans _ _ _
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackId (X := B)).app P).symm
        (leftFibration_pullback hp (𝟙 B)))
      (Relation.EqvGen.trans _ _ _ h'
        (Relation.EqvGen.symm _ _ (printedCovariantYonedaRestriction_zigzag x
          (AreHomotopic.refl _)))))

private theorem fixedSource_colimit_lift_iff {C K : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) (c : simplicialRightCone K ⟶ C) :
    IsColimitDiagram (liftCone.{u,u+1} c ≫ printedCovariantYonedaRestriction x) ↔
      simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd (fixedSourceArrowsTarget x) c)
          (simplicialRightConeDiagram.app K)) := by
  let : (SSet.uliftFunctor.{u+1,u}.obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  let : FunctorToTypes.Small.{u} (SSet.uliftFunctor.{u+1,u}.obj K) := small_lift K
  exact (fixedSource_comp_colimit_iff (liftCone.{u,u+1} c) (ULift.up x)
    (printedCovariantYonedaRestriction x) (fixedSource_classifiedBy_covariantYoneda x)).trans
    (geometric_fixedSource_liftCone_iff x c)

/-- HTT Definition 5.1.6.2 in terms of the actual covariant Yoneda functor.
The universe lift puts the given colimit cone in the universe of its
corepresented space-valued diagram. -/
theorem isCompletelyCompact_iff_covariantYoneda {C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) :
    IsCompletelyCompact.{s,u} x ↔
      ∀ {K : SSet.{u}} [FunctorToTypes.Small.{s} K] (c : simplicialRightCone K ⟶ C),
        IsColimitDiagram c →
          IsColimitDiagram (liftCone.{u,u+1} c ≫ printedCovariantYonedaRestriction x) :=
  ⟨fun h _ _ c hc ↦ (fixedSource_colimit_lift_iff x c).2 (h c hc),
    fun h _ _ c hc ↦ (fixedSource_colimit_lift_iff x c).1 (h c hc)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The same condition tests all small colimit diagrams in the universe of
the corepresented functor. A small diagram there descends through the
degreewise shrink of its indexing shape. -/
theorem isCompletelyCompact_iff_preservesSmallColimits {C : SSet.{max s u}} [C.Quasicategory]
    (x : C _⦋0⦌) :
    IsCompletelyCompact.{s,max s u} x ↔
      PresheafAmbient.PreservesSmallColimits.{s,max s u + 1} (printedCovariantYonedaRestriction x) := by
  let f := printedCovariantYonedaRestriction x
  let : (SSet.uliftFunctor.{max s u + 1,max s u}.obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  constructor
  · intro h K hK c hc
    let : FunctorToTypes.Small.{max s u} K := fun d ↦ by
      let : Small.{s} (K.obj d) := hK d
      exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{u}.symm)
    let J := FunctorToTypes.shrink.{max s u} K
    let e := IndAmbient.shrinkLiftIso.{max s u,max s u + 1} K
    let : FunctorToTypes.Small.{s} J := fun d ↦
      small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective)
    let t := simplicialRightConeFunctor.map e.hom
    let q := IndAmbient.descendCone.{max s u,max s u + 1} (t ≫ c)
    have hLift : liftCone.{max s u,max s u + 1} q = t ≫ c := IndAmbient.liftCone_descendCone _
    have he := isCofinal_of_isIso e.hom
    have hq : IsColimitDiagram q :=
      (IndAmbient.isColimitDiagram_liftCone_iff q).1
        (hLift.symm ▸ (isColimitDiagram_restrict_iff he c).1 hc)
    have hq' := (fixedSource_colimit_lift_iff x q).2 (h q hq)
    apply (isColimitDiagram_restrict_iff he (c ≫ f)).2
    change IsColimitDiagram (t ≫ c ≫ f)
    rw [← Category.assoc, ← hLift]
    exact hq'
  · intro h K hK c hc
    let : FunctorToTypes.Small.{s} (SSet.uliftFunctor.{max s u + 1,max s u}.obj K) :=
      small_lift K
    exact (fixedSource_colimit_lift_iff x c).1
      (h _ ((IndAmbient.isColimitDiagram_liftCone_iff c).2 hc))

private abbrev classifierLift := SSet.uliftFunctor.{u+1,u}

private def covariantYonedaFamily (C : SSet.{u}) :
    classifierLift.obj C.op ⟶ (ihom (classifierLift.obj C)).obj spaces.{u} :=
  printedYonedaEmbedding C.op ≫ (pre (classifierLift.map (opFunctorCompOpFunctorIso.app C).inv)).app _

set_option backward.isDefEq.respectTransparency false in
private theorem covariantYonedaFamily_vertex {C : SSet.{u}} (x : C _⦋0⦌) :
    (covariantYonedaFamily C).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm x)) =
      functionSpaceVertexEquiv _ _ (printedCovariantYonedaRestriction x) := by
  let F := classifierLift.{u}
  let h := (opFunctorCompOpFunctorIso.app C).inv
  change ((pre (F.map h)).app spaces.{u}).app _ ((printedYonedaEmbedding C.op).app _ _) = _
  let z : (F.obj C.op) _⦋0⦌ := ULift.up (opObjEquiv.symm x)
  let g := lift (𝟙 (F.obj C.op.op)) (SSet.const (X := F.obj C.op.op) z) ≫
    Functor.LaxMonoidal.μ F C.op.op C.op ≫ printedYonedaMap C.op
  have hv : (printedYonedaEmbedding C.op).app (op ⦋0⦌) z =
      functionSpaceVertexEquiv (F.obj C.op.op) spaces.{u} g :=
    (Equiv.symm_apply_eq (functionSpaceVertexEquiv _ _)).1 (curry_vertex _ z)
  rw [hv]
  refine (functionSpaceVertexEquiv_pre (F.map h) g).trans ?_
  have hpair : (F.map h ≫ lift (𝟙 (F.obj C.op.op)) (SSet.const z)) ≫
      Functor.LaxMonoidal.μ F C.op.op C.op =
        F.map (lift h (SSet.const (opObjEquiv.symm x))) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro t
    change (Functor.LaxMonoidal.μ F C.op.op C.op).app d
      ⟨ULift.up (h.app d t.down), (SSet.const (X := F.obj C.op.op) z).app d (ULift.up (h.app d t.down))⟩ =
      ULift.up (h.app d t.down, (SSet.const (X := C) (opObjEquiv.symm x)).app d t.down)
    rw [liftedProduct_apply]
    rfl
  have hcomp : F.map h ≫ g = printedCovariantYonedaRestriction x := by
    unfold g printedCovariantYonedaRestriction
    rw [← Category.assoc (F.map h), ← Category.assoc, hpair]
  exact congrArg (functionSpaceVertexEquiv (F.obj C) spaces.{u}) hcomp

set_option backward.isDefEq.respectTransparency false in
/-- HTT Lemma 5.1.6.4. Complete compactness descends along a retract triangle.
Both cones used in the retract criterion are restrictions of the same
covariant Yoneda family along the given colimit cone. -/
theorem IsCompletelyCompact.of_retractTriangle {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} {i : C.Edge x y} {r : C.Edge y x}
    (h : Edge.CompStruct i r (Edge.id x)) (hy : IsCompletelyCompact.{s,u} y) :
    IsCompletelyCompact.{s,u} x := by
  intro K _ c hc
  let d := liftCone.{u,u+1} c
  let f := covariantYonedaFamily C ≫ (pre d).app spaces.{u}
  let v (z : C _⦋0⦌) : (classifierLift.obj C.op) _⦋0⦌ := ULift.up (opObjEquiv.symm z)
  have hv (z : C _⦋0⦌) : f.app (op ⦋0⦌) (v z) =
      functionSpaceVertexEquiv _ _ (d ≫ printedCovariantYonedaRestriction z) := by
    change ((pre d).app spaces.{u}).app _ ((covariantYonedaFamily C).app _ (v z)) = _
    rw [covariantYonedaFamily_vertex, functionSpaceVertexEquiv_pre]
  let upEdge {z w : C.op _⦋0⦌} (e : C.op.Edge z w) :
      (classifierLift.obj C.op).Edge (ULift.up z) (ULift.up w) :=
    Edge.mk (ULift.up e.edge) (ULift.ext e.src_eq) (ULift.ext e.tgt_eq)
  let t : Edge.CompStruct (upEdge (opEdge r)) (upEdge (opEdge i)) (upEdge (opEdge (Edge.id x))) :=
    ⟨ULift.up (opTriangle h).simplex, ULift.ext (opTriangle h).d₂,
      ULift.ext (opTriangle h).d₀, ULift.ext (opTriangle h).d₁⟩
  let t' := t.map f
  have hdeg : upEdge (opEdge (Edge.id x)) = Edge.id (v x) := by
    rw [opEdge_id]
    apply Edge.ext
    rfl
  have hfac := HomotopyCategory.homMk_comp_homMk t'
  rw [hdeg, Edge.map_id, HomotopyCategory.homMk_id] at hfac
  have hretract : Nonempty (Retract
      (HomotopyCategory.mk (f.app (op ⦋0⦌) (v x)))
      (HomotopyCategory.mk (f.app (op ⦋0⦌) (v y)))) :=
    ⟨⟨HomotopyCategory.homMk ((upEdge (opEdge r)).map f),
      HomotopyCategory.homMk ((upEdge (opEdge i)).map f), hfac⟩⟩
  rw [hv x, hv y] at hretract
  apply (fixedSource_colimit_lift_iff x c).1
  exact isColimitDiagram_of_functorRetract hretract ((fixedSource_colimit_lift_iff y c).2 (hy c hc))

/-- HTT Lemma 5.1.6.4 in the homotopy category formulation, with the
retraction realized by an actual triangle in the given quasicategory. -/
theorem IsCompletelyCompact.of_retract {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (h : Retract (HomotopyCategory.mk x) (HomotopyCategory.mk y))
    (hy : IsCompletelyCompact.{s,u} y) : IsCompletelyCompact.{s,u} x := by
  have hi' : ∃ i : C.Edge x y, HomotopyCategory.homMk i = h.i :=
    exists_edge_of_homotopyCategory_hom h.i
  have hr' : ∃ r : C.Edge y x, HomotopyCategory.homMk r = h.r :=
    exists_edge_of_homotopyCategory_hom h.r
  obtain ⟨i, hi⟩ := hi'
  obtain ⟨r, hr⟩ := hr'
  have he : HomotopyCategory.homMk i ≫ HomotopyCategory.homMk r = HomotopyCategory.homMk (Edge.id x) :=
    (congrArg₂ (· ≫ ·) hi hr).trans (h.retract.trans (HomotopyCategory.homMk_id x).symm)
  obtain ⟨triangle⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq he
  intro K _ c hc
  exact IsCompletelyCompact.of_retractTriangle.{s,u} triangle hy c hc

/-- Complete compactness is invariant under equivalence of the original objects. -/
theorem isCompletelyCompact_iff_of_iso {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    IsCompletelyCompact.{s,u} x ↔ IsCompletelyCompact.{s,u} y :=
  ⟨fun h ↦ h.of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩,
    fun h ↦ h.of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩⟩

/-- Evaluation at an original vertex proves complete compactness of its
literal Yoneda presheaf. -/
theorem isCompletelyCompact_printedYonedaVertex {A : SSet.{u}} (a : A _⦋0⦌) :
    IsCompletelyCompact.{u, u+1} (printedYonedaVertex a) := by
  intro K _ c hc
  let e := evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u}
  exact (fixedSource_comp_colimit_iff c (printedYonedaVertex a) e
    (Relation.EqvGen.trans _ _ _ (fixedSource_zigzag_pointUnder _)
      (printedYonedaEvaluation_corepresentable a))).1
    ((isColimitDiagram_functorSpaces_iff c).1 hc (printedYonedaEvaluationVertex a))

private abbrev underProjection {C : SSet.{u}} (x : C _⦋0⦌) :=
  simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)

private abbrev underJoin {C : SSet.{u}} (x : C _⦋0⦌) (T : SSet.{u}) :=
  simplicialUndercategoryHomEquiv (SSet.const (X := Δ[0]) x) T

set_option backward.isDefEq.respectTransparency false in
private theorem joinPoints_src :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
  rw [HigherToposTheory.simplicialJoinStdIso_inl]
  exact congrArg stdSimplex.map (by decide)

private theorem joinPoints_tgt :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
  rw [HigherToposTheory.simplicialJoinStdIso_inr]
  exact congrArg stdSimplex.map (by decide)

set_option backward.isDefEq.respectTransparency false in
private def underArrow {C : SSet.{u}} {x y : C _⦋0⦌}
    (a : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x))
    (ha : a ≫ underProjection x = SSet.const y) : C.Edge x y := by
  let b := (simplicialJoinStdIso.{u} 0 0).inv ≫ (underJoin x _ a).val
  have hl : stdSimplex.δ (1 : Fin 2) ≫ b = SSet.const x := by
    unfold b
    rw [← joinPoints_src, Category.assoc, Iso.hom_inv_id_assoc]
    exact (underJoin x _ a).property
  have hr : stdSimplex.δ (0 : Fin 2) ≫ b = SSet.const y := by
    unfold b
    rw [← joinPoints_tgt, Category.assoc, Iso.hom_inv_id_assoc, ← simplicialUndercategoryProjection_homEquiv]
    exact ha
  exact Edge.mk (SSet.yonedaEquiv b)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hl, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hr, SSet.yonedaEquiv_const])

private theorem prefixedPointCoface (i : Fin 2) :
    stdSimplex.δ.{u} i.succ ≫ (simplicialJoinStdIso.{u} 0 1).inv =
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) := by
  have hi : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) =
      SimplexCategory.δ i.succ := by
    fin_cases i <;> decide
  have h := HigherToposTheory.simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  rw [CategoryTheory.Functor.map_id, hi] at h
  change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) ≫
      (simplicialJoinStdIso.{u} 0 1).hom = (simplicialJoinStdIso.{u} 0 0).hom ≫
        stdSimplex.δ i.succ at h
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 1).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h, Iso.inv_hom_id_assoc]

private theorem prefixedPointFreeEdge :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 1).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, HigherToposTheory.simplicialJoinStdIso_inr]
  exact congrArg stdSimplex.map (by decide)

set_option backward.isDefEq.respectTransparency false in
private def underArrow_triangle {C : SSet.{u}} {x y z : C _⦋0⦌}
    (l : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x))
    (r : C.Edge y z)
    (h : l ≫ underProjection x = SSet.yonedaEquiv.symm r.edge)
    (h₀ : (stdSimplex.δ (1 : Fin 2) ≫ l) ≫ underProjection x = SSet.const y)
    (h₁ : (stdSimplex.δ (0 : Fin 2) ≫ l) ≫ underProjection x = SSet.const z) :
    Edge.CompStruct (underArrow (stdSimplex.δ (1 : Fin 2) ≫ l) h₀) r
      (underArrow (stdSimplex.δ (0 : Fin 2) ≫ l) h₁) := by
  let b := (underJoin x _ l).val
  let t := (simplicialJoinStdIso.{u} 0 1).inv ≫ b
  refine ⟨SSet.yonedaEquiv t, ?_, ?_, ?_⟩
  · change C.δ ((1 : Fin 2).succ) (SSet.yonedaEquiv t) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, prefixedPointCoface,
      Category.assoc, ← simplicialUndercategoryHomEquiv_naturality]
    rfl
  · change C.δ (0 : Fin 3) (SSet.yonedaEquiv t) = r.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, prefixedPointFreeEdge]
    change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ (underJoin x _ l).val) = _
    rw [← simplicialUndercategoryProjection_homEquiv, h, Equiv.apply_symm_apply]
  · change C.δ ((0 : Fin 2).succ) (SSet.yonedaEquiv t) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, prefixedPointCoface,
      Category.assoc, ← simplicialUndercategoryHomEquiv_naturality]
    rfl

private theorem idEdge_probe {C : SSet.{u}} (x : C _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id x).edge = (SSet.const x : Δ[1] ⟶ C) := by
  rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]

private def underPointOfEdge {C : SSet.{u}} {x y : C _⦋0⦌} (g : C.Edge x y) :
    (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x) :=
  (underJoin x _).symm ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm g.edge, by
    rw [← Category.assoc, joinPoints_src, stdSimplex.δ_comp_yonedaEquiv_symm, g.src_eq,
      SSet.yonedaEquiv_symm_zero]⟩

private theorem underPointOfEdge_projection {C : SSet.{u}} {x y : C _⦋0⦌} (g : C.Edge x y) :
    underPointOfEdge g ≫ underProjection x = (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) := by
  rw [simplicialUndercategoryProjection_homEquiv]
  change simplicialJoinInr _ _ ≫ ((underJoin x _) ((underJoin x _).symm _)).val = _
  rw [Equiv.apply_symm_apply, ← Category.assoc, joinPoints_tgt,
    stdSimplex.δ_comp_yonedaEquiv_symm, g.tgt_eq, SSet.yonedaEquiv_symm_zero]

private theorem underArrow_pointOfEdge {C : SSet.{u}} {x y : C _⦋0⦌} (g : C.Edge x y) :
    underArrow (underPointOfEdge g) (underPointOfEdge_projection g) = g := by
  apply Edge.ext
  change SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫
    ((underJoin x _) ((underJoin x _).symm _)).val) = _
  rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

private abbrev coneBase (K : SSet.{u}) := simplicialRightConeDiagram.app K
private abbrev conePoint (K : SSet.{u}) := simplicialRightConePoint.app K

private def coneLegMap {K : SSet.{u}} (k : K _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K :=
  (simplicialJoinStdIso.{u} 0 0).inv ≫
    simplicialJoinBifunctor.map (SSet.const (X := Δ[0]) k ×ₘ 𝟙 (Δ[0] : SSet.{u}))

set_option backward.isDefEq.respectTransparency false in
private theorem coneLegMap_src {K : SSet.{u}} (k : K _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ coneLegMap k = SSet.const k ≫ coneBase K := by
  rw [coneLegMap, ← joinPoints_src, Category.assoc, Iso.hom_inv_id_assoc, simplicialJoinInl_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coneLegMap_tgt {K : SSet.{u}} (k : K _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ coneLegMap k = conePoint K := by
  rw [coneLegMap, ← joinPoints_tgt, Category.assoc, Iso.hom_inv_id_assoc, simplicialJoinInr_naturality,
    Category.id_comp]
  rfl

private def coneLeg {K C : SSet.{u}} {x : C _⦋0⦌} (c : simplicialRightCone K ⟶ C)
    (hc : conePoint K ≫ c = SSet.const x) (k : K _⦋0⦌) :
    C.Edge ((coneBase K ≫ c).app (op ⦋0⦌) k) x :=
  Edge.mk (SSet.yonedaEquiv (coneLegMap k ≫ c))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, coneLegMap_src,
      Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, coneLegMap_tgt, hc,
      SSet.yonedaEquiv_const])

private theorem component_surjective {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : simplicialGeometricWeakEquivalences f) : Function.Surjective (mapπ₀ f) :=
  ((isIso_iff_bijective (π₀Functor.map f)).1
    (simplicialGeometricWeakEquivalences_invertedBy_components f hf)).surjective

private def apexArrowClass {C V : SSet.{u}} (x y : C _⦋0⦌)
    (f : V ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x))
    (hf : f ≫ underProjection x = SSet.const y) :
    π₀ V → (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :=
  π₀.lift (fun v ↦ HomotopyCategory.homMk (underArrow (SSet.const v ≫ f)
      (by rw [Category.assoc, hf, SSet.comp_const]))) (by
    intro v w e
    let l := SSet.yonedaEquiv.symm e.edge ≫ f
    have h₀ : stdSimplex.δ (1 : Fin 2) ≫ l = SSet.const v ≫ f := by
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
        SSet.yonedaEquiv_symm_zero]
    have h₁ : stdSimplex.δ (0 : Fin 2) ≫ l = SSet.const w ≫ f := by
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
        SSet.yonedaEquiv_symm_zero]
    have h := underArrow_triangle l (Edge.id y)
      (by rw [Category.assoc, hf, SSet.comp_const, idEdge_probe])
      (by rw [h₀, Category.assoc, hf, SSet.comp_const])
      (by rw [h₁, Category.assoc, hf, SSet.comp_const])
    have eq := HomotopyCategory.homMk_comp_homMk h
    simpa only [HomotopyCategory.homMk_id, Category.comp_id, h₀, h₁] using eq)

set_option backward.isDefEq.respectTransparency false in
private theorem factor_along_cone_leg {K C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (c : simplicialRightCone K ⟶ C) (hc : conePoint K ≫ c = SSet.const y)
    (targetEdge : C.Edge x y)
    (hcol : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (underProjection x) c) (coneBase K))) :
    ∃ (k : K _⦋0⦌) (i : C.Edge x ((coneBase K ≫ c).app (op ⦋0⦌) k)),
      Nonempty (Edge.CompStruct i (coneLeg c hc k) targetEdge) := by
  let p := underProjection x
  let E := pullback p c
  let q : E ⟶ simplicialRightCone K := pullback.snd p c
  let a : E ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x) := pullback.fst p c
  let B := pullback q (coneBase K)
  let V := pullback q (conePoint K)
  let b : B ⟶ E := pullback.fst q (coneBase K)
  let v : V ⟶ E := pullback.fst q (conePoint K)
  have hp := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))
  have hq : leftFibrations q := leftFibrations.of_isPullback (IsPullback.of_hasPullback p c) hp
  -- The inclusion of the actual apex fibre detects equality of components.
  have hApex : simplicialGeometricWeakEquivalences v :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _
        (rightAnodyneExtensions_leftFibration_rightCone_apexInclusion q hq))
  have vinj : Function.Injective (mapπ₀ v) :=
    ((isIso_iff_bijective (π₀Functor.map v)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components v hApex)).injective
  let targetE : (Δ[0] : SSet.{u}) ⟶ E :=
    pullback.lift (underPointOfEdge targetEdge) (conePoint K) ((underPointOfEdge_projection targetEdge).trans hc.symm)
  have targetEq : targetE ≫ q = conePoint K := pullback.lift_snd _ _ _
  let targetV : (Δ[0] : SSet.{u}) ⟶ V :=
    pullback.lift targetE (𝟙 _) (targetEq.trans (Category.id_comp _).symm)
  -- Represent the target edge component by a vertex over the base of the cone.
  obtain ⟨cls, hcls⟩ := component_surjective b hcol (π₀.mk (SSet.yonedaEquiv targetE))
  obtain ⟨z, rfl⟩ := π₀.mk_surjective cls
  let zE : (Δ[0] : SSet.{u}) ⟶ E := SSet.const z ≫ b
  let k := (pullback.snd q (coneBase K)).app (op ⦋0⦌) z
  have zEq : zE ≫ q = SSet.const k ≫ coneBase K := by
    dsimp only [zE, b]
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.const_comp]
  -- Follow the original cone leg while keeping the source of the arrow fixed.
  have sq : CommSq zE (stdSimplex.δ (1 : Fin 2)) q (coneLegMap k) :=
    ⟨zEq.trans (coneLegMap_src k).symm⟩
  let := leftAnodyneExtensions_initialEndpoint q hq
  let l := sq.lift
  have hl₀ : stdSimplex.δ (1 : Fin 2) ≫ l = zE := sq.fac_left
  have hlq : l ≫ q = coneLegMap k := sq.fac_right
  let tE := stdSimplex.δ (0 : Fin 2) ≫ l
  have htE : tE ≫ q = conePoint K := by
    rw [Category.assoc, hlq, coneLegMap_tgt]
    rfl
  let tV : (Δ[0] : SSet.{u}) ⟶ V :=
    pullback.lift tE (𝟙 _) (htE.trans (Category.id_comp _).symm)
  have htclass : π₀.mk (SSet.yonedaEquiv tE) = π₀.mk (SSet.yonedaEquiv zE) := by
    apply Eq.symm
    apply π₀.sound
    refine Edge.mk (SSet.yonedaEquiv l) ?_ ?_
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hl₀]
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
  have hvc : π₀.mk (SSet.yonedaEquiv tV) = π₀.mk (SSet.yonedaEquiv targetV) := by
    apply vinj
    rw [mapπ₀_mk, mapπ₀_mk, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    rw [pullback.lift_fst, pullback.lift_fst, htclass]
    simpa only [zE, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, ← mapπ₀_mk] using hcls
  have ha : (v ≫ a) ≫ p = SSet.const y := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc]
    simp only [hc, SSet.comp_const]
  have hl : (l ≫ a) ≫ p = SSet.yonedaEquiv.symm (coneLeg c hc k).edge := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hlq]
    exact (Equiv.symm_apply_apply _ _).symm
  have h₀ : (stdSimplex.δ (1 : Fin 2) ≫ (l ≫ a)) ≫ p =
      SSet.const ((coneBase K ≫ c).app (op ⦋0⦌) k) := by
    rw [Category.assoc, hl, stdSimplex.δ_comp_yonedaEquiv_symm, (coneLeg c hc k).src_eq,
      SSet.yonedaEquiv_symm_zero]
  have h₁ : (stdSimplex.δ (0 : Fin 2) ≫ (l ≫ a)) ≫ p = SSet.const y := by
    rw [Category.assoc, hl, stdSimplex.δ_comp_yonedaEquiv_symm, (coneLeg c hc k).tgt_eq,
      SSet.yonedaEquiv_symm_zero]
  let i := underArrow (stdSimplex.δ (1 : Fin 2) ≫ (l ≫ a)) h₀
  let g := underArrow (stdSimplex.δ (0 : Fin 2) ≫ (l ≫ a)) h₁
  have hg : HomotopyCategory.homMk g = HomotopyCategory.homMk targetEdge := by
    have he := congrArg (apexArrowClass x y (v ≫ a) ha) hvc
    change HomotopyCategory.homMk (underArrow (SSet.const (SSet.yonedaEquiv tV) ≫ v ≫ a) _) =
      HomotopyCategory.homMk (underArrow (SSet.const (SSet.yonedaEquiv targetV) ≫ v ≫ a) _) at he
    have hleft : SSet.const (SSet.yonedaEquiv tV) ≫ v ≫ a = stdSimplex.δ (0 : Fin 2) ≫ (l ≫ a) := by
      rw [← SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv tV), Equiv.symm_apply_apply,
        ← Category.assoc]
      change (tV ≫ pullback.fst q (conePoint K)) ≫ a = _
      rw [pullback.lift_fst, Category.assoc]
    have hright : SSet.const (SSet.yonedaEquiv targetV) ≫ v ≫ a = underPointOfEdge targetEdge := by
      rw [← SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv targetV), Equiv.symm_apply_apply,
        ← Category.assoc]
      change (targetV ≫ pullback.fst q (conePoint K)) ≫ pullback.fst p c = _
      rw [pullback.lift_fst, pullback.lift_fst]
    have congrArrow (d e : (Δ[0] : SSet.{u}) ⟶
        simplicialUndercategory (SSet.const (X := Δ[0]) x))
        (hd : d ≫ p = SSet.const y) (he : e ≫ p = SSet.const y) (h : d = e) :
        underArrow d hd = underArrow e he := by
      subst e
      rfl
    exact (congrArg HomotopyCategory.homMk (congrArrow _ _ _ h₁ hleft)).symm.trans
      (he.trans (congrArg HomotopyCategory.homMk
        ((congrArrow _ _ _ (underPointOfEdge_projection targetEdge) hright).trans (underArrow_pointOfEdge targetEdge))))
  have ht := underArrow_triangle (l ≫ a) (coneLeg c hc k) hl h₀ h₁
  exact ⟨k, i, ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    ((HomotopyCategory.homMk_comp_homMk ht).trans hg)⟩

open PointwiseKanExtension (linkProjection)

/-- The original vertex of the simplicial set labelled by a vertex of the
literal Yoneda density slice. -/
abbrev printedYonedaDensityVertex {A : SSet.{u}} {X : (printedPresheaves A) _⦋0⦌}
    (k : (printedYonedaDensityIndex A X) _⦋0⦌) : A _⦋0⦌ :=
  ((linkProjection (printedYonedaEmbedding A) (SSet.const (X := Δ[0]) X)).app (op ⦋0⦌) k).down

private theorem densityCone_vertex (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌)
    (k : (printedYonedaDensityIndex A X) _⦋0⦌) :
    (coneBase _ ≫ printedYonedaDensityCone A X).app (op ⦋0⦌) k =
      printedYonedaVertex (printedYonedaDensityVertex k) := by
  rw [printedYonedaDensityCone_diagram]
  rfl

/-- The retraction edge supplied by the density argument is the leg of the
original Yoneda cone at this slice vertex. -/
def printedYonedaDensityLeg {A : SSet.{u}} {X : (printedPresheaves A) _⦋0⦌}
    (k : (printedYonedaDensityIndex A X) _⦋0⦌) :
    (printedPresheaves A).Edge (printedYonedaVertex (printedYonedaDensityVertex k)) X :=
  (coneLeg (printedYonedaDensityCone A X) (printedYonedaDensityCone_apex A X) k).ofEq
    (densityCone_vertex A X k) rfl

/-- The interval represented by the leg is the corresponding restriction
of the original Yoneda density cone. -/
theorem printedYonedaDensityLeg_interval {A : SSet.{u}} {X : (printedPresheaves A) _⦋0⦌}
    (k : (printedYonedaDensityIndex A X) _⦋0⦌) :
    SSet.yonedaEquiv.symm (printedYonedaDensityLeg k).edge =
      (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k) ≫
        printedYonedaDensityCone A X := by
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (coneLegMap k ≫ printedYonedaDensityCone A X)) = _
  rw [Equiv.symm_apply_apply]
  exact Category.assoc (simplicialJoinStdIso 0 0).inv
    (simplicialRightConeFunctor.map (SSet.const k)) (printedYonedaDensityCone A X)

/-- The identity component factors through a vertex of the original Yoneda
slice. The retraction edge is the actual leg at that vertex. -/
theorem IsCompletelyCompact.exists_printedYonedaDensity_retractTriangle {A : SSet.{u}}
    {X : (printedPresheaves A) _⦋0⦌} (h : IsCompletelyCompact.{u,u+1} X) :
    ∃ (k : (printedYonedaDensityIndex A X) _⦋0⦌)
      (i : (printedPresheaves A).Edge X (printedYonedaVertex (printedYonedaDensityVertex k))),
        Nonempty (Edge.CompStruct i (printedYonedaDensityLeg k) (Edge.id X)) := by
  let K := printedYonedaDensityIndex A X
  let c := printedYonedaDensityCone A X
  let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall A X
  have hg := h c (isColimitDiagram_printedYonedaDensityCone A X)
  have hz := (zigzag_pullback c (fixedSource_zigzag_pointUnder X)).geometric_restriction_iff (coneBase K)
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at hz
  obtain ⟨k, i, ⟨t⟩⟩ := factor_along_cone_leg c (printedYonedaDensityCone_apex A X) (Edge.id X) (hz.1 hg)
  refine ⟨k, i.ofEq rfl (densityCone_vertex A X k), ⟨t.ofEq ?_ ?_ rfl⟩⟩ <;> rfl

/-- HTT Proposition 5.1.6.8 for every small simplicial set. A presheaf is
completely compact exactly when it is a retract of the literal Yoneda image
of an original vertex. The retraction is witnessed by an actual 2-simplex. -/
theorem isCompletelyCompact_iff_printedYoneda_retractTriangle (A : SSet.{u})
    (X : (printedPresheaves A) _⦋0⦌) :
    IsCompletelyCompact.{u,u+1} X ↔
      ∃ (x : A _⦋0⦌) (i : (printedPresheaves A).Edge X (printedYonedaVertex x))
        (r : (printedPresheaves A).Edge (printedYonedaVertex x) X),
        Nonempty (Edge.CompStruct i r (Edge.id X)) := by
  constructor
  · intro h
    obtain ⟨k, i, t⟩ := h.exists_printedYonedaDensity_retractTriangle
    exact ⟨printedYonedaDensityVertex k, i, printedYonedaDensityLeg k, t⟩
  · rintro ⟨x, i, r, ⟨t⟩⟩
    intro K _ c hc
    exact IsCompletelyCompact.of_retractTriangle t (isCompletelyCompact_printedYonedaVertex x) c hc

/-- HTT Proposition 5.1.6.8 in the homotopy category of the original
presheaf quasicategory. -/
theorem isCompletelyCompact_iff_printedYoneda_retract (A : SSet.{u})
    (X : (printedPresheaves A) _⦋0⦌) :
    IsCompletelyCompact.{u,u+1} X ↔
      ∃ x : A _⦋0⦌, Nonempty (Retract (HomotopyCategory.mk X)
        (HomotopyCategory.mk (printedYonedaVertex x))) := by
  constructor
  · intro h
    obtain ⟨x, i, r, ⟨t⟩⟩ := (isCompletelyCompact_iff_printedYoneda_retractTriangle A X).1 h
    exact ⟨x, ⟨⟨HomotopyCategory.homMk i, HomotopyCategory.homMk r,
      (HomotopyCategory.homMk_comp_homMk t).trans (HomotopyCategory.homMk_id X)⟩⟩⟩
  · rintro ⟨x, ⟨h⟩⟩
    intro K _ c hc
    exact IsCompletelyCompact.of_retract h (isCompletelyCompact_printedYonedaVertex x) c hc

end

end HigherToposTheory
