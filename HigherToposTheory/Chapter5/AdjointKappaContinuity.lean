module

public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter6.ZeroToposClassification

import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.AdjointFunctorPairings
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter5.PrintedYonedaStrictSectionComparison
import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter6.UniversalColimitsLocalization

/-!
# Adjoint characterization of κ-continuity (HTT Proposition 5.5.7.2)

Formalization of **HTT Proposition 5.5.7.2** (April 9, 2017 edition, PDF p. 519, printed p. 501)
for an adjunction `F : C ⟶ D ⊣ G : D ⟶ C` at a regular cardinal `κ`:

- **Clause (1)** (`IsQuasicategoryLeftAdjoint.preserves_isKappaCompactObject_of_isSmallKappaContinuous`):
  when `G` preserves small `κ`-filtered colimits, `F` preserves `κ`-compactness on vertices
  (reusing HTT Lemma 5.5.1.4).
- **Clause (2)** (`IsQuasicategoryLeftAdjoint.isSmallKappaContinuous_of_preserves_isKappaCompactObject`):
  given `κ`-accessibility of `C` and small `κ`-filtered colimits in `D`, compactness preservation
  by `F` forces `κ`-continuity of `G`.
- **Combined equivalence** (`IsQuasicategoryLeftAdjoint.isSmallKappaContinuous_iff_preserves_isKappaCompactObject`),
  along with `κ = ℵ₀` (`IsCompactObject`), common-universe (`IsKappaContinuous`), and the
  compact-test colimit detection theorem
  (`IsKappaAccessibleQuasicategory.isColimitDiagram_iff_compactTestCone`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

private abbrev Lift := SSet.uliftFunctor.{v + 1, v}

local instance : PreservesLimitsOfSize.{0, 0} SSet.uliftFunctor.{v + 1, v} where
  preservesLimitsOfShape {J} _ := by
    unfold SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance

private abbrev covariantPresheaf {C : SSet.{v}} (x : C _⦋0⦌) :
    Lift.obj C ⟶ spaces.{v} :=
  Lift.map (opFunctorCompOpFunctorIso.app C).inv ≫ printedYonedaPresheaf (opObjEquiv.symm x)

/-! ### Section 1: Public covariant-Yoneda classification and adjointness -/

private theorem yonedaEquiv_zero_eq {X : SSet.{v}} (f : (Δ[0] : SSet.{v}) ⟶ X) :
    f.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = SSet.yonedaEquiv f := by
  have hId : (𝟙 (Δ[0] : SSet.{v})) = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have h1 := congrArg (fun g : (Δ[0] : SSet.{v}) ⟶ Δ[0] ↦ SSet.yonedaEquiv (g ≫ f)) hId
  simpa only [Category.id_comp, SSet.const_comp, SSet.yonedaEquiv_const] using h1.symm

private theorem pullback_zigzag {C S : SSet.{v}} {P Q : Over C}
    (h : LeftFibrationCovariantZigzag P Q) (b : S ⟶ C) :
    LeftFibrationCovariantZigzag ((Over.pullback b).obj P) ((Over.pullback b).obj Q) := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  | rel A B h =>
    obtain ⟨ha, hb, f, hf⟩ := h
    apply LeftFibrationCovariantZigzag.of_vertexFibres ((Over.pullback b).map f)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) ha)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hb)
    intro v₀
    let e := Over.pullbackComp v₀ b
    have hn :
        ((Over.pullback (v₀ ≫ b)).map f).left ≫ (e.hom.app B).left =
          (e.hom.app A).left ≫ ((Over.pullback v₀).map ((Over.pullback b).map f)).left :=
      congrArg Over.Hom.left (e.hom.naturality f)
    let F := Over.forget (Δ[0] : SSet.{v})
    let : IsIso (e.hom.app A).left := (F.mapIso (e.app A)).isIso_hom
    let : IsIso (e.hom.app B).left := (F.mapIso (e.app B)).isIso_hom
    let W := simplicialGeometricWeakEquivalences.{v}
    change W _
    apply (W.cancel_left_of_respectsIso (e.hom.app A).left _).mp
    rw [← hn, W.cancel_right_of_respectsIso]
    exact (covariantHEquivalences_iff_geometric_vertexFibres f ha hb).1 hf (v₀ ≫ b)

set_option backward.isDefEq.respectTransparency false in
private def undercategoryIsoOfSourceIso {K K' C : SSet.{v}} (e : K' ≅ K) (p : K ⟶ C) :
    simplicialUndercategory p ≅ simplicialUndercategory (e.hom ≫ p) where
  hom := simplicialUndercategoryChange p e.hom (𝟙 C) (by simp)
  inv := simplicialUndercategoryChange (e.hom ≫ p) e.inv (𝟙 C) (by simp)
  hom_inv_id := by
    apply (simplicialUndercategoryHomEquiv p _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change,
      ← Category.id_comp (simplicialUndercategoryChange _ _ _ _),
      simplicialUndercategoryHomEquiv_change]
    simp only [Category.comp_id]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp]
    simp [← CategoryTheory.prod_id]
  inv_hom_id := by
    apply (simplicialUndercategoryHomEquiv (e.hom ≫ p) _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change,
      ← Category.id_comp (simplicialUndercategoryChange _ _ _ _),
      simplicialUndercategoryHomEquiv_change]
    simp only [Category.comp_id]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp]
    simp [← CategoryTheory.prod_id]

set_option backward.isDefEq.respectTransparency false in
private def undercategoryIsoOfTargetIso {K X Y : SSet.{v}} (p : K ⟶ X) (r : K ⟶ Y)
    (e : X ≅ Y) (h : p ≫ e.hom = r) :
    simplicialUndercategory p ≅ simplicialUndercategory r where
  hom := simplicialUndercategoryChange p (𝟙 K) e.hom (by simp [h])
  inv := simplicialUndercategoryChange r (𝟙 K) e.inv (by simp [← h])
  hom_inv_id := by
    apply (simplicialUndercategoryHomEquiv p _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change,
      ← Category.id_comp (simplicialUndercategoryChange _ _ _ _),
      simplicialUndercategoryHomEquiv_change]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp]
    simp [← CategoryTheory.prod_id]
  inv_hom_id := by
    apply (simplicialUndercategoryHomEquiv r _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change,
      ← Category.id_comp (simplicialUndercategoryChange _ _ _ _),
      simplicialUndercategoryHomEquiv_change]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp]
    simp [← CategoryTheory.prod_id]

set_option backward.isDefEq.respectTransparency false in
private theorem uliftJoinProjectionLocal {K C : SSet.{v}} (p : K ⟶ C) :
    (uliftJoinExtensionsIso.{v, v + 1} p).hom ≫
        joinExtensionsProjection (Lift.map p) =
      Lift.map (joinExtensionsProjection p) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let e := uliftJoinStdIso.{v, v + 1} K d.unop
  let T := SSet.stdSimplex.{v}.obj d.unop
  let δ := uliftStdIso.{v, v + 1} d.unop
  have h : Lift.map (simplicialJoinInr K T) ≫ e.hom =
      δ.hom ≫ simplicialJoinInr (Lift.obj K) (SSet.stdSimplex.obj d.unop) := by
    change Lift.map (simplicialJoinInr K T) ≫
      ((uliftJoinIso.{v, v + 1} K T).hom ≫ simplicialJoinBifunctor.map ((𝟙 _) ×ₘ δ.hom)) = _
    rw [← Category.assoc]
    exact (congrArg (fun f ↦ f ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ δ.hom))
      (uliftJoinIso_inr.{v, v + 1} K T)).trans
      (simplicialJoinInr_naturality (𝟙 _) δ.hom)
  have h' : simplicialJoinInr _ _ ≫ e.inv = δ.inv ≫ Lift.map (simplicialJoinInr K T) := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, h, Iso.inv_hom_id_assoc]
  change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ e.inv ≫ Lift.map s.down.right) = _
  rw [← Category.assoc, h', Category.assoc, ← Lift.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def liftPointSliceIsoLocal {C : SSet.{v}} (x : C _⦋0⦌) :
    Lift.obj (simplicialUndercategory (SSet.const (X := Δ[0]) x)) ≅
      simplicialUndercategory (SSet.const (X := (Δ[0] : SSet.{v + 1}))
        (Y := Lift.obj C) (ULift.up x)) := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := SSet.const x
  let k := (uliftStdIso.{v, v + 1} ⦋0⦌).symm
  have hx : k.hom ≫ Lift.map p =
      SSet.const (X := (Δ[0] : SSet.{v + 1})) (Y := Lift.obj C) (ULift.up x) := by
    apply SSet.yonedaEquiv.injective
    rfl
  exact Lift.mapIso (simplicialUndercategoryIsoShared p) ≪≫
    uliftJoinExtensionsIso p ≪≫ (simplicialUndercategoryIsoShared (Lift.map p)).symm ≪≫
    undercategoryIsoOfSourceIso k (Lift.map p) ≪≫ eqToIso (congrArg simplicialUndercategory hx)

set_option backward.isDefEq.respectTransparency false in
private theorem liftPointSliceIsoLocal_projection {C : SSet.{v}} (x : C _⦋0⦌) :
    (liftPointSliceIsoLocal x).hom ≫
      simplicialUndercategoryProjection (SSet.const (X := (Δ[0] : SSet.{v + 1}))
        (Y := Lift.obj C) (ULift.up x)) =
      Lift.map (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)) := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := SSet.const x
  let k := (uliftStdIso.{v, v + 1} ⦋0⦌).symm
  have hx : k.hom ≫ Lift.map p =
      SSet.const (X := (Δ[0] : SSet.{v + 1})) (Y := Lift.obj C) (ULift.up x) := by
    apply SSet.yonedaEquiv.injective
    rfl
  have eqProj {P : SSet.{v + 1}} {f g : P ⟶ Lift.obj C} (h : f = g) :
      eqToHom (congrArg simplicialUndercategory h) ≫ simplicialUndercategoryProjection g =
        simplicialUndercategoryProjection f := by subst h; simp
  simp only [liftPointSliceIsoLocal, Iso.trans_hom, Category.assoc, Functor.mapIso_hom, eqToIso.hom]
  rw [eqProj hx, undercategoryIsoOfSourceIso, simplicialUndercategoryChange_projection,
    Category.comp_id, ← simplicialUndercategoryIsoShared_projection (Lift.map p), Iso.symm_hom,
    Iso.inv_hom_id_assoc, uliftJoinProjectionLocal, ← Lift.map_comp,
    simplicialUndercategoryIsoShared_projection]

set_option backward.isDefEq.respectTransparency false in
private theorem covariantPresheaf_zigzag {C : SSet.{v}} [C.Quasicategory] (x : C _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk (Lift.map (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))))
      (Over.mk (pullback.snd pointedSpacesProjection (covariantPresheaf x))) := by
  let y : C.op _⦋0⦌ := opObjEquiv.symm x
  let : C.op.Quasicategory := quasicategory_op
  let : C.op.op.Quasicategory := quasicategory_op
  let : (Lift.obj C.op.op).Quasicategory := (quasicategory_ulift_iff C.op.op).2 inferInstance
  let αIso : Lift.obj C ≅ Lift.obj C.op.op := Lift.mapIso (opFunctorCompOpFunctorIso.app C).symm
  let α : Lift.obj C ⟶ Lift.obj C.op.op := αIso.hom
  let P : Over (Lift.obj C.op.op) := Over.mk (printedYonedaStrictProjection y)
  let Q : Over (Lift.obj C.op.op) :=
    Over.mk (pullback.snd pointedSpacesProjection (printedYonedaPresheaf y))
  have hp : leftFibrations P.hom :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hq : leftFibrations Q.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      leftFibrations_pointedSpacesProjection
  have hStrict : LeftFibrationCovariantZigzag P Q := by
    let cov : P ⟶ Q :=
      Over.homMk (printedYonedaStrictToPullback y) (printedYonedaStrictToPullback_projection y)
    refine LeftFibrationCovariantZigzag.of_vertexFibres cov hp hq fun v₀ ↦ ?_
    let z : C.op _⦋0⦌ := opObjEquiv (SSet.yonedaEquiv v₀).down
    have hv : v₀ = SSet.const (printedYonedaEvaluationVertex z) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      exact ULift.ext (Equiv.symm_apply_apply _ _).symm
    let t : (Δ[0] : SSet.{v + 1}) ⟶ Lift.obj C.op.op := SSet.const (printedYonedaEvaluationVertex z)
    rw [hv]
    let k := ((Over.pullback t).map cov).left
    let w₀ : (Δ[0] : SSet.{v + 1}) ⟶ spaces.{v} :=
      SSet.const ((printedYonedaPresheaf y).app (Opposite.op ⦋0⦌) (printedYonedaEvaluationVertex z))
    let H : IsPullback
        (pullback.fst Q.hom t ≫ pullback.fst pointedSpacesProjection (printedYonedaPresheaf y))
        (pullback.snd Q.hom t) pointedSpacesProjection w₀ := by
      have h := (IsPullback.of_hasPullback Q.hom t).paste_horiz
        (IsPullback.of_hasPullback pointedSpacesProjection (printedYonedaPresheaf y))
      simpa only [Q, Over.mk_hom, t, w₀, SSet.const_comp] using h
    let evP := pointSectionEvaluation (printedYonedaStrictProjection y)
        (printedYonedaStrictProjection z) (printedYonedaStrictIdentity z) ≫
      eqToHom (congrArg (fun a : (Δ[0] : SSet.{v + 1}) ⟶ Lift.obj C.op.op ↦
        pullback (printedYonedaStrictProjection y) a) (printedYonedaStrictIdentity_projection z))
    let evQ := pointSectionEvaluation pointedSpacesProjection
        (printedYonedaStrictProjection z ≫ printedYonedaPresheaf y)
        (printedYonedaStrictIdentity z) ≫
      eqToHom (congrArg (fun a : (Δ[0] : SSet.{v + 1}) ⟶ spaces.{v} ↦
        pullback pointedSpacesProjection a) (printedYonedaStrictIdentity_target z y))
    have hComm : evP ≫ k ≫ H.isoPullback.hom =
        printedYonedaStrictSectionsToClassifier z y ≫ evQ := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, Category.assoc k, H.isoPullback_hom_fst]
        have hkFst : k ≫ pullback.fst Q.hom t =
            pullback.fst (printedYonedaStrictProjection y) t ≫ printedYonedaStrictToPullback y :=
          pullback.lift_fst _ _ _
        rw [← Category.assoc k, hkFst]
        have hLHS1 : evP ≫ pullback.fst (printedYonedaStrictProjection y) t =
            pointSectionEvaluation (printedYonedaStrictProjection y)
              (printedYonedaStrictProjection z) (printedYonedaStrictIdentity z) ≫
              pullback.fst (printedYonedaStrictProjection y)
                (printedYonedaStrictIdentity z ≫ printedYonedaStrictProjection z) := by
          dsimp only [evP]
          rw [Category.assoc, pullback_fst_after_point_cast _
            (printedYonedaStrictIdentity_projection z)]
        have hLHS3 : evP ≫ (pullback.fst (printedYonedaStrictProjection y) t ≫
              printedYonedaStrictToPullback y) ≫
              pullback.fst pointedSpacesProjection (printedYonedaPresheaf y) =
            (evP ≫ pullback.fst (printedYonedaStrictProjection y) t) ≫
              printedYonedaStrictToPullback y ≫
              pullback.fst pointedSpacesProjection (printedYonedaPresheaf y) := by
          simp only [Category.assoc]
        have hLHS0 : pointSectionEvaluation (printedYonedaStrictProjection y)
              (printedYonedaStrictProjection z) (printedYonedaStrictIdentity z) ≫
              eqToHom (congrArg (fun a : (Δ[0] : SSet.{v + 1}) ⟶ Lift.obj C.op.op ↦
                pullback (printedYonedaStrictProjection y) a)
                (printedYonedaStrictIdentity_projection z)) ≫
              (pullback.fst (printedYonedaStrictProjection y) t ≫ printedYonedaStrictToPullback y) ≫
              pullback.fst pointedSpacesProjection (printedYonedaPresheaf y) =
            evP ≫ (pullback.fst (printedYonedaStrictProjection y) t ≫
                printedYonedaStrictToPullback y) ≫
              pullback.fst pointedSpacesProjection (printedYonedaPresheaf y) := by
          simp only [evP, Category.assoc]
        rw [hLHS0, hLHS3, hLHS1]
        have hLHS := pointSectionEvaluation_fst_eq_family (printedYonedaStrictProjection y)
          (printedYonedaStrictProjection z) (printedYonedaStrictIdentity z) (𝟙 _)
        rw [Category.id_comp] at hLHS
        rw [hLHS]
        have hRHS : (printedYonedaStrictSectionsToClassifier z y ≫ evQ) ≫
            pullback.fst pointedSpacesProjection w₀ =
            (printedYonedaStrictSectionsToClassifier z y ≫
              pointSectionEvaluation pointedSpacesProjection
                (printedYonedaStrictProjection z ≫ printedYonedaPresheaf y)
                (printedYonedaStrictIdentity z)) ≫
              pullback.fst pointedSpacesProjection
                (printedYonedaStrictIdentity z ≫
                  printedYonedaStrictProjection z ≫ printedYonedaPresheaf y) := by
          dsimp only [evQ]
          rw [Category.assoc, Category.assoc, Category.assoc,
            pullback_fst_after_point_cast _ (printedYonedaStrictIdentity_target z y)]
        rw [hRHS, Category.assoc (printedYonedaStrictSectionsToClassifier z y),
          pointSectionEvaluation_fst_eq_family]
        have hFam := printedYonedaStrictSectionsToClassifier_family z y (𝟙 _)
        rw [Category.id_comp] at hFam
        rw [hFam]
        simp only [Category.assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hevP : simplicialGeometricWeakEquivalences evP :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
          ((MorphismProperty.monomorphisms SSet.{v + 1}).rlp.comp_mem _ _
            (rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne _ hp _ _
              (printedYonedaStrictIdentity_leftAnodyne z))
            (MorphismProperty.rlp_of_isIso _ _)))
    have hevQ : simplicialGeometricWeakEquivalences evQ :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
          ((MorphismProperty.monomorphisms SSet.{v + 1}).rlp.comp_mem _ _
            (rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne _
              leftFibrations_pointedSpacesProjection _ _
              (printedYonedaStrictIdentity_leftAnodyne z))
            (MorphismProperty.rlp_of_isIso _ _)))
    have hComp : simplicialGeometricWeakEquivalences (evP ≫ k ≫ H.isoPullback.hom) := by
      rw [hComm]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (printedYonedaStrictSectionsToClassifier_geometric z y) hevQ
    rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso k H.isoPullback.hom]
    apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    have hIsoP : IsIso (toKanHomotopyCategory.map evP) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hevP
    have hIsoC : IsIso (toKanHomotopyCategory.map evP ≫
        toKanHomotopyCategory.map (k ≫ H.isoPullback.hom)) := by
      rw [← Functor.map_comp]
      exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hComp
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map evP) _
  have hPB : LeftFibrationCovariantZigzag ((Over.pullback α).obj P) ((Over.pullback α).obj Q) :=
    pullback_zigzag hStrict α
  have hRpb : IsPullback
      (pullback.fst Q.hom α ≫ pullback.fst pointedSpacesProjection (printedYonedaPresheaf y))
      (pullback.snd Q.hom α) pointedSpacesProjection (covariantPresheaf x) :=
    (IsPullback.of_hasPullback Q.hom α).paste_horiz
      (IsPullback.of_hasPullback pointedSpacesProjection (printedYonedaPresheaf y))
  let eR : ((Over.pullback α).obj Q) ≅
      Over.mk (pullback.snd pointedSpacesProjection (covariantPresheaf x)) :=
    Over.isoMk hRpb.isoPullback hRpb.isoPullback_hom_snd
  have hR : LeftFibrationCovariantZigzag ((Over.pullback α).obj Q)
      (Over.mk (pullback.snd pointedSpacesProjection (covariantPresheaf x))) :=
    LeftFibrationCovariantZigzag.of_iso eR
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        leftFibrations_pointedSpacesProjection)
  have hαx : SSet.const (X := (Δ[0] : SSet.{v + 1})) (Y := Lift.obj C) (ULift.up x) ≫ αIso.hom =
      SSet.const (X := (Δ[0] : SSet.{v + 1})) (printedYonedaEvaluationVertex y) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
    apply ULift.ext
    change (opFunctorCompOpFunctorIso.app C).inv.app (Opposite.op ⦋0⦌) x =
      opObjEquiv.symm (opObjEquiv.symm x)
    rfl
  let uIso : Lift.obj (simplicialUndercategory (SSet.const (X := Δ[0]) x)) ≅
      printedYonedaStrictSlice y :=
    liftPointSliceIsoLocal x ≪≫ undercategoryIsoOfTargetIso _ _ αIso hαx
  have huProj : uIso.hom ≫ P.hom =
      Lift.map (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)) ≫ α := by
    simp only [uIso, P, Over.mk_hom, Iso.trans_hom, Category.assoc]
    rw [undercategoryIsoOfTargetIso, simplicialUndercategoryChange_projection,
      ← Category.assoc, liftPointSliceIsoLocal_projection]
  have hLpb : IsPullback uIso.hom
      (Lift.map (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))) P.hom α :=
    IsPullback.of_horiz_isIso ⟨huProj⟩
  let eL : Over.mk (Lift.map (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))) ≅
      ((Over.pullback α).obj P) :=
    Over.isoMk hLpb.isoPullback hLpb.isoPullback_hom_snd
  have hL : LeftFibrationCovariantZigzag
      (Over.mk (Lift.map (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))))
      ((Over.pullback α).obj P) :=
    LeftFibrationCovariantZigzag.of_iso eL
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp)
  exact Relation.EqvGen.trans _ _ _ hL (Relation.EqvGen.trans _ _ _ hPB hR)

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_compactTestCone_iff_covariantPresheaf
    {K C : SSet.{v}} [C.Quasicategory] (x : C _⦋0⦌) (c : simplicialRightCone K ⟶ C) :
    IsColimitDiagram (compactTestCone x c) ↔
      IsColimitDiagram ((uliftJoinStdIso.{v, v + 1} K ⦋0⦌).inv ≫
        Lift.map c ≫ covariantPresheaf x) := by
  let p₀ := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x : (Δ[0] : SSet.{v}) ⟶ C)
  let j₀ : Lift.obj (simplicialRightCone K) ≅ simplicialRightCone (Lift.obj K) :=
    uliftJoinStdIso.{v, v + 1} K ⦋0⦌
  let cLift : simplicialRightCone (Lift.obj K) ⟶ Lift.obj C :=
    j₀.inv ≫ Lift.map c
  have h1 : IsColimitDiagram (compactTestCone x c) ↔
      simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd p₀ c) (simplicialRightConeDiagram.app K)) :=
    isColimitDiagram_compactTestCone_iff x c
  -- Transport along `Lift = SSet.uliftFunctor.{v + 1, v}` and `j₀`.
  let pb1 := ((IsPullback.of_hasPullback p₀ c).map Lift).of_iso
    (Iso.refl _) (Iso.refl _) j₀ (Iso.refl _)
    (fst' := Lift.map (pullback.fst p₀ c))
    (snd' := Lift.map (pullback.snd p₀ c) ≫ j₀.hom)
    (f' := Lift.map p₀) (g' := cLift)
    (Category.id_comp _).symm (Category.id_comp _).symm (Category.comp_id _)
    (by
      dsimp only [cLift]
      rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc])
  let pb2 := ((IsPullback.of_hasPullback (pullback.snd p₀ c)
      (simplicialRightConeDiagram.app K)).map Lift).of_iso
    (Iso.refl _) pb1.isoPullback (Iso.refl _) j₀
    (fst' := Lift.map (pullback.fst (pullback.snd p₀ c) (simplicialRightConeDiagram.app K)) ≫
      pb1.isoPullback.hom)
    (snd' := Lift.map (pullback.snd (pullback.snd p₀ c) (simplicialRightConeDiagram.app K)))
    (f' := pullback.snd (Lift.map p₀) cLift)
    (g' := simplicialRightConeDiagram.app (Lift.obj K))
    (Category.id_comp _).symm (Category.id_comp _).symm
    (by
      exact pb1.isoPullback_hom_snd.symm)
    (by
      rw [Iso.refl_hom, Category.id_comp]
      exact uliftJoinStdIso_inl.{v, v + 1} K ⦋0⦌)
  have hLiftSquare :
      Lift.map (pullback.fst (pullback.snd p₀ c) (simplicialRightConeDiagram.app K)) ≫
        pb1.isoPullback.hom =
      pb2.isoPullback.hom ≫
        pullback.fst (pullback.snd (Lift.map p₀) cLift)
          (simplicialRightConeDiagram.app (Lift.obj K)) := by
    exact (pb2.isoPullback_hom_fst).symm
  have h2 : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd p₀ c) (simplicialRightConeDiagram.app K)) ↔
      simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd (Lift.map p₀) cLift)
          (simplicialRightConeDiagram.app (Lift.obj K))) := by
    rw [← simplicialGeometricWeakEquivalences_ulift_iff.{v, v + 1}]
    rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ pb1.isoPullback.hom,
      hLiftSquare, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  have hPB : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd (Lift.map p₀) cLift))
      (Over.mk (pullback.snd (pullback.snd pointedSpacesProjection (covariantPresheaf x)) cLift)) :=
    pullback_zigzag (covariantPresheaf_zigzag x) cLift
  have hIso2 : (Over.pullback cLift).obj
      (Over.mk (pullback.snd pointedSpacesProjection (covariantPresheaf x))) ≅
      Over.mk (pullback.snd pointedSpacesProjection (cLift ≫ covariantPresheaf x)) := by
    have hPaste := (IsPullback.of_hasPullback
      (pullback.snd pointedSpacesProjection (covariantPresheaf x)) cLift).paste_horiz
      (IsPullback.of_hasPullback pointedSpacesProjection (covariantPresheaf x))
    exact Over.isoMk hPaste.isoPullback hPaste.isoPullback_hom_snd
  have hZCone : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd (Lift.map p₀) cLift))
      (Over.mk (pullback.snd pointedSpacesProjection (cLift ≫ covariantPresheaf x))) :=
    Relation.EqvGen.trans _ _ _ hPB
      (LeftFibrationCovariantZigzag.of_iso hIso2
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          leftFibrations_pointedSpacesProjection))
  have h3 := LeftFibrationCovariantZigzag.geometric_restriction_iff hZCone
    (simplicialRightConeDiagram.app (Lift.obj K))
  let : FunctorToTypes.Small.{v} (Lift.obj K) := fun _ ↦ small_ulift _
  have h4 : IsColimitDiagram (cLift ≫ covariantPresheaf x) ↔
      simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd pointedSpacesProjection (cLift ≫ covariantPresheaf x))
          (simplicialRightConeDiagram.app (Lift.obj K))) :=
    isColimitDiagram_iff_geometric_pointedBaseInclusion (cLift ≫ covariantPresheaf x)
  rw [← Category.assoc]
  exact h1.trans (h2.trans (h3.trans h4.symm))

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_covariantPresheaf_comp_rightAdjoint
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} {G : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint F G) (x : C _⦋0⦌) :
    AreHomotopic (Lift.map G ≫ covariantPresheaf x)
      (covariantPresheaf (F.app (Opposite.op ⦋0⦌) x)) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  have hPres : AreHomotopic
      (Lift.map (opFunctor.map (opFunctor.map G)) ≫ printedYonedaPresheaf (opObjEquiv.symm x))
      (printedYonedaPresheaf ((opFunctor.map F).app (Opposite.op ⦋0⦌) (opObjEquiv.symm x))) :=
    (IsQuasicategoryLeftAdjoint.op hAdj).areHomotopic_printedYonedaPresheaf (opObjEquiv.symm x)
  have h1 := hPres.comp_left (Lift.map (opFunctorCompOpFunctorIso.app D).inv)
  have hNat : (opFunctorCompOpFunctorIso.app D).inv ≫ opFunctor.map (opFunctor.map G) =
      G ≫ (opFunctorCompOpFunctorIso.app C).inv :=
    (opFunctorCompOpFunctorIso.inv.naturality G).symm
  have hL : Lift.map (opFunctorCompOpFunctorIso.app D).inv ≫
      Lift.map (opFunctor.map (opFunctor.map G)) ≫ printedYonedaPresheaf (opObjEquiv.symm x) =
      Lift.map G ≫ covariantPresheaf x := by
    rw [← Category.assoc, ← Functor.map_comp, hNat, Functor.map_comp, Category.assoc]
  rwa [hL] at h1

set_option backward.isDefEq.respectTransparency false in
/-- Under a quasicategory adjunction `F ⊣ G`, `compactTestCone x (c ≫ G)` is a colimit diagram of
spaces if and only if `compactTestCone (F x) c` is a colimit diagram of spaces. -/
theorem IsQuasicategoryLeftAdjoint.isColimitDiagram_compactTestCone_iff
    {K C D : SSet.{v}} {F : C ⟶ D} {G : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint F G) (x : C _⦋0⦌) (c : simplicialRightCone K ⟶ D) :
    IsColimitDiagram (compactTestCone x (c ≫ G)) ↔
      IsColimitDiagram (compactTestCone (F.app (Opposite.op ⦋0⦌) x) c) := by
  have ⟨M, _, _⟩ := hAdj
  let : C.Quasicategory := M.sourceQuasicategory
  let : D.Quasicategory := M.targetQuasicategory
  rw [isColimitDiagram_compactTestCone_iff_covariantPresheaf x (c ≫ G),
    isColimitDiagram_compactTestCone_iff_covariantPresheaf (F.app (Opposite.op ⦋0⦌) x) c]
  have hHom : AreHomotopic
      ((uliftJoinStdIso.{v, v + 1} K ⦋0⦌).inv ≫ Lift.map (c ≫ G) ≫ covariantPresheaf x)
      ((uliftJoinStdIso.{v, v + 1} K ⦋0⦌).inv ≫ Lift.map c ≫
        covariantPresheaf (F.app (Opposite.op ⦋0⦌) x)) := by
    have h1 := (areHomotopic_covariantPresheaf_comp_rightAdjoint hAdj x).comp_left
      ((uliftJoinStdIso.{v, v + 1} K ⦋0⦌).inv ≫ Lift.map c)
    simpa only [Functor.map_comp, Category.assoc] using h1
  exact isColimitDiagram_iff_of_areHomotopic hHom

/-! ### Section 2: Conservative colimit detection by κ-compact generators -/

private def covariantYonedaEdgeFamily {C : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ C) :
    Lift.obj C.op ⟶ (ihom (Δ[1] : SSet.{v + 1})).obj spaces.{v} :=
  mappingSpaceFamily (A := C.op) (fst C.op.op C.op) (snd C.op.op C.op) ≫
    (pre (Lift.map (opFunctorCompOpFunctorIso.app C).inv)).app spaces.{v} ≫
    (pre ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ Lift.map e)).app spaces.{v}

set_option backward.isDefEq.respectTransparency false in
private theorem covariantYonedaEdgeFamily_vertex {C : SSet.{v}}
    (e : (Δ[1] : SSet.{v}) ⟶ C) (x : C _⦋0⦌) :
    edgeOfArrowVertex
      ((covariantYonedaEdgeFamily e).app (Opposite.op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm x))) =
      (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ Lift.map e ≫ covariantPresheaf x := by
  let fam0 : Lift.obj C.op ⟶ (ihom (Lift.obj C.op.op)).obj spaces.{v} :=
    mappingSpaceFamily (A := C.op) (fst C.op.op C.op) (snd C.op.op C.op)
  let h := (opFunctorCompOpFunctorIso.app C).inv
  let eL := (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ Lift.map e
  let z : (Lift.obj C.op) _⦋0⦌ := ULift.up (SSet.opObjEquiv.symm x)
  have hv0 : SSet.functionSpaceVertexEquiv (Lift.obj C.op.op) spaces.{v}
      (printedYonedaPresheaf (opObjEquiv.symm x)) = fam0.app (Opposite.op ⦋0⦌) z := by
    have h1 := mappingSpaceFamily_vertex (A := C.op) (fst C.op.op C.op) (snd C.op.op C.op)
      (opObjEquiv.symm x)
    rw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
      ← printedYonedaPresheaf_eq_mappingSpaceDiagram] at h1
    change (functorSimplicialSetVertexEquiv (Lift.obj C.op.op) spaces.{v}).symm
      (printedYonedaPresheaf (opObjEquiv.symm x)) = _
    exact (Equiv.symm_apply_eq _).2 h1.symm
  have h1 : (covariantYonedaEdgeFamily e).app (Opposite.op ⦋0⦌) z =
      SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{v + 1}) spaces.{v}
        (eL ≫ covariantPresheaf x) := by
    change ((pre eL).app spaces.{v}).app (Opposite.op ⦋0⦌)
      (((pre (Lift.map h)).app spaces.{v}).app (Opposite.op ⦋0⦌)
        (fam0.app (Opposite.op ⦋0⦌) z)) = _
    rw [← hv0]
    have hp1 : ((pre (Lift.map h)).app spaces.{v}).app (Opposite.op ⦋0⦌)
        (SSet.functionSpaceVertexEquiv (Lift.obj C.op.op) spaces.{v}
          (printedYonedaPresheaf (opObjEquiv.symm x))) =
        SSet.functionSpaceVertexEquiv (Lift.obj C) spaces.{v} (covariantPresheaf x) :=
      functionSpaceVertexEquiv_pre (Lift.map h) (printedYonedaPresheaf (opObjEquiv.symm x))
    have hp2 := functionSpaceVertexEquiv_pre eL (covariantPresheaf x)
    rw [hp1]
    exact hp2
  rw [h1]
  have hArrow : SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{v + 1}) spaces.{v}
      (eL ≫ covariantPresheaf x) = arrowVertex (eL ≫ covariantPresheaf x) := by
    have h2 := uncurry_functionSpaceDiagramPoint (eL ≫ covariantPresheaf x) (Δ[0] : SSet.{v + 1})
    rw [show (SSet.const (X := (Δ[0] : SSet.{v + 1})) (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at h2
    apply SSet.yonedaEquiv.symm.injective
    have h3 := congrArg MonoidalClosed.curry h2
    rw [MonoidalClosed.curry_uncurry] at h3
    rw [arrowVertex, Equiv.symm_apply_apply]
    exact h3
  rw [hArrow, edgeOfArrowVertex_arrowVertex]
  dsimp only [eL]
  rw [Category.assoc]

private theorem edgeOp_edgeOp_local {X : SSet.{v}} (f : (Δ[1] : SSet.{v}) ⟶ X) :
    edgeOp (edgeOp f) ≫ (opFunctorCompOpFunctorIso.app X).hom = f := by
  have hNat : opFunctor.map (opFunctor.map f) ≫ (opFunctorCompOpFunctorIso.app X).hom =
      (opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{v})).hom ≫ f :=
    (opFunctorCompOpFunctorIso.hom.naturality f)
  have hId : (SSet.stdSimplex.opIso.{v} ⦋1⦌).inv ≫
      opFunctor.map (SSet.stdSimplex.opIso.{v} ⦋1⦌).inv ≫
      (opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{v})).hom = 𝟙 (Δ[1] : SSet.{v}) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  calc
    edgeOp (edgeOp f) ≫ (opFunctorCompOpFunctorIso.app X).hom
      = ((SSet.stdSimplex.opIso.{v} ⦋1⦌).inv ≫
          opFunctor.map (SSet.stdSimplex.opIso.{v} ⦋1⦌).inv ≫
          (opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{v})).hom) ≫ f := by
        change ((SSet.stdSimplex.opIso.{v} ⦋1⦌).inv ≫
            opFunctor.map ((SSet.stdSimplex.opIso.{v} ⦋1⦌).inv ≫ opFunctor.map f)) ≫
            (opFunctorCompOpFunctorIso.app X).hom = _
        simp only [Functor.map_comp, Category.assoc, hNat]
    _ = f := by rw [hId, Category.id_comp]

private theorem rightOrthogonal_univ_iff_isEquivalenceEdge {X : SSet.{v + 1}} [X.Quasicategory]
    (f : (Δ[1] : SSet.{v + 1}) ⟶ X) :
    f ∈ rightOrthogonal Set.univ ↔ IsEquivalenceEdge f := by
  let : X.op.Quasicategory := quasicategory_op
  refine ⟨fun hf ↦ isEquivalenceEdge_op_iff.1 ?_, mem_rightOrthogonal_of_isEquivalenceEdge⟩
  change edgeOp f ∈ Set.ofPred IsEquivalenceEdge
  rw [(trivialFactorizationSystem X.op).left_eq_leftOrthogonal]
  intro g _
  let g' := edgeOp g ≫ (opFunctorCompOpFunctorIso.app X).hom
  have hg : edgeOp g' = g := by
    have hh : edgeOp (edgeOp g ≫ (opFunctorCompOpFunctorIso.app X).hom) =
        edgeOp (edgeOp g) ≫ (opFunctorCompOpFunctorIso.app X.op).hom := by
      change (SSet.stdSimplex.opIso.{v + 1} ⦋1⦌).inv ≫
          opFunctor.map (edgeOp g ≫ (opFunctorCompOpFunctorIso.app X).hom) = _
      rw [Functor.map_comp, ← Category.assoc]
      rfl
    dsimp only [g']
    rw [hh, edgeOp_edgeOp_local]
  rw [← hg]
  exact isOrthogonal_op_iff.2 (hf g' (Set.mem_univ _))

private theorem evalAtVertex_pre_local {I J X : SSet.{v}} (i : J ⟶ I) (t : J _⦋0⦌) :
    (pre i).app X ≫ evalAtVertex t X = evalAtVertex (i.app (Opposite.op ⦋0⦌) t) X := by
  rw [comp_evalAtVertex, ← Category.id_comp ((pre i).app X), uncurry_pre_app,
    uncurry_id_eq_ev, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
    SSet.const_comp, ← uncurry_id_eq_ev, ← comp_evalAtVertex, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem isEquivalenceEdge_covariantYoneda_of_colimit {C K : SSet.{v}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{v}) ⟶ C)
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c)
    (hBase : ∀ k : K _⦋0⦌, IsEquivalenceEdge
      ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ Lift.map e ≫
        covariantPresheaf ((simplicialRightConeDiagram.app K ≫ c).app (Opposite.op ⦋0⦌) k))) :
    IsEquivalenceEdge
      ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ Lift.map e ≫
        covariantPresheaf (c.app (Opposite.op ⦋0⦌) (simplicialRightConeVertex K))) := by
  let : C.op.Quasicategory := quasicategory_op
  let q : simplicialLeftCone K.op ⟶ C.op := oppositeCoconeDiagram c
  have hq : IsLimitDiagram q := (isColimitDiagram_iff_isLimitDiagram_opposite c).1 hc
  let M : SSet.{v + 1} := Lift.obj K.op
  let qL : simplicialLeftCone M ⟶ Lift.obj C.op := (printedYonedaLiftedConeIso K.op).inv ≫ Lift.map q
  let qTest : simplicialLeftCone M ⟶ (ihom (Δ[1] : SSet.{v + 1})).obj spaces.{v} :=
    qL ≫ covariantYonedaEdgeFamily e
  have hqL : IsLimitDiagram qL := isLimitDiagram_printedYonedaLiftedCone q hq
  have hqTest : IsLimitDiagram qTest := by
    apply isLimitDiagram_functor_of_pointwise
    intro i
    let eL := (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ Lift.map e
    let h := (opFunctorCompOpFunctorIso.app C).inv
    have hFam0Eq :
        mappingSpaceFamily (A := C.op) (fst C.op.op C.op) (snd C.op.op C.op) =
          curry (Functor.LaxMonoidal.μ Lift C.op.op C.op ≫ printedYonedaMap C.op) := by
      rw [mappingSpaceFamily_eq, CartesianMonoidalCategory.lift_fst_snd, Lift.map_id,
        Category.id_comp]
    have hEval : covariantYonedaEdgeFamily e ≫ evalAtVertex i spaces.{v} =
        curry (Functor.LaxMonoidal.μ Lift C.op.op C.op ≫ printedYonedaMap C.op) ≫
          evalAtVertex ((Lift.map h).app (Opposite.op ⦋0⦌) (eL.app (Opposite.op ⦋0⦌) i))
            spaces.{v} := by
      unfold covariantYonedaEdgeFamily
      rw [Category.assoc, Category.assoc, evalAtVertex_pre_local, evalAtVertex_pre_local, hFam0Eq]
    change IsLimitDiagram (qL ≫ (covariantYonedaEdgeFamily e ≫ evalAtVertex i spaces.{v}))
    rw [hEval, ← Category.assoc]
    exact isLimitDiagram_printedYoneda_evaluation qL hqL _
  have hLimSpaces : ∀ r : M ⟶ spaces.{v},
      ∃ s : simplicialJoin (Δ[0] : SSet.{v + 1}) M ⟶ spaces.{v},
        simplicialJoinInr (Δ[0] : SSet.{v + 1}) M ≫ s = r ∧ IsLimitDiagram s := by
    intro r
    let : FunctorToTypes.Small.{v} M := fun _ ↦
      small_of_injective (f := ULift.down) ULift.down_injective
    obtain ⟨s, hs, _, hlim⟩ := exists_limitDiagram_spaces r
    exact ⟨s, hs, hlim⟩
  have hApexMem := mem_rightOrthogonal_of_isLimitDiagram hLimSpaces hqTest (S := Set.univ)
    (fun x ↦ by
      rw [rightOrthogonal_univ_iff_isEquivalenceEdge]
      let k : K _⦋0⦌ := SSet.opObjEquiv x.down
      have hx : x = ULift.up (SSet.opObjEquiv.symm k) :=
        ULift.ext (Equiv.symm_apply_apply _ _).symm
      rw [hx]
      have hBaseVertex :
          qL.app (Opposite.op ⦋0⦌)
            ((simplicialJoinInr (Δ[0] : SSet.{v + 1}) M).app (Opposite.op ⦋0⦌)
              (ULift.up (SSet.opObjEquiv.symm k))) =
          ULift.up (SSet.opObjEquiv.symm
            ((simplicialRightConeDiagram.app K ≫ c).app (Opposite.op ⦋0⦌) k)) := by
        have hDiag : simplicialLeftConeDiagram.app M ≫ qL =
            Lift.map (opFunctor.map (simplicialRightConeDiagram.app K ≫ c)) := by
          dsimp only [qL, q]
          rw [← Category.assoc, printedYonedaLiftedConeIso_diagram, ← Functor.map_comp]
          change Lift.map (simplicialJoinInr (Δ[0] : SSet.{v}) K.op ≫ oppositeCoconeDiagram c) = _
          rw [oppositeCoconeDiagram_restrict]
          rfl
        have hDiagApp := NatTrans.congr_app hDiag (Opposite.op ⦋0⦌)
        exact ConcreteCategory.congr_hom hDiagApp (ULift.up (SSet.opObjEquiv.symm k) : M _⦋0⦌)
      change IsEquivalenceEdge (edgeOfArrowVertex
        ((covariantYonedaEdgeFamily e).app (Opposite.op ⦋0⦌)
          (qL.app (Opposite.op ⦋0⦌)
            ((simplicialJoinInr (Δ[0] : SSet.{v + 1}) M).app (Opposite.op ⦋0⦌)
              (ULift.up (SSet.opObjEquiv.symm k))))))
      rw [hBaseVertex, covariantYonedaEdgeFamily_vertex]
      exact hBase k)
  rw [rightOrthogonal_univ_iff_isEquivalenceEdge] at hApexMem
  have hApexVal : qL.app (Opposite.op ⦋0⦌) (simplicialLeftConeVertex M) =
      ULift.up (opObjEquiv.symm (c.app (Opposite.op ⦋0⦌) (simplicialRightConeVertex K))) := by
    have hVertInv : (printedYonedaLiftedConeIso K.op).inv.app (Opposite.op ⦋0⦌)
        (simplicialLeftConeVertex M) = ULift.up (simplicialLeftConeVertex K.op) := by
      let w₀ : (simplicialLeftCone K.op) _⦋0⦌ :=
        ((printedYonedaLiftedConeIso K.op).inv.app (Opposite.op ⦋0⦌)
          (simplicialLeftConeVertex M)).down
      rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{v}) K.op w₀ with ⟨v₀, hv₀⟩ | ⟨k, hk⟩
      · have hv0 : v₀ = stdSimplex.obj₀Equiv.symm 0 :=
          stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
        subst hv0
        apply ULift.ext
        change w₀ = simplicialLeftConeVertex K.op
        rw [← hv₀]
        exact yonedaEquiv_zero_eq (simplicialLeftConePoint.app K.op)
      · exfalso
        let k' : M _⦋0⦌ := ULift.up k
        have hIm : (printedYonedaLiftedConeIso K.op).inv.app (Opposite.op ⦋0⦌)
            ((simplicialLeftConeDiagram.app M).app (Opposite.op ⦋0⦌) k') =
            (printedYonedaLiftedConeIso K.op).inv.app (Opposite.op ⦋0⦌)
              (simplicialLeftConeVertex M) := by
          have hD := ConcreteCategory.congr_hom
            (NatTrans.congr_app (printedYonedaLiftedConeIso_diagram K.op) (Opposite.op ⦋0⦌)) k'
          change (printedYonedaLiftedConeIso K.op).inv.app (Opposite.op ⦋0⦌)
            ((simplicialLeftConeDiagram.app M).app (Opposite.op ⦋0⦌) k') =
            ULift.up ((simplicialLeftConeDiagram.app K.op).app (Opposite.op ⦋0⦌) k) at hD
          rw [hD]
          apply ULift.ext
          exact hk
        have hEqM : (simplicialLeftConeDiagram.app M).app (Opposite.op ⦋0⦌) k' =
            simplicialLeftConeVertex M := by
          have h := congrArg ((printedYonedaLiftedConeIso K.op).hom.app (Opposite.op ⦋0⦌)) hIm
          have hIso : ∀ x, (printedYonedaLiftedConeIso K.op).hom.app (Opposite.op ⦋0⦌)
              ((printedYonedaLiftedConeIso K.op).inv.app (Opposite.op ⦋0⦌) x) = x := fun x ↦
            ConcreteCategory.congr_hom
              (NatTrans.congr_app (printedYonedaLiftedConeIso K.op).inv_hom_id (Opposite.op ⦋0⦌)) x
          simpa only [hIso] using h
        let sep : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{v + 1}) M ⟶
            (Δ[1] : SSet.{v + 1}) :=
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{v + 1}) ×ₘ stdSimplex.isTerminalObj₀.from M) ≫
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v + 1} 0 0).hom
        have hSepL : sep.app (Opposite.op ⦋0⦌) (simplicialLeftConeVertex M) =
            stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
          have h1 : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{v + 1}) M ≫
              sep = stdSimplex.δ (1 : Fin 2) := by
            dsimp only [sep]
            rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
              Category.id_comp, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0]
            change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
            congr 1; ext i; fin_cases i; rfl
          have h2 := congrArg SSet.yonedaEquiv h1
          rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const] at h2
          exact h2
        have hSepR : sep.app (Opposite.op ⦋0⦌)
            ((simplicialLeftConeDiagram.app M).app (Opposite.op ⦋0⦌) k') =
            stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
          have h1 : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{v + 1}) M ≫
              sep = stdSimplex.isTerminalObj₀.from M ≫ stdSimplex.δ (0 : Fin 2) := by
            dsimp only [sep]
            rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
              Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0]
            congr 1
            change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
            congr 1; ext i; fin_cases i; rfl
          have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (Opposite.op ⦋0⦌)) k'
          rw [stdSimplex.δ_zero_eq_const] at h2
          exact h2
        have h01 : (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{v + 1}) _⦋0⦌) =
            stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
          rw [← hSepL, ← hEqM, hSepR]
        have h01' := congrArg stdSimplex.obj₀Equiv h01
        simp only [Equiv.apply_symm_apply] at h01'
        exact absurd h01' (by decide)
    have h2 : simplicialLeftConePoint.app K.op ≫ q =
        (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (simplicialRightConePoint.app K ≫ c) := by
      dsimp only [q, oppositeCoconeDiagram]
      have h3 := congrArg (· ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv)
        (oppositeUnderJoinSimplexIso_free K ⦋0⦌)
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h3
      have h4 := congrArg ((stdSimplex.opIso.{v} ⦋0⦌).inv ≫ ·) h3
      rw [← Category.assoc, Iso.inv_hom_id_assoc] at h4
      change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K.op ≫ _ = _
      rw [← Category.assoc, ← h4, Category.assoc, ← opFunctor.map_comp]
      rfl
    have hconst : simplicialRightConePoint.app K ≫ c =
        SSet.const (c.app (Opposite.op ⦋0⦌) (simplicialRightConeVertex K)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
      rfl
    have hop : (stdSimplex.opIso.{v} ⦋0⦌).inv ≫
        opFunctor.map (SSet.const (c.app (Opposite.op ⦋0⦌) (simplicialRightConeVertex K)) :
          (Δ[0] : SSet.{v}) ⟶ C) =
        SSet.const (opObjEquiv.symm (c.app (Opposite.op ⦋0⦌) (simplicialRightConeVertex K))) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
      change opObjEquiv.symm (C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (c.app (Opposite.op ⦋0⦌) (simplicialRightConeVertex K))) = _
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id, C.map_id]
      rfl
    have h3 : q.app (Opposite.op ⦋0⦌) (simplicialLeftConeVertex K.op) =
        opObjEquiv.symm (c.app (Opposite.op ⦋0⦌) (simplicialRightConeVertex K)) := by
      have hApp := congrArg SSet.yonedaEquiv (by rw [h2, hconst, hop] :
        simplicialLeftConePoint.app K.op ≫ q =
          SSet.const (opObjEquiv.symm (c.app (Opposite.op ⦋0⦌) (simplicialRightConeVertex K))))
      rw [SSet.yonedaEquiv_const] at hApp
      exact hApp
    change (Lift.map q).app (Opposite.op ⦋0⦌)
      ((printedYonedaLiftedConeIso K.op).inv.app (Opposite.op ⦋0⦌) (simplicialLeftConeVertex M)) = _
    rw [hVertInv]
    exact congrArg ULift.up h3
  have hApexInl : (simplicialJoinInl (Δ[0] : SSet.{v + 1}) M).app (Opposite.op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = simplicialLeftConeVertex M :=
    yonedaEquiv_zero_eq (simplicialLeftConePoint.app M)
  change IsEquivalenceEdge (edgeOfArrowVertex
    ((covariantYonedaEdgeFamily e).app (Opposite.op ⦋0⦌)
      (qL.app (Opposite.op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{v + 1}) M).app (Opposite.op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))))) at hApexMem
  rw [hApexInl, hApexVal, covariantYonedaEdgeFamily_vertex] at hApexMem
  exact hApexMem

private theorem isEquivalenceEdge_covariantYoneda_of_iso {C : SSet.{v}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{v}) ⟶ C) {x y : C _⦋0⦌}
    (i : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y)
    (hx : IsEquivalenceEdge
      ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ Lift.map e ≫ covariantPresheaf x)) :
    IsEquivalenceEdge
      ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ Lift.map e ≫ covariantPresheaf y) := by
  obtain ⟨u, hu⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have hi : IsIso i.hom := ⟨⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩⟩
  have huCore : u.edge ∈ (SSet.equivalenceCore C).obj (Opposite.op ⦋1⦌) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk u).2 (hu.symm ▸ hi)
  let K : SSet.{v} := Δ[0]
  let j : simplicialJoin K K ≅ (Δ[1] : SSet.{v}) := HigherToposTheory.simplicialJoinStdIso 0 0
  let a : (Δ[1] : SSet.{v}) ⟶ C := SSet.yonedaEquiv.symm u.edge
  let c : simplicialRightCone K ⟶ C := j.hom ≫ a
  let aCore : (Δ[1] : SSet.{v}) ⟶ (SSet.equivalenceCore C : SSet.{v}) :=
    SSet.yonedaEquiv.symm ⟨u.edge, huCore⟩
  have hf : aCore ≫ (SSet.equivalenceCore C).ι = a := SSet.yonedaEquiv_symm_comp _ _
  have hEdges (z : (simplicialRightCone K) _⦋1⦌) :
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (c.app (Opposite.op ⦋1⦌) z))) := by
    apply (edge_mem_equivalenceCore_iff_isIso_homMk _).1
    rw [SSet.Edge.mk'_edge, ← show (j.hom ≫ aCore) ≫ (SSet.equivalenceCore C).ι = c
      from (Category.assoc _ _ _).trans (congrArg (j.hom ≫ ·) hf)]
    exact ((j.hom ≫ aCore).app (Opposite.op ⦋1⦌) z).property
  have hc : IsColimitDiagram c :=
    (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl
      (isWeaklyContractible_stdSimplex ⦋0⦌) c
      (fun z ↦ hEdges ((simplicialRightConeDiagram.app K).app (Opposite.op ⦋1⦌) z))).2 hEdges
  have hSource (k : K _⦋0⦌) :
      (simplicialRightConeDiagram.app K ≫ c).app (Opposite.op ⦋0⦌) k = x := by
    have h1 : simplicialRightConeDiagram.app K ≫ c = SSet.const x := by
      change simplicialJoinInl K K ≫ (j.hom ≫ SSet.yonedaEquiv.symm u.edge) = _
      rw [← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inl,
        ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
        simplicialJoinStdIso_zero_zero_inl, u.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      rfl
    rw [h1]
    simp [SSet.const]
  have hApex : c.app (Opposite.op ⦋0⦌) (simplicialRightConeVertex K) = y := by
    have h1 : simplicialRightConePoint.app K ≫ c = SSet.const y := by
      change simplicialJoinInr K K ≫ (j.hom ≫ SSet.yonedaEquiv.symm u.edge) = _
      rw [← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inr,
        ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
        simplicialJoinStdIso_zero_zero_inr, u.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      rfl
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h2
  rw [← hApex]
  refine isEquivalenceEdge_covariantYoneda_of_colimit e c hc fun k ↦ ?_
  rw [hSource k]
  exact hx

private theorem isColimitDiagram_singleton_of_isEquivalenceEdge {X : SSet.{v + 1}}
    [X.Quasicategory] {K : SSet.{v + 1}} (hK : IsWeaklyContractible K)
    {j : simplicialRightCone K ≅ (Δ[1] : SSet.{v + 1})}
    {g : (Δ[1] : SSet.{v + 1}) ⟶ X} (hg : IsEquivalenceEdge g) :
    IsColimitDiagram (j.hom ≫ g) := by
  let a := SSet.Edge.mk' (SSet.yonedaEquiv g)
  have haCore : (SSet.yonedaEquiv g) ∈ (SSet.equivalenceCore X).obj (Opposite.op ⦋1⦌) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk a).2 hg
  let gCore : (Δ[1] : SSet.{v + 1}) ⟶ (SSet.equivalenceCore X : SSet.{v + 1}) :=
    SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv g, haCore⟩
  have hf : gCore ≫ (SSet.equivalenceCore X).ι = g := by
    rw [SSet.yonedaEquiv_symm_comp]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv g
  have hEdges (z : (simplicialRightCone K) _⦋1⦌) :
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' ((j.hom ≫ g).app (Opposite.op ⦋1⦌) z))) := by
    apply (edge_mem_equivalenceCore_iff_isIso_homMk _).1
    rw [SSet.Edge.mk'_edge, ← show (j.hom ≫ gCore) ≫ (SSet.equivalenceCore X).ι = j.hom ≫ g
      from (Category.assoc _ _ _).trans (congrArg (j.hom ≫ ·) hf)]
    exact ((j.hom ≫ gCore).app (Opposite.op ⦋1⦌) z).property
  exact (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl
    hK (j.hom ≫ g)
    (fun z ↦ hEdges ((simplicialRightConeDiagram.app K).app (Opposite.op ⦋1⦌) z))).2 hEdges

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_leftJoinExtensionsRestrict_of_iso {A B X : SSet.{v}}
    (e : A ≅ B) (p : B ⟶ X) :
    IsIso (leftJoinExtensionsRestrict e.hom p) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro d
  apply (CategoryTheory.isIso_iff_bijective _).2
  let T := SSet.stdSimplex.{v}.obj d.unop
  let k := simplicialJoinBifunctor.mapIso ((Iso.refl T).prod e)
  refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · have h' : k.hom ≫ x.right = k.hom ≫ y.right :=
      congrArg (fun z : (leftJoinExtensions (e.hom ≫ p)).obj d ↦ z.right) h
    exact Under.UnderMorphism.ext ((cancel_epi k.hom).mp h')
  · have hy : simplicialJoinInr T B ≫ k.inv ≫ y.right = p := by
      rw [← Category.assoc, show simplicialJoinInr T B ≫ k.inv =
        e.inv ≫ simplicialJoinInr T A from simplicialJoinInr_naturality (𝟙 T) e.inv,
        Category.assoc, show simplicialJoinInr T A ≫ y.right = e.hom ≫ p from Under.w y,
        Iso.inv_hom_id_assoc]
    exact ⟨Under.homMk (k.inv ≫ y.right) hy, Under.UnderMorphism.ext (k.hom_inv_id_assoc y.right)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isEquivalenceEdge_of_forall_covariantPresheaf
    {C : SSet.{v}} [C.Quasicategory] {e : (Δ[1] : SSet.{v}) ⟶ C}
    (h : ∀ x : C _⦋0⦌, IsEquivalenceEdge
      ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ Lift.map e ≫ covariantPresheaf x)) :
    IsEquivalenceEdge e := by
  let : C.op.Quasicategory := quasicategory_op
  apply isEquivalenceEdge_op_iff.1
  apply LocalEquivalences.isEquivalenceEdge_of_isLocalEquivalence_empty
  rw [LocalEquivalences.isLocalEquivalence_iff_nativePrecomposition]
  intro z _
  let x : C _⦋0⦌ := SSet.opObjEquiv z
  have hz : z = SSet.opObjEquiv.symm x := (Equiv.symm_apply_apply _ _).symm
  rw [hz, LocalEquivalences.isIso_nativePrecomposition_iff_terminalInclusion]
  let j : simplicialRightCone (Δ[0] : SSet.{v}) ≅ (Δ[1] : SSet.{v}) :=
    HigherToposTheory.simplicialJoinStdIso 0 0
  let c_e : simplicialRightCone (Δ[0] : SSet.{v}) ⟶ C := j.hom ≫ e
  let jL : simplicialRightCone (Lift.obj (Δ[0] : SSet.{v})) ≅ (Δ[1] : SSet.{v + 1}) :=
    (uliftJoinStdIso.{v, v + 1} Δ[0] ⦋0⦌).symm ≪≫ Lift.mapIso j ≪≫ uliftStdIso.{v, v + 1} ⦋1⦌
  have hWeakL : IsWeaklyContractible (Lift.obj (Δ[0] : SSet.{v})) :=
    (isWeaklyContractible_ulift_iff (Δ[0] : SSet.{v})).2 (isWeaklyContractible_stdSimplex ⦋0⦌)
  have hColTest : IsColimitDiagram (compactTestCone x c_e) := by
    rw [isColimitDiagram_compactTestCone_iff_covariantPresheaf x c_e]
    have hEq : (uliftJoinStdIso.{v, v + 1} Δ[0] ⦋0⦌).inv ≫ Lift.map c_e ≫ covariantPresheaf x =
        jL.hom ≫ ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ Lift.map e ≫ covariantPresheaf x) := by
      dsimp only [c_e, jL]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
        Category.assoc, Iso.hom_inv_id_assoc]
    rw [hEq]
    exact isColimitDiagram_singleton_of_isEquivalenceEdge hWeakL (h x)
  have hGeomUnder :
      simplicialGeometricWeakEquivalences
        (pullback.fst
          (pullback.snd (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C))
            c_e)
          (simplicialRightConeDiagram.app (Δ[0] : SSet.{v}))) :=
    (isColimitDiagram_compactTestCone_iff x c_e).1 hColTest
  let π := simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)
  have hInl : simplicialRightConeDiagram.app (Δ[0] : SSet.{v}) ≫ j.hom =
      stdSimplex.δ (1 : Fin 2) := by
    change simplicialJoinInl Δ[0] Δ[0] ≫ (HigherToposTheory.simplicialJoinStdIso 0 0).hom = _
    rw [HigherToposTheory.simplicialJoinStdIso_inl,
      ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
      simplicialJoinStdIso_zero_zero_inl]
  have hEqC : simplicialRightConeDiagram.app (Δ[0] : SSet.{v}) ≫ c_e =
      stdSimplex.δ (1 : Fin 2) ≫ e := by
    dsimp only [c_e]; rw [← Category.assoc, hInl]
  let isoTotal : pullback π c_e ≅ pullback π e :=
    { hom := pullback.map π c_e π e (𝟙 _) j.hom (𝟙 C) (Category.comp_id _)
        (by dsimp only [c_e]; rw [Category.comp_id])
      inv := pullback.map π e π c_e (𝟙 _) j.inv (𝟙 C) (Category.comp_id _)
        (by dsimp only [c_e]; rw [Category.comp_id, Iso.inv_hom_id_assoc])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let pbFiber : IsPullback
      (pullback.fst (pullback.snd π c_e) (simplicialRightConeDiagram.app Δ[0]) ≫
        pullback.fst π c_e)
      (pullback.snd (pullback.snd π c_e) (simplicialRightConeDiagram.app Δ[0]))
      π (stdSimplex.δ (1 : Fin 2) ≫ e) :=
    ((IsPullback.of_hasPullback (pullback.snd π c_e)
        (simplicialRightConeDiagram.app Δ[0])).paste_horiz
      (IsPullback.of_hasPullback π c_e)).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (Category.id_comp _).symm (Category.id_comp _).symm (Category.comp_id _)
      (by simp [hEqC])
  let isoFiber :
      pullback (pullback.snd π c_e) (simplicialRightConeDiagram.app Δ[0]) ≅
        pullback π (stdSimplex.δ (1 : Fin 2) ≫ e) :=
    pbFiber.isoPullback
  let incUnder : pullback π (stdSimplex.δ (1 : Fin 2) ≫ e) ⟶ pullback π e :=
    pullback.map π (stdSimplex.δ (1 : Fin 2) ≫ e) π e (𝟙 _) (stdSimplex.δ (1 : Fin 2)) (𝟙 C)
      (Category.comp_id _) (Category.comp_id _)
  have hSquareUnder :
      pullback.fst (pullback.snd π c_e) (simplicialRightConeDiagram.app Δ[0]) ≫ isoTotal.hom =
        isoFiber.hom ≫ incUnder := by
    apply pullback.hom_ext
    · simp only [isoTotal, isoFiber, incUnder, Category.assoc, pullback.lift_fst,
        IsPullback.isoPullback_hom_fst, Category.comp_id]
    · simp only [isoTotal, isoFiber, incUnder, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, pullback.condition, Category.assoc, hInl,
        ← Category.assoc pbFiber.isoPullback.hom, IsPullback.isoPullback_hom_snd]
  have hGeomIncUnder : simplicialGeometricWeakEquivalences incUnder := by
    have : IsIso isoTotal.hom := Iso.isIso_hom isoTotal
    have : IsIso isoFiber.hom := Iso.isIso_hom isoFiber
    have h1 : simplicialGeometricWeakEquivalences (isoFiber.hom ≫ incUnder) := by
      rw [← hSquareUnder]
      exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ isoTotal.hom).2
        hGeomUnder
    exact (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso isoFiber.hom _).1 h1
  let hGeomOp : simplicialGeometricWeakEquivalences (opFunctor.map incUnder) :=
    (simplicialGeometricWeakEquivalences_opFunctor_map_iff incUnder).2 hGeomIncUnder
  let p' := leftJoinExtensionsProjection
    (SSet.const (SSet.opObjEquiv.symm x) : (Δ[0] : SSet.{v}) ⟶ C.op)
  have hp' : rightFibrations p' := rightFibrations_leftJoinExtensionsProjection _
  let k₀ := SSet.stdSimplex.opIso.{v} ⦋0⦌
  have hConstOp : opFunctor.map (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) =
      k₀.hom ≫ SSet.const (SSet.opObjEquiv.symm x) :=
    opFunctor_map_const_vertex x
  let _ := isIso_leftJoinExtensionsRestrict_of_iso k₀
    (SSet.const (SSet.opObjEquiv.symm x) : (Δ[0] : SSet.{v}) ⟶ C.op)
  let eSlice : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).op ≅
      leftJoinExtensions (SSet.const (SSet.opObjEquiv.symm x) : (Δ[0] : SSet.{v}) ⟶ C.op) :=
    opFunctor.mapIso (simplicialUndercategoryIsoShared (SSet.const x)) ≪≫
      joinExtensionsOpIso (SSet.const x) ≪≫
      eqToIso (congrArg leftJoinExtensions hConstOp) ≪≫
      (asIso (leftJoinExtensionsRestrict k₀.hom (SSet.const (SSet.opObjEquiv.symm x)))).symm
  have heSlice : eSlice.hom ≫ p' = opFunctor.map π := by
    dsimp only [eSlice, π, p']
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Functor.mapIso_hom, Category.assoc]
    have hr : inv (leftJoinExtensionsRestrict k₀.hom (SSet.const (SSet.opObjEquiv.symm x))) ≫
        leftJoinExtensionsProjection (SSet.const (SSet.opObjEquiv.symm x)) =
        leftJoinExtensionsProjection (k₀.hom ≫ SSet.const (SSet.opObjEquiv.symm x)) := by
      rw [IsIso.inv_comp_eq, leftJoinExtensionsRestrict_projection]
    have ht {q r : (Δ[0] : SSet.{v}).op ⟶ C.op} (hq : q = r) :
        (eqToIso (congrArg leftJoinExtensions hq)).hom ≫ leftJoinExtensionsProjection r =
          leftJoinExtensionsProjection q := by
      subst hq; simp
    rw [hr, ht hConstOp, joinExtensionsOpIso_projection, ← Functor.map_comp,
      simplicialUndercategoryIsoShared_projection]
  let : PreservesLimits opFunctor.{v} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  have hEdgeOp : (SSet.stdSimplex.opIso.{v} ⦋1⦌).inv ≫ opFunctor.map e = edgeOp e := rfl
  have hDelta :
      stdSimplex.δ (0 : Fin 2) ≫ (SSet.stdSimplex.opIso.{v} ⦋1⦌).inv =
        (SSet.stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2)) := by
    have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
        SimplexCategory.δ (1 : Fin 2) := by decide
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ (SSet.stdSimplex.opIso.{v} ⦋1⦌).inv =
      (SSet.stdSimplex.opIso.{v} ⦋0⦌).inv ≫
        opFunctor.map (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)))
    simpa [hrev] using stdSimplex_opIso_inv_naturality.{v} (SimplexCategory.δ (0 : Fin 2))
  have hPtEdge :
      (SSet.stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2) ≫ e) =
        stdSimplex.δ (0 : Fin 2) ≫ edgeOp e := by
    rw [Functor.map_comp, ← Category.assoc, ← hDelta, Category.assoc, hEdgeOp]
  let pbTotalOp := ((IsPullback.of_hasPullback π e).map opFunctor).of_iso
    (Iso.refl _) eSlice (SSet.stdSimplex.opIso ⦋1⦌) (Iso.refl C.op)
    (fst' := opFunctor.map (pullback.fst π e) ≫ eSlice.hom)
    (snd' := opFunctor.map (pullback.snd π e) ≫ (SSet.stdSimplex.opIso ⦋1⦌).hom)
    (f' := p') (g' := edgeOp e)
    (Category.id_comp _).symm (Category.id_comp _).symm
    ((Category.comp_id _).trans heSlice.symm)
    (by
      change _ ≫ 𝟙 _ = (SSet.stdSimplex.opIso ⦋1⦌).hom ≫ ((SSet.stdSimplex.opIso ⦋1⦌).inv ≫ _)
      simp)
  let pbFiberOp :=
    ((IsPullback.of_hasPullback π (stdSimplex.δ (1 : Fin 2) ≫ e)).map opFunctor).of_iso
      (Iso.refl _) eSlice (SSet.stdSimplex.opIso ⦋0⦌) (Iso.refl C.op)
      (fst' := opFunctor.map (pullback.fst π (stdSimplex.δ (1 : Fin 2) ≫ e)) ≫ eSlice.hom)
      (snd' := opFunctor.map (pullback.snd π (stdSimplex.δ (1 : Fin 2) ≫ e)) ≫
        (SSet.stdSimplex.opIso ⦋0⦌).hom)
      (f' := p') (g' := stdSimplex.δ (0 : Fin 2) ≫ edgeOp e)
      (Category.id_comp _).symm (Category.id_comp _).symm
      ((Category.comp_id _).trans heSlice.symm)
      (by rw [Iso.refl_hom, Category.comp_id, ← hPtEdge, Iso.hom_inv_id_assoc])
  have hCommInc :
      opFunctor.map incUnder ≫ pbTotalOp.isoPullback.hom =
        pbFiberOp.isoPullback.hom ≫ edgeVertexFiberInclusion p' (edgeOp e) 0 := by
    apply pullback.hom_ext
    · simp only [Category.assoc, IsPullback.isoPullback_hom_fst, edgeVertexFiberInclusion_fst]
      rw [← Category.assoc, ← Functor.map_comp]
      dsimp only [incUnder]
      simp
    · simp only [Category.assoc, IsPullback.isoPullback_hom_snd, edgeVertexFiberInclusion_snd]
      rw [← Category.assoc, ← Functor.map_comp]
      dsimp only [incUnder]
      rw [pullback.lift_snd, Functor.map_comp, Category.assoc]
      have hDelta' :
          opFunctor.map (stdSimplex.δ (1 : Fin 2)) ≫ (SSet.stdSimplex.opIso.{v} ⦋1⦌).hom =
            (SSet.stdSimplex.opIso.{v} ⦋0⦌).hom ≫ stdSimplex.δ (0 : Fin 2) := by
        apply (cancel_epi (SSet.stdSimplex.opIso.{v} ⦋0⦌).inv).1
        apply (cancel_mono (SSet.stdSimplex.opIso.{v} ⦋1⦌).inv).1
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← hDelta, Iso.inv_hom_id_assoc]
      rw [hDelta', ← Category.assoc, ← Category.assoc pbFiberOp.isoPullback.hom,
        IsPullback.isoPullback_hom_snd]
  have hGeomEdgeInc :
      simplicialGeometricWeakEquivalences (edgeVertexFiberInclusion p' (edgeOp e) 0) := by
    have h1 : simplicialGeometricWeakEquivalences
        (pbFiberOp.isoPullback.hom ≫ edgeVertexFiberInclusion p' (edgeOp e) 0) := by
      rw [← hCommInc]
      exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
        pbTotalOp.isoPullback.hom).2 hGeomOp
    exact (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso
      pbFiberOp.isoPullback.hom _).1 h1
  let A := KanHomotopyCategory.rightVertexFiber p' hp' (stdSimplex.δ (0 : Fin 2) ≫ edgeOp e)
  let T := replacementClassObj A.obj
  let : A.obj.KanComplex := A.isKan
  let : IsIso (KanHomotopyCategory.classOf (X := A) (Y := T) (kanReplacementUnit.app A.obj)) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_kanReplacementUnit A.obj)
  rw [KanHomotopyCategory.localizedEdgeVertexInclusion_eq_map]
  change IsIso (KanHomotopyCategory.classOf (X := A) (Y := T) (kanReplacementUnit.app A.obj) ≫
    toKanHomotopyCategory.map (edgeVertexFiberInclusion p' (edgeOp e) 0))
  rw [isIso_comp_left_iff]
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hGeomEdgeInc

private theorem coneVertex_joinInterval_local {K C : SSet.{v}} {d : K ⟶ C}
    (z : (Δ[1] : SSet.{v}) ⟶ simplicialUndercategory d) (i : Fin 2) :
    (simplicialUndercategoryVertexEquiv d (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ z))).val =
      joinIntervalConeInclusion K i ≫ (simplicialUndercategoryHomEquiv d Δ[1] z).val := by
  rw [simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply]
  exact simplicialUndercategoryHomEquiv_naturality d (stdSimplex.δ i.rev) z

private theorem exists_joinInterval_of_isColimitDiagram_local {K C : SSet.{v}} {d : K ⟶ C}
    (q₀ q₁ : simplicialRightCone K ⟶ C)
    (h₀ : simplicialJoinInl K Δ[0] ≫ q₀ = d) (h₁ : simplicialJoinInl K Δ[0] ≫ q₁ = d)
    (hq₀ : IsColimitDiagram q₀) :
    ∃ q : simplicialJoin K (Δ[1] : SSet.{v}) ⟶ C,
      joinIntervalConeInclusion K 0 ≫ q = q₀ ∧ joinIntervalConeInclusion K 1 ≫ q = q₁ := by
  let x := (simplicialUndercategoryVertexEquiv d).symm ⟨q₀, h₀⟩
  let y := (simplicialUndercategoryVertexEquiv d).symm ⟨q₁, h₁⟩
  have hx := (isInfinityColimit_iff_isColimitDiagram d x).2 (by simpa [x] using hq₀)
  obtain ⟨e, he₀, he₁⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hx y
  let z : (Δ[1] : SSet.{v}) ⟶ simplicialUndercategory d := SSet.yonedaEquiv.symm e
  refine ⟨(simplicialUndercategoryHomEquiv d Δ[1] z).val, ?_, ?_⟩
  · rw [← coneVertex_joinInterval_local]
    simp [z, stdSimplex.yonedaEquiv_δ_comp, he₀, x]
  · rw [← coneVertex_joinInterval_local]
    simp [z, stdSimplex.yonedaEquiv_δ_comp, he₁, y]

set_option backward.isDefEq.respectTransparency false in
/-- In a `κ`-accessible quasicategory `C`, a `u`-small `κ`-filtered cocone `c` is a colimit
diagram whenever `compactTestCone x c` is a colimit diagram of spaces for every `κ`-compact
object `x` of `C`. -/
theorem IsKappaAccessibleQuasicategory.isColimitDiagram_of_compactTestCone
    {C : SSet.{v}} {κ : Cardinal.{w}} (hC : IsKappaAccessibleQuasicategory.{v, w, u} C κ)
    {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ C)
    (hcTest : ∀ x : C _⦋0⦌, IsKappaCompactObject.{v, w, u} κ x →
      IsColimitDiagram (compactTestCone x c)) :
    IsColimitDiagram c := by
  obtain ⟨hFilt, B, _, _, f, _, hfComp, hGen⟩ := hC
  let : C.Quasicategory := hFilt.quasicategory
  let d : K ⟶ C := simplicialRightConeDiagram.app K ≫ c
  obtain ⟨c₀, hc₀_base, hc₀⟩ := hFilt.exists_colimit hK d
  obtain ⟨q, hq₀, hq₁⟩ := exists_joinInterval_of_isColimitDiagram_local c₀ c hc₀_base rfl hc₀
  let e : (Δ[1] : SSet.{v}) ⟶ C := simplicialJoinInr K Δ[1] ≫ q
  have hJoinStep (i : Fin 2) :
      joinIntervalConeInclusion (Lift.obj K) i ≫ (uliftJoinStdIso.{v, v + 1} K ⦋1⦌).inv =
        (uliftJoinStdIso.{v, v + 1} K ⦋0⦌).inv ≫ Lift.map (joinIntervalConeInclusion K i) := by
    have hδNat : stdSimplex.δ i.rev ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).inv =
        (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ Lift.map (stdSimplex.δ i.rev) := by
      apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; intro s; rfl
    have hMap1 :
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Lift.obj K) ×ₘ stdSimplex.δ i.rev) ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Lift.obj K) ×ₘ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Lift.obj K) ×ₘ (uliftStdIso.{v, v + 1} ⦋0⦌).inv) ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (Lift.map (𝟙 K) ×ₘ Lift.map (stdSimplex.δ i.rev)) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
    have hNatJoin :
        Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 K ×ₘ stdSimplex.δ i.rev)) ≫
          (uliftJoinIso.{v, v + 1} K (Δ[1] : SSet.{v})).hom =
        (uliftJoinIso.{v, v + 1} K (Δ[0] : SSet.{v})).hom ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (Lift.map (𝟙 K) ×ₘ Lift.map (stdSimplex.δ i.rev)) :=
      uliftJoinIso_naturality.{v, v + 1} (𝟙 K) (stdSimplex.δ i.rev)
    have hComp :
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (Lift.map (𝟙 K) ×ₘ Lift.map (stdSimplex.δ i.rev)) ≫
          (uliftJoinIso.{v, v + 1} K (Δ[1] : SSet.{v})).inv =
        (uliftJoinIso.{v, v + 1} K (Δ[0] : SSet.{v})).inv ≫
          Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 K ×ₘ stdSimplex.δ i.rev)) := by
      apply (Iso.comp_inv_eq (uliftJoinIso.{v, v + 1} K (Δ[1] : SSet.{v}))).2
      rw [Category.assoc, hNatJoin, Iso.inv_hom_id_assoc]
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Lift.obj K) ×ₘ stdSimplex.δ i.rev) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Lift.obj K) ×ₘ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫
        (uliftJoinIso.{v, v + 1} K (Δ[1] : SSet.{v})).inv) =
      (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Lift.obj K) ×ₘ (uliftStdIso.{v, v + 1} ⦋0⦌).inv) ≫
        (uliftJoinIso.{v, v + 1} K (Δ[0] : SSet.{v})).inv) ≫
      Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 K ×ₘ stdSimplex.δ i.rev))
    rw [← Category.assoc, hMap1, Category.assoc, hComp, ← Category.assoc]
  have hInrIso :
      simplicialJoinInr (Lift.obj K) (Δ[1] : SSet.{v + 1}) ≫ (uliftJoinStdIso.{v, v + 1} K ⦋1⦌).inv =
        (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ Lift.map (simplicialJoinInr K Δ[1]) := by
    let i := uliftStdIso.{v, v + 1} ⦋1⦌
    let j := uliftJoinIso.{v, v + 1} K (Δ[1] : SSet.{v})
    change LeanFormalizations.Quasicategories.simplicialJoinInr (Lift.obj K) (Δ[1] : SSet.{v + 1}) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Lift.obj K) ×ₘ i.inv) ≫
        j.inv) =
      i.inv ≫ Lift.map (LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[1] : SSet.{v}))
    calc
      _ = (i.inv ≫ LeanFormalizations.Quasicategories.simplicialJoinInr
            (Lift.obj K) (Lift.obj (Δ[1] : SSet.{v}))) ≫ j.inv := by
        rw [← Category.assoc]
        exact congrArg (· ≫ j.inv)
          (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 (Lift.obj K)) i.inv)
      _ = _ := by
        rw [Category.assoc, ← uliftJoinIso_inr.{v, v + 1} K (Δ[1] : SSet.{v}), Category.assoc]
        change i.inv ≫ Lift.map
          (LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[1] : SSet.{v})) ≫
          (j.hom ≫ j.inv) = _
        rw [j.hom_inv_id, Category.comp_id]
  have hGenEquiv : ∀ b : B _⦋0⦌, IsEquivalenceEdge
      ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ Lift.map e ≫
        covariantPresheaf (f.app (Opposite.op ⦋0⦌) b)) := by
    intro b
    let fb := f.app (Opposite.op ⦋0⦌) b
    have hfb : IsKappaCompactObject.{v, w, u} κ fb := hfComp b
    let q_fb : simplicialJoin (Lift.obj K) (Δ[1] : SSet.{v + 1}) ⟶ spaces.{v} :=
      (uliftJoinStdIso.{v, v + 1} K ⦋1⦌).inv ≫ Lift.map q ≫ covariantPresheaf fb
    have hCone (i : Fin 2) :
        joinIntervalConeInclusion (Lift.obj K) i ≫ q_fb =
          (uliftJoinStdIso.{v, v + 1} K ⦋0⦌).inv ≫
            Lift.map (joinIntervalConeInclusion K i ≫ q) ≫ covariantPresheaf fb := by
      dsimp only [q_fb]
      rw [← Category.assoc, hJoinStep i, Category.assoc, ← Category.assoc (Lift.map _),
        ← Functor.map_comp]
    have h₀_fb : IsColimitDiagram (joinIntervalConeInclusion (Lift.obj K) 0 ≫ q_fb) := by
      rw [hCone 0, hq₀]
      exact (isColimitDiagram_compactTestCone_iff_covariantPresheaf fb c₀).1 (hfb.2 hK c₀ hc₀)
    have h₁_fb : IsColimitDiagram (joinIntervalConeInclusion (Lift.obj K) 1 ≫ q_fb) := by
      rw [hCone 1, hq₁]
      exact (isColimitDiagram_compactTestCone_iff_covariantPresheaf fb c).1 (hcTest fb hfb)
    have hInr :
        simplicialJoinInr (Lift.obj K) (Δ[1] : SSet.{v + 1}) ≫ q_fb =
          (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ Lift.map e ≫ covariantPresheaf fb := by
      dsimp only [q_fb, e]
      rw [← Category.assoc, hInrIso, Category.assoc, ← Category.assoc (Lift.map _),
        ← Functor.map_comp]
    have hApexIso := apexEquivalence_of_colimitCones q_fb h₀_fb h₁_fb
    rwa [hInr] at hApexIso
  have hAllEquiv : ∀ x : C _⦋0⦌, IsEquivalenceEdge
      ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ Lift.map e ≫ covariantPresheaf x) := by
    intro x
    obtain ⟨Kx, _, _, dx, cx, hcx_eq, hcx_col, ⟨iApex⟩⟩ := hGen x
    have hApexEquiv : IsEquivalenceEdge
        ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ Lift.map e ≫
          covariantPresheaf (cx.app (Opposite.op ⦋0⦌) (simplicialRightConeVertex Kx))) := by
      refine isEquivalenceEdge_covariantYoneda_of_colimit e cx hcx_col fun k ↦ ?_
      rw [hcx_eq]
      exact hGenEquiv (dx.app (Opposite.op ⦋0⦌) k)
    exact isEquivalenceEdge_covariantYoneda_of_iso e iApex hApexEquiv
  have he : IsEquivalenceEdge e := isEquivalenceEdge_of_forall_covariantPresheaf hAllEquiv
  exact ((colimitCones_iff_of_apexEquivalence q he).1 (hq₀.symm ▸ hc₀)) |> (hq₁ ▸ ·)

/-- In a `κ`-accessible quasicategory `C`, `u`-small `κ`-filtered colimit cones are characterized
by preservation under `compactTestCone x` for every `κ`-compact object `x`. -/
theorem IsKappaAccessibleQuasicategory.isColimitDiagram_iff_compactTestCone
    {C : SSet.{v}} {κ : Cardinal.{w}} (hC : IsKappaAccessibleQuasicategory.{v, w, u} C κ)
    {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ C) :
    IsColimitDiagram c ↔
      ∀ x : C _⦋0⦌, IsKappaCompactObject.{v, w, u} κ x →
        IsColimitDiagram (compactTestCone x c) :=
  ⟨fun hc _ hx ↦ hx.2 hK c hc, hC.isColimitDiagram_of_compactTestCone hK c⟩

/-! ### Section 3: HTT Proposition 5.5.7.2 -/

/-- **HTT Proposition 5.5.7.2(1).** Given an adjunction `F : C ⟶ D ⊣ G : D ⟶ C` whose right
adjoint `G` preserves small `κ`-filtered colimits, the left adjoint `F` preserves `κ`-compactness
on vertices (reusing HTT Lemma 5.5.1.4). -/
theorem IsQuasicategoryLeftAdjoint.preserves_isKappaCompactObject_of_isSmallKappaContinuous
    {C D : SSet.{v}} {F : C ⟶ D} {G : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint F G)
    {κ : Cardinal.{w}} (hG : IsSmallKappaContinuous.{v, w, u} G κ) :
    ∀ x : C _⦋0⦌, IsKappaCompactObject.{v, w, u} κ x →
      IsKappaCompactObject.{v, w, u} κ (F.app (Opposite.op ⦋0⦌) x) := by
  let : C.Quasicategory := hG.codomain
  let : D.Quasicategory := hG.domain.quasicategory
  exact fun _ hx ↦ hAdj.isKappaCompactObject_image hG hx

/-- **HTT Proposition 5.5.7.2(2).** When `C` is `κ`-accessible, `D` has small `κ`-filtered
colimits, and the left adjoint `F : C ⟶ D` preserves `κ`-compactness on vertices, its right
adjoint `G : D ⟶ C` preserves small `κ`-filtered colimits. -/
theorem IsQuasicategoryLeftAdjoint.isSmallKappaContinuous_of_preserves_isKappaCompactObject
    {C D : SSet.{v}} {F : C ⟶ D} {G : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint F G)
    {κ : Cardinal.{w}}
    (hC : IsKappaAccessibleQuasicategory.{v, w, u} C κ)
    (hD : HasSmallKappaFilteredColimits.{v, w, u} D κ)
    (hF : ∀ x : C _⦋0⦌, IsKappaCompactObject.{v, w, u} κ x →
      IsKappaCompactObject.{v, w, u} κ (F.app (Opposite.op ⦋0⦌) x)) :
    IsSmallKappaContinuous.{v, w, u} G κ where
  domain := hD
  codomain := hC.1.quasicategory
  preserves_colimit hK c hc :=
    hC.isColimitDiagram_of_compactTestCone hK (c ≫ G) fun x hx ↦
      (hAdj.isColimitDiagram_compactTestCone_iff x c).2 ((hF x hx).2 hK c hc)

/-- **HTT Proposition 5.5.7.2 (combined equivalence).** For an adjunction `F : C ⟶ D ⊣ G : D ⟶ C`
where `C` is `κ`-accessible and `D` has small `κ`-filtered colimits, the right adjoint `G` is
`κ`-continuous if and only if the left adjoint `F` preserves `κ`-compact objects. -/
theorem IsQuasicategoryLeftAdjoint.isSmallKappaContinuous_iff_preserves_isKappaCompactObject
    {C D : SSet.{v}} {F : C ⟶ D} {G : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint F G)
    {κ : Cardinal.{w}}
    (hC : IsKappaAccessibleQuasicategory.{v, w, u} C κ)
    (hD : HasSmallKappaFilteredColimits.{v, w, u} D κ) :
    IsSmallKappaContinuous.{v, w, u} G κ ↔
      ∀ x : C _⦋0⦌, IsKappaCompactObject.{v, w, u} κ x →
        IsKappaCompactObject.{v, w, u} κ (F.app (Opposite.op ⦋0⦌) x) :=
  ⟨hAdj.preserves_isKappaCompactObject_of_isSmallKappaContinuous,
   hAdj.isSmallKappaContinuous_of_preserves_isKappaCompactObject hC hD⟩

/-- Specialization of HTT Proposition 5.5.7.2 at `κ = ℵ₀` using `IsCompactObject`. -/
theorem IsQuasicategoryLeftAdjoint.isSmallKappaContinuous_aleph0_iff_preserves_isCompactObject
    {C D : SSet.{v}} {F : C ⟶ D} {G : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsKappaAccessibleQuasicategory.{v, w, u} C Cardinal.aleph0)
    (hD : HasSmallKappaFilteredColimits.{v, w, u} D Cardinal.aleph0) :
    IsSmallKappaContinuous.{v, w, u} G Cardinal.aleph0 ↔
      ∀ x : C _⦋0⦌, IsCompactObject.{v, u} x →
        IsCompactObject.{v, u} (F.app (Opposite.op ⦋0⦌) x) := by
  rw [hAdj.isSmallKappaContinuous_iff_preserves_isKappaCompactObject hC hD]
  refine forall_congr' fun x ↦ imp_congr (isCompactObject_iff_isKappaCompactObject x).symm
    (isCompactObject_iff_isKappaCompactObject (F.app (Opposite.op ⦋0⦌) x)).symm

/-- Common-universe specialization of HTT Proposition 5.5.7.2 (`IsKappaContinuous`). -/
theorem IsQuasicategoryLeftAdjoint.isKappaContinuous_iff_preserves_isKappaCompactObject
    {C D : SSet.{u}} {F : C ⟶ D} {G : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint F G)
    {κ : Cardinal.{w}}
    (hC : IsKappaAccessibleQuasicategory.{u, w, u} C κ)
    (hD : HasKappaFilteredColimits D κ) :
    IsKappaContinuous G κ ↔
      ∀ x : C _⦋0⦌, IsKappaCompactObject.{u, w, u} κ x →
        IsKappaCompactObject.{u, w, u} κ (F.app (Opposite.op ⦋0⦌) x) := by
  refine ⟨fun hG ↦ hAdj.preserves_isKappaCompactObject_of_isSmallKappaContinuous hG.of_indexSize,
    fun hF ↦ ?_⟩
  have hSmall := hAdj.isSmallKappaContinuous_of_preserves_isKappaCompactObject
    hC hD.of_indexSize hF
  refine ⟨hD, hSmall.codomain, fun {K} hK c hc ↦ ?_⟩
  let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  exact hSmall.preserves_colimit hK c hc

end

end HigherToposTheory
