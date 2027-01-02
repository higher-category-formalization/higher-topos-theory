module

public import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
public import HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationColimits

import HigherToposTheory.Chapter1.GeometricKanLifting
import all HigherToposTheory.Chapter2.HomotopyCartesianSquares
import all HigherToposTheory.Chapter2.ProductSimplexTests
import HigherToposTheory.Chapter2.CovariantModelCategory
import HigherToposTheory.Chapter3.ContravariantKanSliceComparison
import HigherToposTheory.Chapter4.ContravariantRightFibrationRecognition
import LeanFormalizations.Quasicategories.KanFibrationAnodyneBaseChange
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Complete compactness under a constant-space homotopy pullback

[HTT Lemma 5.1.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=348),
April 2017, printed p. 330.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u w

namespace HigherToposTheory

noncomputable section

private abbrev liftBase := SSet.uliftFunctor.{u + 1, u}

/-- The classified cone obtained by applying the original space-valued
classifier to an actual cone in the base of the left fibration. -/
def compactLeftFibrationTestCone {K C : SSet.{u}} (P : Over C) (c : simplicialRightCone K ⟶ C) :
    simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶ spaces.{u} :=
  (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫
    (SSet.uliftFunctor.{u + 1, u}).map c ≫ smallLeftFibrationDiagram P.hom

set_option backward.isDefEq.respectTransparency false in
/-- Reindexing the original cone commutes with its classified compactness test.
This equality uses the given index map and the original coefficient projection. -/
theorem compactLeftFibrationTestCone_reindex_eq {J K C : SSet.{u}} (f : J ⟶ K)
    (P : Over C) (c : simplicialRightCone K ⟶ C) :
    compactLeftFibrationTestCone P (simplicialRightConeFunctor.map f ≫ c) =
      simplicialRightConeFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map f) ≫
        compactLeftFibrationTestCone P c := by
  let L := SSet.uliftFunctor.{u + 1, u}
  have h : L.map (simplicialRightConeFunctor.map f) ≫ (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).hom =
      (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).hom ≫ simplicialRightConeFunctor.map (L.map f) := by
    change L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ _ = _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (L.map f ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))
    simp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom]
    have hj := uliftJoinIso_naturality.{u, u + 1} f (𝟙 (Δ[0] : SSet.{u}))
    rw [← Category.assoc,
      show L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ (uliftJoinIso K Δ[0]).hom = _ from hj,
      Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    apply congrArg ((uliftJoinIso.{u, u + 1} J Δ[0]).hom ≫ ·)
    apply congrArg LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    change (L.map f ≫ 𝟙 _ ×ₘ L.map (𝟙 (Δ[0] : SSet.{u})) ≫ (uliftStdIso ⦋0⦌).hom) =
      (𝟙 _ ≫ L.map f ×ₘ (uliftStdIso ⦋0⦌).hom ≫ 𝟙 _)
    rw [Category.comp_id, Category.id_comp, Category.comp_id,
      show L.map (𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ from L.map_id _, Category.id_comp]
  let e := uliftJoinStdIso.{u, u + 1} J ⦋0⦌
  let e' := uliftJoinStdIso.{u, u + 1} K ⦋0⦌
  have hinv : e.inv ≫ L.map (simplicialRightConeFunctor.map f) =
      simplicialRightConeFunctor.map (L.map f) ≫ e'.inv := by
    apply (cancel_mono e'.hom).1
    rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [compactLeftFibrationTestCone, Functor.map_comp, Category.assoc]
  exact congrArg (· ≫ L.map c ≫ smallLeftFibrationDiagram P.hom) hinv

/-- Complete compactness of a left fibration means that its classifier
preserves colimits of diagrams small in the indexing universe. -/
def IsCompletelyCompactLeftFibration {C : SSet.{u}} (P : Over C) : Prop :=
  leftFibrations P.hom ∧
    ∀ {K : SSet.{u}} [FunctorToTypes.Small.{w} K] (c : simplicialRightCone K ⟶ C),
      IsColimitDiagram c → IsColimitDiagram (compactLeftFibrationTestCone P c)

private abbrev kanFiber {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) :
    Over C ⥤ SSet.{u} :=
  Over.pullback x ⋙ Over.forget _

private theorem kanComplex_kanFiber {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C)
    (P : Over C) (hP : leftFibrations P.hom) : ((kanFiber x).obj P).KanComplex := by
  have : (Δ[0] : SSet.{u}).KanComplex := by
    apply (isFibrant_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from _) stdSimplex.isTerminalObj₀).2
    rw [show stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _]
    infer_instance
  exact kanComplex_pullback_of_leftFibrations P.hom hP x

set_option backward.isDefEq.respectTransparency false in
private theorem overPullbackMap_isPullback {S T : SSet.{u}} (b : T ⟶ S)
    {P Q : Over S} (f : P ⟶ Q) :
    IsPullback ((Over.pullback b).map f).left (pullback.fst P.hom b) (pullback.fst Q.hom b) f.left := by
  have h₁ : ((Over.pullback b).map f).left ≫ pullback.snd Q.hom b = pullback.snd P.hom b :=
    pullback.lift_snd ..
  have h₂ : ((Over.pullback b).map f).left ≫ pullback.fst Q.hom b = pullback.fst P.hom b ≫ f.left :=
    pullback.lift_fst ..
  apply IsPullback.of_right _ h₂ (IsPullback.of_hasPullback Q.hom b).flip
  rw [h₁, f.w]
  exact (IsPullback.of_hasPullback P.hom b).flip

private theorem kanFibration_kanFiber_map {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C)
    {P Q : Over C} (f : P ⟶ Q) (hf : covariantHFibrations C f)
    (hQ : leftFibrations Q.hom) :
    Fibration ((kanFiber x).map f) := by
  have hleft : leftFibrations f.left :=
    (isLeftFibration_iff_leftFibrations f.left).1 (isLeftFibration_of_covariantHFibrations hf)
  let : ((kanFiber x).obj Q).KanComplex := kanComplex_kanFiber x Q hQ
  apply fibration_of_leftFibrations_of_kanComplex
  exact leftFibrations.of_isPullback (overPullbackMap_isPullback x f).flip hleft

private theorem covariantHEquivalences_iff_fiberHomotopy {C : SSet.{u}} {P Q : Over C}
    (f : P ⟶ Q) (hP : leftFibrations P.hom) (hQ : leftFibrations Q.hom) :
    covariantHEquivalences C f ↔
      ∀ x : (Δ[0] : SSet.{u}) ⟶ C, HasSimplicialHomotopyInverse ((kanFiber x).map f) := by
  rw [covariantHEquivalences_iff_geometric_vertexFibres f hP hQ]
  apply forall_congr'
  intro x
  let : ((kanFiber x).obj P).KanComplex := kanComplex_kanFiber x P hP
  let : ((kanFiber x).obj Q).KanComplex := kanComplex_kanFiber x Q hQ
  change simplicialGeometricWeakEquivalences ((kanFiber x).map f) ↔ _
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    isIso_toKanHomotopyCategory_map_iff_of_kan]

private theorem geometric_of_covariant {C : SSet.{u}} {P Q : Over C}
    (f : P ⟶ Q) (hf : covariantHEquivalences C f) :
    simplicialGeometricWeakEquivalences f.left := by
  apply (simplicialGeometricWeakEquivalences_opFunctor_map_iff f.left).1
  exact simplicialGeometricWeakEquivalences_of_contravariantHEquivalences
    ((overOpFunctor C).map f) (contravariantHEquivalences_op_of_covariantHEquivalences f hf)

private theorem covariantHFibrations_of_kanFibration {C : SSet.{u}} {P Q : Over C}
    (f : P ⟶ Q) [Fibration f.left] : covariantHFibrations C f := by
  apply (covariantHFibrations_iff f).2
  intro A B i hc hw
  have hi : SSet.anodyneExtensions i.left :=
    (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
      ⟨(covariantCofibrations_iff _).1 hc, geometric_of_covariant i hw⟩
  let : HasLiftingProperty i.left f.left := hi f.left (mem_fibrations _)
  exact HasLiftingProperty.over i f

private theorem leftFibrations_pullbackObject {C S : SSet.{u}} (b : S ⟶ C)
    (P : Over C) (hP : leftFibrations P.hom) :
    leftFibrations ((Over.pullback b).obj P).hom :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hP

private theorem compactPullbackZigzag {C S : SSet.{u}} {P Q : Over C}
    (h : LeftFibrationCovariantZigzag P Q) (b : S ⟶ C) :
    LeftFibrationCovariantZigzag ((Over.pullback b).obj P) ((Over.pullback b).obj Q) := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  | rel A B h =>
    obtain ⟨ha, hb, f, hf⟩ := h
    apply LeftFibrationCovariantZigzag.of_vertexFibres ((Over.pullback b).map f)
      (leftFibrations_pullbackObject b A ha) (leftFibrations_pullbackObject b B hb)
    intro v
    let e := Over.pullbackComp v b
    have hn :
        ((Over.pullback (v ≫ b)).map f).left ≫ (e.hom.app B).left =
          (e.hom.app A).left ≫ ((Over.pullback v).map ((Over.pullback b).map f)).left :=
      congrArg Over.Hom.left (e.hom.naturality f)
    let F := Over.forget (Δ[0] : SSet.{u})
    let : IsIso (e.hom.app A).left := (F.mapIso (e.app A)).isIso_hom
    let : IsIso (e.hom.app B).left := (F.mapIso (e.app B)).isIso_hom
    let W := simplicialGeometricWeakEquivalences.{u}
    change W _
    apply (W.cancel_left_of_respectsIso (e.hom.app A).left _).mp
    rw [← hn, W.cancel_right_of_respectsIso]
    exact (covariantHEquivalences_iff_geometric_vertexFibres f ha hb).1 hf (v ≫ b)

set_option backward.isDefEq.respectTransparency false in
private def compactLiftPullbackIso {C K : SSet.{u}} (P : Over C)
    (c : simplicialRightCone K ⟶ C) :
    Over.mk (uliftRightConeProjection.{u, u + 1} ((Over.pullback c).obj P).hom) ≅
      (Over.pullback ((uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ liftBase.map c)).obj
        (Over.mk (liftBase.map P.hom)) := by
  let L := liftBase.{u}
  let e := uliftJoinStdIso.{u, u + 1} K ⦋0⦌
  let b := e.inv ≫ L.map c
  let : PreservesLimitsOfShape WalkingCospan L := by
    unfold L liftBase SSet.uliftFunctor
    infer_instance
  have h : IsPullback (L.map (pullback.fst P.hom c))
      (L.map (pullback.snd P.hom c) ≫ e.hom) (L.map P.hom) b := by
    apply ((IsPullback.of_hasPullback P.hom c).map L).of_iso (Iso.refl _)
      (Iso.refl _) e (Iso.refl _)
    · simp
    · simp
    · simp
    · simp [b]
  exact Over.isoMk h.isoPullback h.isoPullback_hom_snd

set_option backward.isDefEq.respectTransparency false in
private theorem compactTestCone_iff_geometric_of_classification {C K : SSet.{u}}
    (P : Over C) (hP : leftFibrations P.hom)
    (c : simplicialRightCone K ⟶ C) (q : liftBase.obj C ⟶ spaces.{u})
    (hq : LeftFibrationCovariantZigzag (Over.mk (liftBase.map P.hom))
      (Over.mk (pullback.snd pointedSpacesProjection q))) :
    IsColimitDiagram ((uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ liftBase.map c ≫ q) ↔
      simplicialGeometricWeakEquivalences
        (pullback.fst ((Over.pullback c).obj P).hom (simplicialRightConeDiagram.app K)) := by
  let b := (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ liftBase.map c
  let W := (Over.pullback b).obj (Over.mk (pullback.snd pointedSpacesProjection q))
  let e := compactLiftPullbackIso P c
  let e' : Over.mk (pullback.snd pointedSpacesProjection (b ≫ q)) ≅ W :=
    (Over.pullbackComp b q).app (Over.mk pointedSpacesProjection)
  have hf : leftFibrations ((Over.pullback c).obj P).hom := leftFibrations_pullbackObject c P hP
  have hW : leftFibrations (pullback.snd pointedSpacesProjection (b ≫ q)) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have he : leftFibrations ((Over.pullback b).obj (Over.mk (liftBase.map P.hom))).hom := by
    let E := (CategoryTheory.Over.forget _).mapIso e
    have hE : E.hom ≫ ((Over.pullback b).obj (Over.mk (liftBase.map P.hom))).hom =
        uliftRightConeProjection.{u, u + 1} ((Over.pullback c).obj P).hom := e.hom.w
    exact (leftFibrations.cancel_left_of_respectsIso E.hom _).1
      (hE.symm ▸ leftFibrations_uliftRightConeProjection _ hf)
  have ht := Relation.EqvGen.trans _ _ _ (LeftFibrationCovariantZigzag.of_iso e he)
    (Relation.EqvGen.trans _ _ _ (compactPullbackZigzag hq b)
      (LeftFibrationCovariantZigzag.of_iso e'.symm hW))
  exact (classifiedLeftFibrationColimitConditions_native_tfae.{u, u} (b ≫ q) _ hf ht).out 1 3

private theorem compactTestCone_iff_geometric {C K : SSet.{u}} (P : Over C)
    (hP : leftFibrations P.hom) (c : simplicialRightCone K ⟶ C) :
    IsColimitDiagram (compactLeftFibrationTestCone P c) ↔
      simplicialGeometricWeakEquivalences
        (pullback.fst ((Over.pullback c).obj P).hom (simplicialRightConeDiagram.app K)) :=
  compactTestCone_iff_geometric_of_classification P hP c _
    (smallLeftFibration_classification P.hom hP)

/-- A replacement of a cospan by covariantly equivalent fibrant objects,
with the maps of the original cospan preserved. -/
structure CovariantCospanReplacement {C : SSet.{u}} {A B Z : Over C} (f : A ⟶ Z) (g : B ⟶ Z) where
  left : Over C
  right : Over C
  base : Over C
  fibrationLeg : left ⟶ base
  otherLeg : right ⟶ base
  leftComparison : A ⟶ left
  rightComparison : B ⟶ right
  baseComparison : Z ⟶ base
  left_comm : leftComparison ≫ fibrationLeg = f ≫ baseComparison
  right_comm : rightComparison ≫ otherLeg = g ≫ baseComparison
  leftFibrant : leftFibrations left.hom
  rightFibrant : leftFibrations right.hom
  baseFibrant : leftFibrations base.hom
  leftWeakEquivalence : covariantHEquivalences C leftComparison
  rightWeakEquivalence : covariantHEquivalences C rightComparison
  baseWeakEquivalence : covariantHEquivalences C baseComparison

namespace CovariantCospanReplacement

variable {C : SSet.{u}} {P A B Z : Over C} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}

/-- The gap retains both original legs followed by their comparison maps. -/
def gap (R : CovariantCospanReplacement f g) (sq : CommSq a b f g) :
    P ⟶ pullback R.fibrationLeg R.otherLeg :=
  pullback.lift (a ≫ R.leftComparison) (b ≫ R.rightComparison) (by
    rw [Category.assoc, Category.assoc, R.left_comm, R.right_comm,
      ← Category.assoc, ← Category.assoc, sq.w])

end CovariantCospanReplacement

/-- A covariant homotopy pullback square is tested by comparison to a strict
pullback of a fibrant cospan whose two legs are covariant fibrations. -/
def IsCovariantHomotopyCartesian {C : SSet.{u}} {P A B Z : Over C}
    (a : P ⟶ A) (b : P ⟶ B) (f : A ⟶ Z) (g : B ⟶ Z) : Prop :=
  ∃ (sq : CommSq a b f g) (R : CovariantCospanReplacement f g),
    covariantHFibrations C R.fibrationLeg ∧ covariantHFibrations C R.otherLeg ∧
      covariantHEquivalences C (R.gap sq)

private theorem leftFibrations_overPullback {C : SSet.{u}} {A B Z : Over C}
    {f : A ⟶ Z} {g : B ⟶ Z} (hB : leftFibrations B.hom) (hf : covariantHFibrations C f) :
    leftFibrations (pullback f g).hom := by
  have hg : leftFibrations f.left :=
    (isLeftFibration_iff_leftFibrations f.left).1 (isLeftFibration_of_covariantHFibrations hf)
  have hpb := (IsPullback.of_hasPullback f g).map (Over.forget C)
  have hl : leftFibrations (pullback.snd f g).left := leftFibrations.of_isPullback hpb hg
  rw [← Over.w (pullback.snd f g)]
  exact leftFibrations.comp_mem _ _ hl hB

set_option backward.isDefEq.respectTransparency false in
private theorem covariantGap_iff_kanFiberSquare {C : SSet.{u}} {P A B Z : Over C}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z} (sq : CommSq a b f g)
    (hP : leftFibrations P.hom) (hA : leftFibrations A.hom) (hB : leftFibrations B.hom)
    (hZ : leftFibrations Z.hom) (R : CovariantCospanReplacement f g)
    (hR : covariantHFibrations C R.fibrationLeg) :
    covariantHEquivalences C (R.gap sq) ↔
      ∀ x : (Δ[0] : SSet.{u}) ⟶ C, IsHomotopyCartesian
        ((kanFiber x).map a) ((kanFiber x).map b) ((kanFiber x).map f) ((kanFiber x).map g) := by
  rw [covariantHEquivalences_iff_fiberHomotopy (R.gap sq) hP
    (leftFibrations_overPullback R.rightFibrant hR)]
  apply forall_congr'
  intro x
  let F := kanFiber x
  let : (F.obj P).KanComplex := kanComplex_kanFiber x P hP
  let : (F.obj A).KanComplex := kanComplex_kanFiber x A hA
  let : (F.obj B).KanComplex := kanComplex_kanFiber x B hB
  let : (F.obj Z).KanComplex := kanComplex_kanFiber x Z hZ
  let : (F.obj R.left).KanComplex := kanComplex_kanFiber x R.left R.leftFibrant
  let : (F.obj R.right).KanComplex := kanComplex_kanFiber x R.right R.rightFibrant
  let : (F.obj R.base).KanComplex := kanComplex_kanFiber x R.base R.baseFibrant
  let : Fibration (F.map R.fibrationLeg) := kanFibration_kanFiber_map x R.fibrationLeg hR R.baseFibrant
  let u := F.map R.leftComparison
  let v := F.map R.rightComparison
  let t := F.map R.baseComparison
  have hu : u ≫ F.map R.fibrationLeg = F.map f ≫ t := by
    rw [← Functor.map_comp, R.left_comm, Functor.map_comp]
  have hv : v ≫ F.map R.otherLeg = F.map g ≫ t := by
    rw [← Functor.map_comp, R.right_comm, Functor.map_comp]
  have hu' := (covariantHEquivalences_iff_fiberHomotopy R.leftComparison hA R.leftFibrant).1 R.leftWeakEquivalence x
  have hv' := (covariantHEquivalences_iff_fiberHomotopy R.rightComparison hB R.rightFibrant).1 R.rightWeakEquivalence x
  have ht' := (covariantHEquivalences_iff_fiberHomotopy R.baseComparison hZ R.baseFibrant).1 R.baseWeakEquivalence x
  let hpb := (IsPullback.of_hasPullback R.fibrationLeg R.otherLeg).map F
  let e := hpb.isoPullback
  have he :
      F.map (R.gap sq) ≫ e.hom =
        pullback.lift (F.map a ≫ u) (F.map b ≫ v)
          (by rw [Category.assoc, Category.assoc, hu, hv, ← Category.assoc,
            ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, sq.w]
              simp only [t, Functor.map_comp, Category.assoc]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hpb.isoPullback_hom_fst, ← Functor.map_comp, pullback.lift_fst]
      rw [CovariantCospanReplacement.gap, pullback.lift_fst, Functor.map_comp]
    · rw [Category.assoc, hpb.isoPullback_hom_snd, ← Functor.map_comp, pullback.lift_snd]
      rw [CovariantCospanReplacement.gap, pullback.lift_snd, Functor.map_comp]
  have htest := isHomotopyCartesian_iff_of_kanCospan (sq.map F)
    u v t hu hv hu' hv' ht'
  rw [htest, ← he]
  exact (hasSimplicialHomotopyInverse_comp_isIso_iff _ e.hom).symm

/-- The gap over the original square is a covariant equivalence for any
fibrant replacement of the cospan in which the first leg is a fibration.
The second leg can remain unchanged. -/
theorem IsCovariantHomotopyCartesian.covariantGap {C : SSet.{u}} {P A B Z : Over C}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}
    (h : IsCovariantHomotopyCartesian a b f g)
    (hP : leftFibrations P.hom) (hA : leftFibrations A.hom)
    (hB : leftFibrations B.hom) (hZ : leftFibrations Z.hom)
    (R : CovariantCospanReplacement f g) (hR : covariantHFibrations C R.fibrationLeg)
    (sq : CommSq a b f g) : covariantHEquivalences C (R.gap sq) := by
  obtain ⟨s, T, hT, _, hGap⟩ := h
  exact (covariantGap_iff_kanFiberSquare sq hP hA hB hZ R hR).2
    ((covariantGap_iff_kanFiberSquare s hP hA hB hZ T hT).1 hGap)

private theorem covariantHEquivalences_id {C : SSet.{u}} (P : Over C) :
    covariantHEquivalences C (𝟙 P) :=
  covariantHEquivalences_of_rlp_monomorphisms (𝟙 P) (by
    rw [Over.id_left]
    exact (monomorphisms SSet.{u}).rlp.id_mem _)

set_option backward.isDefEq.respectTransparency false in
private theorem covariantHFibrations_to_terminal {C : SSet.{u}} {P Q : Over C}
    (hP : leftFibrations P.hom) (hQ : IsTerminal Q) (g : P ⟶ Q) :
    covariantHFibrations C g := by
  apply (covariantHFibrations_iff g).2
  intro A B i hi hw
  refine ⟨fun {a b} _ ↦ ?_⟩
  let F := overOpFunctor C
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : Mono i.left := (covariantCofibrations_iff i).1 hi
  let : Mono (F.map i).left := inferInstanceAs (Mono (SSet.opFunctor.map i.left))
  obtain ⟨l, hl⟩ := extends_into_rightFibration_of_contravariantHEquivalence (F.map i)
    (contravariantHEquivalences_op_of_covariantHEquivalences i hw)
    ((leftFibrations_iff_op_rightFibrations _).1 hP) (F.map a)
  refine ⟨⟨{ l := F.preimage l, fac_left := F.map_injective ?_, fac_right := hQ.hom_ext _ _ }⟩⟩
  rw [Functor.map_comp, Functor.map_preimage, hl]

set_option backward.isDefEq.respectTransparency false in
/-- A strict pullback of a cospan of left fibrations whose two legs are
covariant fibrations gives a covariant homotopy pullback on its given maps. -/
theorem IsCovariantHomotopyCartesian.of_isPullback {C : SSet.{u}} {P A B Z : Over C}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}
    (hs : IsPullback a b f g) (hA : leftFibrations A.hom) (hB : leftFibrations B.hom)
    (hZ : leftFibrations Z.hom) (hf : covariantHFibrations C f)
    (hg : covariantHFibrations C g) : IsCovariantHomotopyCartesian a b f g := by
  let R : CovariantCospanReplacement f g :=
    { left := A, right := B, base := Z, fibrationLeg := f, otherLeg := g,
      leftComparison := 𝟙 A, rightComparison := 𝟙 B, baseComparison := 𝟙 Z,
      left_comm := by simp, right_comm := by simp,
      leftFibrant := hA, rightFibrant := hB, baseFibrant := hZ,
      leftWeakEquivalence := covariantHEquivalences_id A,
      rightWeakEquivalence := covariantHEquivalences_id B,
      baseWeakEquivalence := covariantHEquivalences_id Z }
  have he : R.gap hs.toCommSq = hs.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [hs.isoPullback_hom_fst]
      exact (pullback.lift_fst ..).trans (Category.comp_id a)
    · rw [hs.isoPullback_hom_snd]
      exact (pullback.lift_snd ..).trans (Category.comp_id b)
  refine ⟨hs.toCommSq, R, hf, hg, ?_⟩
  rw [he]
  apply covariantHEquivalences_of_rlp_monomorphisms
  have : IsIso hs.isoPullback.hom.left := Functor.map_isIso (CategoryTheory.Over.forget C) _
  exact rlp_of_isIso _ _

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_slicePullback_of_kanFibration {X Y : SSet.{u}} (p : X ⟶ Y)
    [Fibration p] {A B : Over Y} (f : A ⟶ B) (hf : simplicialGeometricWeakEquivalences f.left) :
    simplicialGeometricWeakEquivalences ((Over.pullback p).map f).left := by
  let Λ := SSet.modelCategoryQuillen.J.{u}
  let F := factorizationData Λ.rlp.llp Λ.rlp f.left
  let P := Over.mk (F.p ≫ B.hom)
  let a : A ⟶ P := Over.homMk F.i (by change F.i ≫ F.p ≫ B.hom = A.hom; rw [← Category.assoc, F.fac, f.w])
  let b : P ⟶ B := Over.homMk F.p rfl
  have hab : a ≫ b = f := Over.OverMorphism.ext F.fac
  have ha : SSet.anodyneExtensions a.left := F.hi
  let W := simplicialGeometricWeakEquivalences.{u}
  have hb : W b.left := by
    let K := toKanHomotopyCategory.{u}
    have : IsIso (K.map a.left) := isIso_toKanHomotopyCategory_map_of_anodyneExtensions ha
    have : IsIso (K.map a.left ≫ K.map b.left) := by
      rw [← Functor.map_comp, show a.left ≫ b.left = f.left from F.fac]
      exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hf
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      (IsIso.of_isIso_comp_left (K.map a.left) (K.map b.left))
  let : Fibration b.left := (SSet.modelCategoryQuillen.fibration_iff _).2 F.hp
  have ht : (monomorphisms SSet.{u}).rlp b.left :=
    (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2 hb
  have ht' := (monomorphisms SSet.{u}).rlp.of_isPullback (overPullbackMap_isPullback p b).flip ht
  have h₁ : W ((Over.pullback p).map a).left :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (anodyneExtensions_slicePullback_of_kanFibration p a ha)
  have h₂ : W ((Over.pullback p).map b).left :=
    simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (trivialKanFibrations_eq_rlp_monomorphisms.symm ▸ ht')
  rw [← hab, Functor.map_comp, Over.comp_left]
  exact W.comp_mem _ _ h₁ h₂

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_of_fibrationalPullback {P A B S : SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S} [Fibration g]
    (hp : IsPullback a b f g) (hf : simplicialGeometricWeakEquivalences f) :
    simplicialGeometricWeakEquivalences b := by
  let j : Over.mk f ⟶ Over.mk (𝟙 S) := Over.homMk f (Category.comp_id _)
  let U := Over.pullback g
  let W := simplicialGeometricWeakEquivalences.{u}
  have hmap : W (U.map j).left := geometric_slicePullback_of_kanFibration g j hf
  have he : hp.isoPullback.hom ≫ (U.map j).left ≫ pullback.snd (𝟙 S) g = b := by
    rw [show (U.map j).left ≫ pullback.snd (𝟙 S) g = pullback.snd f g from pullback.lift_snd ..]
    exact hp.isoPullback_hom_snd
  rw [← he]
  exact W.comp_mem _ _ (W.of_isIso _) (W.comp_mem _ _ hmap (W.of_isIso _))

open CartesianMonoidalCategory (fst snd lift)
open CategoryTheory.MonoidalCategory

/-- The original constant left fibration with space value `X`. -/
abbrev constantLeftFibration (C X : SSet.{u}) : Over C := Over.mk (snd X C)

/-- The actual constant-space morphism `f × id_C`. -/
def constantLeftFibrationMap (C : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y) :
    constantLeftFibration C X ⟶ constantLeftFibration C Y :=
  Over.homMk (f ▷ C) (CartesianMonoidalCategory.whiskerRight_snd _ _)

private theorem fibration_constantLeftFibrationMap (C : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y)
    [Fibration f] : Fibration (constantLeftFibrationMap C f).left :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (SSet.modelCategoryQuillen.J.{u}.rlp.of_isPullback (isPullback_whiskerRight_fst (T := C) f).flip
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))

private theorem leftFibrations_constantLeftFibration (C X : SSet.{u}) [X.KanComplex] :
    leftFibrations (constantLeftFibration C X).hom := by
  have hp : IsPullback (snd X C) (fst X C) (terminal.from C) (terminal.from X) :=
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct X C) terminalIsTerminal).flip
  apply leftFibrations.of_isPullback hp.flip
  have hf : Fibration (terminal.from X) := inferInstance
  have hf' := (HomotopicalAlgebra.fibration_iff _).1 hf
  rw [kanFibrations_eq_left_inf_right] at hf'
  exact hf'.1

set_option backward.isDefEq.respectTransparency false in
private theorem constantLeftFiber_isPullback {C X : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) :
    IsPullback (lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X ≫ x))
      (stdSimplex.isTerminalObj₀.from X) (snd X C) x := by
  apply IsPullback.mk' (CartesianMonoidalCategory.lift_snd ..)
  · intro T l r h _
    simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id] using
      congrArg (· ≫ fst X C) h
  · intro T l r h
    refine ⟨l ≫ fst X C, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc]
      exact (congrArg (· ≫ x) (stdSimplex.isTerminalObj₀.hom_ext _ r)).trans h.symm

private def constantLeftFiberIso {C X : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) :
    X ≅ (kanFiber x).obj (constantLeftFibration C X) :=
  (constantLeftFiber_isPullback x).isoPullback

private theorem constantLeftFiberIso_hom_fst {C X : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (constantLeftFiberIso x).hom ≫ pullback.fst (snd X C) x =
      lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X ≫ x) :=
  (constantLeftFiber_isPullback x).isoPullback_hom_fst

set_option backward.isDefEq.respectTransparency false in
private theorem constantLeftFiberIso_naturality {C X Y : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C)
    (f : X ⟶ Y) :
    (constantLeftFiberIso x).hom ≫ (kanFiber x).map (constantLeftFibrationMap C f) =
      f ≫ (constantLeftFiberIso x).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, kanFiber, Functor.comp_map, Over.forget_map,
      Over.pullback_map_left, pullback.lift_fst]
    change (constantLeftFiberIso x).hom ≫ pullback.fst (snd X C) x ≫ (f ▷ C) =
      f ≫ (constantLeftFiberIso x).hom ≫ pullback.fst (snd Y C) x
    rw [← Category.assoc, constantLeftFiberIso_hom_fst, constantLeftFiberIso_hom_fst]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, CartesianMonoidalCategory.lift_fst,
        Category.comp_id]
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.lift_snd]
      rw [← Category.assoc]
      exact congrArg (· ≫ x) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem covariantHEquivalences_constantLeftFibrationMap (C : SSet.{u}) {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (hf : HasSimplicialHomotopyInverse f) :
    covariantHEquivalences C (constantLeftFibrationMap C f) := by
  apply (covariantHEquivalences_iff_geometric_vertexFibres _
    (leftFibrations_constantLeftFibration C X) (leftFibrations_constantLeftFibration C Y)).2
  intro v
  let W := simplicialGeometricWeakEquivalences.{u}
  change W ((kanFiber v).map (constantLeftFibrationMap C f))
  apply (W.cancel_left_of_respectsIso (constantLeftFiberIso v).hom _).1
  rw [constantLeftFiberIso_naturality, W.cancel_right_of_respectsIso]
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse hf

/-- Complete compactness is equivalent to preservation of small colimits by the
supplied classifier of the given left fibration, with the original cones lifted
to the universe of spaces. -/
theorem completelyCompactLeftFibration_iff_of_classification {C : SSet.{u}}
    (P : Over C) (hP : leftFibrations P.hom) (q : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u})
    (hq : LeftFibrationCovariantZigzag (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map P.hom))
      (Over.mk (pullback.snd pointedSpacesProjection q))) :
    IsCompletelyCompactLeftFibration.{u, w} P ↔
      ∀ {K : SSet.{u}} [FunctorToTypes.Small.{w} K] (c : simplicialRightCone K ⟶ C),
        IsColimitDiagram c →
          IsColimitDiagram ((uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map c ≫ q) := by
  constructor
  · intro h K _ c hc
    exact (compactTestCone_iff_geometric_of_classification P hP c q hq).2
      ((compactTestCone_iff_geometric P hP c).1 (h.2 c hc))
  · intro h
    refine ⟨hP, ?_⟩
    intro K _ c hc
    exact (compactTestCone_iff_geometric P hP c).2
      ((compactTestCone_iff_geometric_of_classification P hP c q hq).1 (h c hc))

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma 5.1.6.6.** For an actual map of Kan complexes `f : X' ⟶ X`,
pulling back a completely compact left fibration along `f × id_C` in the
covariant homotopy category preserves complete compactness. The conclusion
uses the original left fibration and all the original small colimit diagrams in
`C`. The argument only requires colimits for the diagrams being tested. -/
theorem completelyCompactLeftFibration_of_constantSpaceBaseChange
    {C X X' : SSet.{u}} [X.KanComplex] [X'.KanComplex] (f : X' ⟶ X) {P' P : Over C}
    {a : P' ⟶ constantLeftFibration C X'} {b : P' ⟶ P}
    {g : P ⟶ constantLeftFibration C X}
    (h : IsCovariantHomotopyCartesian a b (constantLeftFibrationMap C f) g)
    (hP' : leftFibrations P'.hom) (hP : IsCompletelyCompactLeftFibration.{u, w} P) :
    IsCompletelyCompactLeftFibration.{u, w} P' := by
  obtain ⟨Q⟩ := KanFibrationReplacement.nonempty f
  let : Q.obj.KanComplex := Q.kanComplex_obj
  let R : CovariantCospanReplacement (constantLeftFibrationMap C f) g :=
    { left := constantLeftFibration C Q.obj
      right := P
      base := constantLeftFibration C X
      fibrationLeg := constantLeftFibrationMap C Q.p
      otherLeg := g
      leftComparison := constantLeftFibrationMap C Q.i
      rightComparison := 𝟙 P
      baseComparison := 𝟙 _
      left_comm := by
        apply Over.OverMorphism.ext
        change (Q.i ▷ C) ≫ (Q.p ▷ C) = (f ▷ C) ≫ 𝟙 _
        rw [← comp_whiskerRight, Q.fac, Category.comp_id]
      right_comm := (Category.id_comp g).trans (Category.comp_id g).symm
      leftFibrant := leftFibrations_constantLeftFibration C Q.obj
      rightFibrant := hP.1
      baseFibrant := leftFibrations_constantLeftFibration C X
      leftWeakEquivalence := covariantHEquivalences_constantLeftFibrationMap C Q.i
        Q.hasSimplicialHomotopyInverse
      rightWeakEquivalence := covariantHEquivalences_id P
      baseWeakEquivalence := covariantHEquivalences_id _ }
  let : Fibration R.fibrationLeg.left := fibration_constantLeftFibrationMap C Q.p
  have hR := covariantHFibrations_of_kanFibration R.fibrationLeg
  have hs := h
  obtain ⟨sq, _, _, _, _⟩ := hs
  have hgap := h.covariantGap hP' (leftFibrations_constantLeftFibration C X') hP.1 R.baseFibrant R hR sq
  let T := pullback R.fibrationLeg g
  have hT : leftFibrations T.hom := leftFibrations_overPullback hP.1 hR
  let projection : T ⟶ P := pullback.snd R.fibrationLeg g
  have hp := (IsPullback.of_hasPullback R.fibrationLeg g).map (CategoryTheory.Over.forget C)
  let : Fibration projection.left := (SSet.modelCategoryQuillen.fibration_iff _).2
    (SSet.modelCategoryQuillen.J.{u}.rlp.of_isPullback hp
      ((SSet.modelCategoryQuillen.fibration_iff _).1 (inferInstance : Fibration R.fibrationLeg.left)))
  have hz : LeftFibrationCovariantZigzag P' T := Relation.EqvGen.rel _ _ ⟨hP', hT, R.gap sq, hgap⟩
  refine ⟨hP', ?_⟩
  intro K _ c hc
  let U := Over.pullback c
  let i := simplicialRightConeDiagram.app K
  let k := U.map projection
  let : Fibration k.left := (SSet.modelCategoryQuillen.fibration_iff _).2
    (SSet.modelCategoryQuillen.J.{u}.rlp.of_isPullback (overPullbackMap_isPullback c projection).flip
      ((SSet.modelCategoryQuillen.fibration_iff _).1 (inferInstance : Fibration projection.left)))
  have hPtest := (compactTestCone_iff_geometric P hP.1 c).1 (hP.2 c hc)
  have hTtest := geometric_of_fibrationalPullback (overPullbackMap_isPullback i k) hPtest
  apply (compactTestCone_iff_geometric P' hP' c).2
  exact ((compactPullbackZigzag hz c).geometric_restriction_iff i).2 hTtest

end

end HigherToposTheory
