module

public import HigherToposTheory.Chapter5.PresentableCorepresentability.AmbientClassifier
public import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter5.PresentableCorepresentability.Classifier
import all HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import all HigherToposTheory.Chapter5.IndAmbientCones
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne

public section

/-!
# Original ambient points and covariant mapping spaces
-/

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.PresentableCorepresentability

noncomputable section

private abbrev pointUnder {C : SSet.{v}} (a : C _⦋0⦌) : Over C :=
  Over.mk (simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{v}) ⟶ C))

private abbrev pointUnderInclusion {C : SSet.{v}} (a : C _⦋0⦌) :
    Over.mk (SSet.const a : (Δ[0] : SSet.{v}) ⟶ C) ⟶ pointUnder a :=
  Over.homMk (SSet.const (simplicialUndercategoryIdVertex a))
    (by
      change (SSet.const (simplicialUndercategoryIdVertex a) : Δ[0] ⟶ _) ≫
        simplicialUndercategoryProjection (SSet.const a : Δ[0] ⟶ C) = SSet.const a
      rw [SSet.const_comp, simplicialUndercategoryProjection_app_idVertex])

private theorem pointUnderInclusion_leftAnodyne {C : SSet.{v}} [C.Quasicategory] (a : C _⦋0⦌) :
    leftAnodyneExtensions (pointUnderInclusion a).left :=
  (isInitial_simplicialUndercategoryIdVertex a).leftAnodyneExtensions_point

private abbrev actionSquare {C T : SSet.{v}} {p : T ⟶ C} (x : T _⦋0⦌) :
    CommSq (SSet.const x) (pointUnderInclusion (p.app (op ⦋0⦌) x)).left p
      (pointUnder (p.app (op ⦋0⦌) x)).hom :=
  ⟨by rw [SSet.const_comp, Over.w]; rfl⟩

private noncomputable def pointAction {C T : SSet.{v}} [C.Quasicategory] {p : T ⟶ C} (hp : leftFibrations p)
    (x : T _⦋0⦌) : pointUnder (p.app (op ⦋0⦌) x) ⟶ Over.mk p := by
  let s := actionSquare (p := p) x
  let : HasLiftingProperty (pointUnderInclusion (p.app (op ⦋0⦌) x)).left p :=
    pointUnderInclusion_leftAnodyne _ p hp
  exact Over.homMk s.lift s.fac_right

private abbrev updatedUnderPointInclusion {C T : SSet.{v}} {p : T ⟶ C} (x : T _⦋0⦌) :
    Over.mk ((SSet.const x : (Δ[0] : SSet.{v}) ⟶ T) ≫ p) ⟶ pointUnder (p.app (op ⦋0⦌) x) :=
  Over.homMk (pointUnderInclusion (p.app (op ⦋0⦌) x)).left (by rw [Over.w, SSet.const_comp])

private theorem updatedUnderPointInclusion_comp {C T : SSet.{v}} [C.Quasicategory] {p : T ⟶ C}
    (hp : leftFibrations p) (x : T _⦋0⦌) :
    updatedUnderPointInclusion (p := p) x ≫ pointAction hp x = corepresentingPointInclusion p x := by
  let s := actionSquare (p := p) x
  let : HasLiftingProperty (pointUnderInclusion (p.app (op ⦋0⦌) x)).left p :=
    pointUnderInclusion_leftAnodyne _ p hp
  exact Over.OverMorphism.ext s.fac_left

/-- The strict vertex fiber of the original ambient pointed classifier. -/
abbrev ambientClassifierValue {C : SSet.{max (u+1) w}}
    (F : C ⟶ (SSet.uliftFunctor.{w,u+1}).obj spaces.{u}) (s : C _⦋0⦌) :=
  ((Over.pullback (SSet.const s : Δ[0] ⟶ C)).obj (ambientClassifierPullback F)).left

set_option backward.isDefEq.respectTransparency false in
/-- The strict fiber reads back the same small value of the original functor,
with its degreewise universe lift. -/
def ambientClassifierValueIso {C : SSet.{max (u+1) w}}
    (F : C ⟶ (SSet.uliftFunctor.{w,u+1}).obj spaces.{u}) (s : C _⦋0⦌) :
    ambientClassifierValue F s ≅ (SSet.uliftFunctor.{w,u+1}).obj
      (pointedSpaceFiber ((F.app (op ⦋0⦌) s).down)) := by
  let A := SSet.uliftFunctor.{w,u+1}
  let P := pointedSpacesProjection.{u}
  let b : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u} := SSet.const ((F.app (op ⦋0⦌) s).down)
  let c : (Δ[0] : SSet.{max (u+1) w}) ⟶ C := SSet.const s
  let e := uliftStdIso.{u+1,w} ⦋0⦌
  let : PreservesLimitsOfShape WalkingCospan A := by
    unfold A SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  have he : A.map b = e.hom ≫ c ≫ F := by
    apply (cancel_epi e.inv).1
    rw [e.inv_hom_id_assoc, IndAmbient.lift_const, SSet.const_comp]
    rfl
  let h := (IsPullback.of_hasPullback b P).map A
  have h' : IsPullback (A.map (pullback.fst b P) ≫ e.hom) (A.map (pullback.snd b P))
      (c ≫ F) (A.map P) :=
    h.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simpa using he) (by simp)
  let i := (Over.forget _).mapIso ((Over.pullbackComp c F).app (Over.mk (A.map P)))
  exact i.symm ≪≫ pullbackSymmetry (A.map P) (c ≫ F) ≪≫ h'.isoPullback.symm

/-- The actual covariant mapping-space action at a vertex, obtained by lifting
the identity of the base vertex to the prescribed point of the original
pointed classifier. Its target is the strict fiber giving the functor value. -/
def ambientCorepresentingMap {C : SSet.{max (u+1) w}} [C.Quasicategory]
    (F : C ⟶ (SSet.uliftFunctor.{w,u+1}).obj spaces.{u})
    (x : (ambientClassifierPullback F).left _⦋0⦌) (s : C _⦋0⦌) :
    leftMappingSpace ((ambientClassifierPullback F).hom.app (op ⦋0⦌) x) s ⟶
      ambientClassifierValue F s :=
  (simplicialUndercategoryPointFiberIsoLeftMappingSpace _ s).inv ≫
    ((Over.pullback (SSet.const s : Δ[0] ⟶ C)).map
      (pointAction (leftFibrations_ambientClassifierPullback F) x)).left

/-- The original point corepresents the classifier precisely when its
specified covariant action is an equivalence at each base vertex. -/
theorem isInitial_iff_ambientCorepresentingMap {C : SSet.{max (u+1) w}} [C.Quasicategory]
    (F : C ⟶ (SSet.uliftFunctor.{w,u+1}).obj spaces.{u})
    (x : (ambientClassifierPullback F).left _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial (ambientClassifierPullback F).left x ↔
      ∀ s : C _⦋0⦌, IsIso (toKanHomotopyCategory.map (ambientCorepresentingMap F x s)) := by
  let p := (ambientClassifierPullback F).hom
  have hp := leftFibrations_ambientClassifierPullback F
  let j := updatedUnderPointInclusion (p := p) x
  let f := pointAction hp x
  have hj : covariantHEquivalences C j :=
    covariantHEquivalences_of_isLeftAnodyne j ((isLeftAnodyne_iff_leftAnodyneExtensions _).2
      (pointUnderInclusion_leftAnodyne _))
  have hJF := updatedUnderPointInclusion_comp hp x
  have hSource : leftFibrations (pointUnder (p.app (op ⦋0⦌) x)).hom :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  rw [isInitial_iff_covariantHEquivalences_corepresentingPoint hp x, ← hJF]
  refine (show covariantHEquivalences C (j ≫ f) ↔ covariantHEquivalences C f from
    ⟨covariantHEquivalences_of_precomp hj, covariantHEquivalences_comp hj⟩).trans ?_
  rw [covariantHEquivalences_iff_geometric_vertexFibres f hSource hp]
  have hMap (s : C _⦋0⦌) :
      simplicialGeometricWeakEquivalences ((Over.pullback (SSet.const s : Δ[0] ⟶ C)).map f).left ↔
      IsIso (toKanHomotopyCategory.map (ambientCorepresentingMap F x s)) := by
    rw [← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    change _ ↔ simplicialGeometricWeakEquivalences
      ((simplicialUndercategoryPointFiberIsoLeftMappingSpace (p.app (op ⦋0⦌) x) s).inv ≫
        ((Over.pullback (SSet.const s : Δ[0] ⟶ C)).map f).left)
    rw [simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact ⟨fun h s ↦ (hMap s).1 (h (SSet.const s)), fun h s ↦ by
    rw [show s = SSet.const (SSet.yonedaEquiv s) by
      apply SSet.yonedaEquiv.injective
      exact (SSet.yonedaEquiv_const _).symm]
    exact (hMap _).2 (h _)⟩

end
end HigherToposTheory.PresentableCorepresentability
