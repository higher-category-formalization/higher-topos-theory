module

public import HigherToposTheory.Chapter7.RelativeDiagramCoreRightFibrationRealization
public import HigherToposTheory.Chapter7.CompactArrowCommaClassifyingLimits
import all HigherToposTheory.Chapter7.CompactArrowCommaClassifyingLimits
import LeanFormalizations.Quasicategories.FibrationDuality

/-! The relative cores of a right fibration yield actual covariant homotopy pullback
cones for the original degree maps on the opposite site. -/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {T Q B : SSet.{u}} {g : T ⟶ Q} {q : Q ⟶ B}

/-- On taking opposites, the actual right-anodyne restriction square of relative
cores gives the original covariant classifying-limit input. -/
theorem isCovariantHomotopyLimit_op_relativeDiagramCoresRightFibrationMap_of_rightAnodyne
    (hg : rightFibrations g) (hq : IsCartesianFibration q) (hT : IsCartesianFibration (g ≫ q))
    {K L : SSet.{u}} {a : K ⟶ L} (ha : rightAnodyneExtensions a) :
    let η := relativeDiagramCoresRightFibrationMap hg hq hT
    let sq := (CommSq.mk (η.naturality a.op)).map (overOpFunctor B)
    let e : WalkingCospan ≌ AsSmall.{u} WalkingCospan := AsSmall.equiv
    IsCovariantHomotopyLimit ((PullbackCone.mk _ _ sq.w).whisker e.inverse) := by
  intro η sq e
  obtain ⟨M, _, hW, hF⟩ := exists_contravariantModelCategory B
  let : ModelCategory (Over B) := M
  obtain ⟨M', _, _, hCo, hWo, hFo, _, _⟩ := exists_covariantModelCategory B.op
  let : ModelCategory (Over B.op) := M'
  have hs : IsHomotopyPullback sq := isHomotopyPullback_map_overOp _ hW hF hWo hFo
    (isHomotopyPullback_relativeDiagramCoresRightFibrationMap_of_rightAnodyne hg hq hT ha hW hF)
  let c := PullbackCone.mk _ _ sq.w
  exact (isCovariantHomotopyLimit_iff_isHomotopyLimit hCo hWo (c.whisker e.inverse)).2
    ((isHomotopyLimit_cospan_of_isHomotopyPullback sq hs).whiskerEquivalence e.symm)

/-- The same original comparison cospan and apex have left-fibration values over
the opposite site, so they can be used directly as a classifying cone. -/
theorem leftFibrations_op_relativeDiagramCoresRightFibrationMap_values
    (hg : rightFibrations g) (hq : IsCartesianFibration q) (hT : IsCartesianFibration (g ≫ q))
    {K L : SSet.{u}} (a : K ⟶ L) :
    let η := relativeDiagramCoresRightFibrationMap hg hq hT
    let sq := (CommSq.mk (η.naturality a.op)).map (overOpFunctor B)
    let e : WalkingCospan ≌ AsSmall.{u} WalkingCospan := AsSmall.equiv
    let F := cospan ((overOpFunctor B).map (η.app (op K)))
      ((overOpFunctor B).map ((relativeDiagramCores hq).map a.op))
    let c := (PullbackCone.mk _ _ sq.w).whisker e.inverse
    (∀ d, leftFibrations ((e.inverse ⋙ F).obj d).hom) ∧ leftFibrations c.pt.hom := by
  intro η sq e F c
  have hQ (J : SSet.{u}) : leftFibrations
      (((relativeDiagramCores hq ⋙ overOpFunctor B).obj (op J)).hom) :=
    (rightFibrations_iff_op_leftFibrations _).1 ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_relativeDiagramCoreBase hq J))
  have hT' (J : SSet.{u}) : leftFibrations
      (((relativeDiagramCores hT ⋙ overOpFunctor B).obj (op J)).hom) :=
    (rightFibrations_iff_op_leftFibrations _).1 ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_relativeDiagramCoreBase hT J))
  refine ⟨fun d ↦ ?_, hT' L⟩
  change leftFibrations (F.obj (e.inverse.obj d)).hom
  cases e.inverse.obj d with
  | none => exact hQ K
  | some i =>
      cases i with
      | left => exact hT' K
      | right => exact hQ L

set_option backward.isDefEq.respectTransparency false in
/-- The actual right-fibration comparison square yields one limiting classifying cone.
Its three original vertices and its original apex retain their covariant classifiers. -/
theorem exists_classifyingCone_op_relativeDiagramCoresRightFibrationMap_of_rightAnodyne
    (hg : rightFibrations g) (hq : IsCartesianFibration q) (hT : IsCartesianFibration (g ≫ q))
    {K L : SSet.{u}} {a : K ⟶ L} (ha : rightAnodyneExtensions a) :
    let η := relativeDiagramCoresRightFibrationMap hg hq hT
    let sq := (CommSq.mk (η.naturality a.op)).map (overOpFunctor B)
    let e : WalkingCospan ≌ AsSmall.{u} WalkingCospan := AsSmall.equiv
    let c := (PullbackCone.mk _ _ sq.w).whisker e.inverse
    let F := e.inverse ⋙ cospan ((overOpFunctor B).map (η.app (op K)))
      ((overOpFunctor B).map ((relativeDiagramCores hq).map a.op))
    let U := SSet.uliftFunctor.{u + 1, u}
    let H := U.obj (nerve (AsSmall.{u} WalkingCospan))
    ∃ d : simplicialLeftCone H ⟶ (ihom (U.obj B.op)).obj spaces.{u},
      IsLimitDiagram d ∧
      (∀ j : AsSmall.{u} WalkingCospan,
        LeftFibrationCovariantZigzag (Over.mk (U.map (F.obj j).hom))
          (Over.mk (pullback.snd pointedSpacesProjection ((functionSpaceVertexEquiv _ spaces.{u}).symm
            ((simplicialLeftConeDiagram.app H ≫ d).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm j))))))) ∧
      LeftFibrationCovariantZigzag (Over.mk (U.map c.pt.hom))
        (Over.mk (pullback.snd pointedSpacesProjection ((functionSpaceVertexEquiv _ spaces.{u}).symm
          (d.app (op ⦋0⦌) (simplicialLeftConeVertex H))))) := by
  intro η sq e c F U H
  obtain ⟨hV, hA⟩ := leftFibrations_op_relativeDiagramCoresRightFibrationMap_values hg hq hT a
  obtain ⟨G, _, _, _, hD, hBase, hApex⟩ := exists_classifyingCone_of_isCovariantHomotopyLimit
    (isCovariantHomotopyLimit_op_relativeDiagramCoresRightFibrationMap_of_rightAnodyne hg hq hT ha) hV hA
  let ι : AsSmall.{u} WalkingCospan ⥤ WithInitial (AsSmall.{u} WalkingCospan) := WithInitial.incl
  let Φ := ι.ran.obj G
  let d := relativeNerveClassifiedCone (ι := ι) WithInitial.starInitial Φ
  refine ⟨d, hD, fun j ↦ ?_, ?_⟩
  · dsimp only [d, U, H]
    rw [relativeNerveClassifiedCone_base (ι := ι) WithInitial.starInitial Φ j]
    exact hBase j
  · dsimp only [d, U, H]
    rw [relativeNerveClassifiedCone_apex (ι := ι) WithInitial.starInitial Φ]
    exact hApex

end
end HigherToposTheory
