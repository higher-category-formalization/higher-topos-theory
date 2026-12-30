module

import HigherToposTheory.Chapter1.DiscreteSimplicialCategory
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter5.EnrichedNerveAdjunction
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.AmbientPointClassifier
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.OriginalReflection
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.PointValueModels
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.SmallKanValue
import HigherToposTheory.Chapter5.PresentableAdjointFunctor
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import Mathlib.CategoryTheory.Category.GaloisConnection

/-!
The diagonal from the walking arrow to its square moves the nondegenerate
edge and has both coherent adjoints. Minimum is right adjoint to the diagonal,
and maximum is left adjoint to it.
-/

open CategoryTheory EnrichedCategory HigherToposTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff uliftStdIso)
open HigherToposTheory.PresentableAdjointFunctor
open scoped Simplicial

noncomputable section

private abbrev enriched (A : Type) [Category A] :=
  discreteSimplicialCategory (Cat.of A)

private abbrev liftFunctor {A B : Type} [Category A] [Category B] (F : A ⥤ B) :
    enriched A ⟶ enriched B :=
  discreteSimplicialMap (Cat.Hom.ofFunctor F)

private local instance degreeHomSubsingleton {A : Type} [Preorder A] (a b : enriched A)
    (n : SimplexCategoryᵒᵖ) : Subsingleton ((a ⟶[SSet.{0}] b).obj n) :=
  inferInstanceAs (Subsingleton ((show A from a) ⟶ (show A from b)))

private theorem locallyKan {A : Type} [Preorder A] (a b : enriched A) :
    (a ⟶[SSet.{0}] b).KanComplex :=
  kanComplex_const ((show A from a) ⟶ (show A from b))

set_option backward.isDefEq.respectTransparency false in
private def enrichAdjunction {A B : Type} [Preorder A] [Preorder B] {F : A ⥤ B} {G : B ⥤ A}
    (h : F ⊣ G) : SimplicialEnrichedAdjunction (liftFunctor F) (liftFunctor G) := by
  let H (a : enriched A) (b : enriched B) :
      (a ⟶[SSet.{0}] (liftFunctor G).obj b) ≅ ((liftFunctor F).obj a ⟶[SSet.{0}] b) :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso (h.homEquiv a b).symm) (by
      intro i j v
      apply ConcreteCategory.hom_ext
      exact fun _ ↦ Subsingleton.elim _ _)
  refine SimplicialEnrichedAdjunction.ofHomIso H ?_ ?_
  · intro a b d
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    exact fun _ ↦ Subsingleton.elim _ _
  · intro c a b
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    exact fun _ ↦ Subsingleton.elim _ _

local instance : Category (Fin 2 × Fin 2) := Preorder.smallCategory _

private def diagonal (x : Fin 2) : Fin 2 × Fin 2 := (x, x)
private def meet (y : Fin 2 × Fin 2) : Fin 2 := min y.1 y.2
private def join (y : Fin 2 × Fin 2) : Fin 2 := max y.1 y.2

private theorem gcMeet : GaloisConnection diagonal meet :=
  fun _ _ ↦ le_min_iff.symm

private theorem gcJoin : GaloisConnection join diagonal :=
  fun _ _ ↦ max_le_iff

private abbrev F := liftFunctor gcMeet.monotone_l.functor
private abbrev R := liftFunctor gcMeet.monotone_u.functor
private abbrev L := liftFunctor gcJoin.monotone_l.functor

private abbrev A := simplicialNerveFunctor.obj (enriched (Fin 2))
private abbrev B := simplicialNerveFunctor.obj (enriched (Fin 2 × Fin 2))

private abbrev f : A ⟶ B := simplicialNerveFunctor.map F
private abbrev r : B ⟶ A := simplicialNerveFunctor.map R

private theorem diagonalLeft : IsQuasicategoryLeftAdjoint f r :=
  isQuasicategoryLeftAdjoint_coherentNerve (enrichAdjunction gcMeet.adjunction) locallyKan locallyKan

private theorem diagonalRight : IsQuasicategoryLeftAdjoint (simplicialNerveFunctor.map L) f :=
  isQuasicategoryLeftAdjoint_coherentNerve (enrichAdjunction gcJoin.adjunction) locallyKan locallyKan

private abbrev start : enriched (Fin 2) := (0 : Fin 2)
private abbrev finish : enriched (Fin 2) := (1 : Fin 2)

private def step : CoherentNerveEdge start finish :=
  (coherentNerveEdgeEquiv start finish).symm (by
    change (0 : Fin 2) ⟶ 1
    exact homOfLE (by decide))

-- The original diagram maps the edge to one with distinct endpoints.
example : F.obj start ≠ F.obj finish := by
  change ((0 : Fin 2), (0 : Fin 2)) ≠ ((1 : Fin 2), (1 : Fin 2))
  decide

example :
    coherentNerveEdgeEquiv (F.obj start) (F.obj finish) (step.map F) =
      (show (F.obj start ⟶[SSet.{0}] F.obj finish) _⦋0⦌ from by
        change ((0 : Fin 2), (0 : Fin 2)) ⟶ ((1 : Fin 2), (1 : Fin 2))
        exact homOfLE (by decide)) :=
  Subsingleton.elim _ _

-- Obtain both interval witnesses from the point-slice criteria for this same diagonal.
example :
    (∃ G : B ⟶ A, ∃ M : QuasicategoryAdjunction A B,
      M.toIntervalCorrespondence.IsAssociatedLeft f ∧ M.toIntervalCorrespondence.IsAssociatedRight G) ∧
    (∃ G : B ⟶ A, ∃ M : QuasicategoryAdjunction B A,
      M.toIntervalCorrespondence.IsAssociatedLeft G ∧ M.toIntervalCorrespondence.IsAssociatedRight f) := by
  let M := coherentNerveAdjunction (enrichAdjunction gcMeet.adjunction) locallyKan locallyKan
  let : A.Quasicategory := M.sourceQuasicategory
  let : B.Quasicategory := M.targetQuasicategory
  have h₁ := exists_rightAdjoint_iff_pointOvercategory_final f
  have h₂ := exists_leftAdjoint_iff_pointUndercategory_initial f
  obtain ⟨G, M, hF, hG⟩ := h₁.2 (h₁.1 ⟨r, diagonalLeft⟩)
  obtain ⟨H, N, hH, hF'⟩ := h₂.2 (h₂.1 ⟨_, diagonalRight⟩)
  exact ⟨⟨G, M, hF, hG⟩, ⟨H, N, hH, hF'⟩⟩

example : PresheafAmbient.PreservesSmallColimits.{0} f ∧ PreservesSmallLimits.{0} f :=
  ⟨preservesSmallColimits_of_isQuasicategoryLeftAdjoint diagonalLeft, PreservesSmallLimits.of_isQuasicategoryLeftAdjoint diagonalRight⟩


private abbrev U := SSet.uliftFunctor.{1,0}
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

/-- Use the checkpoint's diagonal and its moving edge. The comparison is
over the entire diagonal, and reindexing commutes with the whole edge. -/
example :
    let d := U.map f
    let e := (uliftStdIso.{0,1} ⦋1⦌).inv ≫ U.map step.val
    let y := (ULift.up ((coherentNerveVertexEquiv _).symm (F.obj start)) : (U.obj B) _⦋0⦌)
    let p := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ U.obj B)
    let π := SSet.opFunctor.map pointedSpacesProjection.{0}
    ∃ a : (U.obj B).op ⟶ spaces.{0},
      (e ≫ d) ≫ pointRightLabel a = e ≫ pointRightLabel (SSet.opFunctor.map d ≫ a) ∧
        ∃ m : Over.mk (pullback.snd p d) ⟶
          Over.mk (pullback.snd π (d ≫ pointRightLabel a)),
          SimplicialMap.IsCategoricalEquivalence m.left := by
  let M := coherentNerveAdjunction (enrichAdjunction gcMeet.adjunction) locallyKan locallyKan
  let : (U.obj A).Quasicategory := (quasicategory_ulift_iff _).2 M.sourceQuasicategory
  let : (U.obj B).Quasicategory := (quasicategory_ulift_iff _).2 M.targetQuasicategory
  let d := U.map f
  let e := (uliftStdIso.{0,1} ⦋1⦌).inv ≫ U.map step.val
  let y := (ULift.up ((coherentNerveVertexEquiv _).symm (F.obj start)) : (U.obj B) _⦋0⦌)
  have hB : FunctorToTypes.Small.{0} (U.obj B) := fun _ ↦
    small_of_injective ULift.down_injective
  have h (w : (ClassifierBaseLift.obj (U.obj B).op) _⦋0⦌) :
      essentialImageProperty spacesValueUniverseLift.{0}
        (SSet.HomotopyCategory.mk ((printedCovariantYonedaRestriction (SSet.opObjEquiv.symm y :
          (U.obj B).op _⦋0⦌)).app (op ⦋0⦌) w)) := by
    let x := SSet.opObjEquiv w.down
    have hx : IsEssentiallySmallSpace.{0} (HigherToposTheory.rightMappingSpace x y) :=
      ⟨_, smallRightMappingSpace hB x y, kanComplex_simplicialOvercategoryFiber _ _, 𝟙 _,
        simplicialGeometricWeakEquivalences.id_mem _⟩
    have hw : (ULift.up (SSet.opObjEquiv.symm x) :
        (ClassifierBaseLift.obj (U.obj B).op) _⦋0⦌) = w :=
      ULift.down_injective (Equiv.symm_apply_apply _ _)
    simpa only [hw] using essentialImage_smallKanValue _ (pointOver_label_value_essentiallySmall y x hx)
  obtain ⟨a, ha⟩ := exists_small_label_of_essentialImage _ h
  refine ⟨a, ?_, pulledPointOverComparison d y a ha
    (fun g hg ↦ original_classifier_reflection.{1,2} g hg)⟩
  exact (Category.assoc e d _).trans (congrArg (e ≫ ·) (pointRightLabel_comp d a).symm)

-- The two criteria at smallness universe 0 with ambient simplicial sets in universe 2.
example {C D : SSet.{2}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (hC : IsPresentableQuasicategory.{0,2} C) (hD : IsPresentableQuasicategory.{0,2} D) :
    ((∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint F G) ↔ PresheafAmbient.PreservesSmallColimits.{0} F) ∧
      ((∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint G F) ↔
        (∃ κ : Cardinal.{0}, IsSmallKappaContinuous.{2,0,0} F κ) ∧ PreservesSmallLimits.{0} F) :=
  ⟨exists_rightAdjoint_iff_preservesSmallColimits_inAmbient.{0,2} F hC hD,
    exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{0,2} F hC hD⟩

end
