module

public import HigherToposTheory.Chapter3.MarkedPresheafBarEndDegrees
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedPresheafBarEndDegrees
import all HigherToposTheory.Chapter3.MarkedEvaluationFree
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}}
  (F : MarkedSimplicialPresheafDiagram B)

local instance (n : ℕ) : HasColimitsOfShape (Discrete (Fin (n + 1) → B))
    (MarkedSimplicialPresheafDiagram B) :=
  hasColimitsOfShape_of_markedValues

private def zeroSummand (b : Fin 1 → B) :=
  (freeMarkedEvaluation (b 0)).obj (markedBarChain F 0 b)

private def lastFaceSummand (b : Fin 2 → B) :
    (freeMarkedEvaluation (b 0)).obj (markedBarChain F 1 b) ⟶ markedBarDegree F 0 :=
  (freeMarkedEvaluation (b 0)).map (F.action (b 0) (b 1)) ≫
    Sigma.ι (zeroSummand F) (fun _ ↦ b 0)

private def firstFaceSummand (b : Fin 2 → B) :
    (freeMarkedEvaluation (b 0)).obj (markedBarChain F 1 b) ⟶ markedBarDegree F 0 :=
  ((freeMarkedEvaluationAdjunction (b 0)).homEquiv _ _).symm
    (freeMarkedEvaluationValueIso (b 1) (b 0) (F.value (b 1))).inv ≫
      Sigma.ι (zeroSummand F) (fun _ ↦ b 1)

/-- The first degree-one bar face composes the representable with the new label. -/
def markedBarFirstFace : markedBarDegree F 1 ⟶ markedBarDegree F 0 :=
  Sigma.desc (firstFaceSummand F)

/-- The last degree-one bar face acts on the final marked value. -/
def markedBarLastFace : markedBarDegree F 1 ⟶ markedBarDegree F 0 :=
  Sigma.desc (lastFaceSummand F)

variable {F} {G : MarkedSimplicialPresheafDiagram B}

/-- The value component of a map out of bar degree zero. -/
def markedBarZeroFamily (f : markedBarDegree F 0 ⟶ G) (b : B) : F.value b ⟶ G.value b :=
  markedBarDegreeHomEquiv F G 0 f (fun _ ↦ b)

private theorem freeMarkedEvaluation_homEquiv_symm_component
    (b x : B) {M : MarkedSSet.{u}} (a : M ⟶ G.value b) :
    (freeMarkedEvaluationValueIso b x M).inv ≫ component
      (((freeMarkedEvaluationAdjunction b).homEquiv M G).symm a) x =
      MarkedSSet.sharp.obj (x ⟶[SSet.{u}] b) ◁ a ≫ G.action x b := by
  rw [freeMarkedEvaluationValueIso, Iso.refl_inv]
  unfold freeMarkedEvaluationAdjunction Adjunction.adjunctionOfEquivLeft
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  exact (Category.id_comp _).trans (freeLift_component a x)

private theorem markedBarFirstFace_end (f : markedBarDegree F 0 ⟶ G) (b : Fin 2 → B) :
    markedBarDegreeHomEquiv F G 1 (markedBarFirstFace F ≫ f) b =
      MarkedSSet.sharp.obj (b 0 ⟶[SSet.{u}] b 1) ◁ markedBarZeroFamily f (b 1) ≫ G.action (b 0) (b 1) := by
  let A := freeMarkedEvaluationAdjunction (b 0)
  let T := freeMarkedEvaluationAdjunction (b 1)
  let v := (freeMarkedEvaluationValueIso (b 1) (b 0) (F.value (b 1))).inv
  let ι := Sigma.ι (zeroSummand F) (fun _ ↦ b 1)
  let z := markedBarChain F 1 b
  let k : (freeMarkedEvaluation (b 1)).obj (F.value (b 1)) ⟶ G := ι ≫ f
  let s := Sigma.ι (fun c : Fin 2 → B ↦ (freeMarkedEvaluation (c 0)).obj (markedBarChain F 1 c)) b
  change A.homEquiv z G (s ≫ (markedBarFirstFace F ≫ f)) = _
  have h : s ≫ markedBarFirstFace F = (A.homEquiv _ _).symm v ≫ ι :=
    Sigma.ι_comp_desc (firstFaceSummand F) b
  rw [← Category.assoc, h, Category.assoc, A.homEquiv_naturality_right]
  let Q := (freeMarkedEvaluation (b 1)).obj (F.value (b 1))
  change A.homEquiv z Q ((A.homEquiv z Q).symm v) ≫ component k (b 0) = _
  rw [Equiv.apply_symm_apply]
  have hk : (T.homEquiv _ _).symm (markedBarZeroFamily f (b 1)) = k :=
    (T.homEquiv _ _).symm_apply_apply k
  rw [← hk]
  exact freeMarkedEvaluation_homEquiv_symm_component (b 1) (b 0) (markedBarZeroFamily f (b 1))

private theorem markedBarLastFace_end (f : markedBarDegree F 0 ⟶ G) (b : Fin 2 → B) :
    markedBarDegreeHomEquiv F G 1 (markedBarLastFace F ≫ f) b =
      F.action (b 0) (b 1) ≫ markedBarZeroFamily f (b 0) := by
  let A := freeMarkedEvaluationAdjunction (b 0)
  let ι := Sigma.ι (zeroSummand F) (fun _ ↦ b 0)
  let z := markedBarChain F 1 b
  let s := Sigma.ι (fun c : Fin 2 → B ↦ (freeMarkedEvaluation (c 0)).obj (markedBarChain F 1 c)) b
  change A.homEquiv z G (s ≫ (markedBarLastFace F ≫ f)) = _
  have h : s ≫ markedBarLastFace F = (freeMarkedEvaluation (b 0)).map (F.action (b 0) (b 1)) ≫ ι :=
    Sigma.ι_comp_desc (lastFaceSummand F) b
  rw [← Category.assoc, h, Category.assoc, A.homEquiv_naturality_left]
  rfl

/-- Equalizing the two original degree-one faces is exactly naturality of
the ordinary marked component family. -/
theorem markedBarFaces_equalized_iff (f : markedBarDegree F 0 ⟶ G) :
    markedBarLastFace F ≫ f = markedBarFirstFace F ≫ f ↔
      ∀ x y : B, F.action x y ≫ markedBarZeroFamily f x =
        MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ markedBarZeroFamily f y ≫ G.action x y := by
  constructor
  · intro h x y
    let b : Fin 2 → B := ![x, y]
    exact (markedBarLastFace_end f b).symm.trans
      ((congrArg (fun q ↦ markedBarDegreeHomEquiv F G 1 q b) h).trans (markedBarFirstFace_end f b))
  · intro w
    apply (markedBarDegreeHomEquiv F G 1).injective
    funext b
    exact (markedBarLastFace_end f b).trans
      ((w (b 0) (b 1)).trans (markedBarFirstFace_end f b).symm)

private theorem markedBarZeroFamily_injective {f g : markedBarDegree F 0 ⟶ G}
    (h : ∀ b, markedBarZeroFamily f b = markedBarZeroFamily g b) : f = g := by
  apply (markedBarDegreeHomEquiv F G 0).injective
  funext b
  have hb : (fun _ : Fin 1 ↦ b 0) = b := by
    funext j
    exact congrArg b (Subsingleton.elim 0 j)
  have k := h (b 0)
  change markedBarDegreeHomEquiv F G 0 f (fun _ ↦ b 0) =
    markedBarDegreeHomEquiv F G 0 g (fun _ ↦ b 0) at k
  exact (congrArg (fun q : Fin 1 → B ↦
    markedBarDegreeHomEquiv F G 0 f q = markedBarDegreeHomEquiv F G 0 g q) hb).mp k

private theorem markedBarZeroFamily_augmentation (f : F ⟶ G) (b : B) :
    markedBarZeroFamily (markedBarAugmentationZero F ≫ f) b = component f b := by
  let A := freeMarkedEvaluationAdjunction b
  let T := evaluate b
  let c : Fin 1 → B := fun _ ↦ b
  let ι := Sigma.ι (zeroSummand F) c
  have hι : ι ≫ markedBarAugmentationZero F = A.counit.app F :=
    Sigma.ι_comp_desc (barDegreeZeroSummand F) c
  change A.homEquiv (T.obj F) G (ι ≫ markedBarAugmentationZero F ≫ f) = T.map f
  rw [← Category.assoc, hι, A.homEquiv_naturality_right, A.homEquiv_unit]
  exact congrArg (· ≫ T.map f) (A.right_triangle_components F) |>.trans (Category.id_comp _)

private theorem markedBarAugmentation_condition (F : MarkedSimplicialPresheafDiagram B) :
    markedBarLastFace F ≫ markedBarAugmentationZero F =
      markedBarFirstFace F ≫ markedBarAugmentationZero F := by
  have h (b : B) : markedBarZeroFamily (markedBarAugmentationZero F) b = component (𝟙 F) b := by
    simpa only [Category.comp_id] using markedBarZeroFamily_augmentation (𝟙 F) b
  apply (markedBarFaces_equalized_iff _).2
  intro x y
  rw [h x, h y]
  exact marked_component_action (𝟙 F) x y

/-- The original marked diagram is the strict coequalizer of its first
two free bar degrees. Thus the corresponding equalizer is the actual
end of marked natural transformations. -/
def markedBarFirstCofork (F : MarkedSimplicialPresheafDiagram B) :
    Cofork (markedBarLastFace F) (markedBarFirstFace F) :=
  Cofork.ofπ (markedBarAugmentationZero F) (markedBarAugmentation_condition F)

/-- The strict marked natural-transformation end is recovered by the
degree-one equations on the original marked bar degrees. -/
def markedBarFirstCoforkIsColimit (F : MarkedSimplicialPresheafDiagram B) :
    IsColimit (markedBarFirstCofork F) := by
  let desc (s : Cofork (markedBarLastFace F) (markedBarFirstFace F)) : F ⟶ s.pt :=
    ofMarkedComponents (markedBarZeroFamily s.π) ((markedBarFaces_equalized_iff s.π).1 s.condition)
  have hc (s : Cofork (markedBarLastFace F) (markedBarFirstFace F)) (b : B) :
      component (desc s) b = markedBarZeroFamily s.π b := component_ofMarkedComponents _ _ b
  refine Cofork.IsColimit.mk _ desc (fun s ↦ ?_) (fun s f hf ↦ ?_)
  · change markedBarAugmentationZero F ≫ desc s = s.π
    apply markedBarZeroFamily_injective
    intro b
    exact (markedBarZeroFamily_augmentation (desc s) b).trans (hc s b)
  · change markedBarAugmentationZero F ≫ f = s.π at hf
    apply marked_component_ext
    intro b
    exact (markedBarZeroFamily_augmentation f b).symm.trans
      ((congrArg (fun h ↦ markedBarZeroFamily h b) hf).trans (hc s b).symm)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
