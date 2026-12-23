module

public import HigherToposTheory.Chapter3.MarkedPresheafProjectiveModel
import all HigherToposTheory.Chapter3.MarkedEvaluationFree
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}}

local instance : HasColimitsOfShape (Discrete B) (MarkedSimplicialPresheafDiagram B) :=
  hasColimitsOfShape_of_markedValues

local instance (n : ℕ) :
    HasColimitsOfShape (Discrete (Fin (n + 1) → B)) (MarkedSimplicialPresheafDiagram B) :=
  hasColimitsOfShape_of_markedValues

variable (F : MarkedSimplicialPresheafDiagram B)

/-- A chain in the actual label category, in the direction of the original
contravariant action, supplies the marked parameter for a bar summand. -/
@[expose] def markedBarChain (n : ℕ) : (Fin (n + 1) → B) → MarkedSSet.{u} :=
  Nat.rec (motive := fun m ↦ (Fin (m + 1) → B) → MarkedSSet.{u})
    (fun b ↦ F.value (b 0))
    (fun _ chain b ↦ MarkedSSet.sharp.obj (b 0 ⟶[SSet.{u}] b 1) ⊗
      chain (fun j ↦ b j.succ)) n

/-- Each proposed degree of the projective bar resolution is a coproduct
of the original free marked diagrams on the sharp chains of labels. -/
def markedBarDegree (n : ℕ) : MarkedSimplicialPresheafDiagram B :=
  ∐ fun b : Fin (n + 1) → B ↦ (freeMarkedEvaluation (b 0)).obj (markedBarChain F n b)

private def freeInitialLift (M : MarkedSSet.{u}) (b : B)
    {X Y : MarkedSimplicialPresheafDiagram B} (p : X ⟶ Y)
    (hp : projectiveTrivialFibrations B p)
    (f : (freeMarkedEvaluation b).obj M ⟶ Y) :
    { h : (freeMarkedEvaluation b).obj M ⟶ X // h ≫ p = f } := by
  let A := freeMarkedEvaluationAdjunction b
  let T := evaluate b
  let f₀ := A.homEquiv M Y f
  let h₀ := MarkedSSet.isInitialFlatBoundaryZero
  have hs : CommSq (h₀.to (T.obj X)) (h₀.to M) (T.map p) f₀ :=
    ⟨h₀.hom_ext _ _⟩
  let : HasLiftingProperty (h₀.to M) (T.map p) :=
    hp b (h₀.to M) (MarkedSSet.cofibrations_isInitialFlatBoundaryZero_to M)
  let a := hs.lift
  refine ⟨(A.homEquiv M X).symm a, (A.homEquiv M Y).injective ?_⟩
  rw [A.homEquiv_naturality_right, Equiv.apply_symm_apply]
  exact hs.fac_right

/-- Degreewise projective cofibrancy holds for the original marked
cofibration class, independently of any functorial replacement choice. -/
theorem projectiveCofibrations_markedBarDegree (n : ℕ)
    (Z : MarkedSimplicialPresheafDiagram B) (hZ : IsInitial Z) :
    projectiveCofibrations B (hZ.to (markedBarDegree F n)) := by
  intro X Y p hp
  refine ⟨fun {a f} _ ↦ ?_⟩
  let E (b : Fin (n + 1) → B) := (freeMarkedEvaluation (b 0)).obj (markedBarChain F n b)
  let e (b : Fin (n + 1) → B) := freeInitialLift (markedBarChain F n b) (b 0) p hp (Sigma.ι E b ≫ f)
  refine ⟨⟨Sigma.desc (fun b ↦ (e b).val), hZ.hom_ext _ _, ?_⟩⟩
  apply Sigma.hom_ext
  intro b
  rw [Sigma.ι_comp_desc_assoc]
  exact (e b).property

private def barDegreeZeroSummand (b : Fin 1 → B) :
    (freeMarkedEvaluation (b 0)).obj (markedBarChain F 0 b) ⟶ F := by
  exact (freeMarkedEvaluationAdjunction (b 0)).counit.app F

/-- The degree-zero augmentation is induced by the actual free-evaluation counits. -/
def markedBarAugmentationZero : markedBarDegree F 0 ⟶ F :=
  Sigma.desc (barDegreeZeroSummand F)

/-- The augmentation has a section at each original marked value, obtained by
inserting the identity at that label. -/
theorem markedBarAugmentationZero_component_split (b : B) :
    ∃ s : F.value b ⟶ (markedBarDegree F 0).value b,
      s ≫ component (markedBarAugmentationZero F) b = 𝟙 (F.value b) := by
  let H := evaluate b
  let A := freeMarkedEvaluationAdjunction b
  let c : Fin 1 → B := fun _ ↦ b
  let E (c : Fin 1 → B) := (freeMarkedEvaluation (c 0)).obj (markedBarChain F 0 c)
  let ι := Sigma.ι E c
  let s := A.unit.app (H.obj F) ≫ H.map ι
  refine ⟨s, ?_⟩
  change s ≫ H.map (markedBarAugmentationZero F) = 𝟙 (H.obj F)
  have h : ι ≫ markedBarAugmentationZero F = A.counit.app F := Sigma.ι_comp_desc (barDegreeZeroSummand F) c
  change (A.unit.app (H.obj F) ≫ H.map ι) ≫ H.map (markedBarAugmentationZero F) = 𝟙 (H.obj F)
  rw [Category.assoc, ← H.map_comp, h]
  exact A.right_triangle_components F

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
