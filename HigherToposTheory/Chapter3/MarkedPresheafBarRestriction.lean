module

public import HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
public import HigherToposTheory.Chapter3.MarkedPresheafFullyFaithfulExtension
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance (C : SmallSimplicialCategory.{u}) (n : ℕ) :
    HasColimitsOfShape (Discrete (Fin (n + 1) → C)) (MarkedSimplicialPresheafDiagram C) :=
  hasColimitsOfShape_of_markedValues

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (F : MarkedSimplicialPresheafDiagram D)

/-- Restricting an original bar chain uses the original marked evaluation
comparison and the original maps on the sharply marked Hom factors. -/
def markedBarChainRestriction (n : ℕ) (b : Fin (n + 1) → B) :
    markedBarChain ((restrict i).obj F) n b ⟶ markedBarChain F n (i.obj ∘ b) :=
  Nat.rec (motive := fun n ↦ ∀ b : Fin (n + 1) → B,
    markedBarChain ((restrict i).obj F) n b ⟶ markedBarChain F n (i.obj ∘ b))
    (fun b ↦ (restrictionValueNatIso i (b 0)).hom.app F)
    (fun _ r b ↦ MarkedSSet.sharp.map (i.map (b 0) (b 1)) ⊗ₘ r (fun j ↦ b j.succ)) n b

private def markedBarFreeSummand (n : ℕ) (c : Fin (n + 1) → D) :
    MarkedSimplicialPresheafDiagram D :=
  (freeMarkedEvaluation (c 0)).obj (markedBarChain F n c)

private def markedBarSummandRestriction (n : ℕ) (b : Fin (n + 1) → B) :
    (freeMarkedEvaluation (b 0)).obj (markedBarChain ((restrict i).obj F) n b) ⟶
      (restrict i).obj (markedBarDegree F n) := by
  let c : Fin (n + 1) → D := i.obj ∘ b
  let A := freeMarkedEvaluationAdjunction (b 0)
  let T := freeMarkedEvaluationAdjunction (c 0)
  let e := restrictionValueNatIso i (b 0)
  let ι := Sigma.ι (markedBarFreeSummand F n) c
  exact (A.homEquiv _ _).symm (markedBarChainRestriction i F n b ≫ T.unit.app _ ≫
    (evaluate (c 0)).map ι ≫ e.inv.app (markedBarDegree F n))

/-- Comparison to the restriction of each original marked bar degree,
induced by the specified maps on its original chains. -/
def markedBarDegreeRestriction (n : ℕ) :
    markedBarDegree ((restrict i).obj F) n ⟶ (restrict i).obj (markedBarDegree F n) :=
  Sigma.desc (markedBarSummandRestriction i F n)

/-- The degree-zero comparison commutes with the original augmentation
before any identification in a model localization. -/
theorem markedBarDegreeRestriction_augmentationZero :
    markedBarDegreeRestriction i F 0 ≫ (restrict i).map (markedBarAugmentationZero F) =
      markedBarAugmentationZero ((restrict i).obj F) := by
  apply Sigma.hom_ext
  intro b
  rw [markedBarDegreeRestriction, Sigma.ι_comp_desc_assoc]
  have hr := Sigma.ι_comp_desc (barDegreeZeroSummand ((restrict i).obj F)) b
  refine Eq.trans ?_ hr.symm
  let c : Fin 1 → D := i.obj ∘ b
  let A := freeMarkedEvaluationAdjunction (b 0)
  let T := freeMarkedEvaluationAdjunction (c 0)
  let e := restrictionValueNatIso i (b 0)
  let E := evaluate (c 0)
  let ι := Sigma.ι (markedBarFreeSummand F 0) c
  let q := markedBarAugmentationZero F
  apply (A.homEquiv _ _).injective
  rw [A.homEquiv_naturality_right]
  change (A.homEquiv _ _ ((A.homEquiv _ _).symm
    (e.hom.app F ≫ T.unit.app (E.obj F) ≫ E.map ι ≫ e.inv.app (markedBarDegree F 0)))) ≫
      (evaluate (b 0)).map ((restrict i).map q) =
    A.homEquiv _ _ (A.counit.app ((restrict i).obj F))
  rw [Equiv.apply_symm_apply]
  have h : ι ≫ q = T.counit.app F := Sigma.ι_comp_desc (barDegreeZeroSummand F) c
  have hn : e.inv.app (markedBarDegree F 0) ≫ (evaluate (b 0)).map ((restrict i).map q) =
      E.map q ≫ e.inv.app F := (e.inv.naturality q).symm
  have ht : T.unit.app (E.obj F) ≫ E.map (T.counit.app F) = 𝟙 (E.obj F) :=
    T.right_triangle_components F
  simp only [Category.assoc]
  rw [hn, ← E.map_comp_assoc, h, ← Category.assoc (T.unit.app (E.obj F)), ht]
  calc
    e.hom.app F ≫ 𝟙 (E.obj F) ≫ e.inv.app F = e.hom.app F ≫ e.inv.app F :=
      congrArg (e.hom.app F ≫ ·) (Category.id_comp (e.inv.app F))
    _ = 𝟙 _ := e.hom_inv_id_app F
    _ = A.homEquiv _ _ (A.counit.app ((restrict i).obj F)) :=
      ((A.homEquiv_unit _ _ _).trans (A.right_triangle_components ((restrict i).obj F))).symm

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
