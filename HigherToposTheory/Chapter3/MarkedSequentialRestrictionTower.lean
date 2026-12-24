module

public import HigherToposTheory.Chapter3.MarkedSequentialIsoColimitGluing
public import HigherToposTheory.Chapter3.MarkedSequentialLimitProjection
public import HigherToposTheory.Chapter3.MarkedPresheafPointwiseLimits
public import HigherToposTheory.Chapter3.MarkedLimits
public import Mathlib.CategoryTheory.Functor.OfSequence
import all HigherToposTheory.Chapter3.MarkedRefinedComponentCoherence

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "Dg" => MarkedSimplicialPresheafDiagram
local instance (B : SmallSimplicialCategory.{u}) : HasLimitsOfShape ℕᵒᵖ (Dg B) :=
  hasLimitsOfShape_of_markedValues

variable (E : ℕ ⥤ SmallSimplicialCategory.{u}) (F : ∀ n, Dg (E.obj n))
  (p : ∀ n, (restrict (sequentialLabelMap E n)).obj (F (n + 1)) ⟶ F n)

private abbrev sequentialTailLabelMap (n k : ℕ) : E.obj n ⟶ E.obj (n + k) :=
  E.map (homOfLE (Nat.le_add_right n k))

private theorem sequentialTailLabelMap_succ (n k : ℕ) :
    sequentialTailLabelMap E n k ≫ sequentialLabelMap E (n + k) = sequentialTailLabelMap E n (k + 1) := by
  change E.map _ ≫ E.map _ = E.map _
  rw [← E.map_comp]
  congr 1

private abbrev sequentialRestrictionValue (n k : ℕ) : Dg (E.obj n) :=
  (restrict (sequentialTailLabelMap E n k)).obj (F (n + k))

private theorem sequentialRestrictionValue_succ (n k : ℕ) :
    (restrict (sequentialTailLabelMap E n k)).obj
      ((restrict (sequentialLabelMap E (n + k))).obj (F (n + k + 1))) =
      sequentialRestrictionValue E F n (k + 1) :=
  (restrict_obj_comp_eq _ _ _).trans
    (congrArg (fun j ↦ (restrict j).obj (F (n + k + 1))) (sequentialTailLabelMap_succ E n k))

private def sequentialRestrictionMap (n k : ℕ) :
    sequentialRestrictionValue E F n (k + 1) ⟶ sequentialRestrictionValue E F n k :=
  eqToHom (sequentialRestrictionValue_succ E F n k).symm ≫
    (restrict (sequentialTailLabelMap E n k)).map (p (n + k))

/-- Restrict the actual higher marked diagrams to a fixed stage and
take the inverse tower of the actual marked successor maps. -/
def sequentialRestrictionTower (n : ℕ) : ℕᵒᵖ ⥤ Dg (E.obj n) :=
  Functor.ofOpSequence (sequentialRestrictionMap E F p n)

private theorem projectiveTrivialFibrations_restrict_actual
    {A B : SmallSimplicialCategory.{u}} (i : A ⟶ B)
    {X Y : Dg B} (f : X ⟶ Y) (hf : projectiveTrivialFibrations B f) :
    projectiveTrivialFibrations A ((restrict i).map f) := by
  intro a
  rw [component_restrict_eq]
  exact hf (i.obj a)

private theorem sequentialRestrictionMap_trivialFibration
    (n : ℕ) [ModelCategory (Dg (E.obj n))]
    (hT : trivialFibrations (Dg (E.obj n)) = projectiveTrivialFibrations (E.obj n))
    (hp : ∀ k, projectiveTrivialFibrations (E.obj k) (p k)) (k : ℕ) :
    trivialFibrations (Dg (E.obj n)) (sequentialRestrictionMap E F p n k) := by
  unfold sequentialRestrictionMap
  exact (trivialFibrations (Dg (E.obj n))).comp_mem _ _
    ((trivialFibrations (Dg (E.obj n))).of_isIso _)
    (hT.symm ▸ projectiveTrivialFibrations_restrict_actual _ _ (hp (n + k)))

private theorem sequentialRestrictionValue_zero (n : ℕ) : sequentialRestrictionValue E F n 0 = F n := by
  have h : sequentialTailLabelMap E n 0 = 𝟙 (E.obj n) := by
    change E.map _ = _
    rw [show (homOfLE (Nat.le_add_right n 0) : n ⟶ n) = 𝟙 n from Subsingleton.elim _ _, E.map_id]
  exact (congrArg (fun j ↦ (restrict j).obj (F n)) h).trans (restrict_obj_id_eq (F n))

/-- For objectwise projective trivial-fibration successors, the exact
restricted tail limit maps to the original diagram by a projective
trivial fibration. -/
theorem projectiveTrivialFibration_sequentialRestrictionLimit
    (n : ℕ) [ModelCategory (Dg (E.obj n))]
    (hT : trivialFibrations (Dg (E.obj n)) = projectiveTrivialFibrations (E.obj n))
    (hp : ∀ k, projectiveTrivialFibrations (E.obj k) (p k)) :
    ∃ f : limit (sequentialRestrictionTower E F p n) ⟶ F n,
      projectiveTrivialFibrations (E.obj n) f := by
  let T := sequentialRestrictionTower E F p n
  have h (k : ℕ) :
      trivialFibrations (Dg (E.obj n)) (sequentialPredecessorMap T k) := by
    change trivialFibrations (Dg (E.obj n))
      ((Functor.ofOpSequence (sequentialRestrictionMap E F p n)).map (homOfLE (Nat.le_succ k)).op)
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact sequentialRestrictionMap_trivialFibration E F p n hT hp k
  let f : limit T ⟶ F n := limit.π T (op 0) ≫ eqToHom (sequentialRestrictionValue_zero E F n)
  exact ⟨f, hT ▸ (trivialFibrations (Dg (E.obj n))).comp_mem _ _
    (trivialFibration_sequentialLimitProjection T h) ((trivialFibrations (Dg (E.obj n))).of_isIso _)⟩

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
