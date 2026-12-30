module

public import HigherToposTheory.Chapter3.MarkedSequentialRestrictedLimitGluing
public import HigherToposTheory.Chapter3.MarkedSequentialRestrictionTailComparison
public import HigherToposTheory.Chapter3.MarkedSharpRestrictionFullyFaithful
import all HigherToposTheory.Chapter3.MarkedSharpRestrictionFullyFaithful
import all HigherToposTheory.Chapter3.MarkedSequentialRestrictionTower
import all HigherToposTheory.Chapter3.MarkedSequentialRestrictionTailComparison
import all HigherToposTheory.Chapter3.MarkedSequentialRestrictedLimitGluing
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

local notation "Dg" => MarkedSimplicialPresheafDiagram

local instance (B : SmallSimplicialCategory.{u}) : HasLimitsOfShape ℕᵒᵖ (Dg B) :=
  hasLimitsOfShape_of_markedValues

variable (E : ℕ ⥤ SmallSimplicialCategory.{u}) (F : ∀ n, Dg (E.obj n))
  (p : ∀ n, (restrict (sequentialLabelMap E n)).obj (F (n + 1)) ⟶ F n)

private theorem sequentialTailLabelMap_zero (n : ℕ) :
    sequentialTailLabelMap E n 0 = 𝟙 (E.obj n) := by
  change E.map _ = _
  rw [show (homOfLE (Nat.le_add_right n 0) : n ⟶ n) = 𝟙 n from Subsingleton.elim _ _, E.map_id]

private theorem restriction_map_along_identity {A : SmallSimplicialCategory.{u}}
    {u : A ⟶ A} (h : u = 𝟙 A) {X Y : Dg A} (f : X ⟶ Y) :
    (restrict u).map f ≫ eqToHom ((congrArg (fun j ↦ (restrict j).obj Y) h).trans (restrict_obj_id_eq Y)) =
      eqToHom ((congrArg (fun j ↦ (restrict j).obj X) h).trans (restrict_obj_id_eq X)) ≫ f := by
  subst u
  exact (markedRestrictIdentityIso A).hom.naturality f

private def sequentialRestrictedLimitProjection (n : ℕ) :
    limit (sequentialRestrictionTower E F p n) ⟶ F n :=
  limit.π (sequentialRestrictionTower E F p n) (op 0) ≫ eqToHom (sequentialRestrictionValue_zero E F n)

private theorem sequentialRestrictedLimitProjection_trivial (n : ℕ)
    [ModelCategory (Dg (E.obj n))]
    (hT : trivialFibrations (Dg (E.obj n)) = projectiveTrivialFibrations (E.obj n))
    (hp : ∀ k, projectiveTrivialFibrations (E.obj k) (p k)) :
    projectiveTrivialFibrations (E.obj n) (sequentialRestrictedLimitProjection E F p n) := by
  let T := sequentialRestrictionTower E F p n
  have h (k : ℕ) : trivialFibrations (Dg (E.obj n)) (sequentialPredecessorMap T k) := by
    change trivialFibrations (Dg (E.obj n))
      ((Functor.ofOpSequence (sequentialRestrictionMap E F p n)).map (homOfLE (Nat.le_succ k)).op)
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact sequentialRestrictionMap_trivialFibration E F p n hT hp k
  exact hT ▸ (trivialFibrations (Dg (E.obj n))).comp_mem _ _
    (trivialFibration_sequentialLimitProjection T h) ((trivialFibrations (Dg (E.obj n))).of_isIso _)

private theorem sequentialRestrictedLimitIso_π (n k : ℕ) :
    (sequentialRestrictedLimitIso E F p n (sequentialRestrictionTailIso E F p n)).hom ≫
        (restrict (sequentialLabelMap E n)).map (limit.π (sequentialRestrictionTower E F p (n + 1)) (op k)) =
      limit.π (sequentialRestrictionTower E F p n) (op (k + 1)) ≫
        (sequentialRestrictionTailIso E F p n).hom.app (op k) := by
  let L := sequentialRestrictionTower E F p n
  let L' := sequentialRestrictionTower E F p (n + 1)
  let R := restrict (sequentialLabelMap E n)
  let e := sequentialRestrictionTailIso E F p n
  let : R.IsRightAdjoint := (extendAdjunction (sequentialLabelMap E n)).isRightAdjoint
  change (((sequentialTailLimitIso L).hom ≫ (HasLimit.isoOfNatIso e).hom) ≫ (preservesLimitIso R L').inv) ≫
      R.map (limit.π L' (op k)) = _
  have h : (sequentialTailLimitIso L).hom ≫ limit.π (sequentialTail ⋙ L) (op k) =
      limit.π L (op (k + 1)) := limit.pre_π L sequentialTail (op k)
  rw [Category.assoc, Category.assoc, preservesLimitIso_inv_π, HasLimit.isoOfNatIso_hom_π, ← Category.assoc, h]

private theorem sequentialRestrictionMap_zero_comp (n : ℕ) :
    sequentialRestrictionMap E F p n 0 ≫ eqToHom (sequentialRestrictionValue_zero E F n) =
      (sequentialRestrictionTailIso E F p n).hom.app (op 0) ≫
        (restrict (sequentialLabelMap E n)).map (eqToHom (sequentialRestrictionValue_zero E F (n + 1))) ≫ p n := by
  let R := restrict (sequentialLabelMap E n)
  let K := sequentialRestrictionValue E F n 1
  let L := sequentialRestrictionValue E F (n + 1) 0
  let U := R.obj (F (n + 1))
  let q := p n
  let g := sequentialTailLabelMap E n 0
  let b := sequentialRestrictionValue_succ E F n 0
  let t := restrictionTailValue_eq E F n (n + (0 + 1)) ((n + 1) + 0) (by omega)
    (Nat.le_add_right n (0 + 1)) (Nat.le_add_right (n + 1) 0)
  let d := sequentialRestrictionValue_zero E F (n + 1)
  let h := sequentialTailLabelMap_zero E n
  let x : (restrict g).obj U = U :=
    (congrArg (fun j ↦ (restrict j).obj U) h).trans (restrict_obj_id_eq U)
  have hn := restriction_map_along_identity h q
  have hs : (sequentialRestrictionTailIso E F p n).hom.app (op 0) = eqToHom t := rfl
  have hxy : eqToHom b.symm ≫ eqToHom x = eqToHom t ≫ R.map (eqToHom d) := by
    rw [eqToHom_map, eqToHom_trans, eqToHom_trans]
  change (eqToHom b.symm ≫ (restrict g).map q) ≫ eqToHom (sequentialRestrictionValue_zero E F n) = _
  change (restrict g).map q ≫ eqToHom (sequentialRestrictionValue_zero E F n) = eqToHom x ≫ q at hn
  have h₁ := congrArg (eqToHom b.symm ≫ ·) hn
  have h₂ := congrArg (· ≫ q) hxy
  exact (Category.assoc _ _ _).trans (h₁.trans ((Category.assoc _ _ _).symm.trans
    (h₂.trans ((Category.assoc _ _ _).trans (congrArg (· ≫ R.map (eqToHom d) ≫ q) hs.symm)))))

/-- Zeroth projections of the exact restricted tail limits satisfy
the original projective transition equation. -/
private theorem sequentialRestrictedLimitProjection_compatible (n : ℕ) :
    (sequentialRestrictedLimitIso E F p n (sequentialRestrictionTailIso E F p n)).hom ≫
          (restrict (sequentialLabelMap E n)).map (sequentialRestrictedLimitProjection E F p (n + 1)) ≫ p n =
        sequentialRestrictedLimitProjection E F p n := by
  let T := sequentialRestrictionTower E F p n
  let T' := sequentialRestrictionTower E F p (n + 1)
  let R := restrict (sequentialLabelMap E n)
  let e := sequentialRestrictionTailIso E F p n
  let g := sequentialRestrictedLimitIso E F p n e
  let z := sequentialRestrictionValue_zero E F n
  let z' := sequentialRestrictionValue_zero E F (n + 1)
  have hπ : g.hom ≫ R.map (limit.π T' (op 0)) = limit.π T (op 1) ≫ e.hom.app (op 0) :=
    sequentialRestrictedLimitIso_π E F p n 0
  have hz := sequentialRestrictionMap_zero_comp E F p n
  have h0 : limit.π T (op 1) ≫ sequentialRestrictionMap E F p n 0 = limit.π T (op 0) := by
    let f : op (1 : ℕ) ⟶ op (0 : ℕ) := (homOfLE (Nat.le_succ 0)).op
    have hh := limit.w T f
    change limit.π T (op 1) ≫ T.map f = limit.π T (op 0) at hh
    have hm : T.map f = sequentialRestrictionMap E F p n 0 := Functor.ofOpSequence_map_homOfLE_succ _ _
    exact (congrArg (limit.π T (op 1) ≫ ·) hm.symm).trans hh
  change g.hom ≫ R.map (limit.π T' (op 0) ≫ eqToHom z') ≫ p n = limit.π T (op 0) ≫ eqToHom z
  rw [R.map_comp, Category.assoc, ← Category.assoc g.hom, hπ, Category.assoc, ← hz, ← Category.assoc, h0]

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
