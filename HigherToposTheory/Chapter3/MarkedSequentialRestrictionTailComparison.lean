module

public import HigherToposTheory.Chapter3.MarkedSequentialRestrictedLimitGluing
public import HigherToposTheory.Chapter3.MarkedSequentialTailRestrictionSquare
import all HigherToposTheory.Chapter3.MarkedSequentialRestrictionTower
import all HigherToposTheory.Chapter3.MarkedSequentialTailLimit
import all HigherToposTheory.Chapter3.MarkedSequentialTailRestrictionSquare

public section

open CategoryTheory Limits MorphismProperty Opposite SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

local notation "Dg" => MarkedSimplicialPresheafDiagram

variable (E : ℕ ⥤ SmallSimplicialCategory.{u}) (F : ∀ n, Dg (E.obj n))
  (p : ∀ n, (restrict (sequentialLabelMap E n)).obj (F (n + 1)) ⟶ F n)

private abbrev tailLabelAt {n m : ℕ} (h : n ≤ m) : E.obj n ⟶ E.obj m := E.map (homOfLE h)

private theorem tailLabelAt_comp {n m r : ℕ} (h : n ≤ m) (h' : m ≤ r) :
    tailLabelAt E h ≫ tailLabelAt E h' = tailLabelAt E (h.trans h') := by
  change E.map _ ≫ E.map _ = E.map _
  rw [← E.map_comp]
  congr 1

private theorem restrictionTailValue_eq (n m m' : ℕ) (e : m = m')
    (h : n ≤ m) (h' : n + 1 ≤ m') :
    (restrict (tailLabelAt E h)).obj (F m) =
    (restrict (sequentialLabelMap E n)).obj ((restrict (tailLabelAt E h')).obj (F m')) := by
  subst m'
  have hh : sequentialLabelMap E n ≫ tailLabelAt E h' = tailLabelAt E h :=
    tailLabelAt_comp E (Nat.le_succ n) h'
  exact sequentialTailCompareEq (sequentialLabelMap E n) (tailLabelAt E h') (tailLabelAt E h) hh (F m)

private def restrictionTowerMapAt (n m : ℕ) (h : n ≤ m) (h₁ : n ≤ m + 1) :
    (restrict (tailLabelAt E h₁)).obj (F (m + 1)) ⟶ (restrict (tailLabelAt E h)).obj (F m) :=
  eqToHom (sequentialRestrictionStepEq (tailLabelAt E h) (tailLabelAt E h₁) (sequentialLabelMap E m)
    (tailLabelAt_comp E h (Nat.le_succ m)) (F (m + 1))).symm ≫
      (restrict (tailLabelAt E h)).map (p m)

private theorem restrictionTailValue_naturality (n m m' : ℕ) (e : m = m')
    (h : n ≤ m) (h₁ : n ≤ m + 1)
    (h' : n + 1 ≤ m') (h₁' : n + 1 ≤ m' + 1) :
    restrictionTowerMapAt E F p n m h h₁ ≫ eqToHom (restrictionTailValue_eq E F n m m' e h h') =
      eqToHom (restrictionTailValue_eq E F n (m + 1) (m' + 1) (congrArg (· + 1) e) h₁ h₁') ≫
        (restrict (sequentialLabelMap E n)).map (restrictionTowerMapAt E F p (n + 1) m' h' h₁') := by
  subst m'
  let s := sequentialLabelMap E n
  let j := sequentialLabelMap E m
  let u₀ := tailLabelAt E h'
  let v := tailLabelAt E h₁'
  let a := tailLabelAt E h
  let b := tailLabelAt E h₁
  have hu : s ≫ u₀ = a := tailLabelAt_comp E (Nat.le_succ n) h'
  have hv : s ≫ v = b := tailLabelAt_comp E (Nat.le_succ n) h₁'
  have ha : a ≫ j = b := tailLabelAt_comp E h (Nat.le_succ m)
  have hb : u₀ ≫ j = v := tailLabelAt_comp E h' (Nat.le_succ m)
  exact sequentialTailRestrictionSquare s u₀ v a b j hu hv ha hb (F m) (F (m + 1)) (p m)

private theorem sequentialRestrictionMap_eq_at (n k : ℕ) :
    sequentialRestrictionMap E F p n k =
      restrictionTowerMapAt E F p n (n + k) (Nat.le_add_right n k) (Nat.le_add_right n (k + 1)) := rfl

/-- Dropping the first object of the exact stage restriction tower
agrees naturally with restricting the next stage's exact tower. -/
def sequentialRestrictionTailIso (n : ℕ) :
    sequentialTail ⋙ sequentialRestrictionTower E F p n ≅
      sequentialRestrictionTower E F p (n + 1) ⋙ restrict (sequentialLabelMap E n) := by
  let L := sequentialTail ⋙ sequentialRestrictionTower E F p n
  let R := sequentialRestrictionTower E F p (n + 1) ⋙ restrict (sequentialLabelMap E n)
  have h (k : ℕ) : L.obj (op k) = R.obj (op k) := by
    change sequentialRestrictionValue E F n (k + 1) =
      (restrict (sequentialLabelMap E n)).obj (sequentialRestrictionValue E F (n + 1) k)
    exact restrictionTailValue_eq E F n (n + (k + 1)) ((n + 1) + k) (by omega)
      (Nat.le_add_right n (k + 1)) (Nat.le_add_right (n + 1) k)
  let a : L ⟶ R := NatTrans.ofOpSequence (fun k ↦ eqToHom (h k)) (fun k ↦ by
    have hl : L.map (homOfLE (Nat.le_add_right k 1)).op = sequentialRestrictionMap E F p n (k + 1) := by
      change (Functor.ofOpSequence (sequentialRestrictionMap E F p n)).map
        (homOfLE (Nat.le_add_right (k + 1) 1)).op = _
      rw [Functor.ofOpSequence_map_homOfLE_succ]
    have hr : R.map (homOfLE (Nat.le_add_right k 1)).op =
        (restrict (sequentialLabelMap E n)).map (sequentialRestrictionMap E F p (n + 1) k) := by
      change (restrict (sequentialLabelMap E n)).map
        ((Functor.ofOpSequence (sequentialRestrictionMap E F p (n + 1))).map
          (homOfLE (Nat.le_add_right k 1)).op) = _
      rw [Functor.ofOpSequence_map_homOfLE_succ]
    rw [hl, hr, sequentialRestrictionMap_eq_at, sequentialRestrictionMap_eq_at]
    exact restrictionTailValue_naturality E F p n (n + (k + 1)) ((n + 1) + k) (by omega)
      (Nat.le_add_right n (k + 1)) (Nat.le_add_right n (k + 1 + 1))
      (Nat.le_add_right (n + 1) k) (Nat.le_add_right (n + 1) (k + 1)))
  exact NatIso.ofComponents (fun k ↦ eqToIso (h k.unop)) (fun f ↦ a.naturality f)


end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
