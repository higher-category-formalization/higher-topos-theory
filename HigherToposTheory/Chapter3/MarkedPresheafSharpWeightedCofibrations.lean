module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpWeightedRelativePartial
import all HigherToposTheory.Chapter3.MarkedPresheafSharpWeightedRelativePartial
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCofibrancy

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {D : SmallSimplicialCategory.{u}}

variable {Z W : SemiSimplexCategoryᵒᵖ ⥤ MarkedSimplicialPresheafDiagram D} (j : Z ⟶ W)
  (U : SharpWeightedRealization Z) (V : SharpWeightedRealization W) (r : U.pt ⟶ V.pt)
  (hr : ∀ q, U.ι q ≫ r = sharpFatRelabel j q q ≫ V.ι q)
  (hj : ∀ q, projectiveCofibrations D (j.app (op q)))
  {X Y : MarkedSimplicialPresheafDiagram D} (π : X ⟶ Y) (hπ : projectiveTrivialFibrations D π)
  {a : U.pt ⟶ X} {b : V.pt ⟶ Y} (w : CommSq a r π b)

private abbrev relativeSource (U : SharpWeightedRealization Z) (a : U.pt ⟶ X)
    (q : SemiSimplexCategory) := U.ι q ≫ a

private abbrev relativePartial (n : ℕ) := SharpWeightedRelativePartialLift j π V (relativeSource U a) b n

private theorem relativeSource_wedge {p q : SemiSimplexCategory} (k : p ⟶ q) :
    sharpFatHorizontal Z k p ≫ relativeSource U a p =
      sharpFatWeightMap Z k q ≫ relativeSource U a q := by
  rw [relativeSource, relativeSource, ← Category.assoc, ← Category.assoc, U.wedge]

include hr w in
private theorem relativeSource_target (q : SemiSimplexCategory) :
    relativeSource U a q ≫ π = sharpFatRelabel j q q ≫ V.ι q ≫ b := by
  rw [relativeSource, Category.assoc, w.w, ← Category.assoc, hr q, Category.assoc]

private def nextRelativeCell {n : ℕ} (P : relativePartial j U V π (a := a) (b := b) n)
    {q : SemiSimplexCategory} (hq : q.len = n) :=
  sharpWeightedRelativeNextCell j π V (relativeSource U a) b P hq (hj q) hπ
    (fun {_ _} k ↦ relativeSource_wedge U (a := a) k) (relativeSource_target j U V r hr π w q)

private def extendedRelativeCell {n : ℕ} (P : relativePartial j U V π (a := a) (b := b) n)
    (q : SemiSimplexCategory) (hq : q.len < n + 1) : sharpFatScalarCell W q q ⟶ X :=
  if h : q.len < n then P.cell q h
  else (nextRelativeCell j U V r hr hj π hπ w P
    (Nat.le_antisymm (Nat.le_of_lt_succ hq) (Nat.le_of_not_gt h))).val

private theorem extendedRelativeCell_lt {n : ℕ} (P : relativePartial j U V π (a := a) (b := b) n)
    (q : SemiSimplexCategory) (hq : q.len < n) :
    extendedRelativeCell j U V r hr hj π hπ w P q (Nat.lt_succ_of_lt hq) = P.cell q hq :=
  dite_eq_left hq

private theorem extendedRelativeCell_eq {n : ℕ} (P : relativePartial j U V π (a := a) (b := b) n)
    (q : SemiSimplexCategory) (hq : q.len = n) :
    extendedRelativeCell j U V r hr hj π hπ w P q (by omega) =
      (nextRelativeCell j U V r hr hj π hπ w P hq).val :=
  dite_eq_right (by omega)

private def extendPartial {n : ℕ} (P : relativePartial j U V π (a := a) (b := b) n) :
    relativePartial j U V π (a := a) (b := b) (n + 1) where
  cell := extendedRelativeCell j U V r hr hj π hπ w P
  condition {p q} k hp hq := by
    by_cases h : q.len < n
    · have h' : p.len < n := (fatBarFace_len_le k).trans_lt h
      rw [extendedRelativeCell_lt j U V r hr hj π hπ w P _ h',
        extendedRelativeCell_lt j U V r hr hj π hπ w P _ h]
      exact P.condition k h' h
    · have hqn : q.len = n := by omega
      rcases (fatBarFace_len_le k).lt_or_eq with h' | he
      · have hpn : p.len < n := by omega
        rw [extendedRelativeCell_lt j U V r hr hj π hπ w P _ hpn,
          extendedRelativeCell_eq j U V r hr hj π hπ w P _ hqn]
        let c := nextRelativeCell j U V r hr hj π hπ w P hqn
        change sharpFatHorizontal W k p ≫ P.cell p hpn = sharpFatWeightMap W k q ≫ c.val
        rw [← boundaryFaceMap_inclusion W k h', Category.assoc, c.property.2.1,
          sharpWeightedBoundaryLift_face]
      · have e : p = q := SemiSimplexCategory.ext he
        subst p
        have hk : k = 𝟙 q := fatBarFace_endomorphism_id k
        rw [hk, sharpFatHorizontal_id, sharpFatWeightMap_id]
  source q hq := by
    by_cases h : q.len < n
    · rw [extendedRelativeCell_lt j U V r hr hj π hπ w P _ h]
      exact P.source q h
    · have hqn : q.len = n := by omega
      rw [extendedRelativeCell_eq j U V r hr hj π hπ w P _ hqn]
      exact (nextRelativeCell j U V r hr hj π hπ w P hqn).property.1
  target q hq := by
    by_cases h : q.len < n
    · rw [extendedRelativeCell_lt j U V r hr hj π hπ w P _ h]
      exact P.target q h
    · have hqn : q.len = n := by omega
      rw [extendedRelativeCell_eq j U V r hr hj π hπ w P _ hqn]
      exact (nextRelativeCell j U V r hr hj π hπ w P hqn).property.2.2

private def emptyPartial : relativePartial j U V π (a := a) (b := b) 0 where
  cell _ h := (Nat.not_lt_zero _ h).elim
  condition _ h _ := (Nat.not_lt_zero _ h).elim
  source _ h := (Nat.not_lt_zero _ h).elim
  target _ h := (Nat.not_lt_zero _ h).elim

private def relativeLiftTower (n : ℕ) : relativePartial j U V π (a := a) (b := b) n :=
  Nat.rec (motive := relativePartial j U V π (a := a) (b := b)) (emptyPartial j U V π)
    (fun _ P ↦ extendPartial j U V r hr hj π hπ w P) n

private theorem relativeLiftTower_stable {m n : ℕ} (h : m ≤ n)
    (q : SemiSimplexCategory) (hq : q.len < m) :
    (relativeLiftTower j U V r hr hj π hπ w n).cell q (hq.trans_le h) =
      (relativeLiftTower j U V r hr hj π hπ w m).cell q hq := by
  induction h with
  | refl => rfl
  | step h ih =>
    exact (extendedRelativeCell_lt j U V r hr hj π hπ w _ q (hq.trans_le h)).trans ih

private def relativeLiftFamily (q : SemiSimplexCategory) : sharpFatScalarCell W q q ⟶ X :=
  (relativeLiftTower j U V r hr hj π hπ w (q.len + 1)).cell q (Nat.lt_succ_self _)

private theorem relativeLiftFamily_wedge {p q : SemiSimplexCategory} (k : p ⟶ q) :
    sharpFatHorizontal W k p ≫ relativeLiftFamily j U V r hr hj π hπ w p =
      sharpFatWeightMap W k q ≫ relativeLiftFamily j U V r hr hj π hπ w q := by
  unfold relativeLiftFamily
  rw [← relativeLiftTower_stable j U V r hr hj π hπ w
    (Nat.succ_le_succ (fatBarFace_len_le k)) p (Nat.lt_succ_self _)]
  exact (relativeLiftTower j U V r hr hj π hπ w (q.len + 1)).condition k
    ((fatBarFace_len_le k).trans_lt (Nat.lt_succ_self _)) (Nat.lt_succ_self _)

include hr hj in
/-- A projective cofibration in each horizontal semisimplicial degree
induces a projective cofibration of sharply weighted fat realizations. -/
theorem projectiveCofibrations_sharpWeightedRealization : projectiveCofibrations D r := by
  intro X Y π hπ
  refine ⟨fun {a b} w ↦ ?_⟩
  let c := relativeLiftFamily j U V r hr hj π hπ w
  have hc : ∀ ⦃p q : SemiSimplexCategory⦄ (k : p ⟶ q),
      sharpFatHorizontal W k p ≫ c p = sharpFatWeightMap W k q ≫ c q :=
    fun {_ _} k ↦ relativeLiftFamily_wedge j U V r hr hj π hπ w k
  let d := V.desc c hc
  refine ⟨⟨d, U.hom_ext (fun q ↦ ?_), V.hom_ext (fun q ↦ ?_)⟩⟩
  · change U.ι q ≫ r ≫ d = relativeSource U a q
    rw [← Category.assoc, hr q, Category.assoc, V.fac]
    exact (relativeLiftTower j U V r hr hj π hπ w (q.len + 1)).source q (Nat.lt_succ_self _)
  · rw [← Category.assoc, V.fac]
    exact (relativeLiftTower j U V r hr hj π hπ w (q.len + 1)).target q (Nat.lt_succ_self _)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
