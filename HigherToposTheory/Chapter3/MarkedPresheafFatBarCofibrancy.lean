module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarPartialLift
public import HigherToposTheory.Chapter3.MarkedPresheafFatBarAugmentationEquivalence
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarPartialLift
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarMappedCoend
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonal
import all HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies

public section

open CategoryTheory Limits SSet Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B)

local notation "D" => MarkedSimplicialPresheafDiagram B

local instance : HasColimitsOfSize.{0, 0} D := ⟨fun _ _ ↦ hasColimitsOfShape_of_markedValues⟩

variable {X Y : MarkedSimplicialPresheafDiagram B} (π : X ⟶ Y) (f : markedFatBar F ⟶ Y) (hπ : projectiveTrivialFibrations B π)

private theorem fatBarFace_len_le {p q : SemiSimplexCategory} (k : p ⟶ q) : p.len ≤ q.len :=
  SimplexCategory.len_le_of_mono (SemiSimplexCategory.toSimplexCategory.map k)

private theorem fatBarFace_endomorphism_id {q : SemiSimplexCategory} (k : q ⟶ q) : k = 𝟙 q := by
  let T := SemiSimplexCategory.toSimplexCategory
  apply T.map_injective
  rw [T.map_id]
  exact SimplexCategory.eq_id_of_mono (T.map k)

private def fatBarExtendedCell {n : ℕ} (P : FatBarPartialLift F π f n)
    (q : SemiSimplexCategory) (hq : q.len < n + 1) : fatBarScalarCell F q q ⟶ X :=
  if h : q.len < n then P.cell q h
  else (fatBarNextCell F π f P (Nat.le_antisymm (Nat.le_of_lt_succ hq) (Nat.le_of_not_gt h)) hπ).val

private theorem fatBarExtendedCell_of_lt {n : ℕ} (P : FatBarPartialLift F π f n)
    (q : SemiSimplexCategory) (hq : q.len < n) :
    fatBarExtendedCell F π f hπ P q (Nat.lt_succ_of_lt hq) = P.cell q hq :=
  dite_eq_left hq

private theorem fatBarExtendedCell_of_eq {n : ℕ} (P : FatBarPartialLift F π f n)
    (q : SemiSimplexCategory) (hq : q.len = n) :
    fatBarExtendedCell F π f hπ P q (by omega) = (fatBarNextCell F π f P hq hπ).val :=
  dite_eq_right (by omega)

private def FatBarPartialLift.extend {n : ℕ} (P : FatBarPartialLift F π f n) :
    FatBarPartialLift F π f (n + 1) where
  cell := fatBarExtendedCell F π f hπ P
  condition {p q} k hp hq := by
    by_cases h : q.len < n
    · have h' : p.len < n := (fatBarFace_len_le k).trans_lt h
      rw [fatBarExtendedCell_of_lt F π f hπ P p h', fatBarExtendedCell_of_lt F π f hπ P q h]
      exact P.condition k h' h
    · have hqn : q.len = n := by omega
      have hle := fatBarFace_len_le k
      rcases hle.lt_or_eq with h' | he
      · have hpn : p.len < n := by omega
        rw [fatBarExtendedCell_of_lt F π f hπ P p hpn, fatBarExtendedCell_of_eq F π f hπ P q hqn]
        let a := fatBarNextCell F π f P hqn hπ
        change fatBarHorizontal F k p ≫ P.cell p hpn = fatBarWeightMap F k q ≫ a.val
        rw [← fatBarBoundaryFaceMap_inclusion F k h', Category.assoc, a.property.1,
          fatBarBoundaryLift_face]
      · have e : p = q := SemiSimplexCategory.ext he
        subst p
        have hk : k = 𝟙 q := fatBarFace_endomorphism_id k
        subst k
        rw [fatBarHorizontal_id, fatBarWeightMap_id]
  fac q hq := by
    by_cases h : q.len < n
    · rw [fatBarExtendedCell_of_lt F π f hπ P q h]
      exact P.fac q h
    · have hqn : q.len = n := by omega
      rw [fatBarExtendedCell_of_eq F π f hπ P q hqn]
      exact (fatBarNextCell F π f P hqn hπ).property.2

private def fatBarEmptyLift : FatBarPartialLift F π f 0 where
  cell _ h := (Nat.not_lt_zero _ h).elim
  condition _ h _ := (Nat.not_lt_zero _ h).elim
  fac _ h := (Nat.not_lt_zero _ h).elim

private def fatBarLiftTower (n : ℕ) : FatBarPartialLift F π f n :=
  Nat.rec (motive := FatBarPartialLift F π f) (fatBarEmptyLift F π f)
    (fun _ P ↦ FatBarPartialLift.extend F π f hπ P) n

private theorem fatBarLiftTower_cell_stable {m n : ℕ} (h : m ≤ n)
    (q : SemiSimplexCategory) (hq : q.len < m) :
    (fatBarLiftTower F π f hπ n).cell q (hq.trans_le h) =
      (fatBarLiftTower F π f hπ m).cell q hq := by
  induction h with
  | refl => rfl
  | step h ih =>
    change fatBarExtendedCell F π f hπ _ q (Nat.lt_succ_of_lt (hq.trans_le h)) = _
    exact (fatBarExtendedCell_of_lt F π f hπ _ q (hq.trans_le h)).trans ih

private def fatBarLiftFamily (q : SemiSimplexCategory) : fatBarScalarCell F q q ⟶ X :=
  (fatBarLiftTower F π f hπ (q.len + 1)).cell q (Nat.lt_succ_self _)

private theorem fatBarLiftFamily_dinatural {p q : SemiSimplexCategory} (k : p ⟶ q) :
    fatBarHorizontal F k p ≫ fatBarLiftFamily F π f hπ p =
      fatBarWeightMap F k q ≫ fatBarLiftFamily F π f hπ q := by
  unfold fatBarLiftFamily
  rw [← fatBarLiftTower_cell_stable F π f hπ (Nat.succ_le_succ (fatBarFace_len_le k)) p
    (Nat.lt_succ_self _)]
  exact (fatBarLiftTower F π f hπ (q.len + 1)).condition k
    ((fatBarFace_len_le k).trans_lt (Nat.lt_succ_self _)) (Nat.lt_succ_self _)

private theorem fatBarLiftFamily_over (q : SemiSimplexCategory) :
    fatBarLiftFamily F π f hπ q ≫ π = fatBarScalarCellInclusion F q ≫ f :=
  (fatBarLiftTower F π f hπ (q.len + 1)).fac q (Nat.lt_succ_self _)

private def fatBarLift : markedFatBar F ⟶ X :=
  coend.desc (fun q ↦ (fatBarScalarCellIso F q q).hom ≫ fatBarLiftFamily F π f hπ q) (by
    intro p q k
    rw [← Category.assoc, ← Category.assoc, fatBarScalarCellIso_hom_horizontal, fatBarScalarCellIso_hom_weight]
    change ((fatBarScalarCellIso F p q).hom ≫ fatBarHorizontal F k p) ≫ fatBarLiftFamily F π f hπ p =
      ((fatBarScalarCellIso F p q).hom ≫ fatBarWeightMap F k q) ≫ fatBarLiftFamily F π f hπ q
    rw [Category.assoc, Category.assoc, fatBarLiftFamily_dinatural])

private theorem fatBarLift_over : fatBarLift F π f hπ ≫ π = f := by
  apply coend.hom_ext (F := markedFatBarBifunctor F)
  intro q
  change coend.ι (markedFatBarBifunctor F) q ≫ coend.desc
      (fun q ↦ (fatBarScalarCellIso F q q).hom ≫ fatBarLiftFamily F π f hπ q) _ ≫ π = _
  rw [coend.ι_desc_assoc, Category.assoc, fatBarLiftFamily_over, fatBarScalarCellInclusion]
  change (fatBarScalarCellIso F q q).hom ≫
    ((fatBarScalarCellIso F q q).inv ≫ markedFatBarCellInclusion F q) ≫ f =
    markedFatBarCellInclusion F q ≫ f
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The actual marked fat bar is projectively cofibrant. The lifts are
assembled over its original sharp cells, extending at each degree across
the actual simplicial boundary. -/
theorem projectiveCofibrations_markedFatBar (Z : D) (hZ : IsInitial Z) :
    projectiveCofibrations B (hZ.to (markedFatBar F)) := by
  intro X Y π hπ
  refine ⟨fun {_ f} _ ↦ ⟨⟨fatBarLift F π f hπ, hZ.hom_ext _ _, fatBarLift_over F π f hπ⟩⟩⟩

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
