module

public import HigherToposTheory.Chapter1.FundamentalGroupoidTower

/-!
# Moving examples for the fundamental n-groupoid tower

Witnesses on `ℝ`:
- a nonconstant 1-morphism (`0 → 1`) whose inverse `cellInv` cancels up to a 2-morphism
  `cellComp_inv_right`, while `cellComp unitSegment (cellInv unitSegment) ≠ cellId 0`;
- a nonconstant 2-morphism and 3-morphism (cube homotopy) in `CellSpace ℝ 2` and
  `CellSpace ℝ 3`;
- transporting `unitSegment` across `fundamentalGroupoidToSingularHomotopyCategory`
  gives an isomorphism between distinct vertices in `h(Sing ℝ)`.
-/

@[expose] public section

open CategoryTheory unitInterval
open HigherToposTheory.FundamentalGroupoidTower

namespace HigherToposTheory.FundamentalGroupoidTower.Examples

noncomputable section

/-- The `0`-cell `0 : ℝ`. -/
abbrev pt0 : CellSpace ℝ 0 PUnit.unit := (0 : ℝ)

/-- The `0`-cell `1 : ℝ`. -/
abbrev pt1 : CellSpace ℝ 0 PUnit.unit := (1 : ℝ)

/-- Nonconstant path `0 ↦ 1` in `ℝ` viewed as a 1-cell in the tower. -/
def unitSegment : CellSpace ℝ 1 ⟨PUnit.unit, (pt0, pt1)⟩ where
  toFun t := (t : ℝ)
  continuous_toFun := continuous_subtype_val
  source' := rfl
  target' := rfl

/-- Its homotopy inverse `1 ↦ 0` is strictly distinct from `cellId 0` on the midpoint,
yet cancels up to a 2-cell. -/
theorem unitSegment_comp_inv_nonconstant :
    cellComp unitSegment (cellInv unitSegment) ≠ cellId pt0 ∧
      Nonempty (CellSpace ℝ 2
        ⟨⟨PUnit.unit, (pt0, pt0)⟩,
          (cellComp unitSegment (cellInv unitSegment), cellId pt0)⟩) := by
  refine ⟨?_, cellComp_inv_right unitSegment⟩
  intro h
  let u : Path (0 : ℝ) 1 := unitSegment
  have h' : u.trans u.symm = Path.refl (0 : ℝ) := h
  have hm := congrArg (fun p : Path (0 : ℝ) 0 ↦ p ⟨1 / 2, by constructor <;> norm_num⟩) h'
  rw [Path.trans_apply] at hm
  simp only [show (1 / 2 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceDIte, Path.refl_apply] at hm
  change (2 * (1 / 2 : ℝ)) = 0 at hm
  norm_num at hm

/-- A nonconstant 2-cell (loop homotopy on `0`) and a 3-cell contracting it to the
constant 2-cell. -/
def tent (t : I) : ℝ := (t : ℝ) * (1 - (t : ℝ))

abbrev idPt0 : CellSpace ℝ 1 ⟨PUnit.unit, (pt0, pt0)⟩ := cellId pt0

def bulgeTwoCell :
    CellSpace ℝ 2 ⟨⟨PUnit.unit, (pt0, pt0)⟩, (idPt0, idPt0)⟩ :=
  FundamentalTwoLayer.squarePath
    { toFun := fun uv ↦ tent uv.1 * tent uv.2
      continuous_toFun := by unfold tent; fun_prop
      map_zero_left := fun _ ↦ by simp [tent]; rfl
      map_one_left := fun _ ↦ by simp [tent]; rfl
      prop' := fun _ t ht ↦ by rcases ht with rfl | rfl <;> simp [tent] <;> rfl }

abbrev idTwoCell : CellSpace ℝ 2 ⟨⟨PUnit.unit, (pt0, pt0)⟩, (idPt0, idPt0)⟩ :=
  cellId (k := 1) (b := ⟨PUnit.unit, (pt0, pt0)⟩) idPt0

def bulgeThreePath : Path (bulgeTwoCell : Path (Path.refl (0 : ℝ)) (Path.refl 0))
    (Path.refl (Path.refl (0 : ℝ))) where
  toFun r :=
    { toFun := fun s ↦
        { toFun := fun t ↦ (1 - (r : ℝ)) * (tent s * tent t)
          continuous_toFun := by unfold tent; fun_prop
          source' := by simp [tent]
          target' := by simp [tent] }
      continuous_toFun := by
        refine Path.continuous_uncurry_iff.mp ?_
        change Continuous (fun p : I × I ↦ (1 - (r : ℝ)) * (tent p.1 * tent p.2))
        unfold tent; fun_prop
      source' := by ext t; simp [tent]; rfl
      target' := by ext t; simp [tent]; rfl }
  continuous_toFun := by
    refine Path.continuous_uncurry_iff.mp ?_
    refine Path.continuous_uncurry_iff.mp ?_
    change Continuous (fun p : (I × I) × I ↦ (1 - (p.1.1 : ℝ)) * (tent p.1.2 * tent p.2))
    unfold tent; fun_prop
  source' := by
    apply Path.ext; funext s; apply Path.ext; funext t
    simp [bulgeTwoCell, FundamentalTwoLayer.squarePath, tent]; rfl
  target' := by
    apply Path.ext; funext s; apply Path.ext; funext t
    simp; rfl

def bulgeThreeCell :
    CellSpace ℝ 3
      ⟨⟨⟨PUnit.unit, (pt0, pt0)⟩, (idPt0, idPt0)⟩,
        (bulgeTwoCell, idTwoCell)⟩ :=
  bulgeThreePath

theorem bulgeTwoCell_nonconstant_and_contractible :
    bulgeTwoCell ≠ idTwoCell ∧
      Nonempty (CellSpace ℝ 3
        ⟨⟨⟨PUnit.unit, (pt0, pt0)⟩, (idPt0, idPt0)⟩,
          (bulgeTwoCell, idTwoCell)⟩) := by
  refine ⟨?_, ⟨bulgeThreeCell⟩⟩
  intro h
  let m : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have hm := congrArg (fun a : Path (Path.refl (0 : ℝ)) (Path.refl 0) ↦ (a m) m) h
  change ((1 / 2 : ℝ) * (1 - 1 / 2)) * ((1 / 2 : ℝ) * (1 - 1 / 2)) = 0 at hm
  norm_num at hm

/-- Under the isomorphism `h(Sing ℝ) ≅ FundamentalGroupoid ℝ`, the edge attached to
`unitSegment` is an isomorphism between distinct objects `0 ≠ 1`. -/
theorem singular_unitSegment_iso :
    (0 : ℝ) ≠ 1 ∧
      IsIso ((fundamentalGroupoidToSingularHomotopyCategory ℝ).map
        (Path.Homotopic.Quotient.mk unitSegment)) := by
  have : IsGroupoid (singularInfinityGroupoid ℝ).HomotopyCategory :=
    (singularInfinityGroupoid_quasicategory_and_groupoid ℝ).2
  exact ⟨zero_ne_one, inferInstance⟩

end

end HigherToposTheory.FundamentalGroupoidTower.Examples
