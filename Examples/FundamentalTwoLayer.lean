module

public import HigherToposTheory.Chapter1.FundamentalTwoLayer

/-!
A nonconstant square and the constant square are different as point-set homotopies,
but a specific continuous cube (with all four sides fixed) identifies their 2-cells.
-/

@[expose] public section

open CategoryTheory unitInterval
namespace HigherToposTheory.FundamentalTwoLayer.Examples
noncomputable section
abbrev zeroPath := Path.refl (0 : ℝ)
def tent (t : I) : ℝ := t * (1-(t:ℝ))
def bulge : zeroPath.Homotopy zeroPath where
  toFun uv := tent uv.1 * tent uv.2
  continuous_toFun := by unfold tent; fun_prop
  map_zero_left _ := by simp [tent,zeroPath]
  map_one_left _ := by simp [tent,zeroPath]
  prop' _ t ht := by rcases ht with ht | ht <;> simp_all [tent,zeroPath]

def flatten : BoundaryCube bulge (Path.Homotopy.refl zeroPath) where
  fill := ⟨fun (v : (I × I) × I) => (1-(v.1.1:ℝ)) * (tent v.1.2 * tent v.2),
    by unfold tent; fun_prop⟩
  front s t := by change (1-(↑(0:I):ℝ)) * (tent s * tent t) = tent s * tent t; simp
  back _ _ := by simp [zeroPath]
  bottom _ _ := by simp [tent,zeroPath]
  top _ _ := by simp [tent,zeroPath]
  left _ _ := by simp [tent]
  right _ _ := by simp [tent]

theorem sameCell_not_sameSquare :
    bulge ≠ Path.Homotopy.refl zeroPath ∧ squareClass bulge = 𝟙 (FundamentalGroupoid.mk zeroPath) := by
  constructor
  · intro h
    let m : I := ⟨1 / 2, by constructor <;> norm_num⟩
    have hh := congrArg (fun (H : zeroPath.Homotopy zeroPath) => H (m,m)) h
    change ((1/2:ℝ)*(1-1/2))*((1/2)*(1-1/2)) = 0 at hh
    norm_num at hh
  · exact (squareClass_eq_iff_boundaryCube _ _).mpr ⟨flatten⟩

end
end HigherToposTheory.FundamentalTwoLayer.Examples