module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentGeometry
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.RightHigherMaps

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Opposite SSet HigherToposTheory
  LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

open TwistedAttachment
open TwistedAttachment.Lower

set_option backward.isDefEq.respectTransparency false

private theorem mem_rightEndpoints_iff {n d : ℕ} (x : (T (Δ[n] : SSet.{u})) _⦋d⦌)
    (v : Fin (n+1)) :
    v ∈ (chain x).image Prod.snd ↔
      v ∈ Set.range (stdSimplex.objEquiv (((tgt (Δ[n] : SSet.{u})).app (op ⦋d⦌)) x)).toOrderHom := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨i, rfl⟩ := (mem_chain x q).mp hq
    exact ⟨i, (label_snd_eq_tgt x i).symm⟩
  · rintro ⟨i, rfl⟩
    exact Finset.mem_image.mpr ⟨label x i, (mem_chain x _).mpr ⟨i, rfl⟩,
      label_snd_eq_tgt x i⟩

/-- The ranked off-row region is the actual inverse image of the
boundary by the original target projection. -/
theorem rightTwistedShell_eq_offRow (n : ℕ) :
    rightTwistedShell.{u} n = offRowRegion n := by
  ext ⟨⟨d⟩⟩ x
  change (tgt (Δ[n] : SSet.{u})).app (op ⦋d⦌) x ∈ (boundary n).obj (op ⦋d⦌) ↔ _
  rw [mem_boundary_iff_notMem_range, mem_offRowRegion_iff]
  constructor
  · rintro ⟨v, hv⟩
    by_cases ho : (0,0) ∈ chain x
    · left
      refine ⟨v, ?_⟩
      intro hall
      rcases Finset.mem_union.mp hall with hl | hr
      · obtain ⟨w, hw, hwl⟩ := Finset.mem_image.mp hl
        have h0 : w.1 = 0 := by
          rcases chain_nested x (0,0) ho w hw with hn | hn
          · exact Fin.le_zero_iff.mp hn.1
          · exact Fin.le_zero_iff.mp ((chain_valid x w hw).trans hn.2)
        exact hv ((mem_rightEndpoints_iff x v).mp (Finset.mem_image.mpr
          ⟨(0,0), ho, hwl ▸ h0.symm⟩))
      · exact hv ((mem_rightEndpoints_iff x v).mp hr)
    · exact Or.inr ho
  · rintro (⟨v, hv⟩ | h)
    · exact ⟨v, fun hr ↦ hv (Finset.mem_union_right _
        ((mem_rightEndpoints_iff x v).mpr hr))⟩
    · refine ⟨0, ?_⟩
      intro hr
      obtain ⟨w, hw, hw0⟩ := Finset.mem_image.mp ((mem_rightEndpoints_iff x 0).mpr hr)
      have hwl : w.1 = 0 := Fin.le_zero_iff.mp ((chain_valid x w hw).trans_eq hw0)
      exact h ((show w = (0,0) from Prod.ext hwl hw0) ▸ hw)

/-- The exact shell inclusion used by the higher right-boundary filler. -/
theorem leftAnodyneExtensions_rightTwistedBoundaryToShell (n : ℕ) :
    leftAnodyneExtensions (rightTwistedBoundaryToShell.{u} n) := by
  have h := rightTwistedShell_eq_offRow.{u} n
  let P := fun S : (T (Δ[n] : SSet.{u})).Subcomplex ↦
    ∀ i : T (boundary n).toSSet ⟶ S.toSSet,
      i ≫ S.ι = Tmap (boundary n).ι → leftAnodyneExtensions i
  have ho : P (offRowRegion n) := by
    intro i hi
    have he : i = intoOffRow n := (cancel_mono (offRowRegion n).ι).mp
      (hi.trans (intoOffRow_ι n).symm)
    exact he.symm ▸ leftAnodyneExtensions_intoOffRow n
  exact ((congrArg P h).mpr ho) _ (rightTwistedBoundaryToShell_ι n)

end HigherToposTheory.AdjointFunctorCategories
