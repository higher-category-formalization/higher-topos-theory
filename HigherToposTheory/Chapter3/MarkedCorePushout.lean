module

public import HigherToposTheory.Chapter3.SharpRightAnodyne
import all HigherToposTheory.Chapter3.MarkedMappingSpaces

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Marking the edges of the marked core recovers the original marked
simplicial set. The two comparison maps are the identity underneath. -/
def markSubcomplexCoreIso (V : MarkedSSet.{u}) : markSubcomplex (markedCore V) ≅ V where
  hom := ⟨𝟙 _, fun {e} he ↦ by
    rw [Category.comp_id]
    rcases he with ⟨g, rfl⟩ | ⟨a, rfl⟩
    · change g ≫ (markedCore V).ι ∈ V.marked
      rw [← SSet.yonedaEquiv.symm_apply_apply g, SSet.yonedaEquiv_symm_comp]
      exact (edge_mem_markedCore_iff V _).1 (SSet.yonedaEquiv g |>.property)
    · exact V.const_mem a⟩
  inv := ⟨𝟙 _, fun {e} he ↦ by
    rw [Category.comp_id]
    let a := SSet.yonedaEquiv e
    have h : a ∈ (markedCore V).obj (op ⦋1⦌) :=
      (edge_mem_markedCore_iff V a).2 (by simpa only [a, Equiv.symm_apply_apply] using he)
    let k : (Δ[1] : SSet.{u}) ⟶ (markedCore V : SSet.{u}) := SSet.yonedaEquiv.symm ⟨a, h⟩
    refine Or.inl ⟨k, ?_⟩
    change k ≫ (markedCore V).ι = e
    dsimp only [k]
    rw [SSet.yonedaEquiv_symm_comp]
    exact Equiv.symm_apply_apply _ e⟩
  hom_inv_id := MarkedSSet.hom_ext (Category.comp_id _)
  inv_hom_id := MarkedSSet.hom_ext (Category.comp_id _)

/-- The original marking is the pushout of the fully marked core
from the flat core into the flat underlying simplicial set. -/
theorem isPushout_markedCore (V : MarkedSSet.{u}) :
    IsPushout (flatToSharp.app (markedCore V : SSet.{u})) (flat.map (markedCore V).ι)
      ((sharpHomEquivMarkedCore _ V).symm (𝟙 _))
      ((flatHomEquiv V.obj V).symm (𝟙 _)) := by
  refine (isPushout_markSubcomplex (markedCore V)).of_iso (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (markSubcomplexCoreIso V) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · apply MarkedSSet.hom_ext
    change (markedCore V).ι ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ (markedCore V).ι
    simp
  · apply MarkedSSet.hom_ext
    change (𝟙 V.obj) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rfl

end

end HigherToposTheory.MarkedSSet
