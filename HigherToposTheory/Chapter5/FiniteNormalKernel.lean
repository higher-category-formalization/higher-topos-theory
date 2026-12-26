/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
# Finite normal generators of a surjection kernel

Finite normal generators give the relators for the finite attachment in the
Wall converse (HTT Remark 5.4.1.6).
-/

public section

namespace HigherToposTheory

open Subgroup

variable {G H : Type*} [Group G] [Group H]

/-- A split surjection from a finitely generated group has a finitely normally generated
kernel. For each generator `g`, impose the relation `g / s (f g)`. -/
theorem ker_isFinitelyNormallyGenerated_of_splitEpi [Group.FG G]
    (f : G →* H) (s : H →* G) (hs : f.comp s = MonoidHom.id H) :
    f.ker.IsFinitelyNormallyGenerated := by
  obtain ⟨S, hS, hSfinite⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let T : Set G := (fun g ↦ g / s (f g)) '' S
  let N := normalClosure T
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  refine ⟨T, hSfinite.image _, le_antisymm ?_ ?_⟩
  · apply normalClosure_le_normal
    rintro _ ⟨g, _, rfl⟩
    change f (g / s (f g)) = 1
    rw [map_div, ← MonoidHom.comp_apply, hs, MonoidHom.id_apply, div_self']
  · have hq : q = (q.comp s).comp f := by
      apply MonoidHom.eq_of_eqOn_dense hS
      intro g hg
      exact QuotientGroup.eq_iff_div_mem.2 (subset_normalClosure ⟨g, hg, rfl⟩)
    intro g hg
    apply (QuotientGroup.eq_one_iff (N := N) g).1
    change q g = 1
    rw [hq, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one]

private theorem exists_finset_ker_normalClosure (f : G →* H)
    (h : f.ker.IsFinitelyNormallyGenerated) :
    ∃ s : Finset f.ker, normalClosure (Subtype.val '' (s : Set f.ker)) = f.ker := by
  obtain ⟨S, hSfinite, hS⟩ := h
  have hmem (g : S) : g.val ∈ f.ker := hS ▸ subset_normalClosure g.property
  let : Fintype S := hSfinite.fintype
  let liftToKer (g : S) : f.ker := ⟨g.val, hmem g⟩
  classical
  refine ⟨Finset.univ.image liftToKer, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
  change normalClosure (Set.range (Subtype.val : S → G)) = f.ker
  rwa [Subtype.range_coe_subtype]

/-- The normal generators of a split surjection can be chosen as a finset in its kernel. -/
theorem exists_finset_ker_normalClosure_of_splitEpi [Group.FG G]
    (f : G →* H) (s : H →* G) (hs : f.comp s = MonoidHom.id H) :
    ∃ t : Finset f.ker, normalClosure (Subtype.val '' (t : Set f.ker)) = f.ker :=
  exists_finset_ker_normalClosure f (ker_isFinitelyNormallyGenerated_of_splitEpi f s hs)

end HigherToposTheory
