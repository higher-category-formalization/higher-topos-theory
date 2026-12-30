module

public import HigherToposTheory.Chapter5.FiniteNormalKernel

public section

namespace HigherToposTheory.Examples

/-- Identifying two free generators gives a surjection whose kernel requires a nonempty
finite family of normal generators. -/
theorem freeGroup_identify_generators_normalKernel :
    let f := FreeGroup.map (fun _ : Bool ↦ ())
    ∃ s : Finset f.ker, s.Nonempty ∧
      Subgroup.normalClosure (Subtype.val '' (s : Set f.ker)) = f.ker := by
  intro f
  let sectionHom := FreeGroup.map (fun _ : Unit ↦ false)
  have hsection : f.comp sectionHom = MonoidHom.id (FreeGroup Unit) := by
    apply FreeGroup.ext_hom
    rintro ⟨⟩
    simp only [MonoidHom.comp_apply, sectionHom, f, FreeGroup.map.of, MonoidHom.id_apply]
  obtain ⟨s, hs⟩ := exists_finset_ker_normalClosure_of_splitEpi f sectionHom hsection
  refine ⟨s, ?_, hs⟩
  by_contra hempty
  let word := FreeGroup.of false / FreeGroup.of true
  have hker : word ∈ f.ker := by
    change f (FreeGroup.of false / FreeGroup.of true) = 1
    simp only [f, map_div, FreeGroup.map.of, div_self']
  have hword : word = 1 := by
    rw [← hs, Finset.not_nonempty_iff_eq_empty.mp hempty] at hker
    simpa [Subgroup.normalClosure_empty] using hker
  exact Bool.false_ne_true (FreeGroup.of_injective (div_eq_one.mp hword))

end HigherToposTheory.Examples
