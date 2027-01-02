module

import HigherToposTheory.Chapter7.AlexandrovCrownMonodromy

open Set CategoryTheory HigherToposTheory.AlexandrovCrown

namespace HigherToposTheory.Examples.AlexandrovCrownStockTransport

private abbrev moving : P ⥤ B := system ⟨true, false, false, false⟩
private abbrev movingA : Sections moving (Ici P.a) := (localTrivial moving P.a).symm false
private abbrev chartA : Sections moving (Ici P.a) ≃ Sections (norm false) (Ici P.a) :=
  chart (Subset.rfl : Ici P.a ⊆ Ici P.a)

theorem actual_moving_sections :
    movingA.atPoint ⟨P.c, trivial⟩ = true ∧
      movingA.atPoint ⟨P.d, trivial⟩ = false :=
  ⟨rfl, rfl⟩

theorem actual_chart_forward :
    (chartA movingA).atPoint ⟨P.c, trivial⟩ = false ∧
      (chartA movingA).atPoint ⟨P.d, trivial⟩ = false :=
  ⟨rfl, rfl⟩

theorem actual_chart_backward :
    (chartA.symm (chartA movingA)).atPoint ⟨P.c, trivial⟩ = true ∧
      (chartA.symm (chartA movingA)).atPoint ⟨P.d, trivial⟩ = false := by
  simpa only [Equiv.symm_apply_apply] using actual_moving_sections

theorem actual_chart_reverse_inverse (s : Sections (norm false) (Ici P.a)) :
    chartA (chartA.symm s) = s :=
  chartA.apply_symm_apply s

theorem actual_overlap_restriction :
    restrict (inter_subset_left : Ici P.a ∩ Ici P.b ⊆ Ici P.a) (chartA movingA) =
      chart (inter_subset_left : Ici P.a ∩ Ici P.b ⊆ Ici P.a)
        (restrict (inter_subset_left : Ici P.a ∩ Ici P.b ⊆ Ici P.a) movingA) :=
  chart_natural (Subset.rfl : Ici P.a ⊆ Ici P.a)
    (inter_subset_left : Ici P.a ∩ Ici P.b ⊆ Ici P.a) movingA

theorem actual_gauge_and_negative :
    Nonempty (moving ≅ norm true) ∧ IsEmpty (norm false ⟶ norm true) :=
  ⟨⟨normIso moving⟩, ⟨fun h ↦ Bool.false_ne_true (norm_hom_eq h)⟩⟩

theorem actual_continuous_comparable (f : C(P, ℝ)) :
    f P.a = f P.c :=
  comparable_equal f.continuous (show P.a ≤ P.c from trivial)

theorem actual_comparison_failure
    (φ : Quot (@ContinuousMap.Homotopic P ℝ _ _) → SSet.π₀ (nerve (P ⥤ B))) :
    ¬ Function.Surjective φ :=
  comparison_not_surjective φ

end HigherToposTheory.Examples.AlexandrovCrownStockTransport
