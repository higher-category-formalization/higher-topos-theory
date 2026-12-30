module

import HigherToposTheory.Chapter6.NToposEssentialImage
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.CoproductDiagramLegs

/-!
Examples for `HigherToposTheory.Chapter6.NToposEssentialImage`.

For `X = P(C)` and `F = G` the identity, both hypotheses of
`SiteSheaves.nonempty_iso_rightAdjoint_printedYonedaVertex` hold for every small quasicategory `C`:
the identity is self-adjoint, and `j ≫ 𝟙 = j` is fully faithful by HTT Proposition 5.1.3.1
(`printedYonedaEmbedding_isFullyFaithful`). The lemma then supplies, for every object `d`, the
input `hrep` of `SiteSheaves.exists_isEffectiveEpimorphism_of_coproduct`, which is fed into that
lemma below. The hypotheses are discharged here, not assumed.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

namespace NToposEssentialImageExamples

universe u

/-- The identity of `P(C)` is left adjoint to itself. -/
theorem isQuasicategoryLeftAdjoint_id (C : SSet.{u}) :
    IsQuasicategoryLeftAdjoint (𝟙 (presheaves C)) (𝟙 (presheaves C)) :=
  isQuasicategoryLeftAdjoint_of_areHomotopic_id (by rw [Category.id_comp]; exact .refl _)
    (by rw [Category.id_comp]; exact .refl _)

/-- **Representables are values of the right adjoint**, for `F = G = 𝟙`: the hypotheses of
`SiteSheaves.nonempty_iso_rightAdjoint_printedYonedaVertex` are proved, not assumed. -/
theorem hrep_id (C : SSet.{u}) [C.Quasicategory] (d : C _⦋0⦌) :
    ∃ x : (presheaves C) _⦋0⦌, Nonempty (HomotopyCategory.mk (X := presheaves C)
      (printedYonedaVertex d) ≅ HomotopyCategory.mk
        ((𝟙 (presheaves C) : presheaves C ⟶ presheaves C).app (op ⦋0⦌) x)) :=
  ⟨_, SiteSheaves.nonempty_iso_rightAdjoint_printedYonedaVertex (isQuasicategoryLeftAdjoint_id C)
    (printedYonedaEmbedding_isFullyFaithful C) d⟩

/-- The discharged `hrep` feeds `SiteSheaves.exists_isEffectiveEpimorphism_of_coproduct`: every
presheaf is covered by an effective epimorphism from a coproduct of representables. -/
example (C : SSet.{u}) [C.Quasicategory] (A : (presheaves C) _⦋0⦌) :
    ∃ (U : (presheaves C) _⦋0⦌) (p : (presheaves C).Edge
      ((𝟙 (presheaves C) : presheaves C ⟶ presheaves C).app (op ⦋0⦌) U) A),
      IsEffectiveEpimorphism p := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine SiteSheaves.exists_isEffectiveEpimorphism_of_coproduct (G := 𝟙 (presheaves C))
    (fun K _ d ↦ ?_) (hrep_id C) (fun _ ↦ True) (fun q hq B _ φ ↦ hq.exists_leg_comp φ) trivial
  obtain ⟨c, hc, hcol⟩ := exists_colimitDiagram_functorSpaces d
  exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩,
    (isInfinityColimit_iff_isColimitDiagram d _).2 (by rwa [Equiv.apply_symm_apply])⟩

end NToposEssentialImageExamples
