module

import HigherToposTheory.Chapter6.NToposCoverByValues
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.CoproductDiagramLegs

/-!
Examples for `HigherToposTheory.Chapter6.NToposCoverByValues`.

For `X = P(C)` and `G` the identity, both inputs of
`SiteSheaves.exists_isEffectiveEpimorphism_of_coproduct` hold for every small quasicategory `C`:
representables are values of `G`, presheaves have small colimits
(`exists_colimitDiagram_functorSpaces`), and maps out of the summands of a coproduct diagram extend
over its apex (`IsCoproductDiagram.exists_leg_comp`). So the lemma produces, for every presheaf `A`,
an effective epimorphism onto `A` from a coproduct of representables, one for each component of
each value `A(d)`. The hypotheses are discharged here, not assumed.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

namespace NToposCoverByValuesExamples

universe u

/-- Presheaves on a small quasicategory have small colimits, in the form of `hColim`. -/
theorem presheaves_hColim (C : SSet.{u}) (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
    (d : K ⟶ presheaves C) : ∃ v, IsInfinityColimit d v := by
  obtain ⟨c, hc, hcol⟩ := exists_colimitDiagram_functorSpaces d
  exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩,
    (isInfinityColimit_iff_isColimitDiagram d _).2 (by rwa [Equiv.apply_symm_apply])⟩

/-- **A cover of every presheaf by a coproduct of representables**, from
`SiteSheaves.exists_isEffectiveEpimorphism_of_coproduct` with `X = P(C)` and `G = 𝟙`. Both of its
inputs are proved, not assumed. -/
example (C : SSet.{u}) [C.Quasicategory] (A : (presheaves C) _⦋0⦌) :
    ∃ (U : (presheaves C) _⦋0⦌) (p : (presheaves C).Edge
      ((𝟙 (presheaves C) : presheaves C ⟶ presheaves C).app (op ⦋0⦌) U) A),
      IsEffectiveEpimorphism p := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact SiteSheaves.exists_isEffectiveEpimorphism_of_coproduct (G := 𝟙 (presheaves C))
    (presheaves_hColim C) (fun d ↦ ⟨printedYonedaVertex d, ⟨Iso.refl _⟩⟩) (fun _ ↦ True)
    (fun q hq B _ φ ↦ hq.exists_leg_comp φ) trivial

end NToposCoverByValuesExamples
