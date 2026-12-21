module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter7.StrictInitialTruncation

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples

private abbrev bottom : (nerve Bool) _⦋0⦌ := nerveEquiv.symm false

private abbrev top : (nerve Bool) _⦋0⦌ := nerveEquiv.symm true

private theorem noEdgeToBottom : IsEmpty (Edge top bottom) :=
  ⟨fun f ↦ (by decide : ¬ true ≤ false) (by
    simpa only [Equiv.apply_symm_apply] using leOfHom (nerve.homEquiv f))⟩

/-- The original initial vertex in the two-element ordered nerve is
`(-1)`-truncated. The mapping space back from the other vertex is empty,
and the forward mapping space exhibits the original nonidentity edge. -/
example :
    IsTruncatedObject (-1) bottom ∧ ¬ IsTruncatedObject (-2) bottom ∧
      IsEmpty ((rightMappingSpace top bottom) _⦋0⦌) ∧
      ∃ p : (rightMappingSpace bottom top) _⦋0⦌,
        LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv bottom top
          ((rightMappingSpaceIso bottom top).hom.app (op ⦋0⦌) p) =
            nerve.edgeMk (homOfLE (by decide : false ≤ true)) := by
  have hUniv : HasUniversalSmallColimits (nerve Bool) :=
    (hasUniversalSmallColimits_nerve_iff_isLocale (fun s ↦ ⟨sSup s, isLUB_sSup s⟩)).2
      (Order.Frame.isLocale Bool)
  have hInitial : LeanFormalizations.Quasicategories.IsInitial (nerve Bool) bottom :=
    (isInitial_nerve_iff_nonempty_isInitial false).2
      ⟨Limits.IsInitial.ofUniqueHom (fun x ↦ homOfLE (bot_le (a := x)))
        (fun _ _ ↦ Subsingleton.elim _ _)⟩
  refine ⟨HasUniversalSmallColimits.isTruncatedObject_neg_one_of_isInitial hUniv hInitial, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨a, hSource, hTarget⟩ := ((isTruncatedObject_neg_two_iff_isFinal bottom).1 h).exists_hom top
    exact noEdgeToBottom.false ⟨a, hSource, hTarget⟩
  · exact ⟨fun p ↦ noEdgeToBottom.false
      (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv top bottom
        ((rightMappingSpaceIso top bottom).hom.app (op ⦋0⦌) p))⟩
  · let e := rightMappingSpaceIso bottom top
    let pt := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv bottom top
    let p := pt.symm (nerve.edgeMk (homOfLE (by decide : false ≤ true)))
    refine ⟨e.inv.app (op ⦋0⦌) p, ?_⟩
    change pt (((e.inv ≫ e.hom).app (op ⦋0⦌)) p) = _
    rw [e.inv_hom_id]
    exact pt.apply_symm_apply _

end HigherToposTheory.Examples
