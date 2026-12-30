module

import HigherToposTheory.Chapter6.CotopologicalLocalizations
import HigherToposTheory.Chapter6.GeneralizedHypercoverings
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all Examples.CotopologicalLocalizations
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter6.HypercompletionWhitehead
import all HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion

/-!
# Examples for HTT Remark 6.5.3.14

For a localization `L : X ⟶ Y` let `S` be the class of the morphisms `|U| ⟶ x`, where `U` is a
simplicial object of `X_{/x}` such that `L ∘ U` is an effective hypercovering of `Y_{/L x}`.

1. For the identity of an ∞-topos, `S` consists of the equivalences.
2. For the localization of `spaces` on its final objects, `S` contains all morphisms, and the local
   objects are the final objects. So some simplicial space over the point has the empty space as
   colimit, but its image is an effective hypercovering.
3. If the localization of an ∞-topos on its hypercomplete objects is cotopological, then `S`
   consists of the `∞`-connective morphisms. This is the class of HTT Corollary 6.5.3.13.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension
open HigherToposTheoryExamples.CotopologicalLocalizations
open scoped Simplicial

universe u

namespace HigherToposTheoryExamples.GeneralizedHypercoverings

noncomputable section

private theorem mem_invertedArrows_iff {X Y : SSet.{u}} [Y.Quasicategory] (L : X ⟶ Y)
    {a x : X _⦋0⦌} (e : Edge a x) :
    SSet.yonedaEquiv.symm e.edge ∈ invertedArrows L ↔ IsIso (homMk (e.map L)) := by
  have h : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫ L))).edge =
      (e.map L).edge := by
    rw [Edge.mk'_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.map_edge]
  exact (isIso_homMk_iff_nonempty_invStruct _).symm.trans
    ⟨isIso_homMk_of_edge_eq _ _ h, isIso_homMk_of_edge_eq _ _ h.symm⟩

/-! ### The identity -/

private theorem mem_effectiveHypercoveringArrows_id_iff {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {a x : X _⦋0⦌} (e : Edge a x) :
    SSet.yonedaEquiv.symm e.edge ∈ effectiveHypercoveringArrows (𝟙 X) ↔ IsIso (homMk e) := by
  have := hX.connectivityAmbient.quasicategory
  have adj : IsQuasicategoryLeftAdjoint (𝟙 X) (𝟙 X) :=
    isQuasicategoryLeftAdjoint_of_iso (Iso.refl X)
  rw [adj.effectiveHypercoveringArrows_eq_invertedArrows
    hX.connectivityAmbient.exists_isInfinityColimit, mem_invertedArrows_iff]
  exact Iff.rfl

/-! ### The final spaces -/

private theorem mem_effectiveHypercoveringArrows_collapse {a x : spaces.{0} _⦋0⦌} (e : Edge a x) :
    SSet.yonedaEquiv.symm e.edge ∈ effectiveHypercoveringArrows collapse := by
  rw [finals_localization.adjunction.effectiveHypercoveringArrows_eq_invertedArrows
    spacesTopos.connectivityAmbient.exists_isInfinityColimit, mem_invertedArrows_iff]
  exact isIso_finals _

-- The inclusion of the empty space into the point is `|U| ⟶ *` for a simplicial space `U` whose
-- image under `collapse` is an effective hypercovering, but for no effective hypercovering `U`.
example : ∃ e : Edge (spaces.ofKan presheaves.emptySpace.{0}) (spaces.ofKan onePointSpace.{0}),
    SSet.yonedaEquiv.symm e.edge ∈ effectiveHypercoveringArrows collapse ∧
      SSet.yonedaEquiv.symm e.edge ∉ effectiveHypercoveringArrows (𝟙 spaces.{0}) := by
  obtain ⟨e, -, he⟩ := exists_emptyEdge
  exact ⟨e, mem_effectiveHypercoveringArrows_collapse e,
    fun h ↦ he ((mem_effectiveHypercoveringArrows_id_iff spacesTopos e).1 h)⟩

-- The objects that are local for all the morphisms `|U| ⟶ x` are the final objects.
example (z : spaces.{0} _⦋0⦌) :
    IsLocal (effectiveHypercoveringArrows collapse) z ↔ IsFinal spaces.{0} z := by
  rw [finals_localization.adjunction.isLocal_effectiveHypercoveringArrows_iff
    (isFullyFaithful_fullSubcategory_ι _) spacesTopos.connectivityAmbient.exists_isInfinityColimit]
  constructor
  · rintro ⟨y, i⟩
    induction y using HomotopyCategory.rec with
    | mk y =>
      exact isFinal_of_nonempty_iso ((stronglyFinal_iff_isFinal _).1
        ((mem_fullSubcategory_obj_zero _ _).1 y.2)) i
  · intro hz
    exact ⟨HomotopyCategory.mk ⟨z, (mem_fullSubcategory_obj_zero _ _).2
      ((stronglyFinal_iff_isFinal _).2 hz)⟩, ⟨Iso.refl _⟩⟩

/-! ### The hypercompletion -/

/-- The property of being hypercomplete. -/
private abbrev hypercomplete (X : SSet.{u}) : ObjectProperty X.HomotopyCategory :=
  fun x ↦ IsLocal (infinityConnectiveEdges X) (HomotopyCategory.objEquiv x)

private theorem effectiveHypercoveringArrows_eq_infinityConnectiveEdges {X : SSet.{u + 1}}
    [X.Quasicategory] {L : X ⟶ (fullSubcategory X (hypercomplete X) : SSet.{u + 1})}
    (hL : IsAccessibleLeftExactLocalization (hypercomplete X) L)
    (hc : IsCotopologicalLocalization (hypercomplete X)) :
    effectiveHypercoveringArrows L = infinityConnectiveEdges X := by
  have hX := hc.isInfinityTopos
  let : (fullSubcategory X (hypercomplete X) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  rw [hL.adjunction.effectiveHypercoveringArrows_eq_invertedArrows
    hX.connectivityAmbient.exists_isInfinityColimit]
  ext f
  let e := Edge.mk' (SSet.yonedaEquiv f)
  have h := mem_invertedArrows_iff L e
  rw [Edge.mk'_edge, Equiv.symm_apply_apply] at h
  rw [h]
  constructor
  · exact (hL.isCotopologicalLocalization_iff_isNConnective hX).1 hc e
  · intro hf
    refine (LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint hL.adjunction e).2
      fun y ↦ (representedEdge_iff _ f e rfl).1 ?_
    exact (mem_fullSubcategory_obj_zero _ _).1 y.2 f hf

end

end HigherToposTheoryExamples.GeneralizedHypercoverings
