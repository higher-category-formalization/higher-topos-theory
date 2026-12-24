module

import HigherToposTheory.Chapter6.GiraudTheorem
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.PresheafGiraudUniversality
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposPoints

open CategoryTheory Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

/-! HTT Proposition 6.1.5.3 and Theorem 6.1.0.6 (3) ⇒ (1) for presheaves on the walking arrow
`Δ[1]`, with presheaf values and smallness at universe `0` and the ambient simplicial universe `2`,
larger than `1`. The four Giraud axioms are supplied by the Book's results on presheaves, and
presentability is HTT Definition 5.5.0.1.

The slice of spaces over a point is an ∞-topos by HTT Proposition 6.3.5.1, so it satisfies
conditions (2) and (3) of Theorem 6.1.0.6. No descent, disjointness or effectiveness result for
slices is used. In the ambient universe `2`, (2) ⇒ (1) is applied to P(Δ¹), and Theorem 6.1.0.6
(1) ⇒ (2) and (1) ⇒ (3) are applied to P(Δ¹) as an ∞-topos. -/

namespace HigherToposTheory.Examples.GiraudTheorem

noncomputable section

private abbrev A : SSet.{0} := Δ[1]
private abbrev X : SSet.{2} := PresheafAmbient.presheaves.{0, 2} A

private instance : X.Quasicategory :=
  (quasicategory_ulift_iff (printedPresheaves A)).2 (functorSimplicialSet_quasicategory _ _)

private theorem presentable : IsPresentableQuasicategory.{0, 2} X :=
  isPresentableQuasicategory_printedPresheaves_ulift A

/-- The Giraud axioms of `P(Δ[1])` in the ambient universe `2` give an ∞-topos. -/
example : IsInfinityTopos.{0, 2} X :=
  isInfinityTopos_of_giraudAxioms presentable (PresheafAmbient.hasSmallUniversalColimits A)
    (PresheafAmbient.hasDisjointCoproducts A) (PresheafAmbient.isEffectiveGroupoid A)

/-- The presentation of HTT Proposition 6.1.5.3 for `P(Δ[1])`: a small site with finite limits and
an accessible left exact localization onto `X` with a fully faithful right adjoint. -/
example : ∃ (C : SSet.{0}) (_ : C.Quasicategory), AdmitsFiniteColimits C.op ∧
    ∃ (L : PresheafAmbient.presheaves.{0, 2} C ⟶ X) (G : X ⟶ PresheafAmbient.presheaves.{0, 2} C),
      IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧ IsLeftExact L ∧
        ∃ τ : Cardinal.{0}, IsKappaContinuousOfSize (L ≫ G) τ :=
  exists_finiteLimitPresheafLocalization_of_giraudAxioms presentable
    (PresheafAmbient.hasSmallUniversalColimits A) (PresheafAmbient.hasDisjointCoproducts A)
    (PresheafAmbient.isEffectiveGroupoid A)

/-- The slice of spaces over a point satisfies conditions (2) and (3) of HTT Theorem 6.1.0.6. -/
example (y : spaces.{0} _⦋0⦌) :
    let S := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{1}) ⟶ spaces.{0})
    ∃ _ : S.Quasicategory, HasColimitDescent.{0, 1} S ∧ IsPresentableQuasicategory.{0, 1} S ∧
      HasSmallUniversalColimits.{1, 0} S ∧ DisjointCoproductPullback.HasDisjointCoproducts S ∧
        ∀ U : SimplicialObjectIn S, IsGroupoidObject U → IsEffectiveGroupoid U := by
  intro S
  have hS : IsInfinityTopos.{0, 1} S :=
    isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces y
  let : S.Quasicategory := IsInfinityTopos.quasicategory_ambient hS
  have h₂ : IsPresentableQuasicategory.{0, 1} S ∧ HasColimitDescent.{0, 1} S :=
    (isInfinityTopos_tfae.{0, 1}.out 1 2).1 hS
  exact ⟨inferInstance, h₂.2, (isInfinityTopos_tfae.{0, 1}.out 1 3).1 hS⟩

/-- Presheaves on `Δ[1]` in the ambient universe `2` satisfy descent for small colimits, hence
condition (2) of HTT Theorem 6.1.0.6, and condition (2) gives back the ∞-topos. -/
example : IsInfinityTopos.{0, 2} X :=
  have hX : IsInfinityTopos.{0, 2} X :=
    isInfinityTopos_of_giraudAxioms presentable (PresheafAmbient.hasSmallUniversalColimits A)
      (PresheafAmbient.hasDisjointCoproducts A) (PresheafAmbient.isEffectiveGroupoid A)
  isInfinityTopos_of_hasColimitDescent presentable hX.hasColimitDescent

/-- HTT Theorem 6.1.0.6 in the ambient universe `2`, larger than `1`: the ∞-topos `P(Δ[1])`
satisfies condition (2) and the Giraud axioms (3), read off from (1) alone. -/
example : (IsPresentableQuasicategory.{0, 2} X ∧ HasColimitDescent.{0, 2} X) ∧
    IsPresentableQuasicategory.{0, 2} X ∧ HasSmallUniversalColimits.{2, 0} X ∧
      DisjointCoproductPullback.HasDisjointCoproducts X ∧
        ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U :=
  have hX : IsInfinityTopos.{0, 2} X :=
    isInfinityTopos_of_giraudAxioms presentable (PresheafAmbient.hasSmallUniversalColimits A)
      (PresheafAmbient.hasDisjointCoproducts A) (PresheafAmbient.isEffectiveGroupoid A)
  ⟨(isInfinityTopos_tfae.{0, 2}.out 1 2).1 hX, isInfinityTopos_iff_giraudAxioms.{0, 2}.1 hX⟩

end

end HigherToposTheory.Examples.GiraudTheorem
