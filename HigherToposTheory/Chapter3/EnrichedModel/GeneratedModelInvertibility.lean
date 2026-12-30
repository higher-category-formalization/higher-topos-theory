module

public import HigherToposTheory.Chapter3.EnrichedModel.ImageDerivedInvertibility
public import HigherToposTheory.Chapter3.EnrichedModel.ImageModelLocalizedPoints

/-! # Invertibility for the actual generated enlargement -/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

universe w v u u'

noncomputable section

attribute [local instance] enrichedCategory

variable {S : Type u} {T : Type u'} [Category.{w} S] [Category.{max w v} T]
  [MonoidalCategory S] [MonoidalCategory T] [ModelCategory S]
  [(weakEquivalences S).IsMonoidal] [IsCofibrant (𝟙_ S)]
  [ModelCategory (Enr (V := S))] [ModelCategory (Enr (V := T))]
  [IsLocallyPresentable.{w} S] [HasColimitsOfSize.{max w v, max w v} T]
  [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorLeft X)]
  [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorRight X)]
  [∀ X : T, PreservesColimitsOfSize.{max w v, max w v} (tensorLeft X)]
  [∀ X : T, PreservesColimitsOfSize.{max w v, max w v} (tensorRight X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorLeft X)]
  [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorRight X)]
  [HasColimitsOfSize.{max w v, max w v} (Enr (V := T))]
  {J : S ⥤ T} [J.Monoidal] [PreservesLimit (Functor.empty.{0} S) J]

set_option maxHeartbeats 700000 in
/-- The generated target model satisfies enriched invertibility under the
stated enriched-model comparisons. The common rank, localization Hom
comparison and initial comparison come from the original shared core and
generating families. Terminal preservation and the target enriched-model
data are explicit inputs. -/
theorem SharedSmallCore.imageModelStructure_enrichedInvertibility
    (h : SharedSmallCore J) (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : h.rank ≤ κ)
    (G : Bool → MorphismProperty S) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
    (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ)
    (hI : (G true).rlp = trivialFibrations S) (hJ : (G false).rlp = fibrations S)
    (hTMonoidal : letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
      (weakEquivalences T).IsMonoidal)
    (hSourceW : weakEquivalences (Enr (V := S)) = enrichedWeakEquivalences S)
    (hTargetW : letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
      letI := hTMonoidal
      weakEquivalences (Enr (V := T)) = enrichedWeakEquivalences T)
    (hSourceProper : IsLeftProper (Enr (V := S))) (hTargetProper : IsLeftProper (Enr (V := T)))
    (hEnrC : cofibrations (Enr (V := S)) ≤
      (cofibrations (Enr (V := T))).inverseImage (changeBaseLift.{w, v} J))
    (hSourceInv : EnrichedInvertibility (V := S)) :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    letI := hTMonoidal
    EnrichedInvertibility (V := T) := by
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  let := hTMonoidal
  let : PreservesColimitsOfSize.{w, w} J := h.preservesColimits
  let : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  obtain ⟨μ, hμ, hκμ, hUnit, hPoints⟩ :=
    h.exists_imageModelStructure_localizedPoints_rank κ hκ G hG hleft hright hI hJ
  let : Fact μ.IsRegular := hμ
  let : Fact (Cardinal.lift.{v, w} μ).IsRegular := ⟨Cardinal.IsRegular.lift hμ.out⟩
  let : IsCardinalPresentable (𝟙_ T) (Cardinal.lift.{v, w} μ) := hUnit
  let : (localizedPoints (𝟙_ T)).IsCardinalAccessible (Cardinal.lift.{v, w} μ) := hPoints
  let d := factorizationData (cofibrations (Enr (V := S))) (trivialFibrations (Enr (V := S)))
    (walkingArrowToIsomorphism S)
  let interval : EnrichedLocalizationInterval S :=
    ⟨d.Z, d.i, d.p, d.fac, (cofibration_iff _).2 d.hi, (weakEquivalence_iff _).2 d.hp.2⟩
  intro C f _ _
  exact SharedSmallCore.enrichedInvertibility_of_imageHomComparison J hEnrC h μ (hκ.trans hκμ)
    (h.imageModelStructure_preservesWeakEquivalences κ hκ G hG hleft hright hI hJ)
    (h.imageModelStructure_localization_map_bijective κ hκ G hG hleft hright hI hJ)
    hSourceW hTargetW hSourceProper hTargetProper interval hSourceInv f

end

end HigherToposTheory.EnrichedModel
