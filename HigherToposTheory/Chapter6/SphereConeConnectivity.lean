module

public import HigherToposTheory.Chapter6.SpacesSliceHomotopyGroups
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.SpacesSliceMappingModel

/-!
# Independence of the sphere cone in the connectivity test

In HTT Definition 6.5.1.1 and Lemma 6.5.3.10 one must compare an evaluated
limit with a possibly different limit witnessing vanishing. Restriction
along the last vertex gives an actual functor to the point slice, so the
isomorphism between the two limiting cones identifies the sources of
the two localization units in that slice.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex)

universe u

namespace HigherToposTheory

open SpacesSliceMapping

noncomputable section

variable {D : SSet.{u}} {v : D _⦋0⦌} {k : ℕ}

local notation "P" => Δ[0]
local notation "S" => (∂Δ[k + 1] : SSet)

/-- The restriction of a sphere cone to the last vertex is the slice
object classified by its evaluation edge. -/
private theorem sphereCone_restrict (q : simplicialJoin P S ⟶ D)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const v)
    {a : D _⦋0⦌} (ev : Edge a v)
    (he : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge k ≫ q) :
    (simplicialOvercategoryRestrict (SSet.const (boundaryLastVertex k) : P ⟶ S)
      (SSet.comp_const _ v)).app (op ⦋0⦌)
        ((simplicialOvercategoryVertexEquiv (SSet.const v : S ⟶ D)).symm ⟨q, hq⟩) =
      overcategoryVertex ev := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex, he,
    simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
    Equiv.apply_symm_apply]
  change _ = (simplicialJoinStdIso 0 0).hom ≫
    ((simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map
      (𝟙 P ×ₘ SSet.const (boundaryLastVertex k))) ≫ q
  rw [Category.assoc, Iso.hom_inv_id_assoc]

/-- HTT Definition 6.5.1.1 can be tested on *any* chosen limiting sphere
cone with the specified last-vertex evaluation edge. -/
theorem hasTrivialHomotopyGroup_iff_sphereCone [D.Quasicategory]
    (q : simplicialJoin P S ⟶ D) (hq : simplicialJoinInr _ _ ≫ q = SSet.const v)
    (hl : IsLimitDiagram q) {a : D _⦋0⦌} (ev : Edge a v)
    (he : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge k ≫ q) :
    HasTrivialHomotopyGroup v k ↔ HasFinalRelativeTruncation 0 ev := by
  refine ⟨?_, fun ht ↦ ⟨q, hq, hl, a, ev, he, ht⟩⟩
  rintro ⟨q', hq', hl', a', ev', he', t, ht, unit, hu⟩
  let p := (SSet.const v : S ⟶ D)
  let z := (SSet.const v : P ⟶ D)
  let := quasicategory_simplicialOvercategory p
  let := quasicategory_simplicialOvercategory z
  have term (c : simplicialJoin P S ⟶ D) (hc : simplicialJoinInr _ _ ≫ c = p)
      (hlim : IsLimitDiagram c) : Nonempty (Limits.IsTerminal
        (HomotopyCategory.mk ((simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩))) := by
    have hf : IsInfinityLimit p ((simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩) := by
      rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
      exact hlim
    exact ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hf)).isTerminal_homotopyCategory
  obtain ⟨t₁⟩ := term q hq hl
  obtain ⟨t₂⟩ := term q' hq' hl'
  let r : simplicialOvercategory p ⟶ simplicialOvercategory z :=
    simplicialOvercategoryRestrict (SSet.const (boundaryLastVertex k)) (SSet.comp_const _ v)
  have i : HomotopyCategory.mk (overcategoryVertex ev) ≅
      HomotopyCategory.mk (overcategoryVertex ev') := by
    rw [← sphereCone_restrict q hq ev he, ← sphereCone_restrict q' hq' ev' he']
    exact (mapHomotopyCategory r).mapIso (t₁.uniqueUpToIso t₂)
  exact ⟨t, ht, exists_isLocalizationMorphism_of_sourceIso _ unit hu i⟩

end

end HigherToposTheory
