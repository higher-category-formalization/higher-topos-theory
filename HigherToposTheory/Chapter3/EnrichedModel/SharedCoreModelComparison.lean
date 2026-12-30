module

public import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelStructure

import all HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementStability
import all HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelTests

/-! # Model classes under the shared-core enlargement functor -/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel.SharedSmallCore

universe w v u u'

variable {C : Type u} {D : Type u'} [Category.{w} C] [Category.{max w v} D]
  [IsLocallyPresentable.{w} C] [HasColimitsOfSize.{max w v, max w v} D]
  {F : C ⥤ D} (h : SharedSmallCore F)

include h in
/-- The generated left class agrees with the enlarged generated left class
on every image arrow. Preservation uses original-small colimits and
reflection uses the comparison of the right lifting classes. -/
theorem imageGenerators_rlp_llp_map_iff (G : MorphismProperty C)
    (hG : Small.{w} G.toSet) {X Y : C} (f : X ⟶ Y) :
    (imageGenerators F G).rlp.llp (F.map f) ↔ G.rlp.llp f := by
  let : IsSmall.{w} G := ⟨hG⟩
  let G' := imageGenerators F G
  have : Small.{w} G'.toSet := small_of_surjective (imageGenerator_surjective (F := F) G)
  let : IsSmall.{max w v} G' := ⟨small_max_of_small.{w, v}⟩
  have : Fact (Cardinal.lift.{v, w} h.rank).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have := h.isCardinalLocallyPresentable_target
  let : IsLocallyPresentable.{max w v} D := ⟨⟨Cardinal.lift.{v, w} h.rank, inferInstance, inferInstance⟩⟩
  let := h.preservesColimits
  refine ⟨rlp_llp_of_imageGenerators_map h.fullyFaithful G f, fun hf ↦ ?_⟩
  have hSat : weakSaturation.{w} G f :=
    (weakSaturation_eq_llp_rlp_of_isLocallyPresentable G).symm ▸ hf
  have hImage : weakSaturation.{max w v} G' (F.map f) :=
    CompatibleModelEnlargement.weakSaturation_map_le F G G'
      (fun a ↦ le_weakSaturation G' _ ⟨a⟩) f hSat
  exact weakSaturation_eq_llp_rlp_of_isLocallyPresentable G' ▸ hImage

/-- The actual comparison into the generated enlarged model preserves and
reflects weak equivalences, cofibrations, fibrations, trivial cofibrations
and trivial fibrations. The comparison uses the original functor `F`
with its original and enlarged universes. -/
theorem imageModelStructure_map_iff [ModelCategory C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : h.rank ≤ κ)
    (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
    (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ)
    (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C)
    {X Y : C} (f : X ⟶ Y) :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    (weakEquivalences D (F.map f) ↔ weakEquivalences C f) ∧
      (cofibrations D (F.map f) ↔ cofibrations C f) ∧
      (fibrations D (F.map f) ↔ fibrations C f) ∧
      (trivialCofibrations D (F.map f) ↔ trivialCofibrations C f) ∧
      (trivialFibrations D (F.map f) ↔ trivialFibrations C f) := by
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  have hw : weakEquivalences D (F.map f) ↔ weakEquivalences C f :=
    (h.weakEquivalences_iff_imageSmallObjectRight κ hκ (G true) (G false) hI hJ
      (hG false) (hleft false) f).symm
  have hc : cofibrations D (F.map f) ↔ cofibrations C f := by
    change (imageGenerators F (G true)).rlp.llp (F.map f) ↔ cofibrations C f
    rw [← trivialFibrations_llp (C := C), ← hI]
    exact h.imageGenerators_rlp_llp_map_iff (G true) (hG true) f
  have hf : fibrations D (F.map f) ↔ fibrations C f := by
    change (imageGenerators F (G false)).rlp (F.map f) ↔ fibrations C f
    rw [← hJ]
    exact imageGenerators_rlp_map_iff h.fullyFaithful (G false) f
  exact ⟨hw, hc, hf, and_congr hc hw, and_congr hf hw⟩

end HigherToposTheory.EnrichedModel.SharedSmallCore
