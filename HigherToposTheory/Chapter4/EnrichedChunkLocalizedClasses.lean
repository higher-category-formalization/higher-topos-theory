module

public import HigherToposTheory.Chapter4.EnrichedChunkInclusion
public import HigherToposTheory.Chapter4.EnrichedChunkReplacement

/-!
# Comparing strict representatives in a small chunk

The ambient model localization determines equality of strict representatives
in a bifibrant chunk. For the reverse implication, the chunk can first be
closed under the test diagram factorizations, preserving its essential image.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedChunkPathObject
open HigherToposTheory.JoyalBergner

universe s a h

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] [IsLocallyPresentable.{s} A] [LocallySmall.{s} A]
  {U : ObjectProperty A} [Small.{s} U.FullSubcategory]
  {D : SmallSimplicialCategory.{s}} [ModelCategory SmallSimplicialCategory.{s}] [IsCofibrant D]
  (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
  (hT : T.IsModelCompatible)
  (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
  (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
  (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
  (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences)

local notation "L" => MorphismProperty.Q bergnerWeakEquivalences

include hC hW in
/-- A projective weak-equivalence class of strict bifibrant-valued diagrams
determines a single localized enriched map, even when the ambient chunk
only has its own chunk operations. -/
theorem localized_eq_of_projective_diagrams_iso
    (K : SimplicialChunk U)
    (F G : EnrichedFunctor SSet.{s} D (BifibrantChunk U))
    (he : letI := (projectiveModel D T R hT I J hI hJ).model
      let Q := (weakEquivalences (EnrichedFunctorCategory SSet D A)).Q
      Nonempty (Q.obj (underlyingDiagram F) ≅ Q.obj (underlyingDiagram G))) :
    (L).map (shrinkTarget F) = (L).map (shrinkTarget G) := by
  let : ObjectProperty.Small.{s} U := small_of_injective
    (f := fun x : Subtype U ↦ (⟨x.val, x.property⟩ : U.FullSubcategory))
    (fun _ _ e ↦ Subtype.ext (congrArg ObjectProperty.FullSubcategory.obj e))
  let M := projectiveModel D T R hT I J hI hJ
  obtain ⟨V, hUV, hV, ⟨K'⟩, hk, hess⟩ :=
    exists_small_simultaneous_simplicial_chunks (fun _ : Unit ↦ D) T R hT I J hI hJ U
  let := hV
  let : Small.{s} V.FullSubcategory := small_of_injective
    (f := fun x : V.FullSubcategory ↦ (⟨x.obj, x.property⟩ : Subtype V))
    (fun _ _ e ↦ ObjectProperty.FullSubcategory.ext (congrArg Subtype.val e))
  obtain ⟨KD⟩ := hk ()
  let i := fullInclusion (show bifibrantObjects U ≤ bifibrantObjects V from
    fun x hx ↦ ⟨hUV x hx.1, hx.2⟩)
  have H : bergnerWeakEquivalences (smallMap i) :=
    smallBifibrantInclusion_bergnerWeakEquivalences T R hT K K' hUV hess
  let : IsIso ((L).map (smallMap i)) := Localization.inverts L bergnerWeakEquivalences _ H
  have he₁ : underlyingDiagram (F.comp SSet.{s} i) = underlyingDiagram F := by
    apply congrArg of
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    change (F.map x y ≫ 𝟙 _) ≫ 𝟙 _ = F.map x y
    simp
  have he₂ : underlyingDiagram (G.comp SSet.{s} i) = underlyingDiagram G := by
    apply congrArg of
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    change (G.map x y ≫ 𝟙 _) ≫ 𝟙 _ = G.map x y
    simp
  rw [← cancel_mono ((L).map (smallMap i)), ← Functor.map_comp, ← Functor.map_comp,
    shrinkTarget_comp_smallMap, shrinkTarget_comp_smallMap]
  apply (localized_eq_iff_projective_diagrams_iso M R hT K' KD hC hW _ _).2
  simpa only [he₁, he₂] using he

end

end HigherToposTheory.StrictSimplicialDiagrams
