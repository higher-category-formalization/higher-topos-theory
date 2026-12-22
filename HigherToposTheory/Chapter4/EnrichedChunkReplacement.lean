module

public import HigherToposTheory.Chapter4.BergnerProjectiveRestriction
public import HigherToposTheory.Chapter4.EnrichedChunkHomotopyClasses

/-!
# Localized equality after replacing the enriched index

For strict functors to the original bifibrant chunk, equality in the Bergner
localization is detected by the projective diagram localization. The reverse
implication uses the chunk closure for the original index, so no closure
condition on the replacement index is needed.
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
  [ModelCategory A] [IsLocallyPresentable.{s} A]
  {C : SmallSimplicialCategory.{s}} {U : ObjectProperty A} [Small.{s} U.FullSubcategory]
  (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
  (M : ProjectiveModel C T)
  [ModelCategory SmallSimplicialCategory.{s}]
  (hT : T.IsModelCompatible)
  (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
  (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences)

local notation "L" => MorphismProperty.Q bergnerWeakEquivalences

omit [ModelCategory SmallSimplicialCategory.{s}] in
/-- Shrinking the target commutes with precomposition on the original shape. -/
theorem shrinkTarget_precomp {D E : SmallSimplicialCategory.{s}}
    {B : Type a} [EnrichedCategory SSet.{s} B] [Small.{s} B]
    (p : D ⟶ E) (F : EnrichedFunctor SSet.{s} E B) :
    shrinkTarget (p.comp SSet.{s} F) = p ≫ shrinkTarget F := by
  apply (Function.LeftInverse.injective toOriginal_shrinkTarget)
  change (shrinkTarget (p.comp SSet.{s} F)).comp SSet.{s} (toOriginal B) =
    p.comp SSet.{s} ((shrinkTarget F).comp SSet.{s} (toOriginal B))
  rw [shrinkTarget_toOriginal]
  exact congrArg (fun g ↦ p.comp SSet.{s} g) (shrinkTarget_toOriginal F).symm

include R hT hC hW in
/-- Equality of localized strict functors implies that the original diagrams
are isomorphic in the literal projective localization. The good path is
taken on the actual Bergner cofibrant replacement and its span is descended
using literal restriction. -/
theorem projective_diagrams_iso_of_localized_eq
    (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
    (K₀ : SimplicialChunk U) (F G : EnrichedFunctor SSet.{s} C (BifibrantChunk U))
    (he : (L).map (shrinkTarget F) = (L).map (shrinkTarget G)) :
    letI := M.model
    let Q := (weakEquivalences (EnrichedFunctorCategory SSet C A)).Q
    Nonempty (Q.obj (underlyingDiagram F) ≅ Q.obj (underlyingDiagram G)) := by
  let D := CofibrantObject.HoCat.resolutionObj C
  let p : D ⟶ C := CofibrantObject.HoCat.pResolutionObj C
  let N := projectiveModel D T R hT I J hI hJ
  have hpre : (L).map (shrinkTarget (p.comp SSet.{s} F)) =
      (L).map (shrinkTarget (p.comp SSet.{s} G)) := by
    simp only [shrinkTarget_precomp, Functor.map_comp, he]
  apply (bergnerCofibrantReplacement_diagramIso_iff T R C hC hT I J hI hJ
    N M (underlyingDiagram F) (underlyingDiagram G)).1
  exact projective_diagrams_iso_of_localized_eq_of_isCofibrant N R hT K₀ hC hW
    (p.comp SSet.{s} F) (p.comp SSet.{s} G) hpre

include R hT hC hW in
/-- Equality of two strict representatives in the Bergner localization is
equivalent to equality of their projective weak-equivalence classes, with
chunk closure on the original index. -/
theorem localized_eq_iff_projective_diagrams_iso_of_replacement
    (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
    (K₀ : SimplicialChunk U)
    (K : letI := M.model; SimplicialChunk (diagramsIn C U))
    (F G : EnrichedFunctor SSet.{s} C (BifibrantChunk U)) :
    letI := M.model
    let Q := (weakEquivalences (EnrichedFunctorCategory SSet C A)).Q
    (L).map (shrinkTarget F) = (L).map (shrinkTarget G) ↔
      Nonempty (Q.obj (underlyingDiagram F) ≅ Q.obj (underlyingDiagram G)) := by
  let := M.model
  constructor
  · exact projective_diagrams_iso_of_localized_eq T R M hT hC hW I J hI hJ K₀ F G
  · rintro ⟨e⟩
    obtain ⟨Z, hZ, hZc, ⟨l, hl⟩, ⟨r, hr⟩⟩ := M.exists_diagramSpan_of_iso R K F G e
    let := hl
    let := hr
    exact localized_eq_of_diagramSpan T R hT (SimplicialChunk.pathProductFactorization T K₀)
      M.weakEquivalences_eq F G Z hZ hZc l r

end

end HigherToposTheory.StrictSimplicialDiagrams
