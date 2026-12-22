module

public import HigherToposTheory.Chapter4.CoherentUnstraighteningEquivalence
public import HigherToposTheory.Chapter4.SliceEnrichedMappingGluing

/-!
# Gluing the original enriched Hom under coherent unstraightening

The mapping-space square in the proof of
[HTT Proposition 2.2.3.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=103)
uses the strict pullbacks of the two unstraightened right fibrations. Its
universal property recovers the original enriched image of every parameterized
transformation from the two restrictions of its unstraightened family.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits
open scoped Simplicial SSet.modelCategoryQuillen SimplicialUnstraightening

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A B T S : SSet.{u}}

local notation "Un" => coherentUnstraighteningRightFibrationFunctor S

variable (F G : ProjectivelyBifibrantCoherentDiagrams S)

local notation "P" => Subtype.val (EnrichedFunctor.obj Un F : CoherentUnstraighteningRightFibrations S)
local notation "Q" => Subtype.val (EnrichedFunctor.obj Un G : CoherentUnstraighteningRightFibrations S)

/-- The printed mapping-space square for the actual coherent unstraightening functor.
The four corners are the original slice mapping simplicial sets. -/
theorem coherentUnstraighteningEnrichedHom_isPullback
    {i : A ⟶ T} {k : A ⟶ B} {j : T ⟶ S} {b : B ⟶ S} [Mono k]
    (h : IsPushout i k j b) :
    IsPullback (sliceEnrichedMappingRestriction P Q j) (sliceEnrichedMappingRestriction P Q b)
      (sliceEnrichedMappingRestrictionTo P Q j i rfl)
      (sliceEnrichedMappingRestrictionTo P Q b k h.w.symm) :=
  isPullback_sliceEnrichedMappingRestriction P Q h

/-- The bottom leg of the original coherent unstraightening Hom square is a Kan fibration. -/
theorem coherentUnstraighteningEnrichedHom_gluing_fibration
    {i : A ⟶ T} {k : A ⟶ B} {j : T ⟶ S} {b : B ⟶ S} [Mono k]
    (h : IsPushout i k j b) :
    Fibration (sliceEnrichedMappingRestrictionTo P Q b k h.w.symm) :=
  sliceEnrichedMappingRestrictionTo_fibration P Q b k h.w.symm ((Un).obj G).property

/-- The pullback of the original unstraightened parameter family, represented
in the actual enriched Hom over the smaller base. -/
def coherentUnstraighteningEnrichedHomOnBaseChange (g : T ⟶ S) {K : SSet.{u}}
    (a : SimplicialPresheaf.ParameterizedTransformation F.val.presheaf G.val.presheaf K) :
    K ⟶ sliceEnrichedMapping ((Over.pullback g).obj P) ((Over.pullback g).obj Q) :=
  (sliceSimplicialMappingHomEquiv _ _ K).symm
    (sliceSimplicialTensorHomBaseChange P Q g
      (Over.homMk (coherentUnstraighteningParameterizedMap F.val.presheaf (𝟙 _) a)
        (coherentUnstraighteningParameterizedMap_over _ _ _)))

/-- Restricting the original enriched image agrees at every parameter with
the actual base change of the original unstraightened family. -/
theorem coherentUnstraighteningEnrichedHom_restrict_parameter (g : T ⟶ S) {K : SSet.{u}}
    (a : SimplicialPresheaf.ParameterizedTransformation F.val.presheaf G.val.presheaf K) :
    (SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv a ≫ (Un).map F G) ≫
        sliceEnrichedMappingRestriction P Q g =
      coherentUnstraighteningEnrichedHomOnBaseChange F G g a := by
  apply (sliceSimplicialMappingHomEquiv _ _ K).injective
  rw [sliceEnrichedMappingRestriction_parameter, coherentUnstraighteningEnrichedHomOnBaseChange,
    Equiv.apply_symm_apply]
  exact congrArg (sliceSimplicialTensorHomBaseChange P Q g)
    (coherentUnstraighteningEnrichedHom_parameter (S := S) a)

/-- At every simplicial parameter, gluing the two pulled-back unstraightened
families gives exactly the image under the original enriched Hom map. -/
theorem coherentUnstraighteningEnrichedHom_glue_parameter
    {i : A ⟶ T} {k : A ⟶ B} {j : T ⟶ S} {b : B ⟶ S} [Mono k]
    (h : IsPushout i k j b) {K : SSet.{u}}
    (a : SimplicialPresheaf.ParameterizedTransformation F.val.presheaf G.val.presheaf K) :
    ∃ (w : coherentUnstraighteningEnrichedHomOnBaseChange F G j a ≫
          sliceEnrichedMappingRestrictionTo P Q j i rfl =
        coherentUnstraighteningEnrichedHomOnBaseChange F G b a ≫
          sliceEnrichedMappingRestrictionTo P Q b k h.w.symm),
      (coherentUnstraighteningEnrichedHom_isPullback F G h).lift
          (coherentUnstraighteningEnrichedHomOnBaseChange F G j a)
          (coherentUnstraighteningEnrichedHomOnBaseChange F G b a) w =
        SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv a ≫ (Un).map F G := by
  let hp := coherentUnstraighteningEnrichedHom_isPullback F G h
  have hj := coherentUnstraighteningEnrichedHom_restrict_parameter F G j a
  have hb := coherentUnstraighteningEnrichedHom_restrict_parameter F G b a
  have hw : coherentUnstraighteningEnrichedHomOnBaseChange F G j a ≫
        sliceEnrichedMappingRestrictionTo P Q j i rfl =
      coherentUnstraighteningEnrichedHomOnBaseChange F G b a ≫
        sliceEnrichedMappingRestrictionTo P Q b k h.w.symm := by
    rw [← hj, ← hb]
    simp only [Category.assoc]
    rw [hp.w]
  refine ⟨hw, hp.hom_ext ?_ ?_⟩
  · exact (hp.lift_fst _ _ hw).trans hj.symm
  · exact (hp.lift_snd _ _ hw).trans hb.symm

end

end HigherToposTheory
