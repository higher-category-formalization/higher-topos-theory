module

import HigherToposTheory.Chapter6.SheafPushforwardCriterion
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.RightExact

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.RepresentableSubobjects HigherToposTheory.GeneratedSieveImage
  HigherToposTheory.SiteSheaves HigherToposTheory.SheafPushforwardCriterion
open scoped Simplicial

namespace SheafPushforwardCriterionExamples

universe u

/-- HTT Lemma 6.2.3.19 for the identity of `𝒫(C)`: every presheaf is a sheaf exactly when, for
each family generating a covering sieve, the coproduct map `∐ j(C_α) ⟶ j(C)` is an effective
epimorphism of `𝒫(C)`. -/
example (C : SSet.{u}) [C.Quasicategory] (J : InfinityGrothendieckTopology C) :
    (∀ F : (PresheafAmbient.presheaves.{u, u + 1} C) _⦋0⦌,
      ULift.down F ∈ (sheavesOnSite J).obj (op ⦋0⦌)) ↔
      ∀ (c : C _⦋0⦌) (A : Type u) (f : A → (pointSlice c) _⦋0⦌), generated f ∈ J.sieves c →
        ∀ Q : ImageCoproductCone f (𝟙 _), IsEffectiveEpimorphism Q.arrow := by
  have hP := isInfinityTopos_presheaves C
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
    PresheafAmbient.presheaves_quasicategory C
  exact mem_sheavesOnSite_iff_isEffectiveEpimorphism_imageCone J hP
    (isQuasicategoryLeftAdjoint_of_iso (Iso.refl _)) (isLeftExact_of_isIso _)

/-- The coproduct of the images of the Yoneda arrows always exists, so condition (2) is never
vacuous: in an ∞-topos receiving a sheaf-valued pushforward, its induced map is an effective
epimorphism for every covering family. -/
example (C : SSet.{u}) [C.Quasicategory] (J : InfinityGrothendieckTopology C) {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {fStar : X ⟶ PresheafAmbient.presheaves.{u, u + 1} C}
    {fInv : PresheafAmbient.presheaves.{u, u + 1} C ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint fInv fStar) (hLex : IsLeftExact fInv)
    (h1 : ∀ x : X _⦋0⦌, ULift.down (fStar.app (op ⦋0⦌) x) ∈ (sheavesOnSite J).obj (op ⦋0⦌))
    (c : C _⦋0⦌) (A : Type u) (f : A → (pointSlice c) _⦋0⦌) (hf : generated f ∈ J.sieves c) :
    IsEffectiveEpimorphism (imageCone hAdj (coproductCone.{u, u + 1} f)).arrow :=
  (mem_sheavesOnSite_iff_isEffectiveEpimorphism_imageCone J hX hAdj hLex).1 h1 c A f hf _

end SheafPushforwardCriterionExamples
