module

import HigherToposTheory.Chapter5.PresentableFibrationSections
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces

/-!
# Examples for HTT Proposition 5.5.3.17

[HTT Proposition 5.5.3.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=489)
(April 9, 2017, printed p. 471) applies to the product presentable fibration
`snd spaces.{0} S : spaces.{0} ⊗ S ⟶ S` over every small simplicial set `S`, here the
universe lift of any `K : SSet.{0}`. Earlier unconditional cases in
`LiteralPresentableSections` required `S` to be the nerve of a finite poset or `Λ[2, 1]`; the
examples below include the boundary `∂Δ[2]`, which is neither.
-/

open CategoryTheory CartesianMonoidalCategory Limits SSet
open HigherToposTheory HigherToposTheory.PresentableFibrationSections
open HigherToposTheory.LiteralPresentableSections
open HigherToposTheory.PresentableSectionLocalization
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.PresentableFibrationSections

noncomputable section

/-- The universe lift of a simplicial set in `SSet.{0}` is degreewise `0`-small. -/
instance small_uliftFunctor_obj (K : SSet.{0}) :
    FunctorToTypes.Small.{0} ((SSet.uliftFunctor.{1, 0}).obj K) :=
  fun d ↦ Small.mk' (Equiv.ulift : ULift.{1} (K.obj d) ≃ K.obj d)

/-- The projection `spaces.{0} ⊗ S ⟶ S` is a presentable fibration for every `S`. -/
theorem isPresentableFibration_snd_spaces (S : SSet.{1}) :
    PresentableFibrations.IsPresentableFibration.{0, 1} (snd spaces.{0} S) :=
  PresentableFibrations.isPresentableFibration_snd_of_presentable _ _
    isPresentableQuasicategory_spaces

/-- Both printed clauses for the spaces-valued product fibration over the universe lift of any
`K : SSet.{0}`: the section ∞-category is presentable and the Cartesian sections (here, the
diagrams `S ⟶ spaces` inverting every edge) form an accessible localization. -/
example (K : SSet.{0}) :
    let p := snd spaces.{0} ((SSet.uliftFunctor.{1, 0}).obj K)
    (IsIndAccessible.{0} (sectionSpace p (𝟙 _)) ∧ AdmitsSmallColimits.{0, 1} (sectionSpace p (𝟙 _)))
      ∧ IsAccessibleLocalization.{0} (cartesianSectionsProperty p) :=
  ⟨(proposition_5_5_3_17 (isPresentableFibration_snd_spaces _)).1,
    (proposition_5_5_3_17 (isPresentableFibration_snd_spaces _)).2.1⟩

/-- The case `K = ∂Δ[2]`, the boundary of the `2`-simplex, which is not the nerve of a poset. -/
example :
    IsStronglyReflectiveSubcategory.{0, 1}
      (cartesianSectionsProperty
        (snd spaces.{0} ((SSet.uliftFunctor.{1, 0}).obj (∂Δ[2] : SSet.{0})))) :=
  (proposition_5_5_3_17 (isPresentableFibration_snd_spaces _)).2.2

end

end HigherToposTheory.Examples.PresentableFibrationSections
