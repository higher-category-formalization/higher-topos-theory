module

public import HigherToposTheory.Chapter3.RelativeNerveQuillen

/-!
# Covariant fibrations of relative nerves

[HTT Corollary 3.2.5.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=221)
uses the original relative nerve as the right adjoint of a Quillen adjunction.
The transition maps of a tower of pointwise Kan diagrams can therefore be
used as left fibrations in HTT Lemma 5.3.4.11.
-/

public section

open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeNerve

variable {C : Type u} [SmallCategory C]

/-- A pointwise Kan fibration induces a covariant fibration on the literal
relative nerve map over the nerve of the index category. -/
theorem covariantHFibrations_relativeNerveMap {F G : C ⥤ SSet.{u}} (η : F ⟶ G)
    (hη : ∀ c, Fibration (η.app c)) :
    covariantHFibrations (nerve C) (relativeNerveFunctor.map η) := by
  obtain ⟨M, _, _, hM, hQ, _, _⟩ := exists_relativeNerveQuillenEquivalence C
  let := M
  let := projectiveKanQuillenModelCategory C
  have hProjective : fibrations (C ⥤ SSet.{u}) η := by
    rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
    exact fun c ↦ (SSet.modelCategoryQuillen.fibration_iff (η.app c)).1 (hη c)
  rw [← hM, ← trivialCofibrations_rlp]
  intro A B i hi
  apply (adjunction.hasLiftingProperty_iff i η).1
  rw [← trivialCofibrations_rlp] at hProjective
  exact hProjective _ (hQ.map_trivialCofibration i hi)

/-- The original map of total spaces of a pointwise Kan fibration is a left fibration. -/
theorem isLeftFibration_relativeNerveMap {F G : C ⥤ SSet.{u}} (η : F ⟶ G)
    (hη : ∀ c, Fibration (η.app c)) :
    IsLeftFibration (relativeNerveMap η) :=
  isLeftFibration_of_covariantHFibrations (covariantHFibrations_relativeNerveMap η hη)

/-- The original projection of the relative nerve of a pointwise Kan diagram
is a left fibration. -/
theorem isLeftFibration_relativeNerveProjection (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).KanComplex) :
    IsLeftFibration (relativeNerveProjection F) :=
  (isLeftFibration_iff_leftFibrations _).2 (leftFibrations_relativeNerveProjection F hF)

end HigherToposTheory.RelativeNerve
