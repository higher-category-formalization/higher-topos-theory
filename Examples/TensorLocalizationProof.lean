module

import HigherToposTheory.Chapter3.EnrichedModel.TensorLocalizationProof
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory

/-!
# HTT Lemma A.3.5.14 for an excellent model category: the hypotheses are met

`HigherToposTheory.EnrichedModel.weakEquivalence_tensorLocalizationMap` is stated for an arbitrary
excellent model category `S` and an attachment `i : [1]_S ⟶ E` of the walking arrow as in HTT
Section A.3.5. Such an attachment exists over every `S`: factor `[1]_S ⟶ [1]_S^≃` into a
cofibration followed by a trivial fibration. For `C = D = [1]_S` and `W` its nonidentity arrow,
the canonical map `([1]_S ⊗ [1]_S)[W'⁻¹] ⟶ [1]_S[W⁻¹] ⊗ [1]_S` is then a weak equivalence. The
Kan–Quillen model structure on simplicial sets is excellent (`isExcellentModelCategory_kan`),
and the instance arguments of the statement are supplied from it.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedModel

universe w u

namespace HigherToposTheory.Examples.TensorLocalizationProof

noncomputable section

attribute [local instance] enrichedCategory

section General

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]

/-- The family `W` with the single member `[1]_S ⟶ [1]_S`. -/
def ψ : PUnit.{w + 1} → (walkingArrow (𝟙_ S) ⟶ walkingArrow.{w} (𝟙_ S)) :=
  fun _ ↦ 𝟙 _

/-- Over every excellent `S` there is an attachment of the walking arrow as in Section A.3.5, and
for it the map `([1]_S ⊗ [1]_S)[W'⁻¹] ⟶ [1]_S[W⁻¹] ⊗ [1]_S` is a weak equivalence. -/
theorem exists_attachment (hS : IsExcellentModelCategory S) :
    letI := hS.enrichedModel
    ∃ (E : EnrichedCat.{w,u,w} S) (i : walkingArrow (𝟙_ S) ⟶ E)
      (e : E ⟶ walkingIsomorphism S), Cofibration i ∧ WeakEquivalence e ∧
      i ≫ e = walkingArrowToIsomorphism S ∧
      WeakEquivalence (tensorLocalizationMap i ψ (walkingArrow.{w} (𝟙_ S))) := by
  let := hS.enrichedModel
  let h := factorizationData (cofibrations _) (trivialFibrations _)
    (walkingArrowToIsomorphism S)
  have : Cofibration h.i := (cofibration_iff _).2 h.hi
  have : WeakEquivalence h.p := (weakEquivalence_iff _).2 h.hp.2
  exact ⟨h.Z, h.i, h.p, inferInstance, inferInstance, h.fac,
    weakEquivalence_tensorLocalizationMap hS h.i h.p h.fac inferInstance inferInstance ψ _⟩

end General

attribute [local instance] kanQuillenModelCategory isMonoidal_weakEquivalences_kan
  preservesColimits_tensorLeft_sset preservesColimits_tensorRight_sset

/-- The general statement applies to simplicial sets with the Kan–Quillen model structure. -/
example : letI := isExcellentModelCategory_kan.{0}.enrichedModel
    ∃ (E : SmallSimplicialCategory.{0}) (i : walkingArrow (𝟙_ SSet.{0}) ⟶ E)
      (e : E ⟶ walkingIsomorphism SSet.{0}), Cofibration i ∧ WeakEquivalence e ∧
      i ≫ e = walkingArrowToIsomorphism SSet.{0} ∧
      WeakEquivalence (tensorLocalizationMap i ψ (walkingArrow.{0} (𝟙_ SSet.{0}))) :=
  exists_attachment isExcellentModelCategory_kan

end

end HigherToposTheory.Examples.TensorLocalizationProof
