module

import HigherToposTheory.Chapter6.EffectiveRelationsInSets

/-!
Actual quotient of four elements by their first-coordinate labels.
The original relation projections are the kernel pair, and the pushout
descender recovers each label, not merely the quotient cardinality.
-/

open CategoryTheory Limits HigherToposTheory

namespace HigherToposTheory.Examples.EffectiveRelationQuotientValues

noncomputable section

private abbrev X := Bool × Bool
private def sameFirst (a b : X) : Prop := a.1 = b.1
private abbrev p₁ := TypeCat.p₁OfRel sameFirst
private abbrev p₂ := TypeCat.p₂OfRel sameFirst
private def e : EquivalenceRelation p₁ p₂ :=
  TypeCat.EquivalenceRelation.ofEquivalence
    (show Equivalence sameFirst from ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h k ↦ h.trans k⟩)
private abbrev q := quotientOfTypeEquivalenceRelation e

theorem mergesSameLabel : q (false, false) = q (false, true) :=
  (quotientOfTypeEquivalenceRelation_eq_iff e _ _).2
    ⟨⟨((false, false), (false, true)), rfl⟩, rfl, rfl⟩

theorem retainsDistinctLabels : q (false, false) ≠ q (true, false) := by
  intro h
  obtain ⟨r, hr₁, hr₂⟩ := (quotientOfTypeEquivalenceRelation_eq_iff e _ _).1 h
  have hx : r.val.1 = (false, false) := hr₁
  have hy : r.val.2 = (true, false) := hr₂
  have hR : r.val.1.1 = r.val.2.1 := r.property
  rw [hx, hy] at hR
  cases hR

theorem actualKernelPair : IsKernelPair q p₁ p₂ :=
  isKernelPair_quotientOfTypeEquivalenceRelation e

theorem actualPushout : IsPushout p₁ p₂ q q :=
  isPushout_quotientOfTypeEquivalenceRelation e

private def label : X ⟶ Bool := TypeCat.ofHom Prod.fst
private theorem label_coequalizes : p₁ ≫ label = p₂ ≫ label := by
  ext r
  exact r.property
private def quotientLabel : Quotient (setoidOfTypeEquivalenceRelation e) ⟶ Bool :=
  actualPushout.desc label label label_coequalizes

/-- The descender through the actual pushout takes the original quotient
classes to the prescribed first-coordinate values. -/
theorem actualDescLabels :
    quotientLabel (q (false, true)) = false ∧ quotientLabel (q (true, false)) = true := by
  have h := actualPushout.inl_desc label label label_coequalizes
  change q ≫ quotientLabel = label at h
  constructor
  · exact congrArg (fun f : X ⟶ Bool => f (false, true)) h
  · exact congrArg (fun f : X ⟶ Bool => f (true, false)) h

end
end HigherToposTheory.Examples.EffectiveRelationQuotientValues
