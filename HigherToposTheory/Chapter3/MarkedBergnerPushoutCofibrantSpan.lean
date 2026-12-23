module

public import HigherToposTheory.Chapter2.JoyalBergnerComparison
public import HigherToposTheory.Chapter1.ProperModelCategories

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet

universe u

namespace HigherToposTheory.JoyalBergner

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

/-- Factor the other leg of a Bergner cofibration attachment. The actual
comparison of pushouts is a Bergner weak equivalence and has both exact
boundary equations. -/
theorem exists_cellularSpan_of_pushout [ModelCategory SmallSimplicialCategory.{u}]
    (hLP : IsLeftProper SmallSimplicialCategory.{u})
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences)
    {A B C P : SmallSimplicialCategory.{u}} {i : A ⟶ B} {j : A ⟶ C}
    {l : B ⟶ P} {r : C ⟶ P} (s : IsPushout i j l r)
    (hi : weakSaturation.{u} bergnerGenerators i) :
    ∃ (C' : SmallSimplicialCategory.{u}) (j₁ : A ⟶ C') (j₂ : C' ⟶ C)
      (l' : B ⟶ pushout i j₁) (r' : C' ⟶ pushout i j₁) (t : pushout i j₁ ⟶ P),
      weakSaturation.{u} bergnerGenerators j₁ ∧ bergnerWeakEquivalences j₂ ∧
      bergnerWeakEquivalences t ∧ IsPushout i j₁ l' r' ∧
        j₁ ≫ j₂ = j ∧ l' ≫ t = l ∧ r' ≫ t = j₂ ≫ r := by
  let d := factorizationData (cofibrations SmallSimplicialCategory.{u})
    (trivialFibrations SmallSimplicialCategory.{u}) j
  let a := d.i
  let b := d.p
  let l' := pushout.inl i a
  let r' := pushout.inr i a
  have h : i ≫ l = a ≫ (b ≫ r) :=
    s.w.trans ((congrArg (· ≫ r) d.fac).symm.trans (Category.assoc _ _ _))
  let t := pushout.desc l (b ≫ r) h
  have hl : l' ≫ t = l := pushout.inl_desc _ _ _
  have hr : r' ≫ t = b ≫ r := pushout.inr_desc _ _ _
  have s' : IsPushout i a l' r' := IsPushout.of_hasPushout _ _
  have sout : IsPushout (a ≫ b) i r (l' ≫ t) := by
    rw [d.fac, hl]
    exact s.flip
  have sb : IsPushout r' b t r := (sout.of_left hr.symm s'.flip).flip
  have hcof : cofibrations SmallSimplicialCategory.{u} r' :=
    (cofibrations SmallSimplicialCategory.{u}).of_isPushout s'.flip (hC.symm ▸ hi)
  have hbt : WeakEquivalence t := (isLeftProper_iff _).1 hLP sb
    ((cofibration_iff _).2 hcof) ((weakEquivalence_iff _).2 d.hp.2)
  exact ⟨d.Z, a, b, l', r', t, hC ▸ d.hi, hW ▸ d.hp.2,
    hW ▸ (weakEquivalence_iff _).1 hbt, s', d.fac, hl, hr⟩

end
end HigherToposTheory.JoyalBergner
