module

public import HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

variable {C D : Type*} [Category* C] [Category* D] [ModelCategory C] [ModelCategory D]
  {L : C ⥤ D} {R : D ⥤ C} {a : L ⊣ R} (h : IsQuillenAdjunction a)

/-- A local comparison of Quillen equivalence gives an actual weak
map from each cofibrant object to the original right adjoint of
a fibrant object. -/
private theorem exists_weakEquivalence_rightFibrantImage
    (hc : h.WeakEquivalenceCriterion) (X : C) [IsCofibrant X] :
    ∃ (F : D) (f : X ⟶ R.obj F), IsFibrant F ∧ WeakEquivalence f := by
  let F := FibrantObject.HoCat.resolutionObj (L.obj X)
  let g := FibrantObject.HoCat.iResolutionObj (L.obj X)
  let : IsFibrant F := inferInstanceAs (IsFibrant (FibrantObject.HoCat.resolutionObj _))
  let f := a.homEquiv X F g
  refine ⟨F, f, inferInstance, (hc X F f).2 ?_⟩
  change WeakEquivalence ((a.homEquiv X F).symm ((a.homEquiv X F) g))
  rw [Equiv.symm_apply_apply]
  exact inferInstanceAs (WeakEquivalence (FibrantObject.HoCat.iResolutionObj _))

/-- Full faithfulness at the original fibrant images supplies the
precise localized overlap isomorphism between the input diagrams. -/
private theorem exists_fibrantLocalizedIso_preimage (hc : h.WeakEquivalenceCriterion)
    {F G : D} [IsFibrant F] [IsFibrant G]
    (e : Q[C].obj (R.obj F) ≅ Q[C].obj (R.obj G)) :
    ∃ f : Q[D].obj F ≅ Q[D].obj G, fibrantLocalizedMap h f.hom = e.hom := by
  let : h.rightDerived.IsEquivalence := h.right_isEquivalence_iff_criterion.2 hc
  let r := asIso (h.rightComparison.app F)
  let s := asIso (h.rightComparison.app G)
  let f := h.rightDerived.preimageIso (r.symm ≪≫ e ≪≫ s)
  refine ⟨f, ?_⟩
  change r.hom ≫ h.rightDerived.map f.hom ≫ s.inv = e.hom
  rw [show h.rightDerived.map f.hom = r.inv ≫ e.hom ≫ s.hom by simp [f]]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- An isomorphism in the localized model category from an actual
cofibrant object to an actual fibrant object can be represented by
an ordinary weak equivalence between the same objects. -/
private theorem exists_weakEquivalence_representingLocalizedIso
    {X Y : C} [IsCofibrant X] [IsFibrant Y] (e : Q[C].obj X ≅ Q[C].obj Y) :
    ∃ f : X ⟶ Y, WeakEquivalence f ∧ Q[C].map f = e.hom := by
  obtain ⟨f, q⟩ := map_surjective_of_isLocalization (X := X) (Y := Y) Q[C] e.hom
  exact ⟨f, (weakEquivalence_iff_localization_isIso _).2 (q.symm ▸ inferInstanceAs (IsIso e.hom)), q⟩

end
end HigherToposTheory
