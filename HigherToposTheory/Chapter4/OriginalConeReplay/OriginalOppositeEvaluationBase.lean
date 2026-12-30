module

import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import HigherToposTheory.Chapter2.JoyalBergnerComparison
import all HigherToposTheory.Chapter3.PointedSpacesClassifier

open CategoryTheory EnrichedCategory HomotopicalAlgebra Opposite SSet
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.StrictEnrichedCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

variable (I : Type u) [SmallCategory I] [SimplicialCategory I]

local notation "J" => NativeCoherentOpposite.O (EnrichedCat.of SSet I)

/-- The evaluation base is the actual opposite of the original nerve. Its
realization map is the actual nerve-opposite comparison followed by the
coherent counit. -/
def originalOppositeRealizationMap : coherentRealization.obj (SimplicialNerve I).op ⟶ J :=
  coherentRealization.map (simplicialNerveOppositeIso I).hom ≫ coherentRealizationAdjunction.counit.app J

/-- The adjoint of the realization map is the original opposite-nerve
comparison itself. -/
theorem originalOppositeRealizationMap_adjunct :
    (coherentRealizationAdjunction.homEquiv _ J) (originalOppositeRealizationMap I) =
      (simplicialNerveOppositeIso I).hom := by
  apply ((coherentRealizationAdjunction.homEquiv _ J).symm.injective)
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  rfl

/-- The actual opposite realization map meets the provider's weak-equivalence
hypothesis on the original locally Kan simplicial index. -/
theorem originalOppositeRealizationMap_weakEquivalence
    (hI : ∀ x y : I, (x ⟶[SSet.{u}] y).KanComplex) :
    JoyalBergner.bergnerWeakEquivalences (originalOppositeRealizationMap I) := by
  let : ∀ x y : J, (x ⟶[SSet.{u}] y).KanComplex := fun x y ↦ hI y.unop x.unop
  let e : (SimplicialNerve I).op ≅ simplicialNerveFunctor.obj J := simplicialNerveOppositeIso I
  let := joyalModelCategory.{u}
  have h : WeakEquivalence e.hom := inferInstance
  have hw := (JoyalBergner.adjunct_weakEquivalence_iff e.hom).1 ((weakEquivalence_iff e.hom).1 h)
  rwa [← originalOppositeRealizationMap_adjunct I, Equiv.symm_apply_apply] at hw

end

end HigherToposTheory.StrictEnrichedCocone
