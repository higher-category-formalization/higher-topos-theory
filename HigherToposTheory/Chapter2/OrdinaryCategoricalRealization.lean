module

public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Category.Cat.AsSmall
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda

/-!
# Realization and singular functors for ordinary ordinals

[HTT Example 2.2.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=93)
uses the ordinary categories of finite nonempty ordinals as cosimplicial weights.
Its singular functor is the ordinary nerve, and its realization is the homotopy
category functor.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet

universe u

namespace HigherToposTheory

noncomputable section

/-- The ordinary categories of the finite nonempty ordinals, lifted to the universe of the
homotopy category of a simplicial set. The maps are the original ordinal maps lifted by
`Cat.asSmallFunctor`. -/
def ordinaryOrdinalWeights : SimplexCategory ⥤ Cat.{u, u} :=
  SimplexCategory.toCat ⋙ Cat.asSmallFunctor.{u, 0, 0}

/-- Restricting Yoneda to the ordinary ordinal weights gives the ordinary nerve. In each degree
we restrict functors along the canonical universe comparison. -/
def ordinaryOrdinalSingularIso :
    Presheaf.restrictedULiftYoneda.{0} ordinaryOrdinalWeights.{u} ≅ nerveFunctor.{u, u} :=
  NatIso.ofComponents
    (fun C ↦ NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun f ↦ AsSmall.up ⋙ f.down.toFunctor
        invFun := fun x ↦ ULift.up ((AsSmall.down ⋙ x).toCatHom)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (by intros; rfl))
    (by intros; ext n f; rfl)

/-- The comparison on simplices precomposes with the canonical lift of the ordinary ordinal. -/
@[simp]
theorem ordinaryOrdinalSingularIso_hom_app_app (C : Cat.{u, u}) (n : SimplexCategory)
    (f : ordinaryOrdinalWeights.{u}.obj n ⟶ C) :
    (ordinaryOrdinalSingularIso.hom.app C).app (op n) (ULift.up f) =
      AsSmall.up ⋙ f.toFunctor := rfl

instance ordinaryOrdinalWeights_hasPointwiseLeftKanExtension :
    stdSimplex.{u}.HasPointwiseLeftKanExtension ordinaryOrdinalWeights.{u} := by
  let : HasColimitsOfSize.{0, u} Cat.{u, u} := hasColimitsOfSizeShrink.{0, u} _
  intro X
  infer_instance

/-- The actual left Kan extension along the standard simplices is left adjoint to the ordinary
nerve, with its right adjoint comparison induced by the ordinal maps. -/
def ordinaryCategoricalRealizationAdjunction :
    stdSimplex.{u}.leftKanExtension ordinaryOrdinalWeights.{u} ⊣ nerveFunctor.{u, u} := by
  letI : (uliftYoneda.{u} : SimplexCategory ⥤ SSet.{u}).HasPointwiseLeftKanExtension
      ordinaryOrdinalWeights.{u} := ordinaryOrdinalWeights_hasPointwiseLeftKanExtension
  change (uliftYoneda.{u} : SimplexCategory ⥤ SSet.{u}).leftKanExtension
    ordinaryOrdinalWeights.{u} ⊣ nerveFunctor.{u, u}
  exact (Presheaf.restrictedULiftYonedaAdjunction.{0}
    ((uliftYoneda.{u} : SimplexCategory ⥤ SSet.{u}).leftKanExtensionUnit
      ordinaryOrdinalWeights.{u})).ofNatIsoRight ordinaryOrdinalSingularIso

/-- The realization of ordinary ordinal weights is naturally isomorphic to the homotopy
category functor by uniqueness of the left adjoint to the nerve. -/
def ordinaryCategoricalRealizationIso :
    stdSimplex.{u}.leftKanExtension ordinaryOrdinalWeights.{u} ≅ hoFunctor.{u} :=
  ordinaryCategoricalRealizationAdjunction.leftAdjointUniq nerveAdjunction

/-- The realization comparison carries the actual realization adjunction unit to the unit of the
homotopy-category and nerve adjunction. -/
@[reassoc (attr := simp)]
theorem ordinaryCategoricalRealizationIso_unit (X : SSet.{u}) :
    ordinaryCategoricalRealizationAdjunction.unit.app X ≫
      nerveFunctor.map (ordinaryCategoricalRealizationIso.hom.app X) =
        nerveAdjunction.unit.app X :=
  ordinaryCategoricalRealizationAdjunction.unit_leftAdjointUniq_hom_app nerveAdjunction X

end

end HigherToposTheory
