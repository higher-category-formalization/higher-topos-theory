module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
public import Mathlib.CategoryTheory.RestrictedYoneda

/-!
# Realization and singular functors for the standard simplex

[HTT Example 2.2.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=93)
identifies the realization and singular functors of the standard-simplex
cosimplicial object with the identity on simplicial sets. Density identifies
the actual left Kan extension, and Yoneda evaluation identifies the actual
restricted Yoneda functor.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace HigherToposTheory

noncomputable section

local instance : SSet.stdSimplex.{u}.IsDense :=
  inferInstanceAs (uliftYoneda.{u} : SimplexCategory ⥤ SSet.{u}).IsDense

/-- The realization of the standard-simplex weights is naturally isomorphic to the identity. -/
def standardSimplexRealizationIso :
    SSet.stdSimplex.{u}.leftKanExtension SSet.stdSimplex.{u} ≅ 𝟭 SSet.{u} :=
  Functor.IsDense.leftKanExtensionIso SSet.stdSimplex.{u}

/-- On representables the realization comparison inverts the canonical left Kan extension unit. -/
@[reassoc (attr := simp)]
theorem standardSimplexRealizationIso_unit (n : SimplexCategory) :
    (SSet.stdSimplex.{u}.leftKanExtensionUnit SSet.stdSimplex.{u}).app n ≫
      standardSimplexRealizationIso.hom.app (SSet.stdSimplex.{u}.obj n) = 𝟙 _ :=
  Functor.IsDense.leftKanExtensionUnit_leftKanExtensionIso_hom_app SSet.stdSimplex.{u} n

/-- The singular functor of the standard-simplex weights is naturally isomorphic to the identity
by Yoneda evaluation in each degree. -/
def standardSimplexSingularIso :
    Presheaf.restrictedULiftYoneda.{0} SSet.stdSimplex.{u} ≅ 𝟭 SSet.{u} :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents
      (fun n ↦ (Equiv.ulift.trans (SSet.yonedaEquiv (X := X) (n := n.unop))).toIso)
      (by
        intro n m f
        ext g
        exact (SSet.yonedaEquiv_naturality f.unop g.down).symm))
    (by
      intro X Y f
      ext n g
      exact SSet.yonedaEquiv_comp g.down f)

/-- The singular comparison sends a map out of a representable to the simplex it represents. -/
@[simp]
theorem standardSimplexSingularIso_hom_app_app (X : SSet.{u}) (n : SimplexCategory)
    (f : SSet.stdSimplex.{u}.obj n ⟶ X) :
    (standardSimplexSingularIso.hom.app X).app (op n) (ULift.up f) = SSet.yonedaEquiv f :=
  rfl

end

end HigherToposTheory
