module

import HigherToposTheory.Chapter5.AdjunctionEquivalences

/-!
The module on adjunctions and equivalences alone gives its public names. A right adjoint can be
moved along an equivalence of its source.
-/

open CategoryTheory HigherToposTheory SSet

universe u

example : List Lean.Name :=
  [``AreHomotopic.exists_homotopy, ``AdjunctionUnitTransformation.isUnit_of_isIso,
    ``AdjunctionUnitTransformation.isUnit_of_strict,
    ``IsQuasicategoryLeftAdjoint.of_areHomotopic_left,
    ``IsQuasicategoryLeftAdjoint.of_areHomotopic_right,
    ``isQuasicategoryLeftAdjoint_of_areHomotopic_id, ``isQuasicategoryLeftAdjoint_of_iso,
    ``IsQuasicategoryLeftAdjoint.nonempty_adjunction]

-- If `f ≫ e` is left adjoint to `g`, for an equivalence `e`, then `f` is left adjoint to `e ≫ g`.
example {C D D' : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [D'.Quasicategory] {f : C ⟶ D'}
    {e : D' ⟶ D} {g : D ⟶ C} (he : categoricalEquivalences e)
    (h : IsQuasicategoryLeftAdjoint (f ≫ e) g) : IsQuasicategoryLeftAdjoint f (e ≫ g) :=
  h.of_categoricalEquivalences (categoricalEquivalences.id_mem C) he
    ((Category.id_comp (f ≫ e)).symm ▸ AreHomotopic.refl _)
    ((Category.comp_id (e ≫ g)).symm ▸ AreHomotopic.refl _)
