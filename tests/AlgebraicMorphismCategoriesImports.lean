module

import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import HigherToposTheory.Chapter6.GeometricMorphismDuality

open HigherToposTheory

example : List Lean.Name :=
  [``IsGeometricPushforward, ``IsAlgebraicMorphismMap, ``geometricMorphisms,
    ``algebraicMorphisms, ``geometricMorphisms_quasicategory, ``algebraicMorphisms_quasicategory,
    ``exists_algebraicToGeometricEquivalence_of_section, ``exists_algebraicToGeometricEquivalence,
    ``internalComp, ``geometricPostcomposition,
    ``algebraicPrecomposition, ``geometricPostcomposition_eval, ``algebraicPrecomposition_eval,
    ``exists_paired_of_geometric, ``exists_paired_of_algebraic, ``exists_composePaired,
    ``categoricalEquivalences_geometricPostcomposition_iff_algebraicPrecomposition,
    ``funInverseImages_eq_algebraicMorphisms]
