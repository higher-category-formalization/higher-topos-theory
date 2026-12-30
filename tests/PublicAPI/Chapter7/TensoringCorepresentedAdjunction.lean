module

import HigherToposTheory

-- TensoringCorepresentedAdjunction: HTT Lemma 7.3.3.7
example : List Lean.Name :=
  [``HigherToposTheory.printedCovariantYonedaRestriction_eq_map_printedYonedaPresheaf,
    ``HigherToposTheory.IsQuasicategoryLeftAdjoint.areHomotopic_printedCovariantYonedaRestriction,
    ``HigherToposTheory.pointSpace,
    ``HigherToposTheory.areHomotopic_printedCovariantYonedaRestriction_point,
    ``HigherToposTheory.isCorepresentedInSmallSpaces_id,
    ``HigherToposTheory.IsInfinityTopos.exists_isCorepresentedInSmallSpaces,
    ``HigherToposTheory.ToposSpaceTensoring.IsTensoringCone.nonempty_iso_tensorLeft_point,
    ``HigherToposTheory.ToposSpaceTensoring.isQuasicategoryLeftAdjoint_tensorLeft,
    ``HigherToposTheory.ToposSpaceTensoring.constPresheafWith,
    ``HigherToposTheory.ToposSpaceTensoring.tensorLeft_presheavesTensoring_constPresheafWith,
    ``HigherToposTheory.ToposSpaceTensoring.isQuasicategoryLeftAdjoint_presheavesTensorLeft]
