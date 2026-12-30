module

import HigherToposTheory

/-! Public-root import test for `HigherToposTheory.Chapter2.InftyCorrespondences` (HTT Remark 2.3.1.4). -/

open CategoryTheory HigherToposTheory SSet

example : List Lean.Name := [
  ``SimplicialCorrespondence.correspondenceFiber_quasicategory,
  ``SimplicialCorrespondence.fiberMap,
  ``SimplicialCorrespondence.fiberMap_fst,
  ``SimplicialCorrespondence.fiberMap_snd,
  ``SimplicialCorrespondence.fiberMap_id,
  ``SimplicialCorrespondence.fiberMap_comp,
  ``SimplicialCorrespondence.Equivalence,
  ``SimplicialCorrespondence.Equivalence.refl,
  ``SimplicialCorrespondence.Equivalence.trans,
  ``SimplicialCorrespondence.categoricalFibrations_projection,
  ``SimplicialCorrespondence.Equivalence.exists_symm,
  ``SimplicialCorrespondence.Equivalent,
  ``SimplicialCorrespondence.Equivalent.refl,
  ``SimplicialCorrespondence.Equivalent.symm,
  ``SimplicialCorrespondence.Equivalent.trans,
  ``SimplicialCorrespondence.setoid,
  ``CorrespondenceClass,
  ``spacesFunctorSetoid,
  ``SpacesFunctorClass,
  ``correspondenceToSpacesFunctor,
  ``spacesFunctorToCorrespondence,
  ``spacesFunctorToCorrespondence_correspondenceToSpacesFunctor,
  ``correspondenceToSpacesFunctor_spacesFunctorToCorrespondence,
  ``correspondenceToSpacesFunctor_exists_mappingSpace_weakEquiv,
  ``correspondenceEquivSpacesFunctor,
  ``correspondenceEquivSpacesFunctor_apply,
  ``correspondenceEquivSpacesFunctor_symm_apply,
  ``correspondenceEquivFunctorIsoClasses
]

-- Verify `@[expose]` definitional transparency and universe polymorphism via `import HigherToposTheory`.
universe u

example (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory]
    (x : CorrespondenceClass C D) :
    correspondenceEquivSpacesFunctor C D x = correspondenceToSpacesFunctor C D x :=
  rfl

example (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory]
    (y : SpacesFunctorClass C D) :
    (correspondenceEquivSpacesFunctor C D).symm y = spacesFunctorToCorrespondence C D y :=
  rfl
