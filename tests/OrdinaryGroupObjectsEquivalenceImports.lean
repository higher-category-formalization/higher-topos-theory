module

import HigherToposTheory

/-!
Import regression test for `HigherToposTheory.Chapter7.GroupNerves` and
`HigherToposTheory.Chapter7.OrdinaryGroupObjectsEquivalence` through the root import: the public
declarations resolve, a `module` consumer can see through `IsSetGroupObject`, `groupNerve` and the
carrier of the group of edges, and the instances on `Grp C` and on `barConstruction` are found.
-/

open CategoryTheory Limits Opposite HigherToposTheory
open scoped Simplicial

universe u

example : List Lean.Name :=
  [ ``HigherToposTheory.groupNerve
  , ``HigherToposTheory.IsSetGroupObject
  , ``HigherToposTheory.mem_iff_exists_faceInclusion
  , ``HigherToposTheory.faceInclusion_injective
  , ``HigherToposTheory.isSetGroupObject_nerve
  , ``HigherToposTheory.bijective_faceInclusion_iff
  , ``HigherToposTheory.IsSetGroupObject.bijective
  , ``HigherToposTheory.IsSetGroupObject.bijective_concat
  , ``HigherToposTheory.IsSetGroupObject.bijective_inv
  , ``HigherToposTheory.IsSetGroupObject.Carrier
  , ``HigherToposTheory.IsSetGroupObject.mul
  , ``HigherToposTheory.IsSetGroupObject.one
  , ``HigherToposTheory.IsSetGroupObject.inv
  , ``HigherToposTheory.IsSetGroupObject.mul_spec
  , ``HigherToposTheory.IsSetGroupObject.one_mul'
  , ``HigherToposTheory.IsSetGroupObject.inv_mul_cancel'
  , ``HigherToposTheory.IsSetGroupObject.mul_assoc'
  , ``HigherToposTheory.IsSetGroupObject.hom_ext
  , ``HigherToposTheory.IsSetGroupObject.isIso_of_bijective
  , ``HigherToposTheory.IsSetGroupObject.toNerve
  , ``HigherToposTheory.IsSetGroupObject.toNerve_app_one
  , ``HigherToposTheory.IsSetGroupObject.isIso_toNerve
  , ``HigherToposTheory.IsSetGroupObject.groupNerveIso
  , ``HigherToposTheory.IsSetGroupObject.of_iso
  , ``HigherToposTheory.isClosedUnderIsomorphisms_isSetGroupObject
  , ``HigherToposTheory.IsSetGroupObject.isStrictSegal
  , ``HigherToposTheory.isSetGroupObject_groupNerve
  , ``HigherToposTheory.essImage_groupNerve
  , ``HigherToposTheory.groupNerveFullyFaithful
  , ``HigherToposTheory.groupNerveSimplexEquiv
  , ``HigherToposTheory.groupNerveSimplexEquiv_naturality
  , ``HigherToposTheory.groupNerveOneIso
  , ``HigherToposTheory.isOrdinaryGroupObject_iff_forall_isSetGroupObject
  , ``HigherToposTheory.barConstruction
  , ``HigherToposTheory.barConstructionCompIso
  , ``HigherToposTheory.barConstructionHomIso
  , ``HigherToposTheory.barConstructionObjIso
  , ``HigherToposTheory.barConstruction_isEquivalence
  , ``HigherToposTheory.barConstructionEquivalence
  , ``HigherToposTheory.isCategoricalEquivalence_nerveMap_barConstruction
  ]

-- `IsSetGroupObject` is exposed: it unfolds by `Iff.rfl` in a `module` consumer.
example (X : SSet.{u}) :
    IsSetGroupObject X ↔ Nonempty (Unique (X _⦋0⦌)) ∧
      ∀ (n : ℕ) (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)), S ∪ T = Finset.univ →
        S ∩ T = {s} → ∀ (hS : S.Nonempty) (hT : T.Nonempty), Function.Bijective
          (fun x : X _⦋n⦌ ↦ (X.map (faceInclusion S hS).op x, X.map (faceInclusion T hT).op x)) :=
  Iff.rfl

-- `groupNerve` is exposed: its value on a group is the nerve of `SingleObj`.
example (H : GrpCat.{u}) : groupNerve.obj H = nerve (SingleObj H) := rfl

-- The group of edges is carried by the `1`-simplices themselves.
example (X : SSet.{u}) (hX : IsSetGroupObject X) : hX.Carrier = X _⦋1⦌ := rfl

noncomputable example (X : SSet.{u}) (hX : IsSetGroupObject X) : Group hX.Carrier :=
  inferInstance

-- `Grp C` is a small category for a small `C`, so the nerve of the bar construction is a map of
-- simplicial sets in the same universe; the equivalence instance is visible to consumers.
example (C : Type u) [SmallCategory C] [CartesianMonoidalCategory C] : SmallCategory (Grp C) :=
  inferInstance

example (C : Type u) [SmallCategory C] [CartesianMonoidalCategory C] :
    (barConstruction C).IsEquivalence :=
  inferInstance

-- The closure of `IsSetGroupObject` under isomorphisms is found by instance search.
example : ObjectProperty.IsClosedUnderIsomorphisms (IsSetGroupObject : ObjectProperty SSet.{u}) :=
  inferInstance
