module

import HigherToposTheory.Chapter6.EfficientGroupoidRelations
import HigherToposTheory.Chapter6.OrdinaryEfficientGroupoids

/-!
Import and exposure check for `HigherToposTheory.Chapter6.EfficientGroupoidRelations` and
`HigherToposTheory.Chapter6.OrdinaryEfficientGroupoids` (HTT 6.4.3.1, 6.4.3.2, 6.4.3.3).
-/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``IsNEfficientGroupoid,
  ``IsEfficientGroupoid,
  ``isEfficientGroupoid_top,
  ``isNEfficientGroupoid_iff_isTruncatedMorphism_of_productCone,
  ``isNEfficientGroupoid_iff_isTruncatedMorphism_of_homotopyFactors,
  ``isNEfficientGroupoid_iff_representable,
  ``effectiveGroupoidsAreNEfficient_iff_forall_isNEfficientGroupoid,
  ``effectiveGroupoidsAreEfficient_iff_forall_isEfficientGroupoid,
  ``categoricallyEquivalentToNCategory_iff_forall_effectiveGroupoid_isNEfficient,
  ``InternalEquivalenceRelation,
  ``isHomEquivalenceRelation_iff_isEquivalenceRelation,
  ``equivalenceRelationOfOneEfficientGroupoid,
  ``oneEfficientGroupoidToRelation,
  ``oneEfficientGroupoidToRelation_fullyFaithful,
  ``groupoidSimplicialObjectOfRelation,
  ``isNEfficientGroupoid_one_of_relation,
  ``oneEfficientGroupoidEquivalence,
  ``oneEfficientGroupoidSubcomplex,
  ``oneEfficientGroupoidNerveComparison,
  ``isCategoricalEquivalence_oneEfficientGroupoidNerveComparison]

-- HTT Remark 6.4.3.2: every groupoid object is ∞-efficient.
example {C : SSet.{u}} [C.Quasicategory] (U : SimplicialObjectIn C) :
    IsEfficientGroupoid ⊤ U ↔ IsGroupoidObject U :=
  isEfficientGroupoid_top U

-- HTT Example 6.4.3.3: 1-efficient groupoid objects in N(D) are equivalent to internal equivalence
-- relations in D (with pullbacks for constructing the simplicial object from a relation).
noncomputable example (D : Type u) [SmallCategory D] [HasPullbacks D] :
    (oneEfficientGroupoidObjectProperty D).FullSubcategory ≌ InternalEquivalenceRelation D :=
  oneEfficientGroupoidEquivalence D

example (D : Type u) [SmallCategory D] [HasPullbacks D] :
    SimplicialMap.IsCategoricalEquivalence (oneEfficientGroupoidNerveComparison D) :=
  isCategoricalEquivalence_oneEfficientGroupoidNerveComparison D
