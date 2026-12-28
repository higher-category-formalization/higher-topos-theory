module

import HigherToposTheory

-- CofiberedGroupoidSections (HTT §2.1.1, the converse of Example 2.1.1.2)
example : List Lean.Name :=
  [``HigherToposTheory.cofiberedInGroupoids_iff_isStronglyCocartesian,
   ``HigherToposTheory.CofiberedInGroupoids.isGroupoid_fiber,
   ``HigherToposTheory.CofiberedInGroupoids.existsUnique_fiber_comparison,
   ``HigherToposTheory.UnderSection,
   ``HigherToposTheory.UnderSection.eval_isEquivalence,
   ``HigherToposTheory.UnderSection.isGroupoid,
   ``HigherToposTheory.underSectionFunctor,
   ``HigherToposTheory.underSectionGroupoids,
   ``HigherToposTheory.underSectionComparison,
   ``HigherToposTheory.underSectionComparison_comp,
   ``HigherToposTheory.underSectionComparison_isEquivalence,
   ``HigherToposTheory.grothendieckFiberFunctor_isEquivalence]
