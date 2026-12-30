module

import HigherToposTheory.Chapter1.BousfieldLocalEquivalences

/-! `Chapter1/BousfieldLocalEquivalences.lean` provides the balancedness of enriched
composition for simplicial categories, in both forms. -/

example : List Lean.Name :=
  [``HigherToposTheory.eHomWhiskerLeft_whiskerRight_eComp
  , ``HigherToposTheory.eHomWhiskerLeft_whiskerRight_eComp_assoc]
