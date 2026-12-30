module

import HigherToposTheory

-- ProductLeftExactComparison: the comparison functor (proof of HTT Lemma 7.3.3.5)
example : List Lean.Name :=
  [``HigherToposTheory.leftExactFunctors,
    ``HigherToposTheory.mem_leftExactFunctors_iff,
    ``HigherToposTheory.quasicategory_leftExactFunctors,
    ``HigherToposTheory.productSliceLeft,
    ``HigherToposTheory.productSliceRight,
    ``HigherToposTheory.isLeftExact_productSliceLeft,
    ``HigherToposTheory.isLeftExact_productSliceRight,
    ``HigherToposTheory.leftExactFunctorsPrecomp,
    ``HigherToposTheory.leftExactFunctorsPrecomp_ι,
    ``HigherToposTheory.leftExactFunctorsPrecomp_vertex,
    ``HigherToposTheory.productLeftExactRestriction,
    ``HigherToposTheory.productLeftExactRestriction_fst_vertex,
    ``HigherToposTheory.productLeftExactRestriction_snd_vertex]
