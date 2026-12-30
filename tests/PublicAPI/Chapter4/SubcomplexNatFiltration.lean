module

import HigherToposTheory

-- Sequential filtrations by simplicial subsets (shared step of HTT 4.4.2.6 and 4.4.5.6)
example : List Lean.Name :=
  [ ``HigherToposTheory.Subcomplex.natFiltrationComposition
  , ``HigherToposTheory.Subcomplex.homOfLE_iSup_mem_of_succ
  , ``HigherToposTheory.Subcomplex.ι_mem_of_iSup_eq_top
  , ``HigherToposTheory.innerAnodyneExtensions_natSpine_ι
  , ``HigherToposTheory.innerAnodyneExtensions_ret
  ]
