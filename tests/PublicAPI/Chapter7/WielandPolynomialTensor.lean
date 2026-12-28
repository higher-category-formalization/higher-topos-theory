module

import HigherToposTheory

open HigherToposTheory.WielandUnstableSquares

example : List Lean.Name :=
  [``tensor_adem, ``polynomialTensor, ``positivePolynomialTensor, ``tensorProj_tensorSq_pure,
   ``positiveTensorInclusion, ``positiveTensorProjection,
   ``positiveTensorProjection_positiveTensorInclusion]
