module

import HigherToposTheory.Chapter7.WielandCartanPure
import HigherToposTheory.Chapter7.WielandCartanPositive

open HigherToposTheory.WielandUnstableSquares

example : List Lean.Name :=
  [``sqTo, ``sqTo_add, ``TensorGrade, ``tensorBlock, ``tensorSq, ``tensorSq_apply, ``tensorAction,
   ``tensorPure, ``tensorProj, ``sum_tensorPure, ``tensorSq_pure, ``tensorProj_tensorSq_pure]

example : List Lean.Name :=
  [``positiveTensorGrade, ``mem_positiveTensorGrade, ``tensorSq_mem_positive,
   ``tensorEraseLast, ``tensorEraseLast_comm, ``positiveTensorAction,
   ``positiveTensorInclusion, ``positiveTensorProjection, ``positiveTensorProjection_zero,
   ``positiveTensorInclusion_positiveTensorProjection,
   ``positiveTensorProjection_positiveTensorInclusion, ``positiveTensorModule]
