module

import HigherToposTheory

open HigherToposTheory.RelativeBandFunctor

example : True := by
  fail_if_success
    let vertex := @bandedGerbeVertexOfMark.{0}
  fail_if_success
    let criterion := @isFixedBandComponent_of_ambientRepresentative_iff.{0}
  trivial
