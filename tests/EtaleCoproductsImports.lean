module

import HigherToposTheory.Chapter6.EtaleCoproducts

/-! The narrow import exposes small coproducts in `RTop` and in `RTop^ét`, step (a) of HTT Theorem
6.3.5.13. -/

open CategoryTheory HigherToposTheory HigherToposTheory.ProperGeometricMorphisms Opposite SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [ ``admitsSmallCoproducts_rTop
  , ``IsCoproductDiagram.isEtale_of_pushforward_eq_leg
  , ``IsCoproductDiagram.isEtale_iff_forall_comp
  , ``IsCoproductDiagram.leg_mem_rTopEt
  , ``IsCoproductDiagram.mem_rTopEt_of_forall_comp
  , ``exists_isCoproductDiagram_rTopEt
  , ``admitsSmallCoproducts_rTopEt
  , ``preservesSmallCoproducts_rTopEt_ι
  ]

/-- A coproduct diagram of a small family in `RTop^ét` is a coproduct diagram in `RTop`. -/
example {A : Type (u + 2)} [Small.{u} A]
    {q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2})}
    (hq : IsCoproductDiagram q) : IsCoproductDiagram (q ≫ rTopEt.{u}.ι) :=
  preservesSmallCoproducts_rTopEt_ι A q hq
