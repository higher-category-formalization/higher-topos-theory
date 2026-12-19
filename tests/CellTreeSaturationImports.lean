module

import HigherToposTheory

open CategoryTheory Limits HigherToposTheory

example : List Lean.Name :=
  [``CellTree, ``CellTree.latchingMap, ``CellTree.inclusion_mem_weakSaturation,
    ``CellTree.root_mem_weakSaturation]

-- Normal Book import exposes the comparison on colimit legs.
example {A : Type} [PartialOrder A] {C : Type} [Category C] [HasColimits C]
    (F : A ⥤ C) (a : A) :
    colimit.ι (CellTree.restrict F ({a} : Set A)) ⟨a, Set.mem_singleton a⟩ ≫
      CellTree.inclusion F (Set.subset_univ {a}) =
    colimit.ι (CellTree.restrict F Set.univ) ⟨a, Set.mem_univ a⟩ :=
  CellTree.ι_inclusion _ _ _
