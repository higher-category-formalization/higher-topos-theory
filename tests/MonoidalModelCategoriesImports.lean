module

import HigherToposTheory

open CategoryTheory MonoidalCategory HomotopicalAlgebra HigherToposTheory

example : List Lean.Name :=
  [``IsLeftQuillenProductBifunctor, ``isLeftQuillenProductBifunctor_iff,
    ``isLeftQuillenBifunctor_iff_uncurry, ``isMonoidalModelCategory_iff,
    ``monoidalUnitAxiom_iff_of_trivialFibration, ``kanQuillen_isMonoidalModelCategory,
    ``isEnrichedModelCategory_iff_exists, ``isEnrichedModelCategory_iff_pullbackComparison,
    ``isEnrichedModelCategory_iff_isSimplicialModelCategory, ``isEnrichedModelCategory_self,
    ``wellFoundedLT_iff_exists_minimal, ``CellTree.isPushout_of_isColimit,
    ``CellTree.ofSquares_attach, ``CellTree.exists_isPushout_of_isMin]

-- The tensor of the self-enrichment unfolds to the tensor product through the Book import.
open scoped MonoidalClosed in
example {S : Type} [Category S] [MonoidalCategory S] [MonoidalClosed S] (X K : S) :
    (selfEnrichedTensors S).tensor X K = X ⊗ K := rfl

-- The enriched tensors of a simplicially enriched category have the original underlying objects.
example {C : Type 1} [Category.{0} C] [EnrichedOrdinaryCategory SSet.{0} C]
    (T : SimplicialTensorCotensor (C := C)) (X : C) (K : SSet.{0}) :
    (T.enrichedTensors.tensorBifunctor.obj X).obj K = (T.tensor.obj X).obj K := rfl
