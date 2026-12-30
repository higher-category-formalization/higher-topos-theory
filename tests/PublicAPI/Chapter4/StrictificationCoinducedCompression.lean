module

import HigherToposTheory

open HigherToposTheory.StrictificationCoinducedCover

example : List Lean.Name :=
  [``compressedMap, ``Compression, ``Compression.section_over, ``Compression.middle,
    ``Compression.left, ``Compression.right, ``Compression.factorization, ``Compression.bifibrantCover,
    ``factorToCoinduction, ``factorToCoinduction_coordinate, ``factorToCoinduction_compressedMap,
    ``compressionOfFactorization, ``compressionOfFactorization_map]
