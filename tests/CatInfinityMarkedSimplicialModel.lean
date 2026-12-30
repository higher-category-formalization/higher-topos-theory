module

import HigherToposTheory.Chapter4.CatInfinityMarkedSimplicialModel

open HigherToposTheory HigherToposTheory.CatInfinityMarkedModel

example : List Lean.Name :=
  [``absoluteTensor, ``absoluteCotensor, ``absoluteTensorHomAdjunction,
    ``absoluteTensorCotensorAdjunction, ``pointSharpMappingIso, ``pointSharpMappingIso_family,
    ``pointSharpMappingIso_comp, ``pointSharpCotensorIso, ``absoluteTensorPushoutProduct,
    ``absoluteTensorPushoutProduct_ι, ``absoluteTensorPushoutProduct_axiom,
    ``absoluteSharpTensorCotensor, ``absoluteMarked_isSimplicialModelCategory,
    ``exists_absoluteSimplicialModelNerveIso]
