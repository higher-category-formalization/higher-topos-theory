module

import HigherToposTheory

-- ProjectivePresheafSimplicialModel (HTT §5.1.1, simplicial projective model on simplicial presheaves)
example : List Lean.Name :=
  [``HigherToposTheory.PresheafModels.simplicialPresheafEnrichedOrdinaryCategory,
    ``HigherToposTheory.PresheafModels.presheafTensor,
    ``HigherToposTheory.PresheafModels.presheafTensorHom,
    ``HigherToposTheory.PresheafModels.presheafTensorCotensor,
    ``HigherToposTheory.PresheafModels.simplicialPresheafTensorCotensor,
    ``HigherToposTheory.PresheafModels.simplicialPresheaf_isModelCompatible,
    ``HigherToposTheory.PresheafModels.isSimplicialModelCategory_simplicialPresheafDiagram,
    ``HigherToposTheory.PresheafModels.bifibrantNerve_simplicialPresheafDiagram_quasicategory]
