module

import HigherToposTheory.Chapter1.SimplicialModelCriterion

open HigherToposTheory

example : List Lean.Name := [
  ``SimplicialTensorCotensor,
  ``SimplicialTensorCotensor.tensorPointIso,
  ``SimplicialTensorCotensor.simplexProjection,
  ``SimplicialTensorCotensor.pushoutProduct,
  ``SimplicialTensorCotensor.hasLiftingProperty_mappingComparison,
  ``SimplicialTensorCotensor.hasLiftingProperty_cotensorComparison,
  ``SimplicialTensorCotensor.weakEquivalence_tensorParameter,
  ``SimplicialTensorCotensor.weakEquivalence_tensorObject,
  ``IsSimplicialModelCategory,
  ``isSimplicialModelCategory_iff]
