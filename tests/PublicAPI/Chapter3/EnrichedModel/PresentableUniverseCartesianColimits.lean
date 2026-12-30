module

import HigherToposTheory

open HigherToposTheory.PresentableUniverseCartesianColimits

example : List Lean.Name :=
  [``preservesColimitsOfShape_coyoneda_coreImage,
    ``isColimit_iff_coyoneda_coreImage,
    ``preservesColimitsOfShape_presheafInclusion_of_coreIso,
    ``preservesColimitsOfShape_tensorLeft_of_isCardinalFiltered,
    ``preservesColimitsOfShape_tensorRight_of_isCardinalFiltered,
    ``preservesColimitsOfShape_tensorLeft_of_isCardinalFiltered_small,
    ``preservesColimitsOfShape_tensorRight_of_isCardinalFiltered_small,
    ``mem_essImage_of_isCardinalPresentable_lift,
    ``preservesColimit_tensorLeft_obj_comp,
    ``preservesColimitsOfShape_tensorLeft_obj_of_hasCardinalLT,
    ``preservesColimitsOfSize_tensorLeft_obj,
    ``preservesColimitsOfSize_tensorLeft,
    ``preservesColimitsOfSize_tensorRight,
    ``preservesColimitsOfSize_small_tensorLeft,
    ``preservesColimitsOfSize_small_tensorRight,
    ``preservesColimit_empty_tensorLeft,
    ``preservesColimit_empty_tensorRight,
    ``preservesColimits_curriedTensor_obj,
    ``preservesColimits_curriedTensor_flip_obj,
    ``isLeftQuillenBifunctor_curriedTensor_of_pushoutProduct]
