module

import HigherToposTheory

open HigherToposTheory.ReedyCategory

example : List Lean.Name :=
  [``coendDiagram, ``coendDiagramMapLeft, ``coendDiagramMapRight,
    ``coendBifunctor, ``coendBifunctor.ι, ``coendBifunctor.desc,
    ``coendBifunctor.ι_desc, ``coendBifunctor.hom_ext,
    ``coendBifunctorIsoCoequalizer,
    ``coend_condition, ``coend_ι_mapLeft, ``coend_ι_mapRight,
    ``preservesColimitsOfShape_coendBifunctor_obj,
    ``preservesColimitsOfShape_coendBifunctor_flip_obj,
    ``preservesColimitsOfSize_coendBifunctor_obj,
    ``preservesColimitsOfSize_coendBifunctor_flip_obj,
    ``hasLiftingProperty_coendPushoutProduct,
    ``pushoutProductModelAxiom_coendBifunctor,
    ``isLeftQuillenBifunctor_coendBifunctor]
