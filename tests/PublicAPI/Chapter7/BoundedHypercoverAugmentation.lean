module

import HigherToposTheory

open HigherToposTheory.HoyoisTestSpaceNaturality

example : List Lean.Name :=
  [``boundedAugmentationBaseOp, ``boundedPresheafAugmentation, ``boundedPresheafAugmentation_unique,
    ``boundedPresheafProjectionOp_vertex, ``boundedPresheafAugmentation_component,
    ``intrinsicAugmentationSource, ``intrinsicAugmentationCylinder,
    ``intrinsicAugmentationCylinder_source, ``intrinsicAugmentationCylinder_target,
    ``intrinsicAugmentation, ``intrinsicAugmentationSource_evaluation, ``augmentationClass,
    ``boundedAugmentationSource, ``BoundedAugmentationTransport, ``boundedAugmentationTransport,
    ``boundedAugmentationTransport_class, ``boundedAugmentationTransport_isIso,
    ``boundedAugmentationTransport_class_isIso]
