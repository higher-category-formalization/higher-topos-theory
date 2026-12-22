module

import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeModelHom

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits MorphismProperty
open HigherToposTheory

namespace HigherToposTheory.EnrichedTensors

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe s a h

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]

local instance replacementKanModel : ModelCategory SSet.{s} := kanQuillenModelCategory

/-- The native Hom maps relating an original pair to its projective
replacements, under the two model structures on the original diagram type. -/
structure ReplacementHomData (P : ModelCategory A) (X Y : A) where
  source : A
  target : A
  sourceMap : source ⟶ X
  targetMap : target ⟶ Y
  sourceCofibrant : letI := P; IsCofibrant source
  sourceFibrant : letI := P; IsFibrant source
  targetCofibrant : letI := P; IsCofibrant target
  targetFibrant : letI := P; IsFibrant target
  sourceTrivial : letI := P; trivialFibrations A sourceMap
  targetTrivial : letI := P; trivialFibrations A targetMap
  sourceHomKan : (source ⟶[SSet.{s}] X).KanComplex
  projectiveHomKan : (source ⟶[SSet.{s}] target).KanComplex
  mixedHomKan : (source ⟶[SSet.{s}] Y).KanComplex
  literalHomKan : (X ⟶[SSet.{s}] Y).KanComplex
  targetHomKan : (target ⟶[SSet.{s}] Y).KanComplex
  precomposeNative : simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{s} sourceMap Y)
  postcomposeNative : simplicialGeometricWeakEquivalences (eHomWhiskerLeft SSet.{s} source targetMap)

/-- Compare the original source, which is cofibrant for the injective
structure, and the original injectively fibrant target to projectively
bifibrant replacements. Both weak equivalences use the actual Hom maps. -/
def replacementHomData (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
    (P J : ModelCategory A)
    (hP : letI := P; T.IsModelCompatible) (hJ : letI := J; T.IsModelCompatible)
    (hC : (letI := P; cofibrations A) ≤ (letI := J; cofibrations A))
    (hW : (letI := P; weakEquivalences A) = (letI := J; weakEquivalences A))
    {X Y : A} (hxP : letI := P; IsFibrant X) (hyP : letI := P; IsFibrant Y)
    (hxJ : letI := J; IsCofibrant X) (hyJ : letI := J; IsFibrant Y) :
    ReplacementHomData P X Y := by
  letI := P
  let dX := factorizationData (cofibrations A) (trivialFibrations A) (initial.to X)
  let dY := factorizationData (cofibrations A) (trivialFibrations A) (initial.to Y)
  have : IsCofibrant dX.Z := (isCofibrant_iff_of_isInitial dX.i initialIsInitial).2 ((cofibration_iff _).2 dX.hi)
  have : IsCofibrant dY.Z := (isCofibrant_iff_of_isInitial dY.i initialIsInitial).2 ((cofibration_iff _).2 dY.hi)
  let := hxP
  let := hyP
  let : Fibration dX.p := (fibration_iff _).2 dX.hp.1
  let : Fibration dY.p := (fibration_iff _).2 dY.hp.1
  let : WeakEquivalence dY.p := (weakEquivalence_iff _).2 dY.hp.2
  have : IsFibrant dX.Z := isFibrant_of_fibration dX.p
  have : IsFibrant dY.Z := isFibrant_of_fibration dY.p
  refine ⟨dX.Z, dY.Z, dX.p, dY.p, inferInstance, inferInstance, inferInstance, inferInstance,
    dX.hp, dY.hp, nativeKanHom T R hP _ _, nativeKanHom T R hP _ _, nativeKanHom T R hP _ _, ?_,
    nativeKanHom T R hP _ _, ?_, nativePostcompose_weakEquivalence T R hP _ _⟩
  · let := J
    let := hxJ
    let := hyJ
    exact nativeKanHom T R hJ X Y
  · let := J
    let := hxJ
    let := hyJ
    let : IsCofibrant dX.Z := (isCofibrant_iff_of_isInitial dX.i initialIsInitial).2
      ((cofibration_iff _).2 (hC _ dX.hi))
    let : WeakEquivalence dX.p := (weakEquivalence_iff _).2 (hW ▸ dX.hp.2)
    exact nativePrecompose_weakEquivalence T R hJ Y dX.p

end

end HigherToposTheory.EnrichedTensors
