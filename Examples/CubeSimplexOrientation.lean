module

import all HigherToposTheory.Chapter5.CubeSimplexOrientation

open CategoryTheory HigherToposTheory HigherToposTheory.CubeSimplexOrientation
open HigherToposTheory.RelativeDiskAttachment
open scoped Topology unitInterval

namespace CubeSimplexOrientationExamples

private def lowerEndpoint : ULift.{1} (Cube.boundary (Fin 1)) :=
  ULift.up ⟨fun _ ↦ 0, ⟨0, Or.inl rfl⟩⟩

private def upperEndpoint : ULift.{1} (Cube.boundary (Fin 1)) :=
  ULift.up ⟨fun _ ↦ 1, ⟨0, Or.inr rfl⟩⟩

private def cubeReflection : (I^(Fin 1)) ≃ₜ (I^(Fin 1)) :=
  Homeomorph.piCongrRight fun _ ↦ unitInterval.symmHomeomorph

private def boundaryReflection : Cube.boundary (Fin 1) ≃ₜ Cube.boundary (Fin 1) :=
  cubeReflection.subtype fun x ↦ by
    change (∃ j, x j = 0 ∨ x j = 1) ↔ (∃ j, σ (x j) = 0 ∨ σ (x j) = 1)
    simp only [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]

private noncomputable def reflection : cubePair.{1} 1 ≅ cubePair.{1} 1 :=
  let b := (Homeomorph.ulift.trans boundaryReflection).trans Homeomorph.ulift.symm
  let c := (Homeomorph.ulift.trans cubeReflection).trans Homeomorph.ulift.symm
  Arrow.isoMk (TopCat.isoOfHomeo b) (TopCat.isoOfHomeo c) (TopCat.ext fun _ ↦ rfl)

private noncomputable def singularReflection : singularCubePair.{1} 1 ≅ singularCubePair.{1} 1 :=
  let e := TopCat.toSSet.mapArrow.mapIso reflection
  MorphismProperty.Arrow.isoMk (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e)
    (Arrow.w e.hom)

/-- Reflecting the interval exchanges its endpoints and sends the cube generator to
the nonzero class of the reflected realized disk. -/
noncomputable example :
    reflection.hom.left lowerEndpoint = upperEndpoint ∧
    reflection.hom.left upperEndpoint = lowerEndpoint ∧
    lowerEndpoint ≠ upperEndpoint ∧
    let R := AddCommGrpCat.of (ULift.{1} ℤ)
    let z := SSetPair.homologyMap (singularCubePairMap reflection.hom) R 1 (cubeGenerator 1)
    z ≠ 0 ∧ z =
      SSetPair.homologyMap (singularDiskMap ((cubeToSimplexPairIso 1).inv ≫ reflection.hom)) R 1
        ((diskTopHomologyIso 1 R).hom (ULift.up 1)) := by
  refine ⟨?_, ?_, ?_, ?_, homologyMap_cubeGenerator reflection.hom⟩
  · apply ULift.ext
    apply Subtype.ext
    funext j
    exact unitInterval.symm_zero
  · apply ULift.ext
    apply Subtype.ext
    funext j
    exact unitInterval.symm_one
  · intro h
    have h₀ : (0 : I) = 1 := congrArg (fun x ↦ x.down.val 0) h
    exact zero_ne_one (congrArg Subtype.val h₀)
  · let R := AddCommGrpCat.of (ULift.{1} ℤ)
    let e := (cubeTopHomologyIso 1 R ≪≫
      (SSetPair.homologyFunctor R 1).mapIso singularReflection).addCommGroupIsoToAddEquiv
    change e (ULift.up 1) ≠ 0
    intro h
    exact one_ne_zero (congrArg ULift.down (e.injective (h.trans (map_zero e).symm)))

end CubeSimplexOrientationExamples
