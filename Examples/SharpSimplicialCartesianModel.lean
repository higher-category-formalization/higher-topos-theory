module

import HigherToposTheory.Chapter3.SharpSimplicialCartesianModel
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter3.SharpMarkingOverPoint

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace HigherToposTheory.Examples.SharpSimplicialCartesianModel

private abbrev S : SSet.{0} := Δ[2]
private abbrev hornParameter : (Λ[1, 0] : SSet.{0}) ⟶ Δ[1] := (horn 1 0).ι

private def boundaryOverTriangle :
    MarkedSSetOver.mk (flat.obj (boundary 2 : SSet.{0})) (boundary 2).ι ⟶
      MarkedSSetOver.mk (flat.obj S) (𝟙 S) :=
  Over.homMk (flat.map (boundary 2).ι) (MarkedSSet.hom_ext (Category.comp_id _))

private def innerHornOverTriangle :
    MarkedSSetOver.mk (flat.obj (Λ[2, 1] : SSet.{0})) (horn 2 1).ι ⟶
      MarkedSSetOver.mk (flat.obj S) (𝟙 S) :=
  Over.homMk (flat.map (horn 2 1).ι) (MarkedSSet.hom_ext (Category.comp_id _))

-- A nonidentity marked boundary inclusion over the triangle and an outer horn
-- parameter. Both exterior coprojections survive the change of base literally.
example :
    let P := sharpTensorPushoutProduct hornParameter boundaryOverTriangle
    let Q := exteriorPushoutProduct (sharpOverPointMap hornParameter) boundaryOverTriangle
    P.inl.left = Q.inl.left ∧ P.inr.left = Q.inr.left ∧
      cofibrations P.ι.left ∧ IsCartesianEquivalence P.ι := by
  have h := cartesian_sharpTensorPushoutProduct hornParameter boundaryOverTriangle
    ((cofibrations_iff _).2 (inferInstanceAs (Mono (boundary.{0} 2).ι))) inferInstance
  exact ⟨rfl, rfl, h.1, h.2 (Or.inr
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences hornParameter).1
      (anodyneExtensions.horn_ι 0)).2)⟩

-- A boundary parameter uses the other acyclicity clause. Its target is the
-- actual tensor over the triangle, with the underlying second projection.
example :
    let Q := sharpTensorPushoutProduct (boundary.{0} 1).ι innerHornOverTriangle
    (((sharpTensorBifunctor S).obj Δ[1]).obj (MarkedSSetOver.mk (flat.obj S) (𝟙 S))).hom.hom =
      snd (Δ[1] : SSet.{0}) S ≫ 𝟙 S ∧
        cofibrations Q.ι.left ∧ IsCartesianEquivalence Q.ι := by
  have h := cartesian_sharpTensorPushoutProduct (boundary.{0} 1).ι innerHornOverTriangle
    ((cofibrations_iff _).2 (inferInstanceAs (Mono (horn.{0} 2 1).ι))) inferInstance
  exact ⟨sharpTensor_obj_hom _ _, h.1, h.2 (Or.inl
    (isCartesianEquivalence_of_markedAnodyne innerHornOverTriangle
      (markedAnodyne_flat_map_horn_ι (by decide) (by decide))))⟩

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I : SSet.{0} := Δ[1]
private abbrev P : SSet.{0} := Δ[0]
private abbrev A : MarkedSSetOver S := MarkedSSetOver.mk (flat.obj S) (𝟙 S)
private abbrev B := sharpTensor I A
private abbrev C := sharpTensor I B

private abbrev v₀ : P ⟶ I := stdSimplex.δ (1 : Fin 2)
private abbrev v₁ : P ⟶ I := stdSimplex.δ (0 : Fin 2)
private abbrev collapse : I ⟶ I := stdSimplex.isTerminalObj₀.from I ≫ v₁

private def movingComposite : I ⟶ (sharpMapOver A C : SSet.{0}) :=
  lift (sharpTensorUniversal I A) (collapse ≫ sharpTensorUniversal I B) ≫ sharpMapOverComp A B C

-- The two compositions use the original parameter and its nonidentity collapse respectively.
private theorem movingComposite_eval :
    (sharpTensorHomEquiv I A C movingComposite).left =
      lift (fst (sharp.obj I) A.left ≫ sharp.map collapse) (𝟙 B.left) := by
  rw [sharpTensorHomEquiv_left]
  have h := congrArg Over.Hom.left (sharpTensorHomEquiv_comp_parameter collapse B C
    (sharpTensorUniversal I B))
  change (sharpTensorHomEquiv I B C (collapse ≫ sharpTensorUniversal I B)).left =
    (sharp.map collapse ▷ B.left) ≫ (sharpTensorHomEquiv I B C (sharpTensorUniversal I B)).left at h
  rw [sharpTensorHomEquiv_left, sharpTensorHomEquiv_left, sharpTensorUniversal_family,
    Category.comp_id] at h
  rw [movingComposite, sharpMapOverEquiv_comp_families, sharpTensorUniversal_family, h, lift_whiskerRight]
  rfl

-- The canonical enriched tensor comparison gives this same composite.
example :
    lift (𝟙 I) (collapse ≫ sharpTensorUniversal I B) ≫
      uncurry (sharpTensorMappingIso I A C).hom = movingComposite := by
  rw [sharpTensorMappingIso_uncurry, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd,
    Category.id_comp]
  rfl

-- The original relative cotensor, uncurried through its pullback, has the same
-- two outputs. At an input vertex the outer factor is fixed at v₁ and the
-- inner factor recovers the input, so the family varies with the parameter.
private def baseVertex : P ⟶ S := v₀ ≫ stdSimplex.δ (2 : Fin 3)

private def input (v : P ⟶ I) : flat.obj P ⟶ B.left :=
  lift (flatToSharp.app P ≫ sharp.map v) (flat.map baseVertex)

private abbrev cotensorOutput : B.left ⟶ C.left :=
  uncurry ((sharpCotensorOverHomEquiv I A C movingComposite).left ≫ pullback.fst _ _)

example :
    input v₀ ≫ cotensorOutput ≫ fst (sharp.obj I) B.left =
      flatToSharp.app P ≫ sharp.map v₁ ∧
    input v₀ ≫ cotensorOutput ≫ snd (sharp.obj I) B.left ≫ fst (sharp.obj I) A.left =
      flatToSharp.app P ≫ sharp.map v₀ ∧
    input v₁ ≫ cotensorOutput ≫ snd (sharp.obj I) B.left ≫ fst (sharp.obj I) A.left =
      flatToSharp.app P ≫ sharp.map v₁ ∧
    flatToSharp.app P ≫ sharp.map v₀ ≠ flatToSharp.app P ≫ sharp.map v₁ := by
  dsimp only [cotensorOutput]
  rw [sharpCotensorOverHomEquiv_uncurry, movingComposite_eval]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lift_fst]
    have hv : v₀ ≫ collapse = v₁ := by
      rw [collapse, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (v₀ ≫ stdSimplex.isTerminalObj₀.from I) (𝟙 P),
        Category.id_comp]
    have hp : input v₀ ≫ fst (sharp.obj I) A.left = flatToSharp.app P ≫ sharp.map v₀ :=
      lift_fst _ _
    calc
      _ = (flatToSharp.app P ≫ sharp.map v₀) ≫ sharp.map collapse :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ sharp.map collapse) hp)
      _ = flatToSharp.app P ≫ sharp.map v₁ := by
        rw [Category.assoc, ← Functor.map_comp, hv]
  · simp only [lift_snd_assoc, Category.id_comp, input, lift_fst]
  · simp only [lift_snd_assoc, Category.id_comp, input, lift_fst]
  · intro h
    have hEndpoints := congrArg
      (fun f : flat.obj P ⟶ sharp.obj I ↦ (SSet.yonedaEquiv f.hom) (0 : Fin 1)) h
    change (0 : Fin 2) = 1 at hEndpoints
    exact (by decide : (0 : Fin 2) ≠ 1) hEndpoints

end

end HigherToposTheory.Examples.SharpSimplicialCartesianModel
