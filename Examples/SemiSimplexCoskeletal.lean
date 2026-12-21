module

import HigherToposTheory.Chapter6.SemiSimplexCoskeletal
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory Limits Opposite SSet
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples.SemiSimplexCoskeletal

open HigherToposTheory.SemiSimplexCoskeletal

noncomputable section

private def face : ⦋1⦌ ⟶ ⦋3⦌ :=
  SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)

private def repeatFirst : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ (0 : Fin 2)

/-- The original word (0, 0, 2) has an injective image of degree one. -/
private def word : SimplexSlice 2 3 :=
  CostructuredArrow.mk (Y := ⟨⦋2⦌, by decide⟩) (repeatFirst ≫ face)

example : word.hom.toOrderHom 0 = 0 ∧ word.hom.toOrderHom 1 = 0 ∧
    word.hom.toOrderHom 2 = 2 :=
  ⟨rfl, rfl, rfl⟩

example : ¬ Function.Injective word.hom.toOrderHom := by
  intro hinj
  exact (by decide : (0 : Fin 3) ≠ 1) (hinj rfl)

private theorem wordImage : image word.hom = ⦋1⦌ := by
  let he : Epi repeatFirst := by unfold repeatFirst; infer_instance
  let hm : Mono face := by unfold face; infer_instance
  exact @SimplexCategory.image_eq ⦋2⦌ ⦋1⦌ ⦋3⦌ word.hom repeatFirst he face hm rfl

example : (imageSimplex word).left.obj.len = 1 :=
  congrArg SimplexCategory.len wordImage

example : (toImageSimplex word).hom.left.hom ≫
    ((sliceComparison 2 3).obj (imageSimplex word)).hom = word.hom :=
  CostructuredArrow.w (toImageSimplex word).hom

example : IsCofinal (nerveMap (sliceComparison 2 3)) := isCofinal_nerveMap_sliceComparison 2 3

example :
    image.ι word.hom = eqToHom wordImage ≫ face ∧
      factorThruImage word.hom = repeatFirst ≫ eqToHom wordImage.symm := by
  have he : Epi repeatFirst := by unfold repeatFirst; infer_instance
  let : Mono face := by unfold face; infer_instance
  let e := repeatFirst ≫ eqToHom wordImage.symm
  let i := eqToHom wordImage ≫ face
  let he' : Epi e := epi_comp' he (show Epi (eqToHom wordImage.symm) by infer_instance)
  let hi : Mono i := by dsimp [i]; infer_instance
  have fac : e ≫ i = word.hom := by
    change (repeatFirst ≫ eqToHom wordImage.symm) ≫ (eqToHom wordImage ≫ face) =
      repeatFirst ≫ face
    simp [Category.assoc]
  exact ⟨@SimplexCategory.image_ι_eq ⦋2⦌ ⦋3⦌ word.hom e he' i hi fac,
    @SimplexCategory.factorThruImage_eq ⦋2⦌ ⦋3⦌ word.hom e he' i hi fac⟩

/-- This simplicial object sends degrees zero and one to the first vertex
of the walking isomorphism and higher degrees to the second vertex. -/
private def movingDiagram : SimplexIndex.{0} ⟶ SSet.coherentIso.{0} :=
  (SSet.coherentIso.homEquivVertices _).symm fun z ↦
    if (AsSmall.down.obj (z.obj 0).unop).len ≤ 1 then WalkingIso.zero else WalkingIso.one

example :
    SSet.coherentIso.homEquivVertices _ movingDiagram (nerveVertex (ambientObject.{0} ⦋3⦌)) =
      WalkingIso.one ∧
    SSet.coherentIso.homEquivVertices _ movingDiagram
      (nerveVertex (ambientObject.{0}
        (SemiSimplexCategory.toSimplexCategory.obj (imageSimplex word).left.obj))) =
      WalkingIso.zero := by
  simp only [movingDiagram, Equiv.apply_symm_apply]
  constructor
  · rfl
  · change (if (image word.hom).len ≤ 1 then _ else _) = _
    rw [wordImage]
    rfl

-- Apply the exact restriction equality with the genuinely moving diagram.
example :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ rightSliceComparison.{0} 2 3) ≫
      (rightSliceCone (SimplexCategory.Truncated.inclusion 2) ⦋3⦌ ≫ movingDiagram) =
    rightSliceCone (semiTruncatedInclusion 2) ⦋3⦌ₛ ≫
      (semiSimplexInclusion ≫ movingDiagram) := by
  have h := congrArg (fun f ↦ f ≫ movingDiagram) (rightSliceCone_comparison.{0} 2 3)
  exact (Category.assoc _ _ _).symm.trans (h.trans (Category.assoc _ _ _))

example : IsCoskeletal 2 movingDiagram ↔
    IsSemiCoskeletal 2 (semiSimplexInclusion ≫ movingDiagram) :=
  isCoskeletal_iff_isSemiCoskeletal 2 movingDiagram

end

end HigherToposTheory.Examples.SemiSimplexCoskeletal
