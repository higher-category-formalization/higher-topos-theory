module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceReversedGraph
import HigherToposTheory.Chapter7.ToposShape.ActualSliceBivariateSectionTransport
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
import all Examples.CofilteredSliceConeComparison
import all HigherToposTheory.Chapter3.CartesianClassifierSectionLimit

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceOppositeInverseImage

/-- Along the genuine point-to-two-point inclusion the actual bivariate
transport has a homotopy over the moving slice and an exact factorization
through the inverse-image coefficient fibration. The full section
restricting to this coefficient gives the comparisons at both endpoints
using the very same chart and graph triangle. -/
theorem actualSliceOppositeInverseImage_transport_finiteInclusion
    {ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{0})
      (oppositeOfClassifier (ψ ≫ LTop.{0}.ι))) :
    let B := sliceClassifierSpaces.{0}
    let U := SSet.uliftFunctor.{2, 1}
    let a := SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge
    let d : (Δ[1] : SSet.{2}) ⟶ B := (uliftStdIso.{1, 2} ⦋1⦌).inv ≫ U.map a
    let S := (LTop.{0} : SSet.{2}).op
    let b := actualSliceOppositeBase ψ
    let χ := b ≫ SSet.opFunctor.map LTop.{0}.ι
    let D : SmallQuasicategory.{1} := ⟨spaces.{0}, inferInstance⟩
    let Q := Over.mk (MarkedSSet.coefficientProjection (U.obj spaces.{0}.op) lTopMarkedFibration.{0})
    let Q' := Over.mk (lTopInverseImageCoeffProj spaces.{0})
    let d' : Over.mk d ⟶ Over.mk (𝟙 B) := Over.homMk d (Category.comp_id _)
    ∃ (r : Over.mk (𝟙 B) ⟶ classifierCoefficientOver χ D)
      (M : Over S) (f : M ⟶ lTopOppositeRepresentableSpaceCoefficient.{0}) (g : M ⟶ Q)
      (z : Over.mk d ⟶ (Over.pullback b).obj M) (t : Over.mk d ⟶ (Over.pullback b).obj Q'),
      SimplicialHomotopicOver (z ≫ (Over.pullback b).map f)
        (d' ≫ r ≫ actualSliceOppositeRepresentableCoefficientMap ψ) ∧
      z ≫ (Over.pullback b).map g =
        t ≫ (Over.pullback b).map (lTopInverseImageCoefficientInclusion spaces.{0}) ∧
      let E := (ihom (Δ[1] : SSet.{1})).obj spaces.{0}
      ∃ (c : U.obj E ⟶ (cartesianClassifierPullback χ).left.obj)
        (τ : (Δ[2] : SSet.{1}) ⟶ (ihom E).obj E) (t₀ : Over.mk (𝟙 B) ⟶ (Over.pullback b).obj Q'),
        t = d' ≫ t₀ ∧
        HasActualSliceReversedGraphComparison ψ c τ t₀ (spaces.ofKan (discreteKan (Fin 1))) ∧
        HasActualSliceReversedGraphComparison ψ c τ t₀ (spaces.ofKan (discreteKan (Fin 2))) := by
  intro B U a d S b χ D Q Q' d'
  obtain ⟨c, _, _, τ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTransport, hGraph⟩ :=
    exists_actualSliceReversedGraph_for_classifier hψ
  obtain ⟨r, _, M, f, g, z, t, _, _, hL, hR⟩ := hTransport
  refine ⟨r, M, f, g, d' ≫ z, d' ≫ t, ?_, ?_, c, τ, t, rfl, hGraph t _, hGraph t _⟩
  · simpa only [Category.assoc] using hL.precomp d'
  · rw [Category.assoc, hR, Category.assoc]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Along the moving finite inclusion, the exact opposite transport and the
canonical space coefficient extend to one marked bivariate cylinder.
The same cylinder compares the two unmarked universal overcategories. -/
theorem actualSliceOppositeCanonicalCylinder_finiteInclusion
    {ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{0})
      (oppositeOfClassifier (ψ ≫ LTop.{0}.ι))) :
    let B := sliceClassifierSpaces.{0}
    let U := SSet.uliftFunctor.{2, 1}
    let I := (Δ[1] : SSet.{2})
    let a := SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge
    let d : I ⟶ B := (uliftStdIso.{1, 2} ⦋1⦌).inv ≫ U.map a
    let S := (LTop.{0} : SSet.{2}).op
    let b := actualSliceOppositeBase ψ
    let χ := b ≫ SSet.opFunctor.map LTop.{0}.ι
    let D : SmallQuasicategory.{1} := ⟨spaces.{0}, inferInstance⟩
    let K := U.obj spaces.{0}.op
    let J := MarkedSSet.flat.obj K
    let Z := lTopMarkedFibration.{0}
    let P := Over.mk (lTopInverseImageCoeffProj spaces.{0})
    let Q := Over.mk (MarkedSSet.coefficientProjection K Z)
    let j := lTopInverseImageCoefficientInclusion spaces.{0}
    let C := Over.mk (fst I I ≫ d ≫ b)
    ∃ (r : Over.mk (𝟙 B) ⟶ classifierCoefficientOver χ D)
      (M : Over S) (f : M ⟶ lTopOppositeRepresentableSpaceCoefficient.{0}) (g : M ⟶ Q)
      (z : Over.mk (𝟙 B) ⟶ (Over.pullback b).obj M) (t : Over.mk (𝟙 B) ⟶ (Over.pullback b).obj P)
      (F : MarkedSSet.diagramParameter ((MarkedSSet.sharpOver S).obj C) J ⟶ Z),
      SimplicialHomotopicOver (z ≫ (Over.pullback b).map f) (r ≫ actualSliceOppositeRepresentableCoefficientMap ψ) ∧
      z ≫ (Over.pullback b).map g = t ≫ (Over.pullback b).map j ∧
      (SSet.ι₀ (X := I) ▷ K) ≫ F.left.hom =
        (d ▷ K) ≫ (actualSliceOppositeCoefficientFamily (𝟙 B) (t ≫ (Over.pullback b).map j)).left.hom ∧
      (SSet.ι₁ (X := I) ▷ K) ≫ F.left.hom =
        (d ▷ K) ≫ (actualSliceOppositeCoefficientFamily (𝟙 B) (chosenSliceOppositeSpacesCoefficient
          (ψ := ψ) (𝟙 B))).left.hom ∧
      let C₀ := Over.mk (fst B I ≫ (𝟙 B ≫ b))
      let k := SSet.coherentIso.{2}
      let η : I ⟶ k := SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge
      let q := lTopOverInitialProj.{0}
      let a₀ := (actualSliceOppositeCoefficientFamily (𝟙 B) (t ≫ (Over.pullback b).map j)).left.hom
      let a₁ := (actualSliceOppositeCoefficientFamily (𝟙 B)
        (chosenSliceOppositeSpacesCoefficient (ψ := ψ) (𝟙 B))).left.hom
      ∃ (G : MarkedSSet.diagramParameter ((MarkedSSet.sharpOver S).obj C₀) J ⟶ Z)
          (H : (B ⊗ K) ⊗ k ⟶ Z.left.obj),
        F.left.hom = ((d ▷ I) ▷ K) ≫ G.left.hom ∧
        ((B ⊗ K) ◁ η) ≫ H = coefficientCylinderReindex B K I ≫ G.left.hom ∧
        let N := Over.mk (pullback.snd q H ≫ fst (B ⊗ K) k)
        ∃ (g₀ : Over.mk (pullback.snd q a₀) ⟶ N) (g₁ : Over.mk (pullback.snd q a₁) ⟶ N),
          RightFibrationPointwiseEquivalence ((Over.pullback (d ▷ K)).map g₀) ∧
          RightFibrationPointwiseEquivalence ((Over.pullback (d ▷ K)).map g₁) ∧
          g₀.left ≫ pullback.fst q H = pullback.fst q a₀ ∧
          g₁.left ≫ pullback.fst q H = pullback.fst q a₁ ∧
          g₀.left ≫ pullback.snd q H = pullback.snd q a₀ ≫ SSet.ι₀ ≫ (B ⊗ K) ◁ η ∧
          g₁.left ≫ pullback.snd q H = pullback.snd q a₁ ≫ SSet.ι₁ ≫ (B ⊗ K) ◁ η := by
  intro B U I a d S b χ D K J Z P Q j C
  obtain ⟨_, r, _, M, f, g, z, t, _, _, hL, hR⟩ :=
    exists_actualSliceOppositeInverseImageCoefficientSection hψ
  let s := t ≫ (Over.pullback b).map j
  let c := chosenSliceOppositeSpacesCoefficient (ψ := ψ) (𝟙 B)
  have H := homotopicOver_actualSliceOppositeSpacesCoefficient_chosen (ψ := ψ) (𝟙 B) t
  obtain ⟨G, h₀, h₁⟩ := exists_actualSliceOppositeCoefficientFamily_markedCylinder (𝟙 B) s c H
  let d' : C ⟶ Over.mk (fst B I ≫ (𝟙 B ≫ b)) := Over.homMk (d ▷ I) (by
    change (d ▷ I) ≫ fst B I ≫ (𝟙 B ≫ b) = fst I I ≫ d ≫ b
    rw [whiskerRight_fst_assoc]
    have hb : 𝟙 B ≫ b = b := Category.id_comp b
    rw [hb])
  let A := MarkedSSet.sharpOver S
  let F := MarkedSSet.diagramParameterMap (A.map d') (𝟙 J) ≫ G
  have hF : F.left.hom = ((d ▷ I) ▷ K) ≫ G.left.hom := by
    change ((((A.map d').left ⊗ₘ 𝟙 J) ≫ G.left).hom) = _
    rw [MarkedSSet.comp_hom, MarkedSSet.tensorHom_hom, MarkedSSet.id_hom, tensorHom_id]
    rfl
  have e₀ : (SSet.ι₀ (X := B) ▷ K) ≫ G.left.hom =
      (actualSliceOppositeCoefficientFamily (𝟙 B) s).left.hom := by
    have h := congrArg (fun f ↦ f.left.hom) h₀
    change ((((MarkedSSet.sharp.map (SSet.ι₀ (X := B))) ⊗ₘ 𝟙 J) ≫ G.left).hom) = _ at h
    rw [MarkedSSet.comp_hom, MarkedSSet.tensorHom_hom, MarkedSSet.id_hom, tensorHom_id] at h
    exact h
  have e₁ : (SSet.ι₁ (X := B) ▷ K) ≫ G.left.hom =
      (actualSliceOppositeCoefficientFamily (𝟙 B) c).left.hom := by
    have h := congrArg (fun f ↦ f.left.hom) h₁
    change ((((MarkedSSet.sharp.map (SSet.ι₁ (X := B))) ⊗ₘ 𝟙 J) ≫ G.left).hom) = _ at h
    rw [MarkedSSet.comp_hom, MarkedSSet.tensorHom_hom, MarkedSSet.id_hom, tensorHom_id] at h
    exact h
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨H', hH', g₀, g₁, hN, hg₀, hg₁, hG₀, hG₁, hG₀', hG₁'⟩ :=
    exists_actualSliceBivariateUniversalOvercategory_matchedSpan (𝟙 B) s c G h₀ h₁
  let : S.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : InnerFibration Z.hom.hom := isCartesianFibration_lTopMarkedFibration.{0}.innerFibration
  let : Z.left.obj.Quasicategory := quasicategory_of_innerFibration Z.hom.hom
  have hq : rightFibrations lTopOverInitialProj.{0} :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have h₀R : rightFibrations (pullback.snd lTopOverInitialProj.{0}
      (actualSliceOppositeCoefficientFamily (𝟙 B) s).left.hom) :=
    rightFibrations.pullback_snd _ _ hq
  have h₁R : rightFibrations (pullback.snd lTopOverInitialProj.{0}
      (actualSliceOppositeCoefficientFamily (𝟙 B) c).left.hom) :=
    rightFibrations.pullback_snd _ _ hq
  refine ⟨r, M, f, g, z, t, F, hL, hR, ?_, ?_, G, H', hF, hH', g₀, g₁,
    rightFibrationPointwiseEquivalence_baseChange (d ▷ K) h₀R hN hg₀,
    rightFibrationPointwiseEquivalence_baseChange (d ▷ K) h₁R hN hg₁, hG₀, hG₁, hG₀', hG₁'⟩
  · rw [hF, ← Category.assoc, ← comp_whiskerRight, SSet.ι₀_comp, comp_whiskerRight, Category.assoc, e₀]
  · rw [hF, ← Category.assoc, ← comp_whiskerRight, SSet.ι₁_comp, comp_whiskerRight, Category.assoc, e₁]

end Examples.ActualSliceOppositeInverseImage
