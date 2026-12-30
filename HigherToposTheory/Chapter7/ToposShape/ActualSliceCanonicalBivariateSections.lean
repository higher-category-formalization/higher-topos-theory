module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeFixedCoefficient
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeInverseImage
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalSectionPairs
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeFixedCoefficient
import all HigherToposTheory.Chapter7.ToposShape.RepresentableSliceMapping

/-!
# The canonical marked bivariate section over the actual slice classifier

An inverse-image space coefficient compares with the canonical coefficient
over the original space diagram. Uncurrying the comparison retains the
whole family and both exact marked endpoints.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MorphismProperty Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u
namespace HigherToposTheory.ToposShape

noncomputable section

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every inverse-image spaces coefficient in the marked opposite chart
compares over the full base with the canonical spaces coefficient. -/
theorem homotopicOver_actualSliceOppositeSpacesCoefficient_chosen
    {T : SSet.{u + 2}} {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (d : T ⟶ sliceClassifierSpaces.{u}) :
    let b := d ≫ actualSliceOppositeBase ψ
    let P := Over.mk (lTopInverseImageCoeffProj spaces.{u})
    let U := Over.pullback b
    ∀ s : Over.mk (𝟙 T) ⟶ U.obj P,
      SimplicialHomotopicOver
        (s ≫ U.map (lTopInverseImageCoefficientInclusion spaces.{u}))
        (chosenSliceOppositeSpacesCoefficient (ψ := ψ) d) := by
  intro b P U s
  let Z := lTopMarkedFibration.{u}
  let K := (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op
  let q := MarkedSSet.coefficientProjection K Z
  let j := lTopInverseImageCoefficientInclusion spaces.{u}
  let t : Over.mk (𝟙 T) ⟶ U.obj P := Over.homMk
    (pullback.lift (b ≫ lTopSpacesCoeffSection.{u}.left) (𝟙 T) (by
      change (b ≫ lTopSpacesCoeffSection.{u}.left) ≫ P.hom = 𝟙 T ≫ b
      rw [Category.assoc, Over.w lTopSpacesCoeffSection.{u}]
      change b ≫ 𝟙 _ = 𝟙 _ ≫ b
      exact (Category.comp_id b).trans (Category.id_comp b).symm))
    (pullback.lift_snd _ _ _)
  have ht : t ≫ U.map j = chosenSliceOppositeSpacesCoefficient (ψ := ψ) d := by
    apply Over.OverMorphism.ext
    change t.left ≫ (U.map j).left = _
    apply pullback.hom_ext
    · have hj : (U.map j).left ≫ pullback.fst q b = pullback.fst P.hom b ≫ j.left :=
        pullback.lift_fst _ _ _
      have ht : t.left ≫ pullback.fst P.hom b = b ≫ lTopSpacesCoeffSection.{u}.left :=
        pullback.lift_fst _ _ _
      have hCan : (chosenSliceOppositeSpacesCoefficient (ψ := ψ) d).left ≫ pullback.fst q b =
          b ≫ lTopSpacesCoeffSection.{u}.left ≫ j.left := by
        change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
        rw [pullback.lift_fst, Category.assoc]
        rfl
      change t.left ≫ (U.map j).left ≫ pullback.fst q b =
        (chosenSliceOppositeSpacesCoefficient (ψ := ψ) d).left ≫ pullback.fst q b
      rw [hj, ← Category.assoc, ht, Category.assoc, hCan]
    · exact Over.w (t ≫ U.map j) |>.trans (Over.w (chosenSliceOppositeSpacesCoefficient (ψ := ψ) d)).symm
  have hp : trivialKanFibrations (U.obj P).hom :=
    trivialKanFibrations.pullback_snd _ _ trivialKanFibrations_lTopInverseImageCoeff_spaces.{u}
  rw [← ht]
  exact homotopicOver_postcompose
    (homotopicOver_of_codomain_rlp_monomorphisms (trivialKanFibrations_eq_rlp_monomorphisms ▸ hp) s t)
    (U.map j)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- A homotopy over the classifier base uncurries to a marked cylinder for
the entire bivariate family, with both endpoint maps retained exactly. -/
theorem exists_actualSliceOppositeCoefficientFamily_markedCylinder
    {T : SSet.{u + 2}} {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (d : T ⟶ sliceClassifierSpaces.{u}) :
    let I := (Δ[1] : SSet.{u + 2})
    let S := (LTop.{u} : SSet.{u + 2}).op
    let K := (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op
    let J := MarkedSSet.flat.obj K
    let b := d ≫ actualSliceOppositeBase ψ
    let Z := lTopMarkedFibration.{u}
    let A := Over.mk b
    let C := Over.mk (fst T I ≫ b)
    let U := MarkedSSet.sharpOver S
    let p := MarkedSSet.coefficientProjection K Z
    let u₀ : A ⟶ C := Over.homMk SSet.ι₀ (SSet.ι₀_fst_assoc _ _)
    let u₁ : A ⟶ C := Over.homMk SSet.ι₁ (SSet.ι₁_fst_assoc _ _)
    ∀ (s t : Over.mk (𝟙 T) ⟶ (Over.pullback b).obj (Over.mk p)), SimplicialHomotopicOver s t →
    ∃ F : MarkedSSet.diagramParameter (U.obj C) J ⟶ Z,
      MarkedSSet.diagramParameterMap (U.map u₀) (𝟙 J) ≫ F = actualSliceOppositeCoefficientFamily d s ∧
      MarkedSSet.diagramParameterMap (U.map u₁) (𝟙 J) ≫ F = actualSliceOppositeCoefficientFamily d t := by
  intro I S K J b Z A C U p u₀ u₁ s t ⟨H, hH⟩
  have hHbase : H.h ≫ pullback.snd p b = fst T I := by
    change H.h ≫ pullback.snd p b = fst T I ≫ 𝟙 T at hH
    exact hH.trans (Category.comp_id _)
  let W := Over.mk p
  let jC : C ⟶ W := Over.homMk (H.h ≫ pullback.fst p b) (by
    change (H.h ≫ pullback.fst p b) ≫ p = fst T I ≫ b
    rw [Category.assoc, pullback.condition, ← Category.assoc, hHbase])
  let jA (w : Over.mk (𝟙 T) ⟶ (Over.pullback b).obj W) : A ⟶ W :=
    Over.homMk (w.left ≫ pullback.fst p b) (by
      change (w.left ≫ pullback.fst p b) ≫ p = b
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      have hw : w.left ≫ pullback.snd p b = 𝟙 T := Over.w w
      rw [hw]
      exact Category.id_comp b)
  let F := (MarkedSSet.coefficientOverHomEquiv K C Z).symm jC
  have hEdge (v : A ⟶ C) (w : Over.mk (𝟙 T) ⟶ (Over.pullback b).obj W)
      (h : v.left ≫ H.h = w.left) :
      MarkedSSet.diagramParameterMap (U.map v) (𝟙 J) ≫ F = actualSliceOppositeCoefficientFamily d w := by
    have hM : v ≫ jC = jA w := by
      apply Over.OverMorphism.ext
      change v.left ≫ H.h ≫ pullback.fst p b = w.left ≫ pullback.fst p b
      rw [← Category.assoc, h]
    apply (MarkedSSet.coefficientOverHomEquiv K A Z).injective
    rw [MarkedSSet.coefficientOverHomEquiv_precomp]
    change v ≫ MarkedSSet.coefficientOverHomEquiv K C Z F =
      MarkedSSet.coefficientOverHomEquiv K A Z ((MarkedSSet.coefficientOverHomEquiv K A Z).symm (jA w))
    simp only [F, Equiv.apply_symm_apply, hM]
  exact ⟨F, hEdge u₀ s H.h₀, hEdge u₁ t H.h₁⟩

end
end HigherToposTheory.ToposShape
