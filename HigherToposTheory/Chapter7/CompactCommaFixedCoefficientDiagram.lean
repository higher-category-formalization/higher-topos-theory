module

public import HigherToposTheory.Chapter7.CompactCommaClassifierPullbackSquares
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import all HigherToposTheory.Chapter7.CompactCommaClassifierShape
import HigherToposTheory.Chapter4.RelativeNerveOverBasePointwise
import all HigherToposTheory.Chapter7.ParameterizedCompactCommaUnpointedClassifier
import all HigherToposTheory.Chapter5.CompactLeftFibrationLimits

/-! The original degree representatives lift the same fixed presheaf
classifier to one coefficient-valued simplicial object. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The whole fixed classifier restricts to the literal original value
at each degree of its indexing diagram. -/
theorem relativeNerveSmallClassifier_degree
    {D : Type (u + 1)} [SmallCategory D] {S : SSet.{u + 1}} (F : D ⥤ Over S)
    (hF : leftFibrations (relativeNerveOverProjection F)) {c : S ⊗ nerve D ⟶ spaces.{u}}
    (hc : LeftFibrationCovariantZigzag (Over.mk (relativeNerveOverProjection F))
      (Over.mk (pullback.snd pointedSpacesProjection c))) (d : D) :
    LeftFibrationCovariantZigzag (F.obj d)
      (Over.mk (pullback.snd pointedSpacesProjection
        (lift (𝟙 S) (SSet.const (nerveEquiv.symm d)) ≫ c))) := by
  let k : S ⟶ S ⊗ nerve D := lift (𝟙 S) (SSet.const (nerveEquiv.symm d))
  let h := isPullback_relativeNerveOverProjection F d
  let e : F.obj d ≅ (Over.pullback k).obj (Over.mk (relativeNerveOverProjection F)) :=
    Over.isoMk h.isoPullback h.isoPullback_hom_snd
  let e' : Over.mk (pullback.snd pointedSpacesProjection (k ≫ c)) ≅
      (Over.pullback k).obj (Over.mk (pullback.snd pointedSpacesProjection c)) :=
    (Over.pullbackComp k c).app (Over.mk pointedSpacesProjection)
  exact Relation.EqvGen.trans _ _ _
    (LeftFibrationCovariantZigzag.of_iso e (leftFibrations_pullbackObject _ _ hF))
    (Relation.EqvGen.trans _ _ _ (compactPullbackZigzag hc k)
      (LeftFibrationCovariantZigzag.of_iso e'.symm
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          leftFibrations_pointedSpacesProjection)))

set_option backward.isDefEq.respectTransparency false in
/-- When the actual original degree cores are represented by a fully faithful
coefficient functor, the same fixed small classifier lifts to one coherent
native simplicial object. The degree reversal is the one used by the actual
presheaf diagram arrow. -/
theorem exists_compactCommaFixedCoefficientDiagram
    {S J Y : SSet.{u + 1}} [Y.Quasicategory] {q : J ⟶ S} (hq : IsCocartesianFibration q)
    (R : Y ⟶ functorSimplicialSet S spaces.{u}) (hR : SimplicialMap.IsFullyFaithful R)
    {c₀ : S.op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ) ⟶ spaces.{u}}
    (hc₀ : LeftFibrationCovariantZigzag
      (Over.mk (relativeNerveOverProjection (relativeDiagramDegreeCoresOverOpposite hq)))
      (Over.mk (pullback.snd pointedSpacesProjection c₀)))
    (x : (AsSmall.{u + 1} SimplexCategory)ᵒᵖ → Y _⦋0⦌)
    (hx : ∀ d, LeftFibrationCovariantZigzag ((relativeDiagramDegreeCoresOverOpposite hq).obj d)
      (Over.mk (pullback.snd pointedSpacesProjection
        ((opFunctorCompOpFunctorIso.app S).hom ≫
          functorSimplicialSetVertexEquiv S spaces.{u} (R.app (op ⦋0⦌) (x d)))))) :
    ∃ I : (simplexCategoryNerve.{u + 1}).op ⟶ Y,
      AreHomotopic (I ≫ R) (compactCommaPresheafClassifierDiagram c₀) := by
  let D := (AsSmall.{u + 1} SimplexCategory)ᵒᵖ
  let F := relativeDiagramDegreeCoresOverOpposite hq
  let K := (simplexCategoryNerve.{u + 1}).op
  let P := functorSimplicialSet S spaces.{u}
  let w := compactCommaPresheafClassifierDiagram c₀
  let g (d : D) := functorSimplicialSetVertexEquiv S spaces.{u} (R.app (op ⦋0⦌) (x d))
  let φ := compactCommaClassifierDegreeShape.{u + 1}
  let ε := opFunctorCompOpFunctorIso.app S
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hF : leftFibrations (relativeNerveOverProjection F) :=
    leftFibrations_relativeNerveOverProjection_of_pointwise F (leftFibrations_oppositeDegreeCore hq)
  have hImage (z : K _⦋0⦌) :
      (mapHomotopyCategory R).essImage (HomotopyCategory.mk (w.app (op ⦋0⦌) z)) := by
    obtain ⟨d, hd⟩ := nerveVertex_surjective (φ.app (op ⦋0⦌) z)
    let d' := lift (𝟙 S.op.op) (SSet.const (nerveVertex d))
    have hD := relativeNerveSmallClassifier_degree F hF hc₀ d
    have hCompare : AreHomotopic (d' ≫ c₀) (ε.hom ≫ g d) :=
      areHomotopic_of_smallPointedPullbackZigzag
        (Relation.EqvGen.trans _ _ _ hD.symm (hx d))
    have h' := hCompare.comp_left ε.inv
    rw [← Category.assoc ε.inv ε.hom, Iso.inv_hom_id, Category.id_comp] at h'
    have hz : functorSimplicialSetVertexEquiv S spaces.{u} (w.app (op ⦋0⦌) z) =
        ε.inv ≫ d' ≫ c₀ := by
      calc
        _ = lift (𝟙 S) (SSet.const z) ≫ (ε.inv ⊗ₘ φ) ≫ c₀ :=
          functorSimplicialSetVertexEquiv_curry_app ((ε.inv ⊗ₘ φ) ≫ c₀) z
        _ = _ := by
          simp only [← Category.assoc]
          congr 1
          apply CartesianMonoidalCategory.hom_ext
          · have hfst : d' ≫ fst S.op.op (nerve D) = 𝟙 S.op.op := lift_fst _ _
            simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.id_comp]
            change ε.inv = ε.inv ≫ d' ≫ fst S.op.op (nerve D)
            rw [hfst]
            exact (Category.comp_id (ε.inv : S ⟶ S.op.op)).symm
          · have hsnd : d' ≫ snd S.op.op (nerve D) = SSet.const (nerveVertex d) := lift_snd _ _
            simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, SSet.const_comp]
            change SSet.const (φ.app (op ⦋0⦌) z) = ε.inv ≫ d' ≫ snd S.op.op (nerve D)
            rw [hsnd, SSet.comp_const, ← hd]
    rw [← hz] at h'
    change AreHomotopic (functorSimplicialSetVertexEquiv S spaces.{u} (w.app (op ⦋0⦌) z))
      (functorSimplicialSetVertexEquiv S spaces.{u} (R.app (op ⦋0⦌) (x d))) at h'
    simp only [AreHomotopic, Equiv.symm_apply_apply] at h'
    obtain ⟨i⟩ := h'
    exact ⟨HomotopyCategory.mk (x d), ⟨i.symm⟩⟩
  exact hR.exists_lift_of_mem_essImage w hImage

end
end HigherToposTheory
