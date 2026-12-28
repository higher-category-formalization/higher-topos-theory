module

public import HigherToposTheory.Chapter7.CoherentCovariantDiagramClassifierSmall
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import HigherToposTheory.Chapter6.EssentialImageClosure
import LeanFormalizations.Quasicategories.FibrationDuality

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- If every original degree classifier is represented in a fully faithful coefficient
category, the whole coherent diagram has a single coefficient-valued lift. Its presheaf
image is homotopic to the transpose of the same lowered classifier. -/
theorem exists_coherentCoefficientDiagram_of_degreeClassifiers {C X : SSet.{u + 1}}
    [X.Quasicategory] {D : Type (u + 1)} [SmallCategory D]
    (F : D ⥤ Over C) (hF : ∀ d, leftFibrations (F.obj d).hom)
    (R : X ⟶ functorSimplicialSet C spaces.{u}) (hR : SimplicialMap.IsFullyFaithful R)
    (x : D → X _⦋0⦌)
    (hb : ∀ d, LeftFibrationCovariantZigzag (F.obj d)
      (Over.mk (pullback.snd pointedSpacesProjection
        (functorSimplicialSetVertexEquiv C spaces.{u} (R.app (op ⦋0⦌) (x d)))))) :
    ∃ (c : C ⊗ nerve D ⟶ spaces.{u}) (I : nerve D ⟶ X),
      AreHomotopic (I ≫ R) (curry c) ∧
      ∀ d, LeftFibrationCovariantZigzag (F.obj d)
        (Over.mk (pullback.snd pointedSpacesProjection (lift (𝟙 C) (SSet.const (nerveVertex d)) ≫ c))) := by
  let b (d : D) := functorSimplicialSetVertexEquiv C spaces.{u} (R.app (op ⦋0⦌) (x d))
  obtain ⟨c, hc⟩ := exists_smallCoherentCovariantDiagramClassifier F hF b hb
  let D' := functorSimplicialSet C spaces.{u}
  let : D'.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hImage (z : (nerve D) _⦋0⦌) :
      (mapHomotopyCategory R).essImage (HomotopyCategory.mk ((curry c).app (op ⦋0⦌) z)) := by
    obtain ⟨d, rfl⟩ := nerveVertex_surjective z
    have hv : functorSimplicialSetVertexEquiv C spaces.{u}
        ((curry c).app (op ⦋0⦌) (nerveVertex d)) =
      lift (𝟙 C) (SSet.const (nerveVertex d)) ≫ c :=
      functorSimplicialSetVertexEquiv_curry_app c (nerveVertex d)
    have h := (hc d).1
    change AreHomotopic (lift (𝟙 C) (SSet.const (nerveVertex d)) ≫ c) (b d) at h
    rw [← hv] at h
    simp only [AreHomotopic, b, Equiv.symm_apply_apply] at h
    obtain ⟨i⟩ := h
    exact ⟨HomotopyCategory.mk (x d), ⟨i.symm⟩⟩
  obtain ⟨I, hI⟩ := hR.exists_lift_of_mem_essImage (curry c) hImage
  exact ⟨c, I, hI, fun d ↦ (hc d).2⟩

/-- Representing the actual relative degree cores by objects of a fully faithful
coefficient category gives one coefficient-valued simplex diagram over the opposite base. -/
theorem exists_coherentCoefficientDiagram_relativeDiagramDegreeCores
    {Q B X : SSet.{u + 1}} {q : Q ⟶ B} (hq : IsCartesianFibration q) [X.Quasicategory]
    (R : X ⟶ functorSimplicialSet B.op spaces.{u}) (hR : SimplicialMap.IsFullyFaithful R)
    (x : (AsSmall.{u + 1} SimplexCategory)ᵒᵖ → X _⦋0⦌)
    (hb : ∀ d, LeftFibrationCovariantZigzag ((relativeDiagramDegreeCoresOverOpposite hq).obj d)
      (Over.mk (pullback.snd pointedSpacesProjection
        (functorSimplicialSetVertexEquiv B.op spaces.{u} (R.app (op ⦋0⦌) (x d)))))) :
    let D := (AsSmall.{u + 1} SimplexCategory)ᵒᵖ
    ∃ (c : B.op ⊗ nerve D ⟶ spaces.{u}) (I : nerve D ⟶ X),
      AreHomotopic (I ≫ R) (curry c) ∧
      ∀ d, LeftFibrationCovariantZigzag ((relativeDiagramDegreeCoresOverOpposite hq).obj d)
        (Over.mk (pullback.snd pointedSpacesProjection
          (lift (𝟙 B.op) (SSet.const (nerveVertex d)) ≫ c))) := by
  intro D
  apply exists_coherentCoefficientDiagram_of_degreeClassifiers (relativeDiagramDegreeCoresOverOpposite hq)
    (R := R) (hR := hR) (x := x) (hb := hb)
  intro d
  change leftFibrations (opFunctor.map
    (relativeDiagramCoreBase q (stdSimplex.obj (AsSmall.down.obj d.unop))))
  exact (rightFibrations_iff_op_leftFibrations _).1 ((isRightFibration_iff_rightFibrations _).1
    (isRightFibration_relativeDiagramCoreBase hq _))

end
end HigherToposTheory
