module
import all HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import all HigherToposTheory.Chapter5.AdjunctionUnit
open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial
universe u
namespace HigherToposTheory.IntervalCorrespondence
noncomputable section
variable {C D : SSet.{u}} {M : IntervalCorrespondence C D}
variable [M.total.Quasicategory]
variable [IsIso M.source] [IsIso M.target] [InnerFibration M.projection] {f : C ⟶ D} {g : D ⟶ C}
  (K : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion))
  (hK : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ K.hom))
  (J : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion)
  (hJ : ∀ y : D _⦋0⦌, IsCartesianEdge M.projection (intervalEdge y ≫ J.hom))

include hK hJ in
/-- Retain the witness discarded by exists_isUnit_homotopyAdjunction.
This strengthens that theorem in place for the corrected section mate, HTT 6.3.5.21. -/
private theorem unitWithTriangle [C.Quasicategory] [D.Quasicategory]
    (hM : IsCartesianFibration M.projection) :
    ∃ (η : AdjunctionUnitTransformation f g) (T : C ⊗ (Δ[2] : SSet.{u}) ⟶ M.total),
      η.IsUnit ∧
      C ◁ stdSimplex.δ (0 : Fin 3) ≫ T = f ▷ (Δ[1] : SSet.{u}) ≫ J.hom ∧
      C ◁ stdSimplex.δ (1 : Fin 3) ≫ T = K.hom ∧
      T ≫ M.projection = CartesianMonoidalCategory.snd C Δ[2] ≫ stdSimplex.σ (0 : Fin 2) ∧
      η.h ≫ M.sourceInclusion = C ◁ stdSimplex.δ (2 : Fin 3) ≫ T := by
  obtain ⟨η, T, h₀, h₁, hOver, h₂⟩ :=
    exists_adjunctionUnitTransformation_of_isIso_source M hM f g K J hJ
  let B := homotopyAdjunction K hK J hJ
  have key (x : C _⦋0⦌) : B.unit.app (HomotopyCategory.mk x) =
      HomotopyCategory.homMk (η.component x) := by
    let t : Edge.CompStruct ((η.component x).map M.sourceInclusion)
        (J.edge (f.app (op ⦋0⦌) x)) (K.edge x) := by
      refine vertexEvaluation_compStruct x T ?_ ?_ ?_
      · rw [← h₂, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, η.component_yoneda]
        exact vertexEvaluation_postcomp x η.h _
      · rw [h₀, J.yonedaEquiv_symm_edge]
        exact vertexEvaluation_whiskerRight x f J.hom
      · rw [h₁, K.yonedaEquiv_symm_edge]
        rfl
    refine (representsRight J hJ (HomotopyCategory.mk x)
      (HomotopyCategory.mk (f.app (op ⦋0⦌) x))).1 ?_
    dsimp only
    rw [rightHomotopyTrans_app]
    exact (homotopyAdjunction_unit_app K hK J hJ x).trans (HomotopyCategory.homMk_comp_homMk t).symm
  have hM' := M.isCocartesianFibration_of_associatedLeft ⟨K, hK⟩
  let N : QuasicategoryAdjunction C D :=
    { M with
      sourceQuasicategory := inferInstance
      targetQuasicategory := inferInstance
      cartesian := hM
      cocartesian := hM' }
  have hfg : IsQuasicategoryLeftAdjoint f g := ⟨N, ⟨K, hK⟩, ⟨J, hJ⟩⟩
  refine ⟨η, T, hfg.isUnit_of_bijective_component_comp η fun x y ↦ ?_, h₀, h₁, hOver, h₂⟩
  convert! (B.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk y)).bijective using 1
  funext φ
  exact ((B.homEquiv_unit _ _ _).trans (congrArg (· ≫ (mapHomotopyCategory g).map φ) (key x))).symm

end
end HigherToposTheory.IntervalCorrespondence
