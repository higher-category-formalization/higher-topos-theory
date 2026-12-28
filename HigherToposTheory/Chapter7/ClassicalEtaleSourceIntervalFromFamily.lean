module

import all HigherToposTheory.Chapter7.ClassicalEtaleCoefficientSourceFamily
import all HigherToposTheory.Chapter7.ClassicalEtaleSourceIntervalClass

/-! The strict intervals of the actual coherent source cone family recover
the original source coefficient class. -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisEquivalenceRecognition SliceClassification

universe u v

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem exists_homotopy_of_coefficientInterval {T V : SSet.{v}} {q r : T ⟶ V}
    (k : (Δ[1] : SSet.{v}) ⟶ (ihom T).obj V)
    (h₀ : k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = functionSpaceVertexEquiv _ _ q)
    (h₁ : k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = functionSpaceVertexEquiv _ _ r) :
    ∃ H : SSet.Homotopy q r, coefficientInterval H = k := by
  let e := Edge.mk' (SSet.yonedaEquiv k)
  have e₀ := edge_app e 0
  have e₁ := edge_app e 1
  rw [Edge.mk'_edge, Equiv.symm_apply_apply] at e₀ e₁
  have hv₀ : ((ihom T).obj V).δ 1 (SSet.yonedaEquiv k) =
      (functorSimplicialSetVertexEquiv T V).symm q :=
    e₀.symm.trans (h₀.trans (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv T V q).symm)
  have hv₁ : ((ihom T).obj V).δ 0 (SSet.yonedaEquiv k) =
      (functorSimplicialSetVertexEquiv T V).symm r :=
    e₁.symm.trans (h₁.trans (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv T V r).symm)
  let e' := e.ofEq hv₀ hv₁
  let H := (functorSimplicialSetEdgeEquiv q r) e'
  have hH : (functorSimplicialSetEdgeEquiv q r).symm H = e' := Equiv.symm_apply_apply _ _
  refine ⟨H, ?_⟩
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H.h))) = SSet.yonedaEquiv k
  rw [Equiv.apply_symm_apply]
  exact congrArg Edge.edge hH

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

private theorem liftedStrictCoefficient_end {Y Z : KanCat.{u}} (f : Y ⟶ Z) (i : Fin 2) :
    (liftedStrictCoefficient f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      ULift.up (spaces.ofKan (![Y, Z] i)) := by
  change ULift.up ((SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm i)) = _
  rw [edge_app (spacesEdgeOfHom f)]
  fin_cases i <;> rfl

set_option maxHeartbeats 750000 in
private theorem exists_coefficientSourceFamily_agreesOnIntervals :
    let T := UL.obj (BoundedMappingIndex J X)
    let p := (MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app spaces.{u + 1}
    ∃ R : UL.obj spaces.{u} ⟶ (ihom (simplicialRightCone T)).obj spaces.{u + 1},
      R ≫ p = literalBoundedMappingClassifier J hX ∧
      ∀ {Y Z : KanCat.{u}} (f : Y ⟶ Z),
        ∃ H : SSet.Homotopy (boundedSourceCone J X Y) (boundedSourceCone J X Z),
          coefficientInterval H = liftedStrictCoefficient f ≫ R ∧
            natTransHom H = natTransHom (boundedSourceConeCoefficientHomotopy J X f) := by
  obtain ⟨R, hR, hV⟩ := exists_coefficientSourceFamily J hX
  refine ⟨R, hR, ?_⟩
  intro Y Z f
  let k := liftedStrictCoefficient f
  have h₀ : (k ≫ R).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      functionSpaceVertexEquiv _ _ (boundedSourceCone J X Y) :=
    (congrArg (fun x ↦ R.app (op ⦋0⦌) x) (liftedStrictCoefficient_end f 0)).trans (hV Y)
  have h₁ : (k ≫ R).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      functionSpaceVertexEquiv _ _ (boundedSourceCone J X Z) :=
    (congrArg (fun x ↦ R.app (op ⦋0⦌) x) (liftedStrictCoefficient_end f 1)).trans (hV Z)
  obtain ⟨H, hH⟩ := exists_homotopy_of_coefficientInterval (k ≫ R) h₀ h₁
  refine ⟨H, hH, boundedSourceInterval_class J hX f H ?_⟩
  dsimp only
  rw [hH, Category.assoc, hR]

end

end HigherToposTheory.HoyoisTestSpaceNaturality
