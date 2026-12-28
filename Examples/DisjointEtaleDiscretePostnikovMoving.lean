module

public import HigherToposTheory.Chapter7.DisjointEtaleDiscretePostnikov
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter7.SkyscraperSheaves

/-! A moving diagram of finitely truncated tests for the literal bounded
Postnikov apex on the two-summand geometric chart site. -/

public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial
open HigherToposTheory.ToposShape

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable (L : Type u) [Field L]

private def componentSwap (i : Two.{u}) : Two.{u} :=
  component (twoFields L) (swap L (Sigma.ι (summands (twoFields L)) i
    (default : GeometricPointEtale.base L)))

private def swapDiscrete : discreteKan Two.{u} ⟶ discreteKan Two.{u} :=
  discreteKanFunctor.map (TypeCat.ofHom (componentSwap L))

/-- The actual component map of the scheme swap as a test edge in spaces. -/
def twoSummandSwapTest : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  SSet.yonedaEquiv.symm (spacesEdgeOfHom (swapDiscrete L)).edge

private theorem swapTest_ne_identity :
    twoSummandSwapTest L ≠ SSet.yonedaEquiv.symm (spacesEdgeOfHom (𝟙 (discreteKan Two.{u}))).edge := by
  intro h
  have he : spacesEdgeOfHom (swapDiscrete L) = spacesEdgeOfHom (𝟙 (discreteKan Two.{u})) :=
    Edge.ext (SSet.yonedaEquiv.symm.injective h)
  have hh := congrArg spacesHom he
  rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom] at hh
  exact swap_moves_component L ⟨false⟩
    (congrArg (fun f : discreteKan Two.{u} ⟶ discreteKan Two.{u} ↦
      f.hom.app (op ⦋0⦌) ⟨false⟩) hh)

private theorem swapTest_truncated (t : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    ∃ n : ℤ, IsTruncatedObject n ((twoSummandSwapTest L).app (op ⦋0⦌) t) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  have h (i : Fin 2) :
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ twoSummandSwapTest L =
        SSet.yonedaEquiv.symm (spaces.ofKan (discreteKan Two.{u})) := by
    fin_cases i
    · exact (stdSimplex.δ_one_eq_const.symm ▸ (spacesEdgeOfHom (swapDiscrete L)).δ_one_yonedaEquiv_symm)
    · exact (stdSimplex.δ_zero_eq_const.symm ▸ (spacesEdgeOfHom (swapDiscrete L)).δ_zero_yonedaEquiv_symm)
  have hi := congrArg SSet.yonedaEquiv (h i)
  rw [SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hi
  exact ⟨0, hi.symm ▸ isTruncatedObject_ofKan_discreteKan Two.{u}⟩

/-- The component map of the actual scheme swap defines a nonidentity
truncated test, on which the original bounded cone still has the finite
discrete corepresentable as its limit apex. -/
theorem twoSummandSwap_boundedPostnikovComparison [IsSepClosed L] :
    ∃ j : (Δ[1] : SSet.{u + 1}) ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet,
      j ≫ (finitelyTruncatedObjects spaces.{u}).ι = twoSummandSwapTest L ∧
      j ≫ (finitelyTruncatedObjects spaces.{u}).ι ≠
        SSet.yonedaEquiv.symm (spacesEdgeOfHom (𝟙 (discreteKan Two.{u}))).edge ∧
      let P := chartBoundedPostnikovPresentation (twoFields L)
      let r := opFunctor.map ((pre j).app spaces.{u})
      IsLimitDiagram (P.cone ≫ r) ∧
        Nonempty (HomotopyCategory.mk ((P.cone ≫ r).app (op ⦋0⦌)
          (simplicialLeftConeVertex P.index)) ≅
          (mapHomotopyCategory (restrictProSpaceAlong (twoSummandSwapTest L))).obj
            (HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan Two.{u}))))) := by
  let j : (Δ[1] : SSet.{u + 1}) ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet :=
    Subcomplex.lift (twoSummandSwapTest L)
    (range_le_fullSubcategory_of_vertices _ _ (swapTest_truncated L))
  have hj : j ≫ (finitelyTruncatedObjects spaces.{u}).ι = twoSummandSwapTest L := Subcomplex.lift_ι _ _
  refine ⟨j, hj, hj.symm ▸ swapTest_ne_identity L, (chartBoundedPostnikov_restrict (twoFields L) j).1, ?_⟩
  have e := chartBoundedPostnikovIsoDiscrete (twoFields L) j
  exact ⟨e ≪≫ eqToIso (congrArg (fun f ↦ (mapHomotopyCategory (restrictProSpaceAlong f)).obj
    (HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan Two.{u}))))) hj)⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
