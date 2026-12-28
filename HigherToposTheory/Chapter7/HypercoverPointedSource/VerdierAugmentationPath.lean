module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierTriangleTransport
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter1.HigherHornTrivialKan

/-! The exact path equation at a marked stage can be tested in the homotopy
category of the completed replacement. -/

open CategoryTheory Limits Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open VerdierClasses SimplicialHomotopyGroup
open ArrowHomotopyComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem homotopyAtPoint_is_edge {A B : SSet.{u}} {f g : A ⟶ B}
    (H : SSet.Homotopy f g) (x : A _⦋0⦌) :
    homotopyAtPoint H x = pointPathVertex (SSet.yonedaEquiv.symm (SliceClassification.homEdge H x).edge) := by
  let I := (Δ[1] : SSet.{u})
  let P := (Δ[0] : SSet.{u})
  let γ := curry ((β_ I A).hom ≫ H.h)
  change γ.app (op ⦋0⦌) x = _
  have hγ : γ.app (op ⦋0⦌) x = SSet.yonedaEquiv ((SSet.const x : P ⟶ A) ≫ γ) := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have he : (I ◁ (SSet.const x : P ⟶ A)) ≫ (β_ I A).hom =
      fst I P ≫ lift (SSet.const x) (𝟙 I) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hγ, SliceClassification.homEdge_yoneda, pointPathVertex]
  dsimp only [γ]
  rw [← curry_natural_left, ← Category.assoc, he, Category.assoc]

/-- Transport along the evaluated homotopy agrees with its second endpoint
on every positive based homotopy group. -/
theorem edgeGroupTransport_homotopy {A B : SSet.{u}} [B.KanComplex] {f g : A ⟶ B}
    (H : SSet.Homotopy f g) (x : A _⦋0⦌) (n : ℕ)
    (c : SimplicialHomotopyGroup A (n + 1) x) :
    edgeGroupTransport n (SliceClassification.homEdge H x) (map f _ rfl c) = map g _ rfl c := by
  unfold edgeGroupTransport
  simpa only [homotopyAtPoint_is_edge] using groupTransportAlong_homotopy H x n c

end

end HigherToposTheory.HoyoisEquivalenceRecognition
