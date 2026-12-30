module

import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

local notation "I" => Δ[1]

private theorem uncurryPoint {A X : SSet.{u}} (d : A ⟶ X) :
    uncurry (functionSpaceDiagramPoint d) = fst A (Δ[0] : SSet.{u}) ≫ d := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) =
      𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using uncurry_functionSpaceDiagramPoint d (Δ[0] : SSet.{u})

/-- Lift the original Cartesian transformation into a supplied coherent cone of
target diagrams. The whole old transformation is preserved on the apex, and
every edge of the product is sent to a pullback square. -/
private theorem exists_cartesianConeLift
    {A J X : SSet.{u}} [X.Quasicategory] (hp : IsCartesianFibration (arrowEndpoint X 1))
    (d : simplicialRightCone J ⟶ (ihom A).obj X)
    (α : A ⟶ (ihom I).obj X) (hα : IsCartesianTransformation α)
    (htip : simplicialRightConePoint.app J ≫ d =
      functionSpaceDiagramPoint (α ≫ arrowEndpoint X 1)) :
    ∃ θ : A ⊗ simplicialRightCone J ⟶ (ihom I).obj X,
      IsCartesianTransformation θ ∧
      θ ≫ arrowEndpoint X 1 = uncurry d ∧
      (A ◁ simplicialRightConePoint.app J) ≫ θ = fst A (Δ[0] : SSet.{u}) ≫ α := by
  let i := A ◁ simplicialRightConePoint.app J
  have hi : MarkedSSet.markedAnodyne (MarkedSSet.sharp.map i) :=
    MarkedSSet.markedAnodyne_sharp_map_of_rightAnodyne
      ((isRightAnodyne_iff_rightAnodyneExtensions _).1
        ((isRightAnodyne_simplicialRightConePoint J).whiskerLeft A))
  let : HasLiftingProperty (MarkedSSet.sharp.map i)
      (MarkedSSet.naturalHom (arrowEndpoint X 1) hp) :=
    MarkedSSet.rlp_markedAnodyne_naturalHom hp _ hi
  let top : MarkedSSet.sharp.obj (A ⊗ (Δ[0] : SSet.{u})) ⟶
      MarkedSSet.natural (arrowEndpoint X 1) hp :=
    ⟨fst A _ ≫ α, fun {e} _ ↦ (isCartesianTransformation_iff_cartesianEdges α).1 hα
      (e ≫ fst A _)⟩
  let sq : CommSq top (MarkedSSet.sharp.map i)
      (MarkedSSet.naturalHom (arrowEndpoint X 1) hp) (MarkedSSet.sharp.map (uncurry d)) :=
    ⟨MarkedSSet.hom_ext (by
      change (fst A (Δ[0] : SSet.{u}) ≫ α) ≫ arrowEndpoint X 1 =
        (A ◁ simplicialRightConePoint.app J) ≫ uncurry d
      rw [← uncurry_natural_left, htip, uncurryPoint, Category.assoc])⟩
  let θ := sq.lift.hom
  refine ⟨θ, (isCartesianTransformation_iff_cartesianEdges θ).2
    (fun e ↦ sq.lift.map_mem (e := e) trivial), ?_, ?_⟩
  · exact congrArg MarkedSSet.Hom.hom sq.fac_right
  · exact congrArg MarkedSSet.Hom.hom sq.fac_left

private abbrev atParameter {A D : SSet.{u}} (k : D _⦋0⦌) : A ⟶ A ⊗ D :=
  lift (𝟙 A) (SSet.const k)

private abbrev atDiagramPoint {A D : SSet.{u}} (a : A _⦋0⦌) : D ⟶ A ⊗ D :=
  lift (SSet.const a) (𝟙 D)

private theorem atParameter_atDiagramPoint {A D : SSet.{u}}
    (a : A _⦋0⦌) (k : D _⦋0⦌) :
    (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) ≫ atParameter k =
      SSet.const k ≫ atDiagramPoint a := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

private theorem diagramPoint_apex {A J X : SSet.{u}}
    (θ : A ⊗ simplicialRightCone J ⟶ (ihom I).obj X)
    (α : A ⟶ (ihom I).obj X)
    (h : (A ◁ simplicialRightConePoint.app J) ≫ θ = fst A (Δ[0] : SSet.{u}) ≫ α)
    (a : A _⦋0⦌) :
    simplicialRightConePoint.app J ≫ atDiagramPoint a ≫ θ = SSet.const a ≫ α := by
  let i := simplicialRightConePoint.app J
  have he : i ≫ atDiagramPoint a = atDiagramPoint a ≫ (A ◁ i) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · simp
  rw [← Category.assoc, he, Category.assoc, h]
  simp [← Category.assoc]

private theorem diagramPoint_target {A J X : SSet.{u}}
    (d : simplicialRightCone J ⟶ (ihom A).obj X)
    (θ : A ⊗ simplicialRightCone J ⟶ (ihom I).obj X)
    (hθ : θ ≫ arrowEndpoint X 1 = uncurry d) (a : A _⦋0⦌) :
    (atDiagramPoint a ≫ θ) ≫ arrowEndpoint X 1 = d ≫ evalAtVertex a X := by
  rw [Category.assoc, hθ, comp_evalAtVertex]

private theorem restrict_cartesianTransformation {A D X : SSet.{u}}
    {θ : A ⊗ D ⟶ (ihom I).obj X} (hθ : IsCartesianTransformation θ)
    (k : D _⦋0⦌) : IsCartesianTransformation (atParameter k ≫ θ) := fun e ↦ by
  rw [← Category.assoc]
  exact hθ (e ≫ atParameter k)

private theorem diagramPoint_atParameter {A D X : SSet.{u}}
    (θ : A ⊗ D ⟶ (ihom I).obj X) (a : A _⦋0⦌) (k : D _⦋0⦌) :
    (atParameter k ≫ θ).app (op ⦋0⦌) a = (atDiagramPoint a ≫ θ).app (op ⦋0⦌) k := by
  have h := congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ θ)) (atParameter_atDiagramPoint a k)
  simpa only [Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h

end
end HigherToposTheory.RelativeCompactCartesianPushout
