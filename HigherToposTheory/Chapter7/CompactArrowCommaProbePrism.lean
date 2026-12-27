module

public import HigherToposTheory.Chapter7.CompactArrowCommaProbeComparison
import HigherToposTheory.Chapter4.PointedYonedaTransport
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import HigherToposTheory.Chapter6.SlicePullbackSquares

/-!
# The native probe prism of an endpoint family

The arrow chart of a join slice evaluates to the actual universal probe
prism. This identifies the moving base of the compact comma endpoint
cylinder in the native target slice.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.SliceClassification (sliceOver)
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section

private theorem probeArrowSquare_overcategoryArrow_aux
    {Y : SSet.{v}} (W : Y _⦋0⦌) :
    probeArrowSquare (overcategoryArrow (SSet.const (X := (Δ[0] : SSet.{v})) W)) =
      pointOvercategoryArrowPrism W := by
  let K := sliceOver W
  let I := (Δ[1] : SSet.{v})
  let b := SSet.const (X := (Δ[0] : SSet.{v})) W
  let j := fatOvercategoryComparison b
  have h := fatOvercategoryFixedTargetIso_hom_fst b j
  change uncurry (j ≫ (fatOvercategoryFixedTargetIso b).hom ≫ pullback.fst (arrowEndpoint Y 1) b) =
    (targetCylinderIso K).inv ≫ fatJoinCylinder K Δ[0] ≫ (fatOvercategoryHomEquiv b K j).val at h
  have hh := fatOvercategoryHomEquiv_comparison b (𝟙 K)
  rw [Category.id_comp] at hh
  have hcyl : (β_ K I).hom ≫ (targetCylinderIso K).inv =
      (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ▷ I) := by
    dsimp only [targetCylinderIso, Iso.trans_inv, Functor.mapIso_inv]
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rfl
  rw [probeArrowSquare]
  change (β_ K I).hom ≫ uncurry (j ≫ (fatOvercategoryFixedTargetIso b).hom ≫ pullback.fst _ _) = _
  rw [h, hh, ← Category.assoc (β_ K I).hom, hcyl,
    fatJoinCylinder_comparison_assoc]
  have hPrism := pointOvercategoryArrowPrism_probe W (𝟙 K)
  rw [id_whiskerRight, Category.id_comp] at hPrism
  exact hPrism.symm


/-- The native underlying-arrow chart of the join slice is the universal
probe prism, with its parameter on the left. -/
theorem probeArrowSquare_overcategoryArrow
    {Y : SSet.{v}} (W : Y _⦋0⦌) :
    probeArrowSquare (overcategoryArrow (SSet.const (X := (Δ[0] : SSet.{v})) W)) =
      pointOvercategoryArrowPrism W :=
  probeArrowSquare_overcategoryArrow_aux W

/-- Postcomposition of the native probe arrows evaluates to postcomposition
of their universal prism. -/
theorem pointOvercategoryArrowPrism_postcomp
    {Y Z : SSet.{v}} (W : Y _⦋0⦌) (f : Y ⟶ Z) :
    probeArrowSquare (overcategoryArrow (SSet.const (X := (Δ[0] : SSet.{v})) W) ≫
      (ihom (Δ[1] : SSet.{v})).map f) = pointOvercategoryArrowPrism W ≫ f := by
  let g := overcategoryArrow (SSet.const (X := (Δ[0] : SSet.{v})) W)
  let I := (Δ[1] : SSet.{v})
  change (β_ (sliceOver W) I).hom ≫ uncurry (g ≫ (ihom I).map f) = _
  rw [uncurry_natural_right, ← Category.assoc]
  change probeArrowSquare g ≫ f = _
  rw [probeArrowSquare_overcategoryArrow]


end
end HigherToposTheory
