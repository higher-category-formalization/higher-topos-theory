module

public import HigherToposTheory.Chapter7.CompactArrowCommaProbeComparison
import all HigherToposTheory.Chapter7.CompactArrowCommaProbeComparison
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter4.PointedYonedaTransport
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter7.CompactArrowCommaTargetChart
import all HigherToposTheory.Chapter7.CompactArrowPointComma

/-!
# The native probe prism of an endpoint family

The arrow chart of a join slice evaluates to the actual universal probe
prism. This identifies the moving base of the compact comma endpoint
cylinder in the native target slice.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.SliceClassification (sliceProj sliceOver homEdge)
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


private def probeSquareSwap (K : SSet.{v}) :
    (K ⊗ (Δ[1] : SSet.{v})) ⊗ Δ[1] ⟶ (K ⊗ (Δ[1] : SSet.{v})) ⊗ Δ[1] :=
  (α_ K (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (K ◁ (β_ (Δ[1] : SSet.{v}) Δ[1]).hom) ≫
    (α_ K (Δ[1] : SSet.{v}) Δ[1]).inv

private theorem probeSquareSwap_faces (K : SSet.{v}) :
    ((SSet.ι₀ : K ⟶ K ⊗ (Δ[1] : SSet.{v})) ▷ (Δ[1] : SSet.{v})) ≫ probeSquareSwap K = SSet.ι₀ ∧
    ((SSet.ι₁ : K ⟶ K ⊗ (Δ[1] : SSet.{v})) ▷ (Δ[1] : SSet.{v})) ≫ probeSquareSwap K = SSet.ι₁ ∧
    SSet.ι₁ ≫ probeSquareSwap K = (SSet.ι₁ : K ⟶ K ⊗ (Δ[1] : SSet.{v})) ▷ (Δ[1] : SSet.{v}) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    apply SSet.hom_ext <;> intro n <;> apply ConcreteCategory.hom_ext <;> intro a <;> rfl

private theorem probeSquareSwap_probe {K : SSet.{v}} (x : K _⦋0⦌) :
    probeSquareInclusion x ≫ probeSquareSwap K =
      (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ probeSquareInclusion x := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  rfl

private theorem probeArrowSquare_horizontalArrowDiagram {D Y : SSet.{v}}
    (P : D ⊗ (Δ[1] : SSet.{v}) ⟶ Y) :
    probeArrowSquare (horizontalArrowDiagram P) = P := uncurry_horizontalArrowDiagram P

/-- Transpose every pullback square of a probe family at once. The two
transported arrow families are the original source and target projections,
and the new base is the original terminal arrow family. -/
theorem exists_transposeProbeSquares {K Y : SSet.{v}} [Y.Quasicategory]
    (H : K ⊗ (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj Y)
    (hCart : ∀ x : K _⦋0⦌,
      IsCartesianEdge (arrowEndpoint Y 1) (IntervalCorrespondence.intervalEdge x ≫ H)) :
    ∃ V : K ⊗ (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj Y,
      V ≫ arrowEndpoint Y 1 = probeArrowSquare (SSet.ι₁ ≫ H) ∧
      probeArrowSquare (SSet.ι₀ ≫ V) = H ≫ arrowEndpoint Y 0 ∧
      probeArrowSquare (SSet.ι₁ ≫ V) = H ≫ arrowEndpoint Y 1 ∧
      ∀ x : K _⦋0⦌,
        IsCartesianEdge (arrowEndpoint Y 1) (IntervalCorrespondence.intervalEdge x ≫ V) := by
  let V := horizontalArrowDiagram (probeSquareSwap K ≫ probeArrowSquare H)
  have hv : probeArrowSquare V = probeSquareSwap K ≫ probeArrowSquare H :=
    probeArrowSquare_horizontalArrowDiagram _
  obtain ⟨h₀, h₁, hp⟩ := probeSquareSwap_faces K
  refine ⟨V, ?_, ?_, ?_, fun x ↦ ?_⟩
  · dsimp only [V]
    rw [horizontalArrowDiagram_endpoint_one, ← Category.assoc, hp, probeArrowSquare_naturality]
  · rw [probeArrowSquare_naturality, hv, ← Category.assoc, h₀]
    exact (probeArrowSquare_faces H).1
  · rw [probeArrowSquare_naturality, hv, ← Category.assoc, h₁]
    exact (probeArrowSquare_faces H).2
  · apply (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).2
    apply (isPullbackSquare_swap _).1
    change IsPullbackSquare (probeArrowSquare (IntervalCorrespondence.intervalEdge x ≫ V))
    rw [probeArrowSquare_naturality, hv, ← Category.assoc]
    change IsPullbackSquare ((probeSquareInclusion x ≫ probeSquareSwap K) ≫ probeArrowSquare H)
    rw [probeSquareSwap_probe, Category.assoc]
    apply (isPullbackSquare_swap _).2
    change IsPullbackSquare ((IntervalCorrespondence.intervalEdge x ▷ Δ[1]) ≫ probeArrowSquare H)
    rw [← probeArrowSquare_naturality]
    exact (isPullbackSquare_swap _).2 ((isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 (hCart x))


private theorem probeArrowSquare_const {K Y : SSet.{v}}
    (w : ((ihom (Δ[1] : SSet.{v})).obj Y) _⦋0⦌) :
    probeArrowSquare (SSet.const (X := K) w) = snd K Δ[1] ≫ arrowVertexEquiv Y w := by
  let i := stdSimplex.isTerminalObj₀.from K
  have hw : uncurry (SSet.const (X := (Δ[0] : SSet.{v})) w) =
      fst (Δ[1] : SSet.{v}) Δ[0] ≫ arrowVertexEquiv Y w := by
    have h := uncurry_arrowVertexEquiv_symm (arrowVertexEquiv Y w)
    rwa [Equiv.symm_apply_apply] at h
  rw [show SSet.const (X := K) w = i ≫ SSet.const w from (SSet.comp_const i w).symm,
    probeArrowSquare, uncurry_natural_left, hw, whiskerLeft_fst_assoc,
    braiding_hom_fst_assoc]

/-- The actual target counit squares, transposed together, are Cartesian
lifts over the fixed counit at the terminal probe. Their terminal arrow
family is the literal family of probe arrows. Their initial family is
its image under the inverse image and slice projection. -/
theorem exists_targetCounitProbePullbackFamily
    {Y : SSet.{v + 1}} [Y.Quasicategory] (F W : Y _⦋0⦌) (r : Y ⟶ sliceOver F)
    (ε : SSet.Homotopy (r ≫ sliceProj F) (𝟙 Y)) (σ : Y ⟶ arrowPointComma F)
    (hσ : σ ≫ arrowPointCommaEval F = horizontalArrowDiagram ε.h)
    (hs : σ ≫ arrowPointCommaSlice F = r) (hb : σ ≫ arrowPointCommaBase F = 𝟙 Y)
    (hCart : ∀ u : (Δ[1] : SSet.{v + 1}) ⟶ Y,
      IsCartesianEdge (arrowEndpoint Y 1) (u ≫ σ ≫ arrowPointCommaEval F)) :
    let K := sliceOver W
    let b := SSet.const (X := (Δ[0] : SSet.{v + 1})) W
    let e := SSet.yonedaEquiv.symm (homEdge ε W).edge
    ∃ V : K ⊗ (Δ[1] : SSet.{v + 1}) ⟶ (ihom (Δ[1] : SSet.{v + 1})).obj Y,
      V ≫ arrowEndpoint Y 1 = snd K Δ[1] ≫ e ∧
      SSet.ι₀ ≫ V = overcategoryArrow b ≫ (ihom (Δ[1] : SSet.{v + 1})).map (r ≫ sliceProj F) ∧
      SSet.ι₁ ≫ V = overcategoryArrow b ∧
      ∀ x : K _⦋0⦌, IsCartesianEdge (arrowEndpoint Y 1) (IntervalCorrespondence.intervalEdge x ≫ V) := by
  intro K b e
  let H := pointOvercategoryArrowPrism W ≫ σ ≫ arrowPointCommaEval F
  have hH (x : K _⦋0⦌) : IsCartesianEdge (arrowEndpoint Y 1) (IntervalCorrespondence.intervalEdge x ≫ H) := by
    dsimp only [H]
    rw [← Category.assoc (IntervalCorrespondence.intervalEdge x)]
    exact hCart _
  have hH₀ : H ≫ arrowEndpoint Y 0 = pointOvercategoryArrowPrism W ≫ r ≫ sliceProj F := by
    change (pointOvercategoryArrowPrism W ≫ σ ≫ arrowPointCommaEval F) ≫ arrowEndpoint Y 0 = _
    simp only [Category.assoc]
    have hproj : arrowPointCommaEval F ≫ arrowEndpoint Y 0 =
        arrowPointCommaSlice F ≫ sliceProj F := pullback.condition
    rw [hproj, ← Category.assoc σ, hs]
  have hH₁ : H ≫ arrowEndpoint Y 1 = pointOvercategoryArrowPrism W := by
    change (pointOvercategoryArrowPrism W ≫ σ) ≫ arrowPointCommaBase F = _
    rw [Category.assoc, hb, Category.comp_id]
  have hHend : SSet.ι₁ ≫ H = SSet.const ((σ ≫ arrowPointCommaEval F).app (op ⦋0⦌) W) := by
    dsimp only [H]
    rw [← Category.assoc SSet.ι₁, pointOvercategoryArrowPrism_one, SSet.const_comp]
  obtain ⟨V, hVp, hV₀, hV₁, hVC⟩ := exists_transposeProbeSquares H hH
  refine ⟨V, ?_, ?_, ?_, hVC⟩
  · rw [hVp, hHend, probeArrowSquare_const, hσ]
    have h := arrowVertexEquiv_const_horizontalArrowDiagram (sliceProj F) r ε W
    rw [SSet.const_comp, SSet.yonedaEquiv_const] at h
    exact congrArg (snd K Δ[1] ≫ ·) h
  · apply uncurry_injective
    apply (cancel_epi (β_ K (Δ[1] : SSet.{v + 1})).hom).1
    change probeArrowSquare (SSet.ι₀ ≫ V) =
      probeArrowSquare (overcategoryArrow b ≫ (ihom (Δ[1] : SSet.{v + 1})).map (r ≫ sliceProj F))
    rw [hV₀, hH₀, pointOvercategoryArrowPrism_postcomp]
  · apply uncurry_injective
    apply (cancel_epi (β_ K (Δ[1] : SSet.{v + 1})).hom).1
    change probeArrowSquare (SSet.ι₁ ≫ V) = probeArrowSquare (overcategoryArrow b)
    rw [hV₁, hH₁, probeArrowSquare_overcategoryArrow]


end
end HigherToposTheory
