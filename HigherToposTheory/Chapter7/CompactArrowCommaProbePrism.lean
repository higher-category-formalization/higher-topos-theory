module

public import HigherToposTheory.Chapter7.CompactArrowCommaProbeComparison
public import HigherToposTheory.Chapter7.ProductLeftExactInverse
import all HigherToposTheory.Chapter7.CompactArrowCommaProbeComparison
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter4.PointedYonedaTransport
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.EtaleSliceFibration
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter7.CompactArrowCommaTargetChart
import all HigherToposTheory.Chapter7.CompactArrowPointComma
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import all HigherToposTheory.Chapter5.DiagramSliceMateTransport
import all HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import all HigherToposTheory.Chapter6.NTopoi
import all HigherToposTheory.Chapter7.CompactArrowCommaRelativeHom
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.UniversalColimitProducts

/-!
# The native probe prism of an endpoint family

The arrow chart of a join slice evaluates to the actual universal probe
prism. This identifies the moving base of the compact comma endpoint
cylinder in the native target slice.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.SliceClassification (sliceProj sliceOver sliceOne homEdge)
open HigherToposTheory.RelativeHomotopyBoundary (exists_cartesianLiftSourceIso typedSlicePullback)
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


/-- Two Cartesian probe cylinders with the same terminal family and base
induce homotopic source families in the actual strict fibre over the
constant initial base. -/
theorem areHomotopic_probeSourcesOfCartesianCylinders
    {K E B : SSet.{v}} [B.Quasicategory] {p : E ⟶ B} (hp : IsCartesianFibration p)
    (H : K ⊗ (Δ[1] : SSet.{v}) ⟶ B) (V W : K ⊗ (Δ[1] : SSet.{v}) ⟶ E)
    (hV : V ≫ p = H) (hW : W ≫ p = H) (hEnd : SSet.ι₁ ≫ V = SSet.ι₁ ≫ W)
    (hVC : ∀ x : K _⦋0⦌, IsCartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ V))
    (hWC : ∀ x : K _⦋0⦌, IsCartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ W))
    (b : B _⦋0⦌) (hb : SSet.ι₀ ≫ H = SSet.const b)
    (j k : K ⟶ pullback p (SSet.const (X := (Δ[0] : SSet.{v})) b))
    (hj : j ≫ pullback.fst p (SSet.const b) = SSet.ι₀ ≫ V)
    (hk : k ≫ pullback.fst p (SSet.const b) = SSet.ι₀ ≫ W) :
    AreHomotopic j k := by
  let I := (Δ[1] : SSet.{v})
  let pK := (ihom K).map p
  let V' := curry V
  let W' := curry W
  let H' := curry H
  let a := stdSimplex.δ (1 : Fin 2) ≫ H'
  let b₀ : (Δ[0] : SSet.{v}) ⟶ B := SSet.const b
  let X := pullback pK a
  let Y := pullback p b₀
  have hPC := isCartesianFibration_ihom_map hp K
  have h₁ : V' ≫ pK = H' := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, uncurry_curry, hV]
  have h₂ : W' ≫ pK = H' := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, uncurry_curry, hW]
  have h₃ : stdSimplex.δ (0 : Fin 2) ≫ V' = stdSimplex.δ (0 : Fin 2) ≫ W' := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
      probeFace_one, Category.assoc, Category.assoc, hEnd]
  have h₄ : IsCartesianEdge pK V' := (isCartesianEdge_ihom_map_iff hp K _).2 (by
    intro x
    rw [comp_evalAtVertex, uncurry_curry]
    exact hVC x)
  have h₅ : IsCartesianEdge pK W' := (isCartesianEdge_ihom_map_iff hp K _).2 (by
    intro x
    rw [comp_evalAtVertex, uncurry_curry]
    exact hWC x)
  let j' : (Δ[0] : SSet.{v}) ⟶ X := pullback.lift (stdSimplex.δ (1 : Fin 2) ≫ V') (𝟙 _) (by
    rw [Category.assoc, h₁, Category.id_comp])
  let k' : (Δ[0] : SSet.{v}) ⟶ X := pullback.lift (stdSimplex.δ (1 : Fin 2) ≫ W') (𝟙 _) (by
    rw [Category.assoc, h₂, Category.id_comp])
  have hJ : j' ≫ pullback.fst pK a = stdSimplex.δ (1 : Fin 2) ≫ V' := pullback.lift_fst _ _ _
  have hK : k' ≫ pullback.fst pK a = stdSimplex.δ (1 : Fin 2) ≫ W' := pullback.lift_fst _ _ _
  obtain ⟨m⟩ := exists_cartesianLiftSourceIso hPC h₄ h₅ h₃ h₁ h₂ rfl j' k' hJ hK
  have ha : uncurry a = SSet.const b := by
    rw [uncurry_natural_left, uncurry_curry, probeFace_zero, Category.assoc, hb, SSet.comp_const]
  let u := uncurry (pullback.fst pK a)
  have hu : u ≫ p = stdSimplex.isTerminalObj₀.from (K ⊗ X) ≫ b₀ := by
    rw [← uncurry_natural_right, pullback.condition, uncurry_natural_left, ha, SSet.comp_const,
      SSet.comp_const]
  let d : K ⊗ X ⟶ Y := pullback.lift u (stdSimplex.isTerminalObj₀.from (K ⊗ X)) hu
  let d' := curry d
  have hD : d ≫ pullback.fst p b₀ = u := pullback.lift_fst _ _ _
  have hRead (l : (Δ[0] : SSet.{v}) ⟶ X) (M : K ⊗ I ⟶ E) (r : K ⟶ Y)
      (hL : l ≫ pullback.fst pK a = stdSimplex.δ (1 : Fin 2) ≫ curry M)
      (hR : r ≫ pullback.fst p b₀ = SSet.ι₀ ≫ M) :
      l ≫ d' = functionSpaceDiagramPoint r := by
    apply uncurry_injective
    have hUn : uncurry (functionSpaceDiagramPoint r) = fst K Δ[0] ≫ r := by
      let z : (Δ[0] : SSet.{v}) ⟶ Δ[0] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
      have hz : z ≫ functionSpaceDiagramPoint r = functionSpaceDiagramPoint r := by
        rw [stdSimplex.isTerminalObj₀.hom_ext z (𝟙 _), Category.id_comp]
      exact (congrArg uncurry hz).symm.trans (uncurry_functionSpaceDiagramPoint r Δ[0])
    rw [uncurry_natural_left, uncurry_curry, hUn]
    apply pullback.hom_ext
    · rw [Category.assoc, hD, ← uncurry_natural_left, hL, uncurry_natural_left, uncurry_curry,
        probeFace_zero, Category.assoc, Category.assoc, hR]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hReadMk (l : (Δ[0] : SSet.{v}) ⟶ X) (r : K ⟶ Y)
      (h : l ≫ d' = functionSpaceDiagramPoint r) :
      (mapHomotopyCategory d').obj (SSet.HomotopyCategory.mk (SSet.yonedaEquiv l)) =
        SSet.HomotopyCategory.mk (functionSpaceVertexEquiv K Y r) := by
    change SSet.HomotopyCategory.mk (d'.app (op ⦋0⦌) (SSet.yonedaEquiv l)) = _
    exact congrArg SSet.HomotopyCategory.mk (by
      rw [← SSet.yonedaEquiv_comp, h, Equiv.apply_symm_apply])
  exact (areHomotopic_iff_nonempty_iso j k).2
    ⟨eqToIso (hReadMk j' j (hRead j' V j hJ hj)).symm ≪≫
      (mapHomotopyCategory d').mapIso m ≪≫ eqToIso (hReadMk k' k (hRead k' W k hK hk))⟩


private theorem probeInitialArrowBase {K Y : SSet.{v}} {T W : Y _⦋0⦌} (e : Edge T W) :
    (SSet.ι₀ : K ⟶ K ⊗ (Δ[1] : SSet.{v})) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm e.edge = SSet.const T := by
  rw [SSet.ι₀, lift_snd_assoc]
  have h : stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ (1 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
  rw [← h, Category.assoc, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

/-- The image of the original probe family under the target inverse image
is the native slice pullback along the fixed counit. The comparison
lives in the actual strict arrow fibre at the fixed product target. -/
theorem exists_targetCounitProbePullbackComparison
    {Y : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    (F W : Y _⦋0⦌) (r : Y ⟶ sliceOver F)
    (ε : SSet.Homotopy (r ≫ sliceProj F) (𝟙 Y)) (σ : Y ⟶ arrowPointComma F)
    (hσ : σ ≫ arrowPointCommaEval F = horizontalArrowDiagram ε.h)
    (hs : σ ≫ arrowPointCommaSlice F = r) (hb : σ ≫ arrowPointCommaBase F = 𝟙 Y)
    (hCart : ∀ u : (Δ[1] : SSet.{v + 1}) ⟶ Y,
      IsCartesianEdge (arrowEndpoint Y 1) (u ≫ σ ≫ arrowPointCommaEval F)) :
    let T := (r ≫ sliceProj F).app (op ⦋0⦌) W
    let b := SSet.const (X := (Δ[0] : SSet.{v + 1})) T
    let e := SSet.yonedaEquiv.symm (homEdge ε W).edge
    ∀ P : SlicePullback b (SSet.const W) e,
      ∃ a : sliceOver W ⟶ fixedTargetArrowFiber b,
        a ≫ pullback.fst (arrowEndpoint Y 1) b =
          overcategoryArrow (SSet.const W) ≫ (ihom (Δ[1] : SSet.{v + 1})).map (r ≫ sliceProj F) ∧
        AreHomotopic a (P.functor ≫ overcategoryToFixedTargetArrowFiber b) := by
  intro T b e P
  let K := sliceOver W
  let p := arrowEndpoint Y 1
  let H := snd K (Δ[1] : SSet.{v + 1}) ≫ e
  let A := overcategoryArrow (SSet.const (X := (Δ[0] : SSet.{v + 1})) W) ≫
    (ihom (Δ[1] : SSet.{v + 1})).map (r ≫ sliceProj F)
  obtain ⟨V, hV, hV₀, hV₁, hVC⟩ := exists_targetCounitProbePullbackFamily F W r ε σ hσ hs hb hCart
  have hH : SSet.ι₀ ≫ H = SSet.const T := probeInitialArrowBase (homEdge ε W)
  have ha : A ≫ p = stdSimplex.isTerminalObj₀.from K ≫ b := by
    change (overcategoryArrow (SSet.const W) ≫ (ihom (Δ[1] : SSet.{v + 1})).map (r ≫ sliceProj F)) ≫ p = _
    rw [← hV₀, Category.assoc, hV, hH, SSet.comp_const]
  let a : K ⟶ fixedTargetArrowFiber b := pullback.lift A (stdSimplex.isTerminalObj₀.from K) ha
  have hA : a ≫ pullback.fst p b = A := pullback.lift_fst _ _ _
  let c := P.functor ≫ overcategoryToFixedTargetArrowFiber b
  have hc : c ≫ pullback.fst p b = SSet.ι₀ ≫ P.square := by
    rw [Category.assoc, ← overcategoryArrow, P.square_zero]
  refine ⟨a, hA, ?_⟩
  exact areHomotopic_probeSourcesOfCartesianCylinders
    (EtaleSliceFibration.isCartesianFibration_targetEval hY) H V P.square
    hV P.square_target (hV₁.trans P.square_one.symm) hVC P.isCartesianEdge_square
    T hH a c (hA.trans hV₀.symm) hc


/-- A cylinder in the target slice ending in the identity reads, after
projection, as the native arrow family of its initial endpoint. This
comparison is coherent in all probe parameters and lives in the strict
target-arrow fibre. -/
theorem areHomotopic_probeChartOfTerminalCylinder
    {K Y : SSet.{v}} [Y.Quasicategory] (T : Y _⦋0⦌)
    (H : K ⊗ (Δ[1] : SSet.{v}) ⟶ sliceOver T)
    (hH : SSet.ι₁ ≫ H = SSet.const (sliceOne T))
    (a : K ⟶ fixedTargetArrowFiber (SSet.const (X := (Δ[0] : SSet.{v})) T))
    (ha : a ≫ pullback.fst _ _ = horizontalArrowDiagram (H ≫ sliceProj T)) :
    AreHomotopic a (SSet.ι₀ ≫ H ≫ overcategoryToFixedTargetArrowFiber (SSet.const T)) := by
  let Z := sliceOver T
  let p := sliceProj T
  let I := (Δ[1] : SSet.{v})
  let f := SSet.ι₀ ≫ H
  let b₀ : (Δ[0] : SSet.{v}) ⟶ Z := SSet.const (sliceOne T)
  let b₁ : (Δ[0] : SSet.{v}) ⟶ Y := SSet.const T
  let : Z.Quasicategory := quasicategory_simplicialOvercategory _
  let hK := (f ▷ I) ≫ pointOvercategoryContraction T
  have hK₀ : SSet.ι₀ ≫ hK = f := by
    dsimp only [hK]
    rw [SSet.ι₀_comp_assoc, pointOvercategoryContraction_zero, Category.comp_id]
  have hK₁ : SSet.ι₁ ≫ hK = SSet.const (sliceOne T) := by
    dsimp only [hK]
    rw [SSet.ι₁_comp_assoc, pointOvercategoryContraction_one,
      actualPointOvercategoryIdentity_eq_sliceOne, SSet.comp_const, SSet.comp_const]
  have hKp : hK ≫ p = (f ▷ I) ≫ pointOvercategoryArrowPrism T := by
    dsimp only [hK]
    rw [Category.assoc, pointOvercategoryContraction_projection]
  have hb : b₀ ≫ p = b₁ := by
    rw [SSet.const_comp]
    exact congrArg (SSet.const (X := Δ[0])) (simplicialOvercategoryProjection_overcategoryVertex (Edge.id T))
  have hx {U : K ⊗ I ⟶ Z} (h : SSet.ι₁ ≫ U = SSet.const (sliceOne T)) :
      horizontalArrowDiagram U ≫ arrowEndpoint Z 1 = stdSimplex.isTerminalObj₀.from K ≫ b₀ := by
    rw [horizontalArrowDiagram_endpoint_one, h, SSet.comp_const]
  let j := pullback.lift (horizontalArrowDiagram H) (stdSimplex.isTerminalObj₀.from K) (hx hH)
  let k := pullback.lift (horizontalArrowDiagram hK) (stdSimplex.isTerminalObj₀.from K) (hx hK₁)
  have hj : j ≫ pullback.fst (arrowEndpoint Z 1) b₀ = horizontalArrowDiagram H := pullback.lift_fst _ _ _
  have hk : k ≫ pullback.fst (arrowEndpoint Z 1) b₀ = horizontalArrowDiagram hK := pullback.lift_fst _ _ _
  let D := fixedTargetArrowFiber b₀
  let : InnerFibration (fixedTargetSource b₀) :=
    (IntervalCorrespondence.isRightFibration_fixedTargetSource b₀).innerFibration
  let : D.Quasicategory := quasicategory_of_innerFibration (fixedTargetSource b₀)
  have hS : categoricalEquivalences (fixedTargetSource b₀) :=
    categoricalEquivalences_fixedTargetSource_of_isFinal _ (isFinal_overcategoryVertex_id T)
  have hBounds : AreHomotopic j k := by
    refine DiagramSliceAdjunction.areHomotopic_cancel_equivalence _ hS ?_
    have h : j ≫ fixedTargetSource b₀ = k ≫ fixedTargetSource b₀ := by
      change j ≫ pullback.fst _ _ ≫ arrowEndpoint Z 0 = k ≫ pullback.fst _ _ ≫ arrowEndpoint Z 0
      rw [← Category.assoc j, ← Category.assoc k, hj, hk, horizontalArrowDiagram_endpoint_zero,
        horizontalArrowDiagram_endpoint_zero, hK₀]
    rw [h]
    exact AreHomotopic.refl _
  let m : D ⟶ fixedTargetArrowFiber b₁ := pullback.lift
    (pullback.fst (arrowEndpoint Z 1) b₀ ≫ (ihom I).map p)
    (pullback.snd (arrowEndpoint Z 1) b₀) (by
      rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp, ← Category.assoc,
        pullback.condition, Category.assoc, hb])
  have hm : m ≫ pullback.fst (arrowEndpoint Y 1) b₁ =
      pullback.fst (arrowEndpoint Z 1) b₀ ≫ (ihom I).map p := pullback.lift_fst _ _ _
  have hEval (L : K ⊗ I ⟶ Z) :
      horizontalArrowDiagram L ≫ (ihom I).map p = horizontalArrowDiagram (L ≫ p) := by
    apply uncurry_injective
    rw [uncurry_natural_right, horizontalArrowDiagram, horizontalArrowDiagram,
      uncurry_curry, uncurry_curry, Category.assoc]
  have hRead (d : K ⟶ D) (L : K ⊗ I ⟶ Z)
      (hd : d ≫ pullback.fst (arrowEndpoint Z 1) b₀ = horizontalArrowDiagram L) :
      d ≫ m ≫ pullback.fst (arrowEndpoint Y 1) b₁ = horizontalArrowDiagram (L ≫ p) := by
    rw [hm, ← Category.assoc d, hd, hEval]
  have hja : j ≫ m = a := by
    apply pullback.hom_ext
    · rw [Category.assoc, hRead j H hj, ha]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hka : k ≫ m = f ≫ overcategoryToFixedTargetArrowFiber b₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hRead k hK hk, hKp, horizontalArrowDiagram_comp]
      have h : horizontalArrowDiagram (pointOvercategoryArrowPrism T) = overcategoryArrow b₁ := by
        rw [← probeArrowSquare_overcategoryArrow]
        apply uncurry_injective
        rw [horizontalArrowDiagram, uncurry_curry, probeArrowSquare, ← Category.assoc,
          SymmetricCategory.symmetry, Category.id_comp]
      rw [h]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h := hBounds.comp_right m
  rwa [hja, hka] at h


section

local notation "I" => Δ[1]

private def probeSquareUncurryShape (K : SSet.{v}) :
    ((I : SSet.{v}) ⊗ I) ⊗ K ⟶ (K ⊗ I) ⊗ I :=
  (β_ ((I : SSet.{v}) ⊗ I) K).hom ≫ (α_ K (I : SSet.{v}) I).inv

private theorem probeSquareUncurryShape_at_probe {K : SSet.{v}} (x : K _⦋0⦌) :
    lift (𝟙 ((I : SSet.{v}) ⊗ I)) (SSet.const x) ≫ probeSquareUncurryShape K =
      probeSquareInclusion x := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  rfl

private theorem probeSquareUncurryShape_corners (K : SSet.{v}) :
    lift (SSet.const (squareShapeVertex 0 0)) (𝟙 K) ≫ probeSquareUncurryShape K = SSet.ι₀ ≫ SSet.ι₀ ∧
    lift (SSet.const (squareShapeVertex 1 0)) (𝟙 K) ≫ probeSquareUncurryShape K = SSet.ι₁ ≫ SSet.ι₀ ∧
    lift (SSet.const (squareShapeVertex 0 1)) (𝟙 K) ≫ probeSquareUncurryShape K = SSet.ι₀ ≫ SSet.ι₁ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    apply SSet.hom_ext <;> intro n <;> apply ConcreteCategory.hom_ext <;> intro a <;> rfl

/-- A product square in every probe defines one coherent product of the
literal corner families. -/
theorem areHomotopic_productApex_of_probeSquares
    {K Z : SSet.{v}} [Z.Quasicategory]
    {b : Z ⊗ Z ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj Z} (hb : IsBinaryProductFamily b)
    (Q : (K ⊗ (I : SSet.{v})) ⊗ I ⟶ Z)
    (hQ : ∀ x : K _⦋0⦌, IsLimitDiagram (productSpanOfSquare (probeSquareInclusion x ≫ Q))) :
    AreHomotopic (lift (SSet.ι₁ ≫ SSet.ι₀ ≫ Q) (SSet.ι₀ ≫ SSet.ι₁ ≫ Q) ≫ productApex b)
      (SSet.ι₀ ≫ SSet.ι₀ ≫ Q) := by
  let S := curry (probeSquareUncurryShape K ≫ Q)
  have hS (x : K _⦋0⦌) : IsLimitDiagram (productSpanOfSquare
      (functorSimplicialSetVertexEquiv ((I : SSet.{v}) ⊗ I) Z (S.app (op ⦋0⦌) x))) := by
    change IsLimitDiagram (productSpanOfSquare
      (functorSimplicialSetVertexEquiv ((I : SSet.{v}) ⊗ I) Z
        ((curry (probeSquareUncurryShape K ≫ Q)).app (op ⦋0⦌) x)))
    rw [functorSimplicialSetVertexEquiv_curry_app, ← Category.assoc, probeSquareUncurryShape_at_probe]
    exact hQ x
  obtain ⟨h₀, h₁, h₂⟩ := probeSquareUncurryShape_corners K
  have hFace (i j : Fin 2) : S ≫ evalAtVertex (squareShapeVertex i j) Z =
      (lift (SSet.const (squareShapeVertex i j)) (𝟙 K) ≫ probeSquareUncurryShape K) ≫ Q := by
    rw [comp_evalAtVertex, uncurry_curry, Category.assoc]
  have h := areHomotopic_productApex_of_squareFamily hb S hS
  rw [hFace 0 0, hFace 1 0, hFace 0 1, h₀, h₁, h₂] at h
  simpa only [Category.assoc] using h


end

private theorem probeTerminalLeg_endpoints {K : SSet.{v}} :
    SSet.ι₀ ≫ (SSet.ι₁ ▷ (Δ[1] : SSet.{v})) = (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) ≫ SSet.ι₀ ∧
    SSet.ι₁ ≫ (SSet.ι₁ ▷ (Δ[1] : SSet.{v})) = (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) ≫ SSet.ι₁ ∧
    SSet.ι₀ ≫ diagonalSquareFamily K = (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) ≫ SSet.ι₀ ∧
    SSet.ι₁ ≫ diagonalSquareFamily K = (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) ≫ SSet.ι₁ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply SSet.hom_ext <;> intro n <;> apply ConcreteCategory.hom_ext <;> intro x <;> rfl

private theorem horizontalArrowDiagram_probeArrowSquare {K Y : SSet.{v}}
    (a : K ⟶ (ihom (Δ[1] : SSet.{v})).obj Y) :
    horizontalArrowDiagram (probeArrowSquare a) = a := by
  apply uncurry_injective
  rw [horizontalArrowDiagram, uncurry_curry, probeArrowSquare, ← Category.assoc,
    SymmetricCategory.symmetry, Category.id_comp]

/-- For the actual compact source, the canonical coCartesian transport
has the native product test as its terminal source. Both inputs of the
product are recovered from the corresponding literal legs. -/
theorem exists_compactProbeProductReadback
    {Y : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    (F W : Y _⦋0⦌) (r : Y ⟶ sliceOver F)
    (ε : SSet.Homotopy (r ≫ sliceProj F) (𝟙 Y)) (σ : Y ⟶ arrowPointComma F)
    (hσ : σ ≫ arrowPointCommaEval F = horizontalArrowDiagram ε.h)
    (hs : σ ≫ arrowPointCommaSlice F = r) (hb : σ ≫ arrowPointCommaBase F = 𝟙 Y)
    (hCartσ : ∀ u : (Δ[1] : SSet.{v + 1}) ⟶ Y,
      IsCartesianEdge (arrowEndpoint Y 1) (u ≫ σ ≫ arrowPointCommaEval F))
    (J : compactArrowPointComma Y F ⟶ pullback (arrowEndpoint (sliceOver F) 1) r)
    (hJ : J ≫ pullback.snd (arrowEndpoint (sliceOver F) 1) r = compactArrowPointCommaBase Y F)
    (hCartJ : ∀ e : (Δ[1] : SSet.{v + 1}) ⟶ compactArrowPointComma Y F,
      IsCartesianEdge (compactArrowPointCommaBase Y F) e →
        IsCartesianEdge (pullback.snd (arrowEndpoint (sliceOver F) 1) r) (e ≫ J))
    (s : Over.mk (sliceProj W) ⟶ Over.mk (compactArrowCommaCoreBase F)) :
    let K := sliceOver W
    let T := (r ≫ sliceProj F).app (op ⦋0⦌) W
    let b := SSet.const (X := (Δ[0] : SSet.{v + 1})) T
    let Z := sliceOver T
    let I := (Δ[1] : SSet.{v + 1})
    let i := (cartesianEdgeSubcomplex (compactArrowPointCommaBase Y F)).ι
    let G := J ≫ pullback.fst (arrowEndpoint (sliceOver F) 1) r ≫ (ihom I).map (sliceProj F)
    let P := pointOvercategoryArrowPrism W ≫ r ≫ sliceProj F
    let e := SSet.yonedaEquiv.symm (homEdge ε W).edge
    ∀ (k : SlicePullback b (SSet.const W) e)
      {B : Z ⊗ Z ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj Z}, IsBinaryProductFamily B →
      ∃ (S : K ⊗ I ⟶ (ihom I).obj Y) (a₀ : Z _⦋0⦌) (D : K ⟶ Z)
        (a : K ⟶ fixedTargetArrowFiber b),
        S ≫ arrowEndpoint Y 1 = P ∧ SSet.ι₀ ≫ S = s.left ≫ i ≫ G ∧
        (∀ x : K _⦋0⦌, IsCocartesianEdge (arrowEndpoint Y 1) (IntervalCorrespondence.intervalEdge x ≫ S)) ∧
        a ≫ pullback.fst (arrowEndpoint Y 1) b = SSet.ι₁ ≫ S ∧
        SSet.const (X := K) a₀ ≫ overcategoryArrow b = SSet.const ((s.left ≫ i ≫ G).app (op ⦋0⦌) (sliceOne W)) ∧
        AreHomotopic a (D ≫ overcategoryToFixedTargetArrowFiber b) ∧
        AreHomotopic (lift (SSet.const (X := K) a₀) k.functor ≫ productApex B) D := by
  intro K T b Z I i G P e k B hB
  have hT : SSet.ι₁ ≫ P = SSet.const T := by
    dsimp only [P]
    rw [← Category.assoc SSet.ι₁, pointOvercategoryArrowPrism_one, SSet.const_comp]
  obtain ⟨H, hH, hHC⟩ := exists_compactEndpointChart_probeCylinder hY r J hJ hCartJ s
  obtain ⟨S, Q, hS, hS₀, hSC, hQ, hQ₁, hQprod, hE, hU, hD⟩ :=
    exists_actualProbeProductSquare H.h hHC T (by rw [hH, hT])
  let l := (SSet.ι₁ ▷ I) ≫ Q
  let u := SSet.ι₁ ≫ Q
  let d := diagonalSquareFamily K ≫ Q
  let F' := overcategoryToFixedTargetArrowFiber b
  let p := arrowEndpoint Y 1
  let : Z.Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨hl₀, hl₁, hd₀, hd₁⟩ := probeTerminalLeg_endpoints (K := K)
  have hlend : SSet.ι₁ ≫ l = SSet.const (sliceOne T) := by
    rw [← Category.assoc, hl₁, Category.assoc, hQ₁]
  have hdend : SSet.ι₁ ≫ d = SSet.const (sliceOne T) := by
    rw [← Category.assoc, hd₁, Category.assoc, hQ₁]
  have hwBase : SSet.ι₁ ≫ S ≫ p = SSet.const T := by rw [hS, hH, hT]
  let a : K ⟶ fixedTargetArrowFiber b := pullback.lift (SSet.ι₁ ≫ S)
    (stdSimplex.isTerminalObj₀.from K) (by rw [Category.assoc, hwBase, SSet.comp_const])
  have ha : a ≫ pullback.fst p b = SSet.ι₁ ≫ S := pullback.lift_fst _ _ _
  have hDchart : AreHomotopic a (SSet.ι₀ ≫ d ≫ F') := by
    apply areHomotopic_probeChartOfTerminalCylinder T d hdend a
    change a ≫ pullback.fst p b = horizontalArrowDiagram (diagonalSquareFamily K ≫ Q ≫ sliceProj T)
    rw [ha]
    exact (horizontalArrowDiagram_probeArrowSquare _).symm.trans
      (congrArg horizontalArrowDiagram hD.symm)
  obtain ⟨g, hg, hgP⟩ := exists_targetCounitProbePullbackComparison hY F W r ε σ hσ hs hb hCartσ k
  have huChart : AreHomotopic g (SSet.ι₀ ≫ u ≫ F') := by
    apply areHomotopic_probeChartOfTerminalCylinder T u hQ₁ g
    change g ≫ pullback.fst p b = horizontalArrowDiagram (SSet.ι₁ ≫ Q ≫ sliceProj T)
    rw [hg, hU, hH, ← pointOvercategoryArrowPrism_postcomp, horizontalArrowDiagram_probeArrowSquare]
  have hu₀ : AreHomotopic k.functor (SSet.ι₀ ≫ u) := by
    apply DiagramSliceAdjunction.areHomotopic_cancel_equivalence F'
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber b)
    exact hgP.symm.trans huChart
  let w := (s.left ≫ i ≫ G).app (op ⦋0⦌) (sliceOne W)
  have hwp : p.app (op ⦋0⦌) w = T := by
    have h : SSet.const (X := K) w ≫ p = SSet.const T := by
      rw [← H.h₁, Category.assoc, hH, hT]
    rw [SSet.const_comp] at h
    have he := congrArg (fun f ↦ SSet.yonedaEquiv ((SSet.const (X := Δ[0]) (sliceOne W)) ≫ f)) h
    simpa only [SSet.comp_const, SSet.yonedaEquiv_const] using he
  let w₀ := strictFiberVertex p w hwp
  have hw₀ : (pullback.fst p b).app (op ⦋0⦌) w₀ = w := strictFiberVertex_fst p w hwp
  have hh : (pullback.fst p b ≫ p).app (op ⦋0⦌) w₀ = T := by
    change p.app (op ⦋0⦌) ((pullback.fst p b).app (op ⦋0⦌) w₀) = T
    rw [hw₀, hwp]
  let a₀ := arrowVertexInSliceOfEq ((pullback.fst p b).app (op ⦋0⦌) w₀) hh
  have hw₁ : F'.app (op ⦋0⦌) a₀ = w₀ := overcategoryToFixedTargetArrowFiber_readback_vertex T w₀ hh
  have ha₀ : SSet.const (X := K) a₀ ≫ overcategoryArrow b = SSet.const w := by
    change SSet.const (X := K) a₀ ≫ F' ≫ pullback.fst p b = _
    rw [← Category.assoc, SSet.const_comp, hw₁, SSet.const_comp, hw₀]
  have hlChart : AreHomotopic (SSet.const (X := K) a₀ ≫ F') (SSet.ι₀ ≫ l ≫ F') := by
    apply areHomotopic_probeChartOfTerminalCylinder T l hlend
    change SSet.const (X := K) a₀ ≫ F' ≫ pullback.fst p b =
      horizontalArrowDiagram ((SSet.ι₁ ▷ I) ≫ Q ≫ sliceProj T)
    rw [ha₀, hE, horizontalArrowDiagram_probeArrowSquare, H.h₁]
  have hl₀' : AreHomotopic (SSet.const (X := K) a₀) (SSet.ι₀ ≫ l) :=
    DiagramSliceAdjunction.areHomotopic_cancel_equivalence F'
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber b) hlChart
  have hProd := areHomotopic_productApex_of_probeSquares hB Q hQprod
  have hLegs : AreHomotopic (lift (SSet.const (X := K) a₀) k.functor)
      (lift (SSet.ι₁ ≫ SSet.ι₀ ≫ Q) (SSet.ι₀ ≫ SSet.ι₁ ≫ Q)) := by
    have hh := AreHomotopic.lift hl₀' hu₀
    change AreHomotopic _ (lift (SSet.ι₀ ≫ (SSet.ι₁ ▷ I) ≫ Q) (SSet.ι₀ ≫ SSet.ι₁ ≫ Q)) at hh
    rw [← Category.assoc SSet.ι₀, hl₀, Category.assoc] at hh
    exact hh
  have hFix : SSet.ι₀ ≫ d = SSet.ι₀ ≫ SSet.ι₀ ≫ Q := by rw [← Category.assoc, hd₀, Category.assoc]
  refine ⟨S, a₀, SSet.ι₀ ≫ d, a, hS.trans hH, hS₀.trans H.h₀, hSC, ha, ha₀, ?_, ?_⟩
  · simpa only [Category.assoc] using hDchart
  · rw [hFix]
    exact (hLegs.comp_right _).trans hProd


/-- The native probe product test has a right adjoint. Its pullback square
family is chosen for the same associated pullback functor that supplies
the dependent product. -/
theorem exists_rightAdjoint_compactProbeTest
    {Y : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    {T W : Y _⦋0⦌} (f : Edge T W)
    {g : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)}
    (hg : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight g) :
    let Z := sliceOver T
    ∃ P : SlicePullback (SSet.const T) (SSet.const W) (SSet.yonedaEquiv.symm f.edge),
      P.functor = typedSlicePullback f g ∧
      ∀ (a : Z _⦋0⦌) {B : Z ⊗ Z ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj Z},
        IsBinaryProductFamily B →
        ∃ R : Z ⟶ sliceOver W,
          IsQuasicategoryLeftAdjoint (lift (SSet.const (X := sliceOver W) a) P.functor ≫ productApex B) R := by
  intro Z
  let e := SSet.yonedaEquiv.symm f.edge
  have hC := EtaleSliceFibration.isCartesianFibration_targetEval hY
  obtain ⟨Q, hQ⟩ := exists_slicePullback_of_associatedRight hC e hg
  have hCast {b₀ b₁ : (Δ[0] : SSet.{v + 1}) ⟶ Y}
      (h₀ : edgeEndpointPoint e 0 = b₀) (h₁ : edgeEndpointPoint e 1 = b₁) :
      ∃ P : SlicePullback b₀ b₁ e,
        P.functor = eqToHom (congrArg simplicialOvercategory h₁.symm) ≫ g ≫
          eqToHom (congrArg simplicialOvercategory h₀) := by
    subst b₀
    subst b₁
    exact ⟨Q, by simpa using hQ⟩
  have h₀ : edgeEndpointPoint e 0 = SSet.const T := RelativeHomotopyBoundary.endpoint_zero f
  have h₁ : edgeEndpointPoint e 1 = SSet.const W := RelativeHomotopyBoundary.endpoint_one f
  obtain ⟨P, hP⟩ := hCast h₀ h₁
  have hG : P.functor = typedSlicePullback f g := hP
  obtain ⟨_, push, _, hPush⟩ := exists_adjoints_typedSlicePullback hY f hg
  let : Z.Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceOver W).Quasicategory := quasicategory_simplicialOvercategory _
  let hZ := isInfinityTopos_simplicialOvercategory hY T
  refine ⟨P, hG, fun a B hB ↦ ?_⟩
  let L := lift (SSet.const (X := Z) a) (𝟙 Z) ≫ productApex B
  have hL : PresheafAmbient.PreservesSmallColimits.{v} L := by
    intro K _ d hd
    have h := (hZ.binaryProductPreservesColimitsSeparately (K := K) hB).2 (SSet.const a) d hd
    simpa only [L, productApex, SSet.comp_const] using h
  obtain ⟨E, hE⟩ := hZ.exists_rightAdjoint hZ hL
  have hTest : P.functor ≫ L = lift (SSet.const (X := sliceOver W) a) P.functor ≫ productApex B := by
    dsimp only [L]
    rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  have hPAdj : IsQuasicategoryLeftAdjoint P.functor push := hG.symm ▸ hPush
  exact ⟨E ≫ push, hTest ▸ isQuasicategoryLeftAdjoint_comp _ _ _ _ hPAdj hE⟩


end
end HigherToposTheory
