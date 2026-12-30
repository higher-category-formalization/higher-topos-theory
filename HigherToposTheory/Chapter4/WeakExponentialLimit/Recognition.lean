module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerSimplicial
public import HigherToposTheory.Chapter4.WeakExponentialLimit.QuillenConeTransfer
import HigherToposTheory.Chapter4.MarkedProjectiveColimitRecognition
import HigherToposTheory.Chapter4.OriginalModelSmallLimits

/-!
# Recognizing the original cones in HTT Proposition A.3.6.15

For the change of model on printed p. 903, the projective and injective
recognition theorems both apply to the simplicial source of the Quillen
**equivalence**. In the Dugger construction this is the localized model:
we retain the generating cofibrations but use the new generating trivial
cofibrations. No enrichment is needed on the original model `M`.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

variable {M N : Type (u + 1)} [Category.{u} M] [ModelCategory M]
  [Category.{u} N] [ModelCategory N] {L : N ⥤ M} {G : M ⥤ N} {adj : L ⊣ G}
  [IsLocallyPresentable.{u} M] [IsLocallyPresentable.{u} N]
  [EnrichedOrdinaryCategory SSet.{u} N]
  {A : Type u} [PartialOrder A] [OrderTop A]
  [HasColimitsOfShape (BelowTop A) M] [HasLimitsOfShape (BelowTop A)ᵒᵖ M]
  {d : ModelDiagram A M} (H : ModelHypotheses.{u,u+1,u,u} d)

include H in
/-- Given a simplicial Quillen presentation, transfer (iv) and reflect the
conclusion for the original `d`, with neither nerve test as a hypothesis. -/
theorem ModelHypotheses.exists_recognizedQuillenPresentation
    (q : IsQuillenAdjunction adj) (eqv : q.WeakEquivalenceCriterion)
    {I R : MorphismProperty N} [IsSmall.{u} I] [IsSmall.{u} R]
    (hI : I.rlp = trivialFibrations N) (hR : R.rlp = fibrations N)
    (hN : IsSimplicialModelCategory.{u} N) :
    ∃ (J : MorphismProperty M) (s : IsSmall.{u} J) (hJ : J.rlp = fibrations M),
      letI := s
      let r := quillenRealization hJ hI hR G
      (modelBifibrantNerve.{u,u+1,u} N).Quasicategory ∧
      (∀ ⦃X Y : M⦄ (f : X ⟶ Y), IsIso (HomotopyCategory.homMk (Edge.mk'
        (r.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map f))))) ↔ WeakEquivalence f) ∧
      ModelPresentation.{u,u+1,u,u} r ∧
      IsColimitDiagram (topChart.{u,u+1} ≫ ModelDiagram.realizedY.{u,u+1,u,u} d r) ∧
      (IsLimitDiagram (topChartOp.{u,u+1} ≫ ModelDiagram.realizedZ.{u,u+1,u,u} d r) →
        IsHomotopyLimit d.zCone) :=
  H.exists_quillenPresentation q eqv hI hR hN
    (OriginalModelSmallColimits.projectiveColimitNerveTest hN I R hI hR)
    (OriginalModelSmallColimits.injectiveLimitNerveTest hN I R hI hR)

include H in
/-- A homotopically surjective left Quillen functor from a left proper
simplicial model suffices. The realization applies `G` to fibrant replacements
in `M`, then takes bifibrant replacements for the detected equivalences in `N`.
The realized cone still has the given apex, not a separately chosen limit. -/
theorem ModelHypotheses.exists_duggerPresentation (q : IsQuillenAdjunction adj)
    {I : MorphismProperty N} [IsSmall.{u} I] (hI : I.rlp = trivialFibrations N)
    (hN : IsSimplicialModelCategory.{u} N) (hP : IsLeftProper N)
    (hs : HomotopicallySurjective hI adj) :
    let C := cofibrations N
    let W := presentationEquivalences hI L
    ∃ m : ModelCategory N, letI := m
      IsLeftProper N ∧ IsSimplicialModelCategory.{u} N ∧ cofibrations N = C ∧
      weakEquivalences N = W ∧
      ∃ (hI' : I.rlp = trivialFibrations N) (R : MorphismProperty N) (sR : IsSmall.{u} R)
          (hR : R.rlp = fibrations N) (J : MorphismProperty M) (sJ : IsSmall.{u} J)
          (hJ : J.rlp = fibrations M),
        letI := sR
        letI := sJ
        let r := quillenRealization hJ hI' hR G
        (modelBifibrantNerve.{u,u+1,u} N).Quasicategory ∧
        (∀ ⦃X Y : M⦄ (f : X ⟶ Y), IsIso (HomotopyCategory.homMk (Edge.mk'
          (r.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map f))))) ↔ WeakEquivalence f) ∧
        ModelPresentation.{u,u+1,u,u} r ∧
        IsColimitDiagram (topChart.{u,u+1} ≫ ModelDiagram.realizedY.{u,u+1,u,u} d r) ∧
        (IsLimitDiagram (topChartOp.{u,u+1} ≫ ModelDiagram.realizedZ.{u,u+1,u,u} d r) →
          IsHomotopyLimit d.zCone) := by
  obtain ⟨D, J, _, _, hD, hJ⟩ := H.generators
  obtain ⟨T, hT⟩ := hN
  obtain ⟨m, hp, ht, hc, hw, hI', ⟨R, sR, hR⟩, q', eqv⟩ :=
    exists_simplicialLocalizedQuillenEquivalence q hI hD hJ T hT hP hs
  exact ⟨m, hp, ⟨T, ht⟩, hc, hw, hI', R, sR, hR,
    H.exists_recognizedQuillenPresentation q' eqv hI' hR ⟨T, ht⟩⟩

end HigherToposTheory.WeakExponentialLimit
