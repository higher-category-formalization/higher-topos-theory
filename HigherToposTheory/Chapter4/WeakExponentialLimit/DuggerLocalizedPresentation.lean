module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerSimplicial
public import HigherToposTheory.Chapter4.WeakExponentialLimit.QuillenConeTransfer

/-!
# The localized model presentation (HTT A.3.6.15)

The simplicial localized Quillen equivalence of `DuggerSimplicial` gives a
`ModelPresentation` of the functorial bifibrant realization.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet

universe u

namespace HigherToposTheory.WeakExponentialLimit

section

open Opposite
open scoped Simplicial

variable {M N : Type (u + 1)} [Category.{u} M] [ModelCategory M] [IsLocallyPresentable.{u} M]
  [Category.{u} N] [ModelCategory N] [IsLocallyPresentable.{u} N]
  [EnrichedOrdinaryCategory SSet.{u} N]
  {L : N ⥤ M} {G : M ⥤ N} {adj : L ⊣ G} (q : IsQuillenAdjunction adj)
  {I : MorphismProperty N} [IsSmall.{u} I] (hI : I.rlp = trivialFibrations N)
  {D J : MorphismProperty M} [IsSmall.{u} D] [IsSmall.{u} J]
  (hD : D.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M)
  (T : SimplicialTensorCotensor (C := N)) (hT : T.IsModelCompatible)

include q hD hT in
/-- Presentation step of HTT A.3.6.15, p. 903. The realization of the
original model is fixed before either recognition test. Both tests are
on the *localized* simplicial model. The resulting `ModelPresentation`
applies to the original diagrams by `ModelPresentation.transfer`. -/
theorem exists_localizedModelPresentation (hP : IsLeftProper N)
    (hs : HomotopicallySurjective hI adj) :
    let C := cofibrations N
    let W := presentationEquivalences hI L
    ∃ m : ModelCategory N, letI := m
      IsLeftProper N ∧ T.IsModelCompatible ∧ cofibrations N = C ∧ weakEquivalences N = W ∧
      ∃ (hI' : I.rlp = trivialFibrations N) (R : MorphismProperty N) (s : IsSmall.{u} R)
          (hR : R.rlp = fibrations N),
        letI := s
        let r := quillenRealization hJ hI' hR G
        (modelBifibrantNerve.{u,u+1,u} N).Quasicategory ∧
        (∀ ⦃X Y : M⦄ (f : X ⟶ Y), IsIso (HomotopyCategory.homMk (Edge.mk'
          (r.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map f))))) ↔ WeakEquivalence f) ∧
        (OriginalModelSmallColimits.ProjectiveColimitNerveTest N →
          OriginalModelSmallColimits.InjectiveLimitNerveTest N → ModelPresentation.{u,u+1,u,u} r) := by
  obtain ⟨m, hp, ht, hc, hw, hI', ⟨R, s, hR⟩, q', eqv⟩ :=
    exists_simplicialLocalizedQuillenEquivalence q hI hD hJ T hT hP hs
  have hN : IsSimplicialModelCategory.{u} N := ⟨T, ht⟩
  exact ⟨m, hp, ht, hc, hw, hI', R, s, hR, bifibrantNerve_quasicategory.{u,u+1,u,0} N hN,
    fun _ _ f ↦ quillenRealization_isIso_iff q' eqv hJ hI' hR hN f,
    ModelPresentation.of_quillenEquivalence q' eqv hD hJ hI' hR hN⟩

end

end HigherToposTheory.WeakExponentialLimit
