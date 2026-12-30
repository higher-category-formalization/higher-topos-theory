module

import HigherToposTheory.Chapter6.GerbeDeloopingBoundary
import HigherToposTheory.Chapter7.GerbeObstruction.BandedRelativeGerbes
import all Examples.GerbeDeloopingReduction
import all Examples.GerbeObstructionConstruction

/-!
# The gerbe-delooping square and HTT Proposition 6.3.6.6

Witnesses for `HigherToposTheory.Chapter6.GerbeDeloopingSquare` and
`HigherToposTheory.Chapter6.GerbeDeloopingBoundary`.

1. **A delooping square which is not a loop square.** In the slice `spaces_{/K(ℤ/2, 3)}` the
   zero point `* ⟶ K(ℤ/2, 3)` is a `2`-gerbe without a global section
   (`Examples.GerbeObstructionConstruction`). Its delooping square `x → t`, `x → s`, `c : t → E`,
   `p : s → E` exists, and `c` does not factor through `p` in the homotopy category: the two
   final objects map to `E` by different classes. So `HasGerbeDelooping` cannot be strengthened
   to ask for the loop square of a pointed object.
2. **HTT Proposition 6.3.6.6 on a moving geometric morphism.** For the geometric automorphism
   `f` of the presheaves on three points given by the transposition of two points
   (`Examples.GerbeDeloopingReduction`), the boundary `HasGerbeDelooping` left open there holds,
   and the hypotheses of the proposition are met.
-/

open CategoryTheory HigherToposTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open HigherToposTheory.LowDegreeNonabelianCohomologyDim (IsGerbe)
open HigherToposTheory.Examples.GerbeObstructionConstruction
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.ConnectiveMorphisms (spacesAmbient)
open HigherToposTheory.GerbeObstructionConstruction (gerbeObstruction_of_isPullbackSquare)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

noncomputable section

/-- The delooping square of the zero-point `2`-gerbe of `spaces_{/K(ℤ/2, 3)}`: the class
`c : t ⟶ E` is not the base point `p : s ⟶ E` of the Eilenberg–MacLane object. -/
example :
    letI := quasicategory_simplicialOvercategory (SSet.const xK3 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})
    ∃ (p : ((ihom (Δ[1] : SSet.{1})).obj sliceOverK3) _⦋0⦌)
      (f : Edge zeroPointOverK3 (overcategoryVertex (Edge.id xK3)))
      (q : Edge zeroPointOverK3 ((arrowEndpoint sliceOverK3 0).app (op ⦋0⦌) p))
      (c : Edge (overcategoryVertex (Edge.id xK3)) ((arrowEndpoint sliceOverK3 1).app (op ⦋0⦌) p))
      (S : (Δ[1] : SSet.{1}) ⊗ (Δ[1] : SSet.{1}) ⟶ sliceOverK3),
      IsEilenbergMacLaneObject 3 p ∧ IsPullbackSquare S ∧
        IsSquareWithSides S f q c (evaluatedEdge p) ∧
        ¬ ∃ e : HomotopyCategory.mk (overcategoryVertex (Edge.id xK3)) ⟶
            HomotopyCategory.mk ((arrowEndpoint sliceOverK3 0).app (op ⦋0⦌) p),
          homMk c = e ≫ homMk (evaluatedEdge p) := by
  have := spacesAmbient.quasicategory
  have := quasicategory_simplicialOvercategory (SSet.const xK3 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})
  have hY := isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces xK3
  have htY := isFinal_overcategoryVertex_id xK3
  obtain ⟨p, f, q, c, S, hp, hS, hsq⟩ :=
    hY.exists_isPullbackSquare_of_isGerbe htY le_rfl isGerbe_two_zeroPointOverK3
  exact ⟨p, f, q, c, S, hp, hS, hsq, fun h ↦ not_nonempty_globalSection_zeroPointOverK3
    ((gerbeObstruction_of_isPullbackSquare htY p c f q S hS hsq).2 h)⟩

/-- The presheaves on three points satisfy the gerbe-delooping boundary, and the inverse image of
the moving geometric automorphism `f` is essentially surjective on `n`-truncated objects for
every `n` by HTT Proposition 6.3.6.6. -/
example :
    HasGerbeDelooping P ∧ f.inverseImage ≠ 𝟙 P ∧
      ∀ (n : ℤ) (x : P _⦋0⦌), IsTruncatedObject n x →
        (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x) := by
  have hMove : value 0 (f.inverseImage.app (op ⦋0⦌) probe) ≠ value 0 probe := by
    rw [inverseImage_probe, value_probe]
    exact fun h ↦ absurd (spaceAt_injective h) (by decide)
  exact ⟨presheafTopos.hasGerbeDelooping, fun h ↦ hMove (by rw [h]; rfl),
    f.essSurj_truncated isFullyFaithful_inverseImage fun x _ ↦ mem_essImage_inverseImage x⟩
