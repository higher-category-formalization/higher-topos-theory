module

public import HigherToposTheory.Chapter3.MarkedCartesianModel
public import HigherToposTheory.Chapter1.CombinatorialModelCategory

import all HigherToposTheory.Chapter3.MarkedCartesianModel
import all HigherToposTheory.Chapter3.MarkedDerivedUnit
import all HigherToposTheory.Chapter3.CartesianModelRecognition
import all HigherToposTheory.Chapter3.MarkedPresentability
import HigherToposTheory.Chapter2.JoyalModelCategory

/-!
# HTT Proposition 3.1.3.7: the Cartesian model structure is combinatorial

[April 9, 2017 source, PDF pp. 175–176](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=175)

Step (1) of the printed proof shows that the Cartesian equivalences form a perfect
class (Definition A.2.6.12). After the finite Cartesian replacement `T`, a map is a
Cartesian equivalence exactly when its strict vertex fibers `T(X)_s → T(Y)_s` are
categorical equivalences. These fiber functors preserve filtered colimits, and the
categorical equivalences are perfect.

The main theorem packages the model structure of
`MarkedSSet.exists_cartesianModelCategory` with the printed adjectives. It is left
proper and combinatorial in the sense of Definition A.2.6.1, and it arises from the
perfect class of Cartesian equivalences as in Proposition A.2.6.15 (Remark A.2.6.16).
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- **HTT Proposition 3.1.3.7, step (1).** The Cartesian equivalences in the marked
slice over any simplicial set form a perfect class of morphisms. -/
theorem isPerfectMorphismClass_cartesianEquivalences (S : SSet.{u}) :
    IsPerfectMorphismClass.{u} (cartesianEquivalences S) := by
  refine ⟨fun _ _ f (hf : IsIso f) ↦ isCartesianEquivalence_of_isIso f, inferInstance,
    fun {J _ _ D c} hc h ↦ ?_, ?_⟩
  · change IsCartesianEquivalence c.pt.hom
    rw [cartesianEquivalence_iff_finiteReplacementVertexFiber]
    intro s
    let F := finiteReplacementVertexFiber s
    let : PreservesColimitsOfShape J F := preservesColimitsOfShape_finiteReplacementVertexFiber s
    let : PreservesColimitsOfShape J F.mapArrow := preservesColimitsOfShape_mapArrow F
    have hj (j : J) : categoricalEquivalences.{u} ((D ⋙ F.mapArrow).obj j).hom :=
      (cartesianEquivalence_iff_finiteReplacementVertexFiber (D.obj j).hom).1 (h j) s
    have hpt := isPerfectMorphismClass_categoricalEquivalences.{u}.filteredColimits
      (D := D ⋙ F.mapArrow) (c := F.mapArrow.mapCocone c)
      (isColimitOfPreserves F.mapArrow hc) hj
    exact hpt
  · obtain ⟨κ, _, hκ⟩ := isAccessibleSubcategory_cartesianEquivalences S
    obtain ⟨Q, hQ, hW, hGen⟩ := ((isKappaAccessibleSubcategory_iff_posets _ _).1 hκ).2
    refine ⟨Q, hQ, hW, fun A hA ↦ ?_⟩
    obtain ⟨J, hJ, hFiltered, p⟩ := hGen A hA
    let : PartialOrder J := hJ
    exact ⟨J, hJ, isFiltered_of_isCardinalFiltered J κ, p⟩

/-- Cartesian equivalences are stable under filtered colimits of arrows. -/
theorem isStableUnderFilteredColimits_cartesianEquivalences (S : SSet.{u}) :
    (cartesianEquivalences S).IsStableUnderFilteredColimits.{u, u} :=
  (isPerfectMorphismClass_cartesianEquivalences S).isStableUnderFilteredColimits

/-- **HTT Proposition 3.1.3.7.** For every simplicial set `S` there is a left proper
combinatorial model structure on marked simplicial sets over `S` whose cofibrations
are the maps with monomorphic underlying map, whose weak equivalences are the
Cartesian equivalences, and whose fibrations are the maps with the right lifting
property against the cofibrations that are Cartesian equivalences. It arises from
the perfect class of Cartesian equivalences by Proposition A.2.6.15. -/
theorem exists_leftProper_combinatorialCartesianModelCategory (S : SSet.{u}) :
    ∃ M : ModelCategory (MarkedSSetOver S), letI := M
      IsLeftProper (MarkedSSetOver S) ∧ IsCombinatorialModelCategory.{u} (MarkedSSetOver S) ∧
      HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S ∧
      weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S ∧
      fibrations (MarkedSSetOver S) = (cofibrationsOver S ⊓ cartesianEquivalences S).rlp ∧
      ArisesFromPerfectMorphismClass.{u} (MarkedSSetOver S) := by
  obtain ⟨M, hP, hC, hW, hF, J, hJs, hJ⟩ := exists_cartesianModelCategory S
  let : ModelCategory (MarkedSSetOver S) := M
  let : IsLocallyPresentable.{u} (MarkedSSetOver S) := isLocallyPresentable_over (sharp.obj S)
  have hComb : IsCombinatorialModelCategory.{u} (MarkedSSetOver S) :=
    IsCombinatorialModelCategory.of_generators (I := sliceCofibrationGenerators S)
      (hC.trans (weakSaturation_sliceCofibrationGenerators S).symm) hJ
  refine ⟨M, hP, hComb, hC, hW, hF, arisesFromPerfectMorphismClass_iff.2 ⟨hComb, hP, ?_⟩⟩
  rw [hW]
  exact isStableUnderFilteredColimits_cartesianEquivalences S

end

end HigherToposTheory.MarkedSSet
