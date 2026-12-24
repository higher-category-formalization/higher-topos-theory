module

import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import all Examples.ConnectiveMorphisms
import all Examples.InfinityToposTruncationConnectivity
import all Examples.PostnikovTowerExtension
import all Examples.SpacesEffectiveEpimorphisms

/-!
# The homotopy groups of `B(ℤ/2)`

We consider the homotopy groups of HTT Definition 6.5.1.1, defined by spheres, for the object
`B(ℤ/2)` of the ∞-topos of spaces. They exist in every degree. The group `π₁` is not trivial, that
is, it is not a final object of the slice over `B(ℤ/2)`. The groups `πₙ` for `n ≥ 2` are
trivial.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.InfinityToposTruncationConnectivity
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial

namespace HigherToposTheory.Examples.SphereHomotopyGroups

/-- The space `B(ℤ/2)` as an object of the ∞-category of spaces. -/
noncomputable abbrev b2 : spaces.{0} _⦋0⦌ := spaces.ofKan (KanCat.of B2)

private theorem isTruncatedMorphism_iff {n : ℤ} (hn : -2 ≤ n) :
    IsTruncatedMorphism n (spacesEdge (toPt B2)) ↔ IsTruncatedObject n b2 :=
  (isTruncatedObject_source_iff_isTruncatedMorphism
    (((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt).mono hn) _).symm

/-- The space `B(ℤ/2)` is `1`-truncated. -/
theorem isTruncatedObject_one_b2 : IsTruncatedObject 1 b2 :=
  (isTruncatedObject_spaces_iff 1 B2).2 PostnikovTowerExtension.isHomotopyTruncated_one_B2

/-- The space `B(ℤ/2)` is not `0`-truncated: it is connected and not contractible. -/
theorem not_isTruncatedObject_zero_b2 : ¬ IsTruncatedObject 0 b2 := fun h ↦ by
  have := spacesAmbient.quasicategory
  exact not_isIso_basepoint (isIso_of_isIso_toPt basepoint
    (spacesAmbient.isIso_homMk_of_isNConnective_of_isTruncatedMorphism (n := 0)
      ((isNConnective_one_iff basepoint).2 surjective_mapπ₀_basepoint)
      ((isTruncatedMorphism_iff (by norm_num)).2 h)))

/-- The homotopy groups of an object of `spaces` are those of its map to the point. -/
theorem hasTrivialHomotopyGroup_iff (n : ℕ) :
    HasTrivialHomotopyGroup b2 n ↔
      HasTrivialHomotopyGroup (overcategoryVertex (spacesEdge (toPt B2))) n := by
  have := spacesAmbient.quasicategory
  let : (simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of pt)) :
    (Δ[0] : SSet.{1}) ⟶ spaces.{0})).Quasicategory := quasicategory_simplicialOvercategory _
  rw [hasTrivialHomotopyGroup_iff_of_trivialKanFibration
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 isFinal_pt),
    simplicialOvercategoryProjection_overcategoryVertex]

/-- The homotopy groups of `B(ℤ/2)` exist in every degree. The group `π₁` is not trivial, and `πₙ`
is trivial for `n ≥ 2`. -/
example (n : ℕ) (k : (∂Δ[n + 1] : SSet.{1}) _⦋0⦌) :
    ∃ (t : (simplicialOvercategory (SSet.const b2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌)
      (b : Edge (overcategoryVertex (Edge.id b2)) t), IsSphereHomotopyGroup n k b ∧
        (n = 1 → ¬ IsFinal _ t) ∧ (2 ≤ n → IsFinal _ t) := by
  have := spacesAmbient.quasicategory
  have hC : ∀ (K : SSet.{1}) [K.Finite] (d : K ⟶ spaces.{0}), ∃ q, _ ∧ _ :=
    fun K _ d ↦ spacesAmbient.exists_isLimitDiagram K d
  obtain ⟨t, b, hb⟩ := spacesTopos.exists_isSphereHomotopyGroup b2 n k
  have h₁ := (isTruncatedMorphism_iff (n := 1) (by norm_num)).2 isTruncatedObject_one_b2
  refine ⟨t, b, hb, ?_, fun hn ↦ ?_⟩
  · rintro rfl ht
    rw [hb.isFinal_iff, hasTrivialHomotopyGroup_iff,
      hasTrivialHomotopyGroup_iff_of_isTruncatedMorphism hC h₁] at ht
    exact not_isTruncatedObject_zero_b2 ((isTruncatedMorphism_iff (n := 0) (by norm_num)).1 ht)
  · obtain ⟨t', b', hb'⟩ :=
      spacesTopos.exists_isRelativeSphereHomotopyGroup (spacesEdge (toPt B2)) n k
    rw [hb.isFinal_iff, hasTrivialHomotopyGroup_iff, ← hb'.isFinal_iff]
    exact (sphereHomotopyGroups_of_isTruncatedMorphism hC h₁ hb').1 (by omega)

end HigherToposTheory.Examples.SphereHomotopyGroups
