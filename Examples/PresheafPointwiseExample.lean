module

public import HigherToposTheory.Chapter6.PresheafPointwiseConnectivity
public import Examples.PresheafConnectivityExample
import all HigherToposTheory.Chapter6.SplitTruncationUnits
import all HigherToposTheory.Chapter6.SpacesSliceMappingModel
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# Higher connectivity on the moving interval sieve

At the two vertices the identity restricts to different maps (on a point
and on the empty space). Check the evaluated sphere tests at every index,
then detect the global connectivity by pointwise evaluation.
-/

public section
open CategoryTheory Opposite SSet
open scoped Simplicial
universe u
namespace HigherToposTheory.presheaves
open SpacesSliceMapping
noncomputable section

private theorem finalRelative_of_iso {D : SSet.{u}} [D.Quasicategory] {v w : D _⦋0⦌}
    (e : Edge v w) (h : IsIso (HomotopyCategory.homMk e)) : HasFinalRelativeTruncation 0 e := by
  let := quasicategory_simplicialOvercategory (SSet.const w : Δ[0] ⟶ D)
  have ht : IsTruncatedObject (-2) (overcategoryVertex e) := by
    rwa [← isTruncatedMorphism_iff_isTruncatedObject_overcategory,
      isTruncatedMorphism_neg_two_iff_isIso]
  let i := Edge.id (overcategoryVertex e)
  refine ⟨_, ht, i, (isLocalizationMorphism_iff_isIso_precompose_edge _ i).2
    ⟨ht.mono (by decide : (-2 : ℤ) ≤ 0), fun z _ ↦ ?_⟩⟩
  exact ⟨_, split_precompose ht i i z, split_precompose ht i i z⟩

/-- The pointwise tests on an identity, including all the higher tests. -/
theorem isNConnective_evaluation_id {C : SSet.{u}} (U : (presheaves C) _⦋0⦌)
    (n : WithBot (WithTop ℕ)) (x : C _⦋0⦌) :
    IsNConnective n ((Edge.id U).map (evaluation x)) := by
  cases n with
  | bot => trivial
  | coe n =>
    let := quasicategory_simplicialOvercategory (SSet.const U : Δ[0] ⟶ presheaves C)
    obtain ⟨q, s, ev, hq, -, hx⟩ := exists_connectivityTests (Edge.id U)
    apply (hx x n).2
    refine ⟨by rw [Edge.map_id]; exact isEffectiveEpimorphism_id _, fun k _ ↦ ?_⟩
    obtain ⟨hb, hl, he⟩ := hq k
    have ht : IsTruncatedObject (-2) (overcategoryVertex (Edge.id U)) := by
      rw [← isTruncatedMorphism_iff_isTruncatedObject_overcategory,
        isTruncatedMorphism_neg_two_iff_isIso, HomotopyCategory.homMk_id]
      infer_instance
    have := sphereCone_isIso_of_final (q k) hb hl (ev k) he ht
    let P := simplicialOvercategoryProjection (SSet.const U : Δ[0] ⟶ presheaves C)
    apply finalRelative_of_iso
    have h := (mapHomotopyCategory (P ≫ evaluation x)).map_isIso (HomotopyCategory.homMk (ev k))
    rw [mapHomotopyCategory_map_homMk] at h
    exact h

/-- In particular, taking `n = ⊤` exercises every sphere test. -/
theorem intervalSupport_connectivity (n : WithBot (WithTop ℕ)) :
    let f := Edge.id intervalSupport.{u}
    (f.map (evaluation (stdSimplex.obj₀Equiv.symm 0))).edge ≠
      (f.map (evaluation (stdSimplex.obj₀Equiv.symm 1))).edge ∧
    IsNConnective n f ∧ ∀ x, IsNConnective n (f.map (evaluation x)) := by
  intro f
  have h := isNConnective_evaluation_id intervalSupport.{u} n
  exact ⟨intervalSupport_resolution.1, isNConnective_of_evaluation f n h, h⟩

end
end HigherToposTheory.presheaves
