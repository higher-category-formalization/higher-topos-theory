module

public import HigherToposTheory.Chapter6.PresheafConnectivity
public import HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter6.SubterminalPresheaves

/-!
# Degree-zero detection on the proper nonempty sieve of the walking arrow

The restriction along `0 → 1` goes from the empty Kan complex to the point.
Use the same Čech object at both vertices; neither the presheaf nor its
augmentation edge has constant components.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.presheaves

noncomputable section

/-- The proper nonempty sieve classified by the identity of the interval. -/
def intervalSupport : (presheaves (Δ[1] : SSet.{u})) _⦋0⦌ :=
  ofSieve ((InfinitySieve.charMapEquiv Δ[1]).symm (𝟙 _))

/-- Explicit variance check of the components of `intervalSupport`. -/
theorem evaluation_intervalSupport (i : Fin 2) :
    spaces.vertexEquiv ((evaluation (C := (Δ[1] : SSet.{u}))
      (stdSimplex.obj₀Equiv.symm i)).app (op ⦋0⦌) intervalSupport) =
        if i = 0 then onePointSpace else emptySpace := by
  rw [evaluation_vertex]
  let S := (InfinitySieve.charMapEquiv (Δ[1] : SSet.{u})).symm (𝟙 _)
  change kanValue (ofSieve S) _ = _
  rw [kanValue_ofSieve]
  have hi : S.obj (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm i)) ↔ i = 0 := by
    change stdSimplex.obj₀Equiv.{u} (stdSimplex.obj₀Equiv.symm i) = 0 ↔ _
    rw [Equiv.apply_symm_apply]
  classical
  exact if_congr hi rfl rfl

/-- The evaluated edges are distinct, and a single Čech nerve realizes the
identity on this moving presheaf, both globally and after every evaluation. -/
theorem intervalSupport_resolution :
    let U := intervalSupport.{u}
    let f := Edge.id U
    (f.map (evaluation (stdSimplex.obj₀Equiv.symm 0))).edge ≠
      (f.map (evaluation (stdSimplex.obj₀Equiv.symm 1))).edge ∧
    IsNConnective 0 f ∧
    ∃ V, IsCechNerveOf V f ∧ IsSimplicialResolution V ∧
      ∀ x, IsCechNerveOf (V ≫ evaluation x) (f.map (evaluation x)) ∧
        IsSimplicialResolution (V ≫ evaluation x) := by
  intro U f
  constructor
  · intro he
    have h := ((f.map (evaluation (stdSimplex.obj₀Equiv.symm 0))).src_eq.symm.trans
      (congrArg (spaces.δ 1) he)).trans (f.map (evaluation (stdSimplex.obj₀Equiv.symm 1))).src_eq
    have h' := congrArg spaces.vertexEquiv h
    unfold U at h'
    rw [evaluation_intervalSupport, evaluation_intervalSupport, ite_eq_left rfl,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h'
    have hn : Nonempty (emptySpace.{u}.obj _⦋0⦌) := h' ▸
      (show Nonempty (onePointSpace.{u}.obj _⦋0⦌) from ⟨PUnit.unit⟩)
    exact hn.elim fun e ↦ nomatch e
  have hf : IsNConnective 0 f := (isNConnective_zero_iff f).2 fun x ↦ by
    rw [HigherToposTheory.isNConnective_zero_iff, show f = Edge.id U from rfl, Edge.map_id]
    exact isEffectiveEpimorphism_id _
  obtain ⟨V, hV⟩ := exists_cechNerveOf f
  have hres := hV.isEffectiveEpimorphism_iff.mp ((HigherToposTheory.isNConnective_zero_iff f).mp hf)
  exact ⟨hf, V, hV, hres, fun x ↦ ⟨isCechNerveOf_evaluation f hV x,
    (isSimplicialResolution_iff V).mp hres x⟩⟩

end

end HigherToposTheory.presheaves
