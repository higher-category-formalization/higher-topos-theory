module

public import HigherToposTheory.Chapter6.PresheafSliceLimits
public import HigherToposTheory.Chapter6.SphereConeConnectivity
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# Common sphere tests for presheaf connectivity

HTT Lemma 6.5.3.10, printed p. 679. A single family of sphere legs, formed
in the original presheaf slice, works simultaneously for every connectivity
index and every evaluation. Only the relative 0-truncation tests remain to
be compared; no compatibility of independently chosen space limits or units
is required.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.presheaves

open SpacesSliceMapping

noncomputable section

variable {C : SSet.{u}} {a b : (presheaves C) _⦋0⦌} (f : Edge a b)

local notation "z" => (SSet.const b : Δ[0] ⟶ presheaves C)
local notation "D" => simplicialOvercategory z
local notation "π" => simplicialOvercategoryProjection z

/-- Projecting an evaluated edge is exactly evaluating the projected edge,
not just an isomorphic representative. -/
private theorem projected_evaluation {s t : D _⦋0⦌} (e : Edge s t) (x : C _⦋0⦌) :
    ((e.map (pointSliceMap (evaluation x) b)).map (simplicialOvercategoryProjection
      (SSet.const ((evaluation x).app (op ⦋0⦌) b) : Δ[0] ⟶ spaces.{u}))).edge =
    ((e.map π).map (evaluation x)).edge := by
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (simplicialOvercategoryChange_projection z (𝟙 Δ[0]) (evaluation x)
      (by rw [Category.id_comp, SSet.const_comp])) (op ⦋1⦌)) e.edge

/-- The two tests on a common family of original cones. The projected
edge on the right has target the source of `f`, not its target. -/
theorem exists_connectivityTests :
    ∃ (q : ∀ k : ℕ, simplicialJoin Δ[0] (∂Δ[k + 1] : SSet.{u + 1}) ⟶ D)
      (s : ℕ → D _⦋0⦌) (ev : ∀ k, Edge (s k) (overcategoryVertex f)),
      (∀ k, simplicialJoinInr _ _ ≫ q k = SSet.const (overcategoryVertex f) ∧
        IsLimitDiagram (q k) ∧ SSet.yonedaEquiv.symm (ev k).edge = sphereEvaluationEdge k ≫ q k) ∧
      (∀ n : WithTop ℕ, IsNConnective (↑n) f ↔ IsEffectiveEpimorphism f ∧
        ∀ k : ℕ, (k : WithTop ℕ) < n → HasFinalRelativeTruncation 0 ((ev k).map π)) ∧
      (∀ (x : C _⦋0⦌) (n : WithTop ℕ), IsNConnective (↑n) (f.map (evaluation x)) ↔
        IsEffectiveEpimorphism (f.map (evaluation x)) ∧
          ∀ k : ℕ, (k : WithTop ℕ) < n →
            HasFinalRelativeTruncation 0 (((ev k).map π).map (evaluation x))) := by
  let := quasicategory_simplicialOvercategory z
  choose q hq hl s ev he hx using exists_pointwise_sphereCone b (overcategoryVertex f)
  refine ⟨q, s, ev, fun k ↦ ⟨hq k, hl k, he k⟩, fun n ↦ ?_, fun x n ↦ ?_⟩
  · unfold IsNConnective
    refine and_congr_right fun _ ↦ forall_congr' fun k ↦ forall_congr' fun _ ↦ ?_
    exact (hasTrivialHomotopyGroup_iff_sphereCone _ (hq k) (hl k) _ (he k)).trans
      (hasFinalRelativeTruncation_iff_map_sliceProjection z (ev k) 0)
  · unfold IsNConnective
    refine and_congr_right fun _ ↦ forall_congr' fun k ↦ forall_congr' fun _ ↦ ?_
    let F := pointSliceMap (evaluation x) b
    let w := (SSet.const ((evaluation x).app (op ⦋0⦌) b) : Δ[0] ⟶ spaces.{u})
    let := quasicategory_simplicialOvercategory w
    obtain ⟨hq', hl', he'⟩ := hx k x
    rw [← pointSliceMap_overcategoryVertex]
    exact (hasTrivialHomotopyGroup_iff_sphereCone (q k ≫ F) hq' hl' ((ev k).map F) he').trans
      ((hasFinalRelativeTruncation_iff_map_sliceProjection w _ 0).trans
        (hasFinalRelativeTruncation_congr 0 _ _ (projected_evaluation (ev k) x)))

end

end HigherToposTheory.presheaves
