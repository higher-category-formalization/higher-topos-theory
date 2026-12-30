module

public import HigherToposTheory.Chapter6.SubterminalEdgeDetection
public import HigherToposTheory.Chapter6.PresheafSliceUnits
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# Subterminal tests in the cone categories of presheaf slices

In particular we can check existence of a morphism to a subterminal
cone on the two-point boundary in the slice over the source of a presheaf
map (HTT 6.5.3.10). The evaluation changes the whole cone including its
fixed base, by postcomposing with the point-slice evaluation.
-/

public section
open CategoryTheory Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories (IsFinal)

universe u
namespace HigherToposTheory.presheaves
noncomputable section

variable {C : SSet.{u}} {b : (presheaves C) _⦋0⦌} {T K : SSet.{u + 1}}
local notation "D" => simplicialOvercategory (SSet.const b : Δ[0] ⟶ presheaves C)
variable (p : T ⟶ simplicialOvercategory (SSet.const b : Δ[0] ⟶ presheaves C))

/-- Evaluation on the category of cones over `p`. -/
def coneEvaluation (x : C _⦋0⦌) : simplicialOvercategory p ⟶
    simplicialOvercategory (p ≫ pointSliceMap (evaluation x) b) :=
  simplicialOvercategoryChange p (𝟙 T) (pointSliceMap (evaluation x) b) (Category.id_comp _)

variable [FunctorToTypes.Small.{u} T]

theorem isLimitDiagram_cone_iff [FunctorToTypes.Small.{u} K]
    (c : simplicialJoin Δ[0] K ⟶ simplicialOvercategory p) :
    IsLimitDiagram c ↔ ∀ x : C _⦋0⦌, IsLimitDiagram (c ≫ coneEvaluation p x) := by
  have : FunctorToTypes.Small.{u} (simplicialJoin K T) := smallJoin inferInstance inferInstance
  rw [isLimitDiagram_overcategory_iff, isLimitDiagram_slice_iff (K := simplicialJoin K T)]
  refine forall_congr' fun x ↦ ?_
  rw [isLimitDiagram_overcategory_iff (p ≫ pointSliceMap (evaluation x) b), coneEvaluation,
    overcategoryAmbientCone_change]

theorem finiteLimits_cone : ∀ ⦃K : SSet.{u + 1}⦄, K.Finite →
    ∀ d : K ⟶ simplicialOvercategory p, ∃ c, IsInfinityLimit d c := by
  intro K hK d
  have : FunctorToTypes.Small.{u} (simplicialJoin K T) :=
    smallJoin (fun i ↦ by infer_instance) inferInstance
  let j := overcategoryJoinDiagram p d
  obtain ⟨q, hq, hl⟩ := exists_limitDiagram_slice b j
  let y := (simplicialOvercategoryVertexEquiv j).symm ⟨q, hq⟩
  have hy : IsInfinityLimit j y := by
    unfold y
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hl
  exact ⟨_, IsFinal.map_iso hy (iteratedOvercategoryJoinIso p d).symm⟩

theorem isLeftExact_coneEvaluation (x : C _⦋0⦌) : IsLeftExact (coneEvaluation p x) := by
  let := quasicategory_simplicialOvercategory (SSet.const b : Δ[0] ⟶ presheaves C)
  let := quasicategory_simplicialOvercategory p
  let := quasicategory_simplicialOvercategory
    (SSet.const ((evaluation x).app (op ⦋0⦌) b) : Δ[0] ⟶ spaces.{u})
  let := quasicategory_simplicialOvercategory (p ≫ pointSliceMap (evaluation x) b)
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams
    ((admitsFiniteColimits_op_iff_exists_isInfinityLimit).2
      (fun _ hK ↦ finiteLimits_cone p hK)) _).2
  intro K hK q hq
  let : FunctorToTypes.Small.{u} K := fun i ↦ by infer_instance
  exact (isLimitDiagram_cone_iff p q).1 hq x

/-- Existence, not a system of compatible choices, is detected pointwise. -/
theorem nonempty_edge_cone_iff {v w : (simplicialOvercategory p) _⦋0⦌}
    (hw : IsTruncatedObject (-1) w) : Nonempty (Edge v w) ↔ ∀ x : C _⦋0⦌,
      Nonempty (Edge ((coneEvaluation p x).app (op ⦋0⦌) v)
        ((coneEvaluation p x).app (op ⦋0⦌) w)) := by
  refine ⟨fun ⟨e⟩ x ↦ ⟨e.map _⟩, ?_⟩
  let := quasicategory_simplicialOvercategory (SSet.const b : Δ[0] ⟶ presheaves C)
  let := quasicategory_simplicialOvercategory p
  let X (x : C _⦋0⦌) := simplicialOvercategory (p ≫ pointSliceMap (evaluation x) b)
  let : ∀ x, (X x).Quasicategory := fun x ↦ by
    let := quasicategory_simplicialOvercategory
      (SSet.const ((evaluation x).app (op ⦋0⦌) b) : Δ[0] ⟶ spaces.{u})
    exact quasicategory_simplicialOvercategory _
  let := smallStdSimplex.{u, u + 1} 0
  exact nonempty_edge_of_subterminal_of_limit_detection (finiteLimits_cone p)
    (X := X) (coneEvaluation p) (isLeftExact_coneEvaluation p)
    (fun q ↦ (isLimitDiagram_cone_iff p q).2) hw

/-- Specialize to the two legs into a fixed relative test object. -/
theorem nonempty_edge_pair_iff (y : D _⦋0⦌)
    {v w : (simplicialOvercategory (SSet.const y : (∂Δ[1] : SSet.{u + 1}) ⟶ D)) _⦋0⦌}
    (hw : IsTruncatedObject (-1) w) : Nonempty (Edge v w) ↔ ∀ x : C _⦋0⦌,
      Nonempty (Edge ((coneEvaluation (SSet.const y) x).app (op ⦋0⦌) v)
        ((coneEvaluation (SSet.const y) x).app (op ⦋0⦌) w)) := by
  let : FunctorToTypes.Small.{u} (∂Δ[1] : SSet.{u + 1}) := fun i ↦ by infer_instance
  exact nonempty_edge_cone_iff _ hw

end
end HigherToposTheory.presheaves
