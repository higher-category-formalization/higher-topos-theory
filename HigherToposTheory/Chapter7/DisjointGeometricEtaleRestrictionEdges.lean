module

public import HigherToposTheory.Chapter7.DisjointGeometricEtaleLocalEquivalences
public import HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction

/-! Literal space-valued restriction detects the original local-equivalence edges. -/

@[expose] public noncomputable section

open CategoryTheory SSet Opposite HomotopicalAlgebra MonoidalClosed MonoidalCategory
open SSet.HomotopyCategory (homMk)
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure
open scoped Simplicial
attribute [local instance] HigherToposTheory.kanQuillenModelCategory diagramSimplicialEnrichment

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)]

/-- The map on ambient presheaves used literally in `hypersheafRestriction`. -/
abbrev affinePresheafRestriction :
    presheaves (nerve (SmallAffineEtale K)) ⟶ presheaves (nerve (Discrete I)) :=
  presheaves.restrict (nerveMap (smallAffineBasis K))

private theorem evalAtVertex_pre_eq {X Y Z : SSet.{u + 1}} (f : X ⟶ Y) (v : X _⦋0⦌) :
    (pre f).app Z ≫ evalAtVertex v Z = evalAtVertex (f.app (op ⦋0⦌) v) Z := by
  rw [comp_evalAtVertex, uncurry_pre, ← Category.assoc, lift_whiskerRight, SSet.const_comp,
    ← Category.id_comp (evalAtVertex _ Z), comp_evalAtVertex, uncurry_id_eq_ev]

theorem affinePresheafRestriction_eval (i : I) :
    affinePresheafRestriction K ≫
      evalAtVertex (printedYonedaEvaluationVertex (nerveObj (Discrete.mk i))) spaces.{u} =
    evalAtVertex (printedYonedaEvaluationVertex (nerveObj (smallAffineSummand K i))) spaces.{u} := by
  let U := presheaves.oppositeLift (nerveMap (smallAffineBasis K))
  let v := printedYonedaEvaluationVertex (nerveObj (Discrete.mk i))
  let z := printedYonedaEvaluationVertex (nerveObj (smallAffineSummand K i))
  change (pre U).app spaces.{u} ≫ evalAtVertex v spaces.{u} = evalAtVertex z spaces.{u}
  have hf : (nerveMap (smallAffineBasis K)).app (op ⦋0⦌) (nerveObj (Discrete.mk i)) =
      nerveObj (smallAffineSummand K i) :=
    ComposableArrows.ext (fun j ↦ by fin_cases j; rfl) (fun _ hj ↦ by simp at hj)
  have hz : U.app (op ⦋0⦌) v = z :=
    congrArg (fun x ↦ ULift.up (SSet.opObjEquiv.symm x)) hf
  exact (evalAtVertex_pre_eq U v).trans (congrArg (fun w ↦ evalAtVertex w spaces.{u}) hz)

set_option backward.isDefEq.respectTransparency false in
theorem isEquivalenceEdge_affinePresheafRestriction_iff
    (e : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve (SmallAffineEtale K))) :
    IsEquivalenceEdge (e ≫ affinePresheafRestriction K) ↔
      ∀ i : I, simplicialGeometricWeakEquivalences
        (presheaves.kanValueMap  (edgeOfMap e) (nerveObj (smallAffineSummand K i))).hom := by
  unfold IsEquivalenceEdge
  rw [PointwiseIsomorphisms.isIso_homMk_iff]
  have h (i : I) :
      IsIso (homMk ((Edge.mk' (SSet.yonedaEquiv (e ≫ affinePresheafRestriction K))).map
        (evalAtVertex (printedYonedaEvaluationVertex (nerveObj (Discrete.mk i))) spaces.{u}))) ↔
      simplicialGeometricWeakEquivalences
        (presheaves.kanValueMap  (edgeOfMap e) (nerveObj (smallAffineSummand K i))).hom := by
    let c := nerveObj (smallAffineSummand K i)
    let v := printedYonedaEvaluationVertex (nerveObj (Discrete.mk i))
    let z := printedYonedaEvaluationVertex c
    let f := presheaves.kanValueMap  (edgeOfMap e) c
    have he :
        ((Edge.mk' (SSet.yonedaEquiv (e ≫ affinePresheafRestriction K))).map (evalAtVertex v spaces.{u})).edge =
          (spacesEdgeOfHom f).edge := by
      rw [presheaves.spacesEdgeOfHom_kanValueMap]
      change (evalAtVertex v spaces.{u}).app (op ⦋1⦌)
        (SSet.yonedaEquiv (e ≫ affinePresheafRestriction K)) =
          (evalAtVertex z spaces.{u}).app (op ⦋1⦌) (SSet.yonedaEquiv e)
      exact (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv
          ((Category.assoc _ _ _).trans (congrArg (e ≫ ·) (affinePresheafRestriction_eval K i)))).trans
            (SSet.yonedaEquiv_comp _ _))
    exact ⟨fun hx ↦ (isIso_homMk_spacesEdgeOfHom_iff f).1
      (isIso_homMk_of_edge_eq _ _ he hx),
      fun hx ↦ isIso_homMk_of_edge_eq _ _ he.symm ((isIso_homMk_spacesEdgeOfHom_iff f).2 hx)⟩
  constructor
  · intro hv i
    exact (h i).1 (hv _)
  · intro hi v
    rcases v with ⟨v'⟩
    obtain ⟨d, rfl⟩ := SSet.opObjEquiv.symm.surjective v'
    have hd : d = nerveObj (d.obj 0) :=
      ComposableArrows.ext (fun j ↦ by fin_cases j; rfl) (fun _ hj ↦ by simp at hj)
    rw [hd]
    exact (h (d.obj 0).as).2 (hi _)

variable [∀ i, IsSepClosed (K i)]

set_option backward.isDefEq.respectTransparency false in
/-- The literal restriction inverts precisely the local-equivalence edges of the
original injective comparison, with evaluation at the actual geometric summands. -/
theorem affinePresheafRestriction_inverts_iff
    (M : ModelCategory ((SmallAffineEtale K)ᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations _ = injectiveCofibrations (SmallAffineEtale K)ᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences _ = diagramWeakEquivalences (SmallAffineEtale K)ᵒᵖ SSet.{u})
    (e : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve M) :
    IsEquivalenceEdge (e ≫ injectivePresheafComparison _ M hMcof hMw ≫
      affinePresheafRestriction K) ↔ e ∈ localEquivalenceEdges (smallAffineTopology K) M := by
  rw [← Category.assoc, isEquivalenceEdge_affinePresheafRestriction_iff]
  change _ ↔ IsLocalEquivalence (smallAffineTopology K) (edgePresheafMap M e)
  rw [isLocalEquivalence_iff_summands K]
  refine forall_congr' fun i ↦ ?_
  rw [kanValueMap_injectivePresheafComparison_hom]
  simp only [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    Functor.map_comp, isIso_comp_left_iff, isIso_comp_right_iff]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
