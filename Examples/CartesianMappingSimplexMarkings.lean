module

import HigherToposTheory.Chapter3.CartesianMappingSimplexMarkings
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
HTT Remark 3.2.2.4 needs a suitable diagram. For the one-object diagram at `Δ¹`
the projection is again a Cartesian fibration, but the two markings agree: an
equivalence of `Δ¹` has equal endpoints, so it is degenerate. The witness in
`HigherToposTheory.Chapter3.CartesianMappingSimplexMarkings` uses the nerve of the
walking isomorphism, which has a nondegenerate equivalence instead.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev intervalDiagram : (Fin 1)ᵒᵖ ⥤ SSet.{0} := (Functor.const _).obj Δ[1]

private theorem intervalProjection :
    IsCartesianFibration (cartesianMappingSimplexProjection intervalDiagram) :=
  let : (intervalDiagram.obj (op 0)).Quasicategory :=
    inferInstanceAs (Δ[1] : SSet.{0}).Quasicategory
  isCartesianFibration_cartesianMappingSimplexProjection_zero _

/-- An edge of `Δ¹` with an inverse is degenerate. -/
private theorem degenerate_of_invStruct (x : (Δ[1] : SSet.{0}) _⦋1⦌)
    (I : (Edge.mk' x).InvStruct) : x ∈ (Δ[1] : SSet.{0}).degenerate 1 := by
  have hs : I.inv.edge 0 = x 1 := congrArg (fun z : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ z 0) I.inv.src_eq
  have ht : I.inv.edge 1 = x 0 := congrArg (fun z : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ z 0) I.inv.tgt_eq
  have h₁ : x 1 ≤ x 0 := hs ▸ ht ▸
    stdSimplex.monotone_apply I.inv.edge (by decide : (0 : Fin 2) ≤ 1)
  have h₀ : x 0 ≤ x 1 := stdSimplex.monotone_apply x (by decide : (0 : Fin 2) ≤ 1)
  by_contra hx
  have hmono := (stdSimplex.mem_nonDegenerate_iff_strictMono x).1
    ((mem_nonDegenerate_iff_notMem_degenerate _ x).2 hx)
  exact (le_antisymm h₀ h₁ ▸ hmono (by decide : (0 : Fin 2) < 1)).false

example : (markedCartesianMappingSimplex intervalDiagram).marked =
    (MarkedSSet.natural _ intervalProjection).marked := by
  refine le_antisymm (markedCartesianMappingSimplex_marked_subset_natural_zero _ _) ?_
  intro e he
  let : KanComplex (Δ[0] : SSet.{0}) := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let : InnerFibration (cartesianMappingSimplexProjection intervalDiagram) :=
    intervalProjection.innerFibration
  obtain ⟨I⟩ := (isCartesianEdge_iff_invStruct_of_kanBase
    (cartesianMappingSimplexProjection intervalDiagram) e).1 he
  let Z := cartesianMappingSimplexZeroIso intervalDiagram
  obtain ⟨⟨f, x⟩, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  obtain rfl : f = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := SimplexCategory.eq_const_to_zero f
  let s : (cartesianMappingSimplex intervalDiagram) _⦋1⦌ := ⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, x⟩
  have hx : Z.hom.app _ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm s)) = x := by
    refine ((congrArg (Z.hom.app _) (Equiv.apply_symm_apply SSet.yonedaEquiv s)).trans
      (congrArg (Z.hom.app _)
        (cartesianMappingSimplexZeroIso_inv_app intervalDiagram _ x).symm)).trans ?_
    exact ConcreteCategory.congr_hom (Z.inv_hom_id_app _) x
  exact (cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm intervalDiagram _ x).2
    (degenerate_of_invStruct x ((I.map Z.hom).ofEq (hom' := Edge.mk' x) hx))
