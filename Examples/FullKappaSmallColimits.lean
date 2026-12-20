module

import all Examples.KappaSmallColimits
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter3.CountableKanGenerators
import HigherToposTheory.Chapter4.FullKappaSmallColimits
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate

/-!
The nerve of the natural numbers is a countable, infinite-dimensional shape. Its diagram in
`Δ[0]` has a colimit by the full κ-small theorem at `ℵ₁`. We also give the stage cones and
check the two restrictions of a common decomposition cocone, with a specified spine cocone
and the same apex on the original shape.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.DiagramDecomposition KappaSmallColimitsExamples
open scoped Simplicial Cardinal

universe u v

namespace FullKappaSmallColimitsExamples

private abbrev K := nerve (ULift.{u} ℕ)
private abbrev C := (Δ[0] : SSet.{u})

/-- The simplex `0 < 1 < ⋯ < n` witnesses nondegeneracy in every dimension. -/
private def increasingSimplex (n : ℕ) : K.{u}.nonDegenerate n := by
  let x := (natSimplex.{u} n).app (op ⦋n⦌) (stdSimplex.objMk OrderHom.id)
  refine ⟨x, (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono x).2 ?_⟩
  intro i j h
  rw [natSimplex_app_obj, natSimplex_app_obj, ULift.up_lt]
  exact Fin.lt_def.1 h

theorem ordinalNerve_not_hasDimensionLT (d : ℕ) : ¬ K.{u}.HasDimensionLT d := by
  intro h
  exact (Nat.lt_irrefl d) (K.dim_lt_of_nonDegenerate (increasingSimplex d) d)

/-- The increasing simplex first occurs at the stage indexed by its own dimension. -/
theorem increasingSimplex_mem_natSkeleta_iff (n i : ℕ) :
    (increasingSimplex.{u} n).val ∈ (natSkeleta K (ULift.up i)).obj (op ⦋n⦌) ↔ n ≤ i :=
  (K.mem_skeleton_obj_iff_of_nonDegenerate (increasingSimplex n) (i + 1)).trans
    Nat.lt_succ_iff

theorem ordinalNerve_hasCardinalLT {κ : Cardinal.{v}} (hκ : ℵ₀ < κ) :
    HasCardinalLT K.{u}.N κ := by
  have : Countable K.{u}.S := (countable_S_iff K).2 fun _ ↦ inferInstance
  have : Countable K.{u}.N :=
    Function.Injective.countable (f := SSet.N.toS) fun x y h ↦ (SSet.N.ext_iff x y).2 h
  exact (Cardinal.lift_le.mpr Cardinal.mk_le_aleph0).trans_lt (by simpa using hκ)

private noncomputable def ordinalDiagram : K.{u} ⟶ C.{u} :=
  SSet.stdSimplex.isTerminalObj₀.from _

/-- Apply the full theorem to the actual diagram at the bound `ℵ₁` in a larger universe. -/
theorem ordinalDiagram_has_colimit :
    ∃ c : simplicialRightCone K.{u} ⟶ C.{u},
      simplicialJoinInl K Δ[0] ≫ c = ordinalDiagram ∧ IsColimitDiagram c :=
  (isKappaClosed_of_admitsKappaSmallCoproducts Cardinal.isRegular_aleph_one.{u + 1}
    admitsPushouts_deltaZero (admitsKappaSmallCoproducts_deltaZero _)).exists_colimitDiagram
      (ordinalNerve_hasCardinalLT Cardinal.aleph0_lt_aleph_one) ordinalDiagram

private noncomputable def terminalCocone {L : SSet.{u}} (p : L ⟶ C.{u}) :
    (simplicialUndercategory p) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv p).symm
    ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private theorem terminalCocone_isColimit {L : SSet.{u}} (p : L ⟶ C.{u}) :
    IsInfinityColimit p (terminalCocone p) := by
  rw [isInfinityColimit_iff_isColimitDiagram, terminalCocone, Equiv.apply_symm_apply]
  exact isColimitDiagram_deltaZero _

/-- The literal restrictions of a single decomposition cocone give the original colimit and
the sequential colimit. The latter restricts to the specified cocone on the Nat spine, and the
original colimit extends the actual diagram with the same apex. -/
theorem ordinalDiagram_colimit_on_original_maps :
    ∃ (q : decompositionSSet (natSkeletalDiagram K.{u}) ⟶ C.{u})
      (hp : prefixInclusion (natSkeletalDiagram K) ≫ q = ordinalDiagram)
      (d : (simplicialUndercategory q) _⦋0⦌),
      let F := natSkeletalDiagram K
      let s := nerveInclusion F ≫ q
      let e := (nerveUndercategoryRestriction F q).app (op ⦋0⦌) d
      let b := (prefixUndercategoryRestriction F ordinalDiagram q hp).app (op ⦋0⦌) d
      let c := terminalCocone (natSpine.ι ≫ s)
      (natSpineUndercategoryRestriction s).app (op ⦋0⦌) e = c ∧
        IsInfinityColimit s e ∧ IsInfinityColimit ordinalDiagram b ∧
        simplicialJoinInl K Δ[0] ≫ (simplicialUndercategoryVertexEquiv ordinalDiagram b).val =
          ordinalDiagram ∧
        (simplicialUndercategoryProjection ordinalDiagram).app (op ⦋0⦌) b =
          (simplicialUndercategoryProjection (natSpine.ι ≫ s)).app (op ⦋0⦌) c := by
  let F := natSkeletalDiagram K.{u}
  let h : IsTerminal C.{u} := SSet.stdSimplex.isTerminalObj₀
  let stage (i : ULift.{u} ℕ) : simplicialRightCone (F.obj i).left ⟶ C.{u} := h.from _
  obtain ⟨q, hp, hq⟩ := exists_decomposition_extension F ordinalDiagram stage
    (fun _ ↦ h.hom_ext _ _) (fun _ ↦ isColimitDiagram_deltaZero _)
  have hc i : IsColimitDiagram (coneMap F i ≫ q) := hq i ▸ isColimitDiagram_deltaZero (stage i)
  let s := nerveInclusion F ≫ q
  let c := terminalCocone (natSpine.ι ≫ s)
  obtain ⟨d, he, hseq, horig⟩ := exists_skeletalDecomposition_colimit_of_natSpine
    ordinalDiagram q hp hc c (terminalCocone_isColimit _)
  refine ⟨q, hp, d, he, hseq, horig, (simplicialUndercategoryVertexEquiv _ _).property, ?_⟩
  change _ = (simplicialUndercategoryProjection (natSpine.ι ≫ s)).app (op ⦋0⦌) c
  let A := simplicialUndercategory q
  have hproj :
      prefixUndercategoryRestriction F ordinalDiagram q hp ≫
          simplicialUndercategoryProjection ordinalDiagram =
        nerveUndercategoryRestriction F q ≫ natSpineUndercategoryRestriction s ≫
          simplicialUndercategoryProjection (natSpine.ι ≫ s) := by
    rw [prefixUndercategoryRestriction_projection, natSpineUndercategoryRestriction_projection,
      nerveUndercategoryRestriction_projection]
  rw [← he]
  exact congrArg (fun f : A ⟶ C.{u} ↦ f.app (op ⦋0⦌) d) hproj

end FullKappaSmallColimitsExamples
