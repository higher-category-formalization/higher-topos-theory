module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.WeakExponentialLimit.TwistedSpine

/-!
The twisted spine of the triangle misses `[0,2]` but contains `[0,1]` and `[1,2]`.
The arrow `[0,2] ⟶ [1,1]` moves both endpoints. Restrict sections of the slice
over the last vertex along this proper cofinal inclusion, using the moving source.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev triangleSpine : twistedArrow (necklaceSubcomplex.{0} [1, 1] : SSet) ⟶
    twistedArrow (Δ[2] : SSet.{0}) :=
  Functor.whiskerLeft twistedArrowOrdinal.op (necklaceSubcomplex [1, 1]).ι

example : IsRightCofinal triangleSpine := isRightCofinal_twistedSpine 2

example :
    stdSimplex.edge 2 0 1 (by decide) ∈ (Subcomplex.range triangleSpine).obj (op ⦋0⦌) ∧
    stdSimplex.edge 2 1 2 (by decide) ∈ (Subcomplex.range triangleSpine).obj (op ⦋0⦌) ∧
    stdSimplex.edge 2 0 2 (by decide) ∉ (Subcomplex.range triangleSpine).obj (op ⦋0⦌) := by
  refine ⟨(mem_range_twistedSpine 2 ⦋0⦌ _).2 ?_, (mem_range_twistedSpine 2 ⦋0⦌ _).2 ?_,
    fun h ↦ ?_⟩
  · exact Nat.le_refl 1
  · exact Nat.le_refl 2
  · exact (show ¬ 2 ≤ 0 + 1 by decide) ((mem_range_twistedSpine 2 ⦋0⦌ _).1 h)

private def moving : (twistedArrow (Δ[2] : SSet.{0})) _⦋1⦌ :=
  stdSimplex.objMk (show Fin 4 →o Fin 3 from
    ⟨![0, 1, 1, 2], by change ∀ i j : Fin 4, i ≤ j → _; decide⟩)

example :
    let l := (twistedArrowSource Δ[2]).app (op ⦋1⦌) moving
    let r := SSet.opObjEquiv ((twistedArrowTarget Δ[2]).app (op ⦋1⦌) moving)
    l 0 = 0 ∧ l 1 = 1 ∧ r 0 = 1 ∧ r 1 = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem triangleSpine_source :
    triangleSpine ≫ twistedArrowSource Δ[2] =
      twistedArrowSource _ ≫ (necklaceSubcomplex.{0} [1, 1]).ι := by
  apply SSet.hom_ext
  intro d
  exact ((necklaceSubcomplex.{0} [1, 1]).ι.naturality
    (AugmentedSimplexCategory.inl' d.unop d.unop).op).symm

example : (MorphismProperty.monomorphisms SSet.{0}).rlp
    (sectionSpaceRestrictTo
      (leftJoinExtensionsProjection (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 2)) :
        (Δ[0] : SSet.{0}) ⟶ Δ[2])) triangleSpine triangleSpine_source) :=
  rlp_monomorphisms_sectionSpaceRestrictTo_twistedSpine 2
    (rightFibrations_leftJoinExtensionsProjection _) triangleSpine_source

end
