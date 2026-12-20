module

import HigherToposTheory.Chapter4.CoequalizerCoproductColimits
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Limits.Preorder
import all Examples.FullKappaSmallColimits

/-!
The two edges from the empty set to the distinct singletons in the powerset of
`Fin 2` give a nonconstant pushout diagram. Its cone is constructed by lifting a
colimit of the induced parallel pair. A second witness applies the proposition
to the actual infinite-dimensional ordinal diagram at `ℵ₁`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.DiagramDecomposition
open HigherToposTheory.CoequalizerCoproductColimits
open scoped Simplicial CategoryTheory.Prod Cardinal

namespace CoequalizerCoproductColimitsExamples

noncomputable section

private abbrev Subsets := Set (Fin 2)
private abbrev C := nerve Subsets

private theorem nerveColimit {I : Type} [SmallCategory I] (p : nerve I ⟶ C) :
    ∃ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit p c := by
  let F : I ⥤ Subsets := (nerveFunctor.preimage (X := Cat.of I) (Y := Cat.of Subsets) p).toFunctor
  have hF : nerveMap F = p :=
    nerveFunctor.map_preimage (X := Cat.of I) (Y := Cat.of Subsets) p
  let d : ColimitCocone F := Preorder.colimitCoconeOfIsLUB F (isLUB_sSup _)
  have hd := (isColimitDiagram_nerveCoconeDiagram_iff d.cocone).2 ⟨d.isColimit⟩
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm
    ⟨nerveCoconeDiagram d.cocone, (nerveCoconeDiagram_inl _).trans hF⟩, ?_⟩
  rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]

private theorem coequalizers : AdmitsCoequalizers C := fun p ↦ nerveColimit p

private theorem coproducts (κ : Cardinal) : AdmitsKappaSmallCoproducts C κ :=
  fun _ _ X ↦ nerveColimit (discreteDiagram X)

private def singleton (b : ULift.{0} Bool) : Subsets := if b.down then {1} else {0}

private def originalArrow (b : ULift.{0} Bool) : (∅ : Subsets) ⟶ singleton b :=
  homOfLE (Set.empty_subset _)

private def originalEdge (b : ULift.{0} Bool) : (Δ[1] : SSet) ⟶ C :=
  SSet.yonedaEquiv.symm (nerve.edgeMk (originalArrow b)).edge

private theorem originalEdge_source (b : ULift.{0} Bool) :
    stdSimplex.δ 1 ≫ originalEdge b = SSet.yonedaEquiv.symm (nerveEquiv.symm (∅ : Subsets)) := by
  let x : C _⦋0⦌ := nerveEquiv.symm (∅ : Subsets)
  let e₀ := SSet.yonedaEquiv (X := C) (n := ⦋0⦌)
  let e₁ := SSet.yonedaEquiv (X := C) (n := ⦋1⦌)
  apply e₀.injective
  exact (stdSimplex.yonedaEquiv_δ_comp (originalEdge b) 1).trans
    ((congrArg (fun z : C _⦋1⦌ ↦ C.δ 1 z) (e₁.apply_symm_apply _)).trans
      ((nerve.edgeMk (originalArrow b)).src_eq.trans
        (e₀.apply_symm_apply x).symm))

private def diagram : (Λ[2, 0] : SSet) ⟶ C :=
  horn₂₀.isPushout.desc (originalEdge ⟨false⟩) (originalEdge ⟨true⟩)
    ((originalEdge_source _).trans (originalEdge_source _).symm)

private theorem hornEdge_diagram (b : ULift.{0} Bool) : hornEdge b ≫ diagram = originalEdge b := by
  obtain ⟨b⟩ := b
  cases b
  · exact horn₂₀.isPushout.inl_desc _ _ _
  · exact horn₂₀.isPushout.inr_desc _ _ _

private theorem singleton_ne_empty (b : ULift.{0} Bool) : singleton b ≠ ∅ := by
  obtain ⟨b⟩ := b
  cases b <;> simp [singleton]

private theorem legs_distinct : originalEdge ⟨false⟩ ≠ originalEdge ⟨true⟩ := by
  intro h
  have h' := congrArg (fun f : (Δ[1] : SSet) ⟶ C ↦
    (SSet.yonedaEquiv (X := C) (n := ⦋1⦌) f).obj (1 : Fin 2)) h
  change (SSet.yonedaEquiv (originalEdge ⟨false⟩)).obj 1 =
    (SSet.yonedaEquiv (originalEdge ⟨true⟩)).obj 1 at h'
  simp only [originalEdge, Equiv.apply_symm_apply] at h'
  change ({0} : Subsets) = {1} at h'
  have := Set.ext_iff.mp h' (0 : Fin 2)
  simp at this

/-- Both original edges have unequal source and target. The pushout cone keeps
these edges, and its apex is the apex of the colimit on the induced pair. -/
theorem nonidentityPushout :
    ∃ (P : decompositionSSet hornDecomposition ⟶ C)
      (c : (simplicialUndercategory (nerveInclusion hornDecomposition ≫ P)) _⦋0⦌)
      (d : (simplicialUndercategory P) _⦋0⦌)
      (q : simplicialRightCone (Λ[2, 0] : SSet) ⟶ C),
      let j := nerveInclusion hornDecomposition
      (simplicialUndercategoryChange (r := j ≫ P) P j (𝟙 C) (by simp)).app (op ⦋0⦌) d = c ∧
      IsInfinityColimit (j ≫ P) c ∧ IsColimitDiagram q ∧
      (∀ b, simplicialJoinInl (Δ[1] : SSet) Δ[0] ≫
        simplicialJoinBifunctor.map (hornEdge b ×ₘ 𝟙 (Δ[0] : SSet)) ≫ q = originalEdge b) ∧
      (∀ b, (SSet.yonedaEquiv (originalEdge b)).obj 1 ≠
        (SSet.yonedaEquiv (originalEdge b)).obj 0) ∧
      originalEdge ⟨false⟩ ≠ originalEdge ⟨true⟩ ∧
      simplicialJoinInr _ Δ[0] ≫ q =
        SSet.yonedaEquiv.symm ((simplicialUndercategoryProjection (j ≫ P)).app (op ⦋0⦌) c) := by
  obtain ⟨cA, hA, hcA⟩ :=
    exists_isColimitDiagram_stdSimplex 0 (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ diagram)
  obtain ⟨cK, hK, hcK⟩ := exists_isColimitDiagram_sigma_of_admitsKappaSmallCoproducts
    (coproducts Cardinal.aleph0.{0}) (hasCardinalLT_of_finite (ULift.{0} Bool) Cardinal.aleph0.{0} le_rfl)
    (fun _ ↦ exists_isColimitDiagram_stdSimplex 1) (Sigma.desc fun b ↦ hornEdge b ≫ diagram)
  obtain ⟨P, _, _, _, h⟩ := exists_pushoutConeComparison diagram cA cK hA hK hcA hcK
  obtain ⟨c, hc⟩ := coequalizers (nerveInclusion hornDecomposition ≫ P)
  obtain ⟨d, q, hd, _, _, hq, hlegs, hpt⟩ := h c hc
  refine ⟨P, c, d, q, hd, hc, hq, fun b ↦ (hlegs b).trans (hornEdge_diagram b), ?_, legs_distinct, hpt⟩
  intro b
  simp only [originalEdge, Equiv.apply_symm_apply]
  exact singleton_ne_empty b

/-- The coequalizer and coproduct hypotheses apply at `ℵ₁` to the ordinal
nerve, which has nondegenerate simplices in every dimension. -/
theorem infiniteDimensionalColimit (p : nerve (ULift ℕ) ⟶ C) :
    (∀ n, ¬ (nerve (ULift ℕ) : SSet).HasDimensionLT n) ∧
      ∃ q : simplicialRightCone (nerve (ULift ℕ)) ⟶ C,
        simplicialJoinInl _ Δ[0] ≫ q = p ∧ IsColimitDiagram q := by
  have hκ := Cardinal.isRegular_aleph_one.{1}
  have hCoprod : AdmitsKappaSmallCoproducts C (ℵ₁ : Cardinal.{1}) :=
    fun _ _ X ↦ nerveColimit (discreteDiagram X)
  have hClosed := (isKappaClosed_iff_admitsCoequalizers_and_admitsKappaSmallCoproducts hκ).2
    ⟨coequalizers, hCoprod⟩
  exact ⟨FullKappaSmallColimitsExamples.ordinalNerve_not_hasDimensionLT,
    hClosed.exists_colimitDiagram
      (FullKappaSmallColimitsExamples.ordinalNerve_hasCardinalLT Cardinal.aleph0_lt_aleph_one) p⟩

end
end CoequalizerCoproductColimitsExamples
