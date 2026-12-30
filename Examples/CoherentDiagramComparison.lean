module

import HigherToposTheory.Chapter1.CoherentDiagramComparison
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory

/-!
# Examples for HTT Remark 1.2.6.1

Non-vacuous positive and negative examples exercising
`HigherToposTheory.CoherentDiagramComparison`:

1. **Positive (strict functor with constant homotopies)**: a strict functor
   `Fin 3 ⥤ ForgetEnrichment CG unitIntervalMonoid` assigning `1/2`, `1/2`, `1/4` induces a
   homotopy coherent diagram agreeing with `TopologicalCategory.coherentDiagramOfStrict`,
   recovering vertices/edges, and having constant 2-simplex homotopy `1/4` at every parameter.
2. **Positive (mixed universes `u = 0, v = 1`)**: a strict functor from a small category `Fin 2`
   into the mixed-universe topological category `unitIntervalMonoid.{0, 1}` induces a constant
   coherent diagram via `coherentDiagramOfSmallFunctor`, and any coherent diagram lifts up to
   equivalence along the identity equivalence in `TopologicalCategory.{0, 1}` via
   `exists_coherentDiagramLift_mixed`.
3. **Negative (strict inequality & non-constant 2-simplex homotopy)**: `nonStrictTriangle` on
   `ULift (Fin 3)` into `unitIntervalMonoid` has non-constant 2-simplex homotopy (`1 ≠ 1/4`)
   and is not equal to `coherentDiagramOfFunctor F` for any strict functor `F`.
4. **Negative (failure even up to equivalence & strict lifting failure)**: `collapseRay` is a
   genuine topological equivalence along which `walkingIdemIdFunctor` lifts coherently to `q`,
   yet no strict functor into `rayCategory` lifts it even up to equivalence (`¬ AreHomotopic`),
   and `q` is not equivalent (`¬ AreHomotopic`) to `coherentDiagramOfFunctor F` for any strict
   functor `F`.
-/

open CategoryTheory EnrichedCategory Opposite SSet
open HigherToposTheory HigherToposTheory.CoherentDiagramComparison
open scoped Simplicial

namespace HigherToposTheory.CoherentDiagramComparisonExamples

noncomputable section

private abbrev V₀ := CompactlyGeneratedWeakHausdorff.{0}
private abbrev UMon := TopologicalCategory.unitIntervalMonoid.{0, 0}
private abbrev UMonMixed := TopologicalCategory.unitIntervalMonoid.{0, 1}
private abbrev uPt : UMon := PUnit.unit
private abbrev halfI : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev quarterI : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
private abbrev oneI : unitInterval := 1

private def intervalScalar (t : unitInterval) :
    ForgetEnrichment.of V₀ (C := UMon) uPt ⟶ ForgetEnrichment.of V₀ (C := UMon) uPt :=
  ForgetEnrichment.homOf V₀ (C := UMon) (cgHom (ContinuousMap.const _ (ULift.up t)))

private def strictTriangleVal (i j : Fin 3) : unitInterval :=
  match i.val, j.val with
  | 0, 2 => quarterI
  | 0, 1 => halfI
  | 1, 2 => halfI
  | _, _ => oneI

private theorem strictTriangleVal_refl (i : Fin 3) : strictTriangleVal i i = oneI := by
  fin_cases i <;> rfl

private theorem strictTriangleVal_comp {i j k : Fin 3} (hij : i ≤ j) (hjk : j ≤ k) :
    strictTriangleVal i k = strictTriangleVal i j * strictTriangleVal j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals
    first
    | exact absurd hij (by decide)
    | exact absurd hjk (by decide)
    | (apply Subtype.ext; norm_num [strictTriangleVal, oneI, halfI, quarterI])

/-- A strict functor `Fin 3 ⥤ ForgetEnrichment CG unitIntervalMonoid` sending `0 ≤ 1` and `1 ≤ 2`
to `1/2`, `0 ≤ 2` to `1/4`, and identities to `1`. -/
private def strictTriangleFunctor : ULift.{0} (Fin 3) ⥤ ForgetEnrichment V₀ UMon where
  obj _ := ForgetEnrichment.of V₀ (C := UMon) uPt
  map {i j} _ := intervalScalar (strictTriangleVal i.down j.down)
  map_id i := by
    rw [strictTriangleVal_refl]
    have hhom : ForgetEnrichment.homTo V₀ (C := UMon) (intervalScalar oneI) =
        ForgetEnrichment.homTo V₀ (C := UMon) (𝟙 (ForgetEnrichment.of V₀ (C := UMon) uPt)) := by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro p
      cases p
      rfl
    exact congrArg (ForgetEnrichment.homOf V₀ (C := UMon)) hhom
  map_comp {i j k} hij hjk := by
    rw [strictTriangleVal_comp (leOfHom hij) (leOfHom hjk)]
    have hhom : ForgetEnrichment.homTo V₀ (C := UMon)
        (intervalScalar (strictTriangleVal i.down j.down * strictTriangleVal j.down k.down)) =
        ForgetEnrichment.homTo V₀ (C := UMon)
          (intervalScalar (strictTriangleVal i.down j.down) ≫
            intervalScalar (strictTriangleVal j.down k.down)) := by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro p
      cases p
      rfl
    exact congrArg (ForgetEnrichment.homOf V₀ (C := UMon)) hhom

/-- Positive example 1: `coherentDiagramOfFunctor strictTriangleFunctor` agrees with
`TopologicalCategory.coherentDiagramOfStrict`, preserves vertices, and has constant 2-simplex
homotopy equal to `1/4` on every parameter simplex and every point of the topological simplex. -/
example :
    coherentDiagramOfFunctor strictTriangleFunctor =
      TopologicalCategory.coherentDiagramOfStrict strictTriangleFunctor ∧
    TopologicalCategory.originalNerveVertexEquiv UMon
      ((coherentDiagramOfFunctor strictTriangleFunctor).app (op ⦋0⦌)
        (nerveEquiv.symm (ULift.up (0 : Fin 3)))) = uPt ∧
    ∀ (d : SimplexCategoryᵒᵖ)
      (p : (SimplicialThickening.mk (ULift.up (0 : Fin 3)) ⟶[SSet.{0}]
        SimplicialThickening.mk (ULift.up (2 : Fin 3))).obj d)
      (t : Convexity.StdSimplex ℝ (Fin (d.unop.len + 1))),
      (TopCat.toSSetObjEquiv _ d
        ((singularEnrichmentHomIso UMon uPt uPt).hom.app d
          ((((coherentDiagramOfFunctor strictTriangleFunctor).app (op ⦋2⦌)
            (SSet.yonedaEquiv (stdSimplex.isoNerve.{0} 2).hom)).map
            (SimplicialThickening.mk (ULift.up 0))
            (SimplicialThickening.mk (ULift.up 2))).app d p)) t).down = quarterI := by
  refine ⟨coherentDiagramOfFunctor_eq_coherentDiagramOfStrict strictTriangleFunctor,
    coherentDiagramOfFunctor_vertex strictTriangleFunctor (ULift.up 0), fun d p t ↦ ?_⟩
  have hconst := coherentDiagramOfFunctor_homotopy_const strictTriangleFunctor
    (SSet.yonedaEquiv (stdSimplex.isoNerve.{0} 2).hom)
    (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up 2))
    (by decide) d p t
  exact (congrArg ULift.down hconst).trans (by
    have hmap : (SSet.yonedaEquiv (stdSimplex.isoNerve.{0} 2).hom).map
        (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
        (homOfLE (by decide : (ULift.up (0 : Fin 3) : ULift.{0} (Fin 3)) ≤ ULift.up 2)) :=
      Subsingleton.elim _ _
    rw [hmap]
    exact congrArg (fun x ↦ (TopologicalCategory.underlyingPoint (intervalScalar x)).down)
      (show strictTriangleVal ((SSet.yonedaEquiv (stdSimplex.isoNerve.{0} 2).hom).obj 0).down
        ((SSet.yonedaEquiv (stdSimplex.isoNerve.{0} 2).hom).obj 2).down = quarterI from rfl))

/-- Positive example 2 (mixed universes `u = 0, v = 1`): a small strict functor into
`unitIntervalMonoid.{0, 1}` induces a constant-homotopy coherent diagram via
`coherentDiagramOfSmallFunctor`, and lifts coherently along the identity equivalence in
`TopologicalCategory.{0, 1}` via `exists_coherentDiagramLift_mixed`. -/
example :
    let uPtMixed : UMonMixed := PUnit.unit
    let F : Fin 2 ⥤ ForgetEnrichment V₀ UMonMixed :=
      (Functor.const (Fin 2)).obj (ForgetEnrichment.of V₀ (C := UMonMixed) uPtMixed)
    TopologicalCategory.originalNerveVertexEquiv UMonMixed
      ((coherentDiagramOfSmallFunctor.{0, 1} F).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm 0))) =
      uPtMixed ∧
    ∃ q : SSet.uliftFunctor.{1, 0}.obj (nerve (Fin 2)) ⟶ topologicalNerve UMonMixed,
      AreHomotopic (q ≫ topologicalNerveFunctor.map (𝟙 UMonMixed))
        (coherentDiagramOfSmallFunctor.{0, 1} F) := by
  intro uPtMixed F
  refine ⟨coherentDiagramOfSmallFunctor_vertex.{0, 1} F 0,
    exists_coherentDiagramLift_mixed (𝟙 UMonMixed) ?_
      (coherentDiagramOfSmallFunctor.{0, 1} F)⟩
  rw [TopologicalCategory.isGeometricEquivalence_iff_weakHomotopyEquivalence]
  exact ⟨fun _ _ ↦ isWeakHomotopyEquivalence_id _,
    fun d ↦ by cases d; exact ⟨uPtMixed, ⟨Iso.refl _⟩⟩⟩

/-- Negative example 1: `nonStrictTriangle` has a genuinely non-constant 2-simplex homotopy
and is not equal to `coherentDiagramOfFunctor F` for any strict functor `F`. -/
example :
    (∀ F : ULift.{0} (Fin 3) ⥤ ForgetEnrichment V₀ UMon,
      coherentDiagramOfFunctor F ≠ nonStrictTriangle.{0}) ∧
    (∃ (I : Type 0) (_ : SmallCategory I) (C : TopologicalCategory.{0, 0})
      (p : nerve I ⟶ topologicalNerve C),
      ∀ F : I ⥤ ForgetEnrichment V₀ C, coherentDiagramOfFunctor F ≠ p) :=
  ⟨nonStrictTriangle_ne_coherentDiagramOfFunctor.{0}, exists_nonStrict_coherentDiagram.{0}⟩

/-- Negative example 2: `collapseRay : rayCategory ⟶ walkingIdemTarget` is a topological
equivalence along which the strict identity diagram lifts coherently to a diagram `q` that is
not equivalent (`¬ AreHomotopic`) to `coherentDiagramOfFunctor F` for any strict functor `F`,
and no strict functor into `rayCategory` lifts the identity diagram even up to equivalence. -/
example :
    let star : WalkingIdem.{0} := PUnit.unit
    let idemArrow : star ⟶ star :=
      ULift.up LeanFormalizations.Quasicategories.WalkingIdempotentEnd.idempotent
    TopologicalCategory.IsGeometricEquivalence collapseRay.{0} ∧
    (∀ (F : WalkingIdem.{0} ⥤ ForgetEnrichment V₀ rayCategory.{0}),
      rayHomVal (TopologicalCategory.underlyingPoint (F.map idemArrow)) = 0) ∧
    (∃ q : nerve WalkingIdem.{0} ⟶ topologicalNerve rayCategory.{0},
      AreHomotopic (q ≫ topologicalNerveFunctor.map collapseRay.{0})
        (coherentDiagramOfFunctor walkingIdemIdFunctor.{0}) ∧
      ∀ F : WalkingIdem.{0} ⥤ ForgetEnrichment V₀ rayCategory.{0},
        ¬ AreHomotopic (coherentDiagramOfFunctor F) q) := by
  intro star idemArrow
  obtain ⟨q, hq⟩ := exists_coherentDiagramLift_of_strict_mixed collapseRay.{0}
    collapseRay_isGeometricEquivalence.{0} walkingIdemIdFunctor.{0}
  exact ⟨collapseRay_isGeometricEquivalence.{0},
    fun F ↦ strictFunctor_ray_trivial F idemArrow,
    ⟨q, hq, fun F hF ↦ strictFunctor_collapseRay_not_homotopic_id F
      ((hF.comp_right (topologicalNerveFunctor.map collapseRay.{0})).trans hq)⟩⟩

end

end HigherToposTheory.CoherentDiagramComparisonExamples
