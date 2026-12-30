module

import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonDescent
import all Examples.WeakExponentialEndComparisonWalkingArrowSurjective

/-!
The identity cylinder over the triangle moves along both nonidentity edges
and changes height. Its twisted section has a unique strict preimage. We
also test normalization up to homotopy on the walking arrow and strict
normalization on the glued tetrahedra in the nerve of `Fin 3`.
-/

open CategoryTheory MonoidalCategory Opposite SSet AugmentedSimplexCategory
open HigherToposTheory.WeakExponentialLimit LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev triangle : SSet.{0} := Δ[2]
private abbrev prism := triangle ⊗ (Δ[1] : SSet.{0})
private abbrev sectionOfPrism := twistedCylinder (𝟙 prism)

private theorem prismSource : sectionOfPrism ≫ twistedArrowSource prism =
    twistedArrowSource triangle ≫ ι₀ := by
  simpa only [Category.comp_id] using twistedCylinder_source (K := triangle) (𝟙 prism)

private theorem prismTarget : sectionOfPrism ≫ twistedArrowTarget prism =
    twistedArrowTarget triangle ≫ opFunctor.map ι₁ := by
  simpa only [Category.comp_id] using twistedCylinder_target (K := triangle) (𝟙 prism)

private theorem prismCompatible : CutCompatible sectionOfPrism :=
  cutCompatible_twistedCylinder _

private theorem prismReadback : prismCompatible.cylinder = 𝟙 prism :=
  cylinder_twistedCylinder _

private theorem prismPreimage :
    ∃! t : (Δ[0] : SSet.{0}) ⟶ RightTransformations (ι₀ : triangle ⟶ prism) ι₁,
      t ≫ rightTransformationsToEnd _ _ = mappingEndPoint _ prismSource prismTarget :=
  (existsUnique_comparisonPreimage_iff_cutCompatible prismSource prismTarget).2 prismCompatible

private theorem gluedCutNormalized : CutNormalized glued :=
  cutCompatible_iff_cutNormalized.mp
    ((existsUnique_comparisonPreimage_iff_cutCompatible glued_source glued_target).mp
      movingUniquePreimage)

private theorem movingNormalization (p : (Δ[0] : SSet.{0}) ⟶ comparisonEnd Z E) :
    ∃ (a : twistedArrow (Δ[1] : SSet.{0}) ⟶ twistedArrow C)
      (hz : a ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z)
      (he : a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E),
      CutNormalized a ∧ Nonempty (SSet.Homotopy (mappingEndPoint a hz he) p) :=
  (exists_comparisonHomotopy_iff_cutNormalized p).mp
    (rightTransformationsToEnd_surjective_stdSimplex_one p)

/-! ### A section outside the strict image

In the simplicial set of matrices, each restriction pulls back both
indices. The two diagrams have vertex labels `0 → 1` and `1 → 2`. The
left tetrahedron has an exceptional entry at `(1,2)`, invisible to the
two blocks and the common long edge. It distinguishes two copies of the
same vertical edge of the cylinder. Normalization must actually move it.
-/

open CategoryTheory.Limits

private abbrev matrixSet : SSet.{0} where
  obj d := Fin (d.unop.len + 1) → Fin (d.unop.len + 1) → Fin 3
  map f := ↾fun a i j ↦ a (f.unop.toOrderHom i) (f.unop.toOrderHom j)
  map_id _ := rfl
  map_comp _ _ := rfl

private def rowZ : (Δ[1] : SSet.{0}) ⟶ matrixSet :=
  SSet.yonedaEquiv.symm (fun i _ ↦ i.castSucc)

private def rowE : (Δ[1] : SSet.{0}) ⟶ matrixSet :=
  SSet.yonedaEquiv.symm (fun i _ ↦ i.succ)

private theorem rowsMove :
    stdSimplex.δ 1 ≫ rowZ ≠ stdSimplex.δ 0 ≫ rowZ ∧
    stdSimplex.δ 1 ≫ rowE ≠ stdSimplex.δ 0 ≫ rowE := by
  constructor <;> intro h <;>
    exact absurd (congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ matrixSet ↦ SSet.yonedaEquiv f 0 0) h)
      (by change (_ : Fin 3) ≠ _; decide)

private def matL : (Δ[1] : SSet.{0}) ⟶ twistedArrow matrixSet :=
  SSet.yonedaEquiv.symm (fun i j ↦ if i = 1 ∧ j = 2 then 1 else ![0, 0, 1, 2] i)

private def matR : (Δ[1] : SSet.{0}) ⟶ twistedArrow matrixSet :=
  SSet.yonedaEquiv.symm (fun i _ ↦ ![0, 1, 2, 2] i)

local macro "check_matrix" : tactic => `(tactic| (
  funext i j
  fin_cases i <;> fin_cases j <;> rfl))

private def matSection : twistedArrow (Δ[1] : SSet.{0}) ⟶ twistedArrow matrixSet :=
  isPushout_walkingArrowTw.desc matL matR (by
    apply SSet.yonedaEquiv.injective
    check_matrix)

private theorem matSource : matSection ≫ twistedArrowSource matrixSet =
    twistedArrowSource _ ≫ rowZ := by
  apply isPushout_walkingArrowTw.hom_ext
  · rw [← Category.assoc, matSection, IsPushout.inl_desc, walkingArrowTwLeft_source_assoc]
    apply SSet.yonedaEquiv.injective
    check_matrix
  · rw [← Category.assoc, matSection, IsPushout.inr_desc, walkingArrowTwRight_source_assoc]
    apply SSet.yonedaEquiv.injective
    check_matrix

private theorem matTarget : matSection ≫ twistedArrowTarget matrixSet =
    twistedArrowTarget _ ≫ opFunctor.map rowE := by
  apply isPushout_walkingArrowTw.hom_ext
  · rw [← Category.assoc, matSection, IsPushout.inl_desc, walkingArrowTwLeft_target_assoc]
    apply SSet.yonedaEquiv.injective
    apply opObjEquiv.injective
    check_matrix
  · rw [← Category.assoc, matSection, IsPushout.inr_desc, walkingArrowTwRight_target_assoc]
    apply SSet.yonedaEquiv.injective
    apply opObjEquiv.injective
    check_matrix

private theorem matNotCompatible : ¬ CutCompatible matSection := by
  intro h
  let j : ⦋1⦌ ⟶ twistedArrowOrdinal.obj ⦋1⦌ := SimplexCategory.δ 1 ≫ SimplexCategory.δ 3
  let k : ⦋1⦌ ⟶ twistedArrowOrdinal.obj ⦋1⦌ := SimplexCategory.δ 0 ≫ SimplexCategory.δ 3
  let x := SSet.yonedaEquiv (walkingArrowTwLeft.{0})
  unfold CutCompatible at h
  have he := h (d := ⦋1⦌) (e := ⦋1⦌) x x j k (by
    apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> apply SimplexCategory.Hom.ext <;>
      refine DFunLike.ext _ _ fun i ↦ ?_ <;> fin_cases i <;> rfl)
  have hl : matSection.app (op ⦋1⦌) x = SSet.yonedaEquiv matL := by
    rw [← SSet.yonedaEquiv_comp, matSection, IsPushout.inl_desc]
  rw [hl] at he
  exact (show (0 : Fin 3) ≠ 1 by decide)
    (congrArg (fun a : matrixSet _⦋1⦌ ↦ a 0 1) he)

private abbrev matPoint := mappingEndPoint matSection matSource matTarget

private theorem matMissed (t : (Δ[0] : SSet.{0}) ⟶ RightTransformations rowZ rowE) :
    t ≫ rightTransformationsToEnd _ _ ≠ matPoint := by
  intro h
  exact matNotCompatible ((existsUnique_comparisonPreimage_iff_cutCompatible matSource matTarget).mp
    ⟨t, h, fun _ e ↦ rightTransformationsToEnd_injective_points rowZ rowE (e.trans h.symm)⟩)

private theorem matMoves :
    ∃ (a : twistedArrow (Δ[1] : SSet.{0}) ⟶ twistedArrow matrixSet)
      (hz : a ≫ twistedArrowSource matrixSet = twistedArrowSource _ ≫ rowZ)
      (he : a ≫ twistedArrowTarget matrixSet = twistedArrowTarget _ ≫ opFunctor.map rowE),
      CutNormalized a ∧ mappingEndPoint a hz he ≠ matPoint ∧
        Nonempty (SSet.Homotopy (mappingEndPoint a hz he) matPoint) := by
  obtain ⟨a, hz, he, hn, hh⟩ := (exists_comparisonHomotopy_iff_cutNormalized matPoint).mp
    (rightTransformationsToEnd_surjective_stdSimplex_one matPoint)
  obtain ⟨t, ht, _⟩ := (existsUnique_comparisonPreimage_iff_cutCompatible hz he).mpr
    (cutCompatible_iff_cutNormalized.mpr hn)
  exact ⟨a, hz, he, hn, fun e ↦ matMissed t (ht.trans e), hh⟩

end
