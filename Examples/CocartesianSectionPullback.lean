module

import HigherToposTheory.Chapter5.CocartesianSectionPullback
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-! A nonconstant terminal-fiber arrow in the actual pullback of HTT 5.4.7.15. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

namespace HigherToposTheory.Examples.CocartesianSectionPullback

private abbrev I : SSet.{0} := Δ[1]

private abbrev projection : I ⊗ I ⟶ I := snd I I

private abbrev fiberVertex (i : Fin 2) : (Δ[0] : SSet) ⟶ I :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

private abbrev fiberFace (i : Fin 2) : I ⟶ I ⊗ I :=
  lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm i))

private def fixtureFiberLift (i : Fin 2) : I ⟶ correspondenceFiber projection i :=
  pullback.lift (fiberFace i) (stdSimplex.isTerminalObj₀.from _)
    (by rw [lift_snd, SSet.comp_const])

@[reassoc]
private theorem fixtureFiberLift_fst (i : Fin 2) :
    fixtureFiberLift i ≫ pullback.fst projection (fiberVertex i) = fiberFace i :=
  pullback.lift_fst _ _ _

private def fixtureFiberIso (i : Fin 2) : correspondenceFiber projection i ≅ I where
  hom := pullback.fst _ _ ≫ fst _ _
  inv := fixtureFiberLift i
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, fixtureFiberLift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc]
        simp only [lift_snd, pullback.condition, SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by rw [← Category.assoc, fixtureFiberLift_fst, lift_fst]

private def transport :
    correspondenceFiber projection 0 ⟶ correspondenceFiber projection 1 :=
  (fixtureFiberIso 0).hom ≫
    (fixtureFiberIso 1).inv

private theorem projectionPullback :
    IsPullback (fst I I) projection (terminal.from I) (terminal.from I) :=
  IsPullback.of_is_product' (tensorProductIsBinaryProduct I I) terminalIsTerminal

private theorem hcocartesian : IsCocartesianFibration projection := by
  let : I.Quasicategory := quasicategory_stdSimplex 1
  exact (isCocartesianFibration_iff_shared _).2
    (cocartesianFibrations_of_isPullback projectionPullback
      (cocartesianFibrations_of_isTerminal _ terminalIsTerminal))

private theorem productAssociated :
    (strictSectionIntervalCorrespondence projection).IsAssociatedLeft transport := by
  let e := fixtureFiberIso 0
  refine ⟨⟨lift (fst _ _ ≫ e.hom) (snd _ _), lift_snd _ _, ?_, ?_⟩, ?_⟩
  · change IntervalCorrespondence.intervalFace _ 0 ≫ lift (fst _ _ ≫ e.hom) (snd _ _) =
      𝟙 _ ≫ pullback.fst projection (fiberVertex 0)
    rw [Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, lift_fst, Category.id_comp]
      rfl
    · rw [Category.assoc, lift_snd, lift_snd, pullback.condition, SSet.comp_const]
  · change IntervalCorrespondence.intervalFace _ 1 ≫ lift (fst _ _ ≫ e.hom) (snd _ _) =
      transport ≫ 𝟙 _ ≫ pullback.fst projection (fiberVertex 1)
    simp only [transport, fixtureFiberIso, Category.id_comp, Category.assoc, fixtureFiberLift_fst]
    apply CartesianMonoidalCategory.hom_ext
    · simp [e, fixtureFiberIso]
    · simp [e, fixtureFiberIso]
  · intro x
    let C := correspondenceFiber projection 0
    let u : I ⟶ I ⊗ I :=
      IntervalCorrespondence.intervalEdge x ≫ lift (fst C I ≫ e.hom) (snd C I)
    change HigherToposTheory.IsCocartesianEdge projection u
    let : InnerFibration (terminal.from I) :=
      (quasicategory_iff_innerFibration I).1 (quasicategory_stdSimplex 1)
    let : Quasicategory (⊤_ SSet.{0}) :=
      (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
    have hu : u ≫ fst I I = SSet.const (e.hom.app (Opposite.op ⦋0⦌) x) := by
      change (lift (SSet.const x) (𝟙 I) ≫ lift (fst C I ≫ e.hom) (snd C I)) ≫ fst I I = _
      rw [Category.assoc, lift_fst, lift_fst_assoc, SSet.const_comp]
    apply (isCocartesianEdge_iff_shared _ _).2
    apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback projectionPullback u
    rw [hu]
    exact LeanFormalizations.Quasicategories.isCocartesianEdge_const _ _

private abbrev arrowInTerminalFiber : I ⟶ correspondenceFiber projection 1 :=
  (fixtureFiberIso 1).inv

private def nonconstantArrow :
    (Δ[0] : SSet) ⟶ (ihom I).obj (correspondenceFiber projection 1) :=
  curry (fst I Δ[0] ≫ arrowInTerminalFiber)

private theorem nonconstantArrow_uncurry :
    uncurry nonconstantArrow ≫ (fixtureFiberIso 1).hom =
      fst I Δ[0] := by
  rw [nonconstantArrow, uncurry_curry, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def productInput : (Δ[0] : SSet) ⟶ cocartesianSectionPullback projection transport :=
  pullback.lift (stdSimplex.δ (1 : Fin 2) ≫
    (fixtureFiberIso 0).inv) nonconstantArrow (by
      rw [targetFiberArrowSource_probe, nonconstantArrow, uncurry_curry, Category.assoc, lift_fst_assoc]
      simp [transport, stdSimplex.δ_one_eq_const])

private theorem productInput_secondEdge (a : cocartesianSectionPullback projection transport ⟶
    cocartesianSectionTriangle projection hcocartesian)
    (h : a ≫ cocartesianSectionTriangleToHorn projection hcocartesian ≫
      cocartesianSectionHornSecondEdge projection hcocartesian = pullback.snd _ _) :
    uncurry (productInput ≫ a ≫ cocartesianSectionTriangleToHorn projection hcocartesian ≫
      cocartesianSectionHornSecondEdge projection hcocartesian) ≫
      (fixtureFiberIso 1).hom = fst I Δ[0] := by
  rw [h, productInput, pullback.lift_snd, nonconstantArrow_uncurry]

example : ∃ (a : cocartesianSectionPullback projection transport ⟶
        cocartesianSectionTriangle projection hcocartesian),
    categoricalEquivalences (a ≫ cocartesianSectionTriangleToSections projection hcocartesian) ∧
    uncurry (productInput ≫ a ≫ cocartesianSectionTriangleToHorn projection hcocartesian ≫
      cocartesianSectionHornSecondEdge projection hcocartesian) ≫
      (fixtureFiberIso 1).hom = fst I Δ[0] := by
  obtain ⟨_, a, _, _, _, hArrow, hEquiv⟩ :=
    exists_cocartesianSectionTriangleComparison projection hcocartesian transport productAssociated
  exact ⟨a, hEquiv, productInput_secondEdge a hArrow⟩

end HigherToposTheory.Examples.CocartesianSectionPullback
