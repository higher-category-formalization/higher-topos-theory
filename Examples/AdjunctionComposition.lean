module

import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.FiberInitialSectionAdjunction
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.InitialObjectDuality

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory SSet HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev Point : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev origin : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev toPoint : I ⟶ Point := stdSimplex.isTerminalObj₀.from I
private abbrev initialSection : Point ⟶ I := SSet.const origin
private abbrev projection : I ⊗ I ⟶ I := snd I I
private abbrev squareSection : I ⟶ I ⊗ I := lift (SSet.const origin) (𝟙 I)

private theorem initialSectionAdjoint : IsQuasicategoryLeftAdjoint initialSection toPoint := by
  have hp := MarkedSSet.isCartesianFibration_toPoint I
  let : InnerFibration toPoint := hp.innerFibration
  apply isQuasicategoryLeftAdjoint_of_fiberInitialSection hp initialSection
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  intro x
  let v := initialSection.app (op ⦋0⦌) x
  let d : Point ⟶ Point := SSet.const (toPoint.app (op ⦋0⦌) v)
  let : IsIso d := by
    rw [stdSimplex.isTerminalObj₀.hom_ext d (𝟙 _)]
    infer_instance
  let e := asIso (pullback.fst toPoint d)
  let y := strictFiberVertex toPoint v rfl
  let : (pullback toPoint d).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  change LeanFormalizations.Quasicategories.IsInitial _ y
  apply (SimplicialMap.isHInitial_iff_isInitial y).1
  apply (SimplicialMap.isHInitial_iff_of_iso e y).1
  rw [show e.hom.app (op ⦋0⦌) y = v from strictFiberVertex_fst toPoint v rfl]
  exact isHInitial_stdSimplex_zero

private theorem squareSectionAdjoint : IsQuasicategoryLeftAdjoint squareSection projection := by
  have hPB : IsPullback (fst I I) projection toPoint toPoint :=
    IsPullback.of_is_product' (tensorProductIsBinaryProduct I I) stdSimplex.isTerminalObj₀
  have hp := isCartesianFibration_of_isPullback hPB (MarkedSSet.isCartesianFibration_toPoint I)
  let : InnerFibration projection := hp.innerFibration
  apply isQuasicategoryLeftAdjoint_of_fiberInitialSection hp squareSection (lift_snd _ _)
  intro x
  let v := squareSection.app (op ⦋0⦌) x
  let z := projection.app (op ⦋0⦌) v
  let d : Point ⟶ I := SSet.const z
  let i := stdSimplex.obj₀Equiv z
  let F := productFiberIso I i
  let b : pullback projection (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≅ pullback projection d :=
    pullback.congrHom rfl (congrArg (SSet.const (X := Point)) (Equiv.symm_apply_apply _ _))
  let e := F ≪≫ b
  have hInv : e.inv = pullback.fst projection d ≫ fst I I := by
    dsimp only [e, F, Iso.trans_inv]
    rw [productFiberIso, ← Category.assoc]
    congr 1
    simp [b, pullback.map]
    exact pullback.lift_fst _ _ _
  let y := strictFiberVertex projection v rfl
  let : (pullback projection d).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  change LeanFormalizations.Quasicategories.IsInitial _ y
  apply (SimplicialMap.isHInitial_iff_isInitial y).1
  apply (SimplicialMap.isHInitial_iff_of_iso e.symm y).1
  change SimplicialMap.IsHInitial (e.inv.app (op ⦋0⦌) y)
  rw [hInv]
  change SimplicialMap.IsHInitial ((fst I I).app (op ⦋0⦌) ((pullback.fst projection d).app (op ⦋0⦌) y))
  rw [strictFiberVertex_fst]
  change SimplicialMap.IsHInitial ((fst I I).app (op ⦋0⦌) (squareSection.app (op ⦋0⦌) x))
  have hFirst := ConcreteCategory.congr_hom (NatTrans.congr_app (lift_fst (SSet.const (X := I) origin) (𝟙 I)) (op ⦋0⦌)) x
  change (fst I I).app (op ⦋0⦌) (squareSection.app (op ⦋0⦌) x) = origin at hFirst
  rw [hFirst]
  exact isHInitial_stdSimplex_zero

-- Both left adjoints enlarge the simplicial set. Their composite selects
-- the (0, 0) vertex of the product of two walking arrows.
example : IsQuasicategoryLeftAdjoint (initialSection ≫ squareSection) (projection ≫ toPoint) ∧
    initialSection ≫ squareSection ≫ fst I I = initialSection ∧
    initialSection ≫ squareSection ≫ snd I I = initialSection := by
  refine ⟨isQuasicategoryLeftAdjoint_comp _ _ _ _ initialSectionAdjoint squareSectionAdjoint, ?_, ?_⟩
  · rw [squareSection, lift_fst, SSet.comp_const]
  · rw [squareSection, lift_snd, Category.comp_id]
