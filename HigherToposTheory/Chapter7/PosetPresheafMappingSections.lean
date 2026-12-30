module

public import HigherToposTheory.Chapter2.CovariantModelCategory
public import HigherToposTheory.Chapter2.CovariantSimplicialModel
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
public import HigherToposTheory.Chapter3.LeftFibrationCotensor
public import HigherToposTheory.Chapter3.RelativeNerveQuillen
public import HigherToposTheory.Chapter4.ColimitSectionCriterion
public import HigherToposTheory.Chapter4.LeftFibrationSectionEquivalences
public import HigherToposTheory.Chapter4.StrictKanPullbacks
public import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
public import HigherToposTheory.Chapter5.PrintedYonedaSections
public import HigherToposTheory.Chapter5.StrictArrowDiagrams
public import HigherToposTheory.Chapter7.RelativeNerveMappingSections

import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
import HigherToposTheory.Chapter2.TruncatedKanComplexes
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.PointedEvaluationTriangles
import HigherToposTheory.Chapter4.PointedYonedaTransport
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter5.PrintedYonedaStrictSectionComparison
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter7.PullbackSquareFibres
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import all HigherToposTheory.Chapter2.CovariantModelCategory
import all HigherToposTheory.Chapter2.CovariantModelStructure
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import Mathlib.CategoryTheory.Category.ULift
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter3.RelativeNerveQuillen
import all HigherToposTheory.Chapter4.CofinalPointedColimits
import all HigherToposTheory.Chapter4.ColimitSectionCriterion
import all HigherToposTheory.Chapter4.OppositeSectionSpaces
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageKan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageMappingSpan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageRetraction
import all HigherToposTheory.Chapter5.PrintedYonedaSections
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionComparison
import all HigherToposTheory.Chapter6.UniversalColimits

/-!
# Mapping spaces of presheaves on a poset and sections of classified left fibrations

Let `B` be a small poset, `A = nerve B`, and `S = ULift (Aᵒᵖ) ≅ ULift (nerve Bᵒᵖ)`.
For presheaves of spaces `F, G : S ⟶ spaces.{u}`, the natural prism-lifting map
`diagramRightMappingToSections pointedSpacesProjection F G` compares the mapping space
`rightMappingSpace F G` in `Fun(S, spaces.{u})` with the space of sections of the left fibration
classified by `G` over the left fibration classified by `F`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty HomotopicalAlgebra
  Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeNerve
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Covariant fibrancy of left fibrations and section restriction -/

section CovariantFibrancy

/-- In a Kan complex, any edge `e : x ⟶ y` admits a reverse edge `y ⟶ x`. -/
private def kanEdgeReverse {K : SSet.{u}} [K.KanComplex] {x y : K _⦋0⦌} (e : Edge x y) :
    Edge y x := by
  let h : (Λ[2, (0 : Fin 3)] : SSet.{u}) ⟶ K :=
    SSet.horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm e.edge)
      (SSet.yonedaEquiv.symm (Edge.id x).edge) (by
        rw [e.δ_one_yonedaEquiv_symm, (Edge.id x).δ_one_yonedaEquiv_symm])
  have hL : HasLiftingProperty (SSet.horn 2 (0 : Fin 3)).ι (terminal.from K) := inferInstance
  let sq : CommSq h (SSet.horn 2 (0 : Fin 3)).ι (terminal.from K) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let σ : (Δ[2] : SSet.{u}) ⟶ K := sq.lift
  have h2 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e.edge := by
    have hEq := congrArg (SSet.horn₂₀.ι₀₁ ≫ ·) sq.fac_left
    have hι : SSet.horn₂₀.ι₀₁ ≫ (SSet.horn 2 (0 : Fin 3)).ι = stdSimplex.δ (2 : Fin 3) :=
      SSet.horn.ι_ι _ _ _
    rw [← Category.assoc, hι, SSet.horn₂₀.isPushout.inl_desc] at hEq
    exact hEq
  have h1 : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (Edge.id x).edge := by
    have hEq := congrArg (SSet.horn₂₀.ι₀₂ ≫ ·) sq.fac_left
    have hι : SSet.horn₂₀.ι₀₂ ≫ (SSet.horn 2 (0 : Fin 3)).ι = stdSimplex.δ (1 : Fin 3) :=
      SSet.horn.ι_ι _ _ _
    rw [← Category.assoc, hι, SSet.horn₂₀.isPushout.inr_desc] at hEq
    exact hEq
  refine Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ)) ?_ ?_
  · apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc]
    have hface : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
      (stdSimplex.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)).symm
    rw [hface, Category.assoc, h2, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc]
    have hface : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
      (stdSimplex.δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide)).symm
    rw [hface, Category.assoc, h1, (Edge.id x).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

/-- Every left fibration `X.hom : X.left ⟶ S` is fibrant in the covariant model structure on
`Over S`, i.e., the unique morphism `X ⟶ Over.mk (𝟙 S)` is a covariant fibration. -/
theorem covariantHFibrations_terminal_of_leftFibrations {S : SSet.{u}} (X : Over S)
    (hX : leftFibrations X.hom) :
    covariantHFibrations S (Over.homMk X.hom (Category.comp_id X.hom) : X ⟶ Over.mk (𝟙 S)) := by
  obtain ⟨M, _, _, hC, hW, hF, _, _⟩ := exists_covariantModelCategory S
  let _ := M
  let tX : X ⟶ Over.mk (𝟙 S) := Over.homMk X.hom (Category.comp_id X.hom)
  let fac := factorizationData (trivialCofibrations (Over S)) (fibrations (Over S)) tX
  have hi_cof : covariantCofibrations S fac.i := hC ▸ fac.hi.1
  have hi_weq : covariantHEquivalences S fac.i := hW ▸ fac.hi.2
  have hp_fib : covariantHFibrations S fac.p := hF ▸ fac.hp
  have hY : leftFibrations fac.Z.hom :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_hom_of_covariantHFibrations fac.p hp_fib)
  have hi_mono : Mono fac.i.left := (covariantCofibrations_iff fac.i).1 hi_cof
  -- Pass to opposite right fibrations over `S.op` to get `r₀ : F.obj fac.Z ⟶ F.obj X` and `H : i.op ≫ r₀ ~ 𝟙`.
  let F := overOpFunctor S
  have hXop : rightFibrations (F.obj X).hom := (leftFibrations_iff_op_rightFibrations _).1 hX
  have hYop : rightFibrations (F.obj fac.Z).hom := (leftFibrations_iff_op_rightFibrations _).1 hY
  have hiop_weq : contravariantHEquivalences S.op (F.map fac.i) :=
    contravariantHEquivalences_op_of_covariantHEquivalences fac.i hi_weq
  have hpt := rightFibrationPointwiseEquivalence_of_contravariantHEquivalences
    (F.map fac.i) hXop hYop hiop_weq
  obtain ⟨r₀, ⟨H, hH⟩, _⟩ :=
    ((rightFibrationPointwiseEquivalence_tfae (F.map fac.i) hXop hYop).out 1 2).1 hpt
  -- Transport `r₀` back to `Over S`: `r₁ : fac.Z ⟶ X`.
  let r₀Left : SSet.opEquivalence.functor.obj fac.Z.left ⟶ SSet.opEquivalence.functor.obj X.left := r₀.left
  let r₁ : fac.Z ⟶ X := Over.homMk
    (SSet.opEquivalence.fullyFaithfulFunctor.preimage r₀Left) (by
      apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
      rw [SSet.opEquivalence.functor.map_comp, SSet.opEquivalence.fullyFaithfulFunctor.map_preimage]
      exact Over.w r₀)
  have hr₁_op : (F.map r₁).left = r₀.left :=
    SSet.opEquivalence.fullyFaithfulFunctor.map_preimage r₀Left
  -- Transport `H` to an edge in `(sectionSpace X.hom X.hom).op` via `sectionSpaceOpIso`,
  -- giving an edge `𝟙 X ⟶ fac.i ≫ r₁` in `sectionSpace X.hom X.hom`, then reverse it in the Kan complex!
  let secX := sectionSpace X.hom X.hom
  have : secX.KanComplex := kanComplex_sectionSpace_left hX X.hom
  let secOpIso := sectionSpaceOpIso X.hom X.hom
  let hMapOp : (Δ[1] : SSet.{u}) ⟶ sectionSpace (SSet.opFunctor.map X.hom) (SSet.opFunctor.map X.hom) :=
    (sectionSpaceHomEquiv (F.obj X).hom (F.obj X).hom Δ[1]).symm ⟨H.h, hH⟩
  let eOp : secX.op _⦋1⦌ := SSet.yonedaEquiv (hMapOp ≫ secOpIso.inv)
  let mkSecV (g : X ⟶ X) : secX _⦋0⦌ :=
    SSet.yonedaEquiv ((sectionSpaceHomEquiv X.hom X.hom Δ[0]).symm
      ⟨fst X.left Δ[0] ≫ g.left, by rw [Category.assoc, Over.w]⟩)
  let v_id : secX _⦋0⦌ := mkSecV (𝟙 X)
  let v_ir : secX _⦋0⦌ := mkSecV (fac.i ≫ r₁)
  have heOp_v (t : Fin 2) (g : X ⟶ X)
      (hgt : stdSimplex.δ t ≫ hMapOp =
        (sectionSpaceHomEquiv (SSet.opFunctor.map X.hom) (SSet.opFunctor.map X.hom) Δ[0]).symm
          ⟨fst (SSet.opFunctor.obj X.left) Δ[0] ≫ (F.map g).left, by
            rw [Category.assoc]; exact congrArg (fst _ _ ≫ ·) (Over.w (F.map g))⟩) :
      secX.op.δ t eOp = opObjEquiv.symm (mkSecV g) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc, hgt]
    apply (cancel_mono secOpIso.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    let e0 : (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u}).op := (stdSimplex.opIso ⦋0⦌).symm
    let p_g : (Δ[0] : SSet.{u}) ⟶ secX := SSet.yonedaEquiv.symm (mkSecV g)
    have hconst : SSet.yonedaEquiv.symm (opObjEquiv.symm (mkSecV g)) =
        e0.hom ≫ SSet.opFunctor.map p_g := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      have h0 : SSet.yonedaEquiv (e0.hom ≫ SSet.opFunctor.map p_g) =
          (SSet.opFunctor.map p_g).app (op ⦋0⦌) (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) := by
        change (SSet.opFunctor.map p_g).app (op ⦋0⦌) (e0.hom.app (op ⦋0⦌) _) = _
        congr 1; apply opObjEquiv.injective; apply stdSimplex.obj₀Equiv.injective
        exact Fin.ext (by omega)
      rw [h0]
      change opObjEquiv.symm (mkSecV g) =
        opObjEquiv.symm (p_g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      have hp_eq : p_g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = mkSecV g := by
        have h0_eq : stdSimplex.obj₀Equiv.symm (0 : Fin 1) =
            stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
          stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
        rw [h0_eq]
        exact Equiv.apply_symm_apply SSet.yonedaEquiv (mkSecV g)
      exact congrArg opObjEquiv.symm hp_eq.symm
    refine Eq.trans ?_ (congrArg (· ≫ secOpIso.hom) hconst.symm)
    refine Eq.trans ?_ (Category.assoc e0.hom (SSet.opFunctor.map p_g) secOpIso.hom).symm
    change _ = e0.hom ≫ SSet.opFunctor.map p_g ≫ sectionSpaceOpHom X.hom X.hom
    rw [sectionSpaceOpHom_probe]
    apply (sectionSpaceHomEquiv (SSet.opFunctor.map X.hom) (SSet.opFunctor.map X.hom) Δ[0]).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, sectionSpaceHomEquiv_comp_parameter, sectionOpTests_val]
    have hp_val : (sectionSpaceHomEquiv X.hom X.hom Δ[0] p_g).val = fst X.left Δ[0] ≫ g.left := by
      dsimp only [p_g, mkSecV]; rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    change fst (SSet.opFunctor.obj X.left) Δ[0] ≫ (F.map g).left = _
    rw [hp_val, SSet.opFunctor.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
  have heOp_1 : secX.op.δ 1 eOp = opObjEquiv.symm v_ir := by
    refine heOp_v 1 (fac.i ≫ r₁) ?_
    apply (sectionSpaceHomEquiv (SSet.opFunctor.map X.hom) (SSet.opFunctor.map X.hom) Δ[0]).injective
    apply Subtype.ext
    have hcp := sectionSpaceHomEquiv_comp_parameter (SSet.opFunctor.map X.hom) (SSet.opFunctor.map X.hom)
      hMapOp (stdSimplex.δ (1 : Fin 2))
    rw [hcp, Equiv.apply_symm_apply]
    have hHval : (sectionSpaceHomEquiv (SSet.opFunctor.map X.hom) (SSet.opFunctor.map X.hom) Δ[1] hMapOp).val =
        H.h := Equiv.apply_symm_apply (sectionSpaceHomEquiv (F.obj X).hom (F.obj X).hom Δ[1]) ⟨H.h, hH⟩ |> congrArg Subtype.val
    rw [hHval]
    have hδ : SSet.opFunctor.obj X.left ◁ stdSimplex.δ (1 : Fin 2) =
        fst (SSet.opFunctor.obj X.left) Δ[0] ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hδ, Category.assoc, H.h₀]
    change fst _ _ ≫ (F.map fac.i).left ≫ r₀.left = fst _ _ ≫ (F.map fac.i).left ≫ (F.map r₁).left
    rw [hr₁_op]
  have heOp_0 : secX.op.δ 0 eOp = opObjEquiv.symm v_id := by
    refine heOp_v 0 (𝟙 X) ?_
    apply (sectionSpaceHomEquiv (SSet.opFunctor.map X.hom) (SSet.opFunctor.map X.hom) Δ[0]).injective
    apply Subtype.ext
    have hcp := sectionSpaceHomEquiv_comp_parameter (SSet.opFunctor.map X.hom) (SSet.opFunctor.map X.hom)
      hMapOp (stdSimplex.δ (0 : Fin 2))
    rw [hcp, Equiv.apply_symm_apply]
    have hHval : (sectionSpaceHomEquiv (SSet.opFunctor.map X.hom) (SSet.opFunctor.map X.hom) Δ[1] hMapOp).val =
        H.h := Equiv.apply_symm_apply (sectionSpaceHomEquiv (F.obj X).hom (F.obj X).hom Δ[1]) ⟨H.h, hH⟩ |> congrArg Subtype.val
    rw [hHval]
    have hδ : SSet.opFunctor.obj X.left ◁ stdSimplex.δ (0 : Fin 2) =
        fst (SSet.opFunctor.obj X.left) Δ[0] ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [hδ, Category.assoc, H.h₁]
    change fst _ _ ≫ 𝟙 _ = fst _ _ ≫ 𝟙 _
    rfl
  let eFwd : Edge v_id v_ir :=
    Edge.mk (SSet.opObjEquiv eOp)
      (by
        rw [SSet.op_δ] at heOp_0
        exact opObjEquiv.symm.injective heOp_0)
      (by
        rw [SSet.op_δ] at heOp_1
        exact opObjEquiv.symm.injective heOp_1)
  let eBack : Edge v_ir v_id := kanEdgeReverse eFwd
  let Kpair := sectionSpaceHomEquiv X.hom X.hom Δ[1] (SSet.yonedaEquiv.symm eBack.edge)
  have hK₀ : SSet.ι₀ ≫ Kpair.val = (fac.i ≫ r₁).left := by
    have h1 : (sectionSpaceHomEquiv X.hom X.hom Δ[0]
        (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eBack.edge)).val =
        (X.left ◁ stdSimplex.δ (1 : Fin 2)) ≫ Kpair.val :=
      sectionSpaceHomEquiv_comp_parameter X.hom X.hom (SSet.yonedaEquiv.symm eBack.edge)
        (stdSimplex.δ (1 : Fin 2))
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, eBack.src_eq,
      Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h1
    have hδ : SSet.ι₀ = lift (𝟙 X.left) (stdSimplex.isTerminalObj₀.from _) ≫
        X.left ◁ stdSimplex.δ (1 : Fin 2) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hδ, Category.assoc, ← h1, CartesianMonoidalCategory.lift_fst_assoc]
    exact Category.id_comp _
  have hK₁ : SSet.ι₁ ≫ Kpair.val = 𝟙 X.left := by
    have h1 : (sectionSpaceHomEquiv X.hom X.hom Δ[0]
        (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eBack.edge)).val =
        (X.left ◁ stdSimplex.δ (0 : Fin 2)) ≫ Kpair.val :=
      sectionSpaceHomEquiv_comp_parameter X.hom X.hom (SSet.yonedaEquiv.symm eBack.edge)
        (stdSimplex.δ (0 : Fin 2))
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, eBack.tgt_eq,
      Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h1
    have hδ : SSet.ι₁ = lift (𝟙 X.left) (stdSimplex.isTerminalObj₀.from _) ≫
        X.left ◁ stdSimplex.δ (0 : Fin 2) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [hδ, Category.assoc, ← h1, CartesianMonoidalCategory.lift_fst_assoc]
    exact Category.id_comp _
  let j₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  have hj₀ : leftAnodyneExtensions j₀ := by
    have heq : SSet.ι₀ ≫ snd (Δ[0] : SSet.{u}) Δ[1] = j₀ :=
      (SSet.ι₀_snd Δ[0]).trans stdSimplex.δ_one_eq_const.symm
    have : IsIso (snd (Δ[0] : SSet.{u}) Δ[1]) :=
      ⟨lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
        by apply CartesianMonoidalCategory.hom_ext
           · exact stdSimplex.isTerminalObj₀.hom_ext _ _
           · simp,
        by simp⟩
    intro _ _ q hq
    rw [← heq]
    have : HasLiftingProperty (SSet.ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) q :=
      leftAnodyneExtensions_initialCylinderEndpoint Δ[0] q hq
    infer_instance
  have : Mono fac.i.left := hi_mono
  let sqPP := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) fac.i.left j₀
  have hpp_la : leftAnodyneExtensions sqPP.ι :=
    leftAnodyneExtensions_cartesianPushoutProduct hj₀ sqPP
  have hLift : HasLiftingProperty sqPP.ι X.hom := hpp_la X.hom hX
  let top : sqPP.pt ⟶ X.left := sqPP.isPushout.desc (fst _ _ ≫ r₁.left) Kpair.val (by
    have hδ : X.left ◁ j₀ = fst X.left Δ[0] ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [j₀]
      · simp [j₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
    change (fac.i.left ▷ Δ[0]) ≫ fst _ _ ≫ r₁.left = (X.left ◁ j₀) ≫ Kpair.val
    rw [hδ, Category.assoc, hK₀, CartesianMonoidalCategory.whiskerRight_fst_assoc]; rfl)
  let bot : fac.Z.left ⊗ Δ[1] ⟶ S := fst _ _ ≫ fac.Z.hom
  have hsq : CommSq top sqPP.ι X.hom bot := ⟨by
    apply sqPP.isPushout.hom_ext
    · rw [← Category.assoc, sqPP.isPushout.inl_desc, Category.assoc, Over.w,
        ← Category.assoc, Functor.PushoutObjObj.inl_ι]
      exact (CartesianMonoidalCategory.whiskerLeft_fst_assoc fac.Z.left j₀ fac.Z.hom).symm
    · rw [← Category.assoc, sqPP.isPushout.inr_desc, Kpair.property,
        ← Category.assoc, Functor.PushoutObjObj.inr_ι]
      change fst X.left Δ[1] ≫ X.hom = (fac.i.left ▷ Δ[1]) ≫ fst fac.Z.left Δ[1] ≫ fac.Z.hom
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, Over.w]⟩
  obtain ⟨L⟩ := (hLift.sq_hasLift hsq).exists_lift
  let r : fac.Z ⟶ X := Over.homMk (SSet.ι₁ ≫ L.l) (by
    rw [Category.assoc, L.fac_right, SSet.ι₁_fst_assoc])
  have hr_retract : fac.i ≫ r = 𝟙 X := by
    apply Over.OverMorphism.ext
    change fac.i.left ≫ SSet.ι₁ ≫ L.l = 𝟙 X.left
    rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc]
    have h2 : fac.i.left ▷ Δ[1] ≫ L.l = Kpair.val := by
      have := congrArg (sqPP.inr ≫ ·) L.fac_left
      rwa [Functor.PushoutObjObj.inr_ι_assoc, sqPP.isPushout.inr_desc] at this
    rw [h2, hK₁]
  have hret : RetractArrow tX fac.p :=
    { i := Arrow.homMk fac.i (𝟙 _) (by rw [Category.comp_id]; exact fac.fac)
      r := Arrow.homMk r (𝟙 _) (by
        rw [Category.comp_id]
        apply Over.OverMorphism.ext
        exact (Over.w r).trans (Over.w fac.p).symm)
      retract := by
        apply Arrow.hom_ext
        · exact hr_retract
        · exact Category.id_comp _ }
  rw [← hF] at hp_fib ⊢
  exact (fibrations (Over S)).of_retract hret hp_fib

private theorem sectionSpaceHomEquiv_comp_restriction_eqToHom {E S A B T : SSet.{u}}
    (q : E ⟶ S) (f : A ⟶ B) {a : A ⟶ S} {b : B ⟶ S} (hw : f ≫ b = a)
    (u : T ⟶ sectionSpace q b) :
    (sectionSpaceHomEquiv q a T
      (u ≫ sectionSpaceRestriction f q b ≫ eqToHom (congrArg (sectionSpace q) hw))).val =
      (f ▷ T) ≫ (sectionSpaceHomEquiv q b T u).val := by
  subst hw
  simp only [eqToHom_refl, Category.comp_id]
  exact sectionSpaceHomEquiv_comp_restriction q b f u

set_option backward.isDefEq.respectTransparency false in
/-- Restricting sections of a left fibration along a covariant trivial cofibration (monomorphism
that is a covariant equivalence) is a trivial Kan fibration. -/
theorem rlp_monomorphisms_sectionSpaceRestriction_of_covariant {S : SSet.{u}}
    {A B : Over S} (f : A ⟶ B) (hf_mono : Mono f.left) (hf_cov : covariantHEquivalences S f)
    {E : SSet.{u}} (q : E ⟶ S) (hq : leftFibrations q) :
    (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction f.left q B.hom ≫
      eqToHom (congrArg (sectionSpace q) f.w)) := by
  obtain ⟨M, hC, hW, hF, _, _, _, _, hPP⟩ := exists_covariantSimplicialModelCategory S
  let _ := M
  let qOver : Over S := Over.mk q
  have hqFib : covariantHFibrations S (Over.homMk q (Category.comp_id q) : qOver ⟶ Over.mk (𝟙 S)) :=
    covariantHFibrations_terminal_of_leftFibrations qOver hq
  intro K L j hj
  have hjm : Mono j := hj
  have hfc : cofibrations (Over S) f := hC ▸ (covariantCofibrations_iff f).2 hf_mono
  have hft : trivialCofibrations (Over S) f := ⟨hfc, hW ▸ hf_cov⟩
  have hpp_triv : trivialCofibrations (Over S) (sliceSimplicialPushoutProduct f j) :=
    (hPP f j hfc hjm).2 (.inl hft)
  have hLift : HasLiftingProperty (sliceSimplicialPushoutProduct f j)
      (Over.homMk q (Category.comp_id q) : qOver ⟶ Over.mk (𝟙 S)) :=
    (covariantHFibrations_iff _).1 hqFib _ (hC ▸ hpp_triv.1) (hW ▸ hpp_triv.2)
  refine ⟨fun {u v} sq ↦ ?_⟩
  let uVal := sectionSpaceHomEquiv q B.hom K u
  let vVal := sectionSpaceHomEquiv q A.hom L v
  have hvVal : vVal.val ≫ q = fst A.left L ≫ A.hom := vVal.property
  have huVal : uVal.val ≫ q = fst B.left K ≫ B.hom := uVal.property
  have hagree : (f.left ▷ K) ≫ uVal.val = (A.left ◁ j) ≫ vVal.val := by
    have h1 := congrArg (fun a : K ⟶ sectionSpace q A.hom ↦ (sectionSpaceHomEquiv q A.hom K a).val) sq.w
    rw [sectionSpaceHomEquiv_comp_restriction_eqToHom q f.left f.w u,
      sectionSpaceHomEquiv_comp_parameter q A.hom v j] at h1
    exact h1
  let topMap : (sliceTensorPushoutSquare f j).pt ⟶ E :=
    (sliceTensorPushoutSquare f j).isPushout.desc uVal.val vVal.val hagree
  let topOver : sliceSimplicialPushoutProductSource f j ⟶ qOver :=
    Over.homMk topMap (by
      apply (sliceTensorPushoutSquare f j).isPushout.hom_ext
      · rw [← Category.assoc, (sliceTensorPushoutSquare f j).isPushout.inl_desc]
        change uVal.val ≫ q = (sliceTensorPushoutSquare f j).inl ≫
          (sliceTensorPushoutSquare f j).ι ≫ fst B.left L ≫ B.hom
        rw [huVal, ← Category.assoc, Functor.PushoutObjObj.inl_ι]
        exact (CartesianMonoidalCategory.whiskerLeft_fst_assoc B.left j B.hom).symm
      · rw [← Category.assoc, (sliceTensorPushoutSquare f j).isPushout.inr_desc]
        change vVal.val ≫ q = (sliceTensorPushoutSquare f j).inr ≫
          (sliceTensorPushoutSquare f j).ι ≫ fst B.left L ≫ B.hom
        rw [hvVal, ← Category.assoc, Functor.PushoutObjObj.inr_ι]
        change fst A.left L ≫ A.hom = (f.left ▷ L) ≫ fst B.left L ≫ B.hom
        rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, Over.w])
  let botOver : (sliceSimplicialTensor S L).obj B ⟶ Over.mk (𝟙 S) :=
    Over.homMk (fst B.left L ≫ B.hom) (Category.comp_id _)
  have hsqOver : CommSq topOver (sliceSimplicialPushoutProduct f j)
      (Over.homMk q (Category.comp_id q) : qOver ⟶ Over.mk (𝟙 S)) botOver := ⟨by
    apply Over.OverMorphism.ext
    exact Over.w topOver⟩
  obtain ⟨lOver⟩ := (hLift.sq_hasLift hsqOver).exists_lift
  let l : L ⟶ sectionSpace q B.hom :=
    (sectionSpaceHomEquiv q B.hom L).symm ⟨lOver.l.left, by
      have hw := congrArg Over.Hom.left lOver.fac_right
      simpa only [Over.comp_left, Over.homMk_left, botOver] using hw⟩
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply (sectionSpaceHomEquiv q B.hom K).injective; apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    have h1 := congrArg (fun m ↦ (sliceTensorPushoutSquare f j).inl ≫ m.left) lOver.fac_left
    simp only [sliceSimplicialPushoutProduct, Over.comp_left, Over.homMk_left, topOver, topMap,
      Functor.PushoutObjObj.inl_ι_assoc, (sliceTensorPushoutSquare f j).isPushout.inl_desc] at h1
    exact h1
  · apply (sectionSpaceHomEquiv q A.hom L).injective; apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_restriction_eqToHom q f.left f.w l, Equiv.apply_symm_apply]
    have h2 := congrArg (fun m ↦ (sliceTensorPushoutSquare f j).inr ≫ m.left) lOver.fac_left
    simp only [sliceSimplicialPushoutProduct, Over.comp_left, Over.homMk_left, topOver, topMap,
      Functor.PushoutObjObj.inr_ι_assoc, (sliceTensorPushoutSquare f j).isPushout.inr_desc] at h2
    exact h2

/-- A morphism `f : A ⟶ B` in `Over (nerve C)` whose pullback to every slice `nerve (Over c)` is a
geometric weak equivalence is a covariant equivalence over `nerve C`. -/
theorem covariantHEquivalences_of_over_nerve_slice_fibres {C : Type u} [SmallCategory C]
    {A B : Over (nerve C)} (f : A ⟶ B)
    (hf : ∀ c : C, simplicialGeometricWeakEquivalences
      ((Over.pullback (nerveMap (Over.forget c))).map f).left) :
    covariantHEquivalences (nerve C) f := by
  obtain ⟨M, hC, hW, _, hQ, _, _⟩ := exists_relativeNerveQuillenEquivalence C
  let _ := M
  let _ := projectiveKanQuillenModelCategory C
  have hcrit := relativeNerveQuillenCriterion hW hQ
  have hCof : ∀ X : Over (nerve C), IsCofibrant X := fun X ↦ by
    rw [isCofibrant_iff, cofibration_iff, hC, covariantCofibrations_iff]
    exact (initialIsInitial.isInitialObj (Over.forget (nerve C))).mono_from _
  have hA_cof : IsCofibrant A := hCof A
  have hB_cof : IsCofibrant B := hCof B
  have hL_weq : WeakEquivalence (leftAdjointFunctor.map f) := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro c
    have hnat := leftAdjointValueIso_naturality f c
    rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ (leftAdjointValueIso B c).hom,
      hnat, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    exact hf c
  let fac := factorizationData (trivialCofibrations (C ⥤ SSet.{u})) (fibrations (C ⥤ SSet.{u}))
    (terminal.from (leftAdjointFunctor.obj B))
  have hF_fib : IsFibrant fac.Z := by
    rw [isFibrant_iff, fibration_iff]
    have hterm : terminal.from fac.Z = fac.p := terminalIsTerminal.hom_ext _ _
    rw [hterm]
    exact fac.hp
  have hj_weq : WeakEquivalence fac.i := (weakEquivalence_iff _).2 fac.hi.2
  have hgB : WeakEquivalence ((RelativeNerve.adjunction.homEquiv B fac.Z) fac.i) :=
    (hcrit B fac.Z ((RelativeNerve.adjunction.homEquiv B fac.Z) fac.i)).2
      (by rwa [Equiv.symm_apply_apply])
  have hgA : WeakEquivalence (f ≫ (RelativeNerve.adjunction.homEquiv B fac.Z) fac.i) :=
    (hcrit A fac.Z (f ≫ (RelativeNerve.adjunction.homEquiv B fac.Z) fac.i)).2 (by
      rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
      infer_instance)
  have hf_weq : WeakEquivalence f :=
    weakEquivalence_of_postcomp_of_fac (f := f)
      (g := (RelativeNerve.adjunction.homEquiv B fac.Z) fac.i) rfl
  exact hW ▸ (weakEquivalence_iff f).1 hf_weq

end CovariantFibrancy

/-! ### Section 2: Generalized prism-lifting transport and naturality up to homotopy -/

section PrismTransport

/-- Uniqueness up to simplicial homotopy of prism lifts along a left fibration with the same
initial face. -/
private theorem homotopic_of_same_prismLift {E S K T : SSet.{u}} (p : E ⟶ S) (hp : leftFibrations p)
    (g : K ⟶ S) (h : (K ⊗ T) ⊗ Δ[1] ⟶ S) (hh₁ : SSet.ι₁ ≫ h = fst K T ≫ g)
    (L₁ L₂ : (K ⊗ T) ⊗ Δ[1] ⟶ E) (hL₁ : L₁ ≫ p = h) (hL₂ : L₂ ≫ p = h)
    (hinit : SSet.ι₀ ≫ L₁ = SSet.ι₀ ≫ L₂) :
    let s₁ : T ⟶ sectionSpace p g :=
      (sectionSpaceHomEquiv p g T).symm ⟨SSet.ι₁ ≫ L₁, by rw [Category.assoc, hL₁, hh₁]⟩
    let s₂ : T ⟶ sectionSpace p g :=
      (sectionSpaceHomEquiv p g T).symm ⟨SSet.ι₁ ≫ L₂, by rw [Category.assoc, hL₂, hh₁]⟩
    Nonempty (SSet.Homotopy s₁ s₂) := by
  intro s₁ s₂
  have hpKT : leftFibrations ((ihom (K ⊗ T)).map p) := leftFibrations_ihom_map (K ⊗ T) hp
  let l₁ : (Δ[1] : SSet.{u}) ⟶ (ihom (K ⊗ T)).obj E := curry L₁
  let l₂ : (Δ[1] : SSet.{u}) ⟶ (ihom (K ⊗ T)).obj E := curry L₂
  have hagree : stdSimplex.δ (1 : Fin 2) ≫ l₁ = stdSimplex.δ (1 : Fin 2) ≫ l₂ := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
    have hδ : (K ⊗ T) ◁ stdSimplex.δ (1 : Fin 2) = fst (K ⊗ T) Δ[0] ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, SSet.ι₀_fst, Category.comp_id, CartesianMonoidalCategory.whiskerLeft_fst]
      · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hδ, Category.assoc, Category.assoc, hinit]
  let hornMap : (Λ[2, (0 : Fin 3)] : SSet.{u}) ⟶ (ihom (K ⊗ T)).obj E :=
    SSet.horn₂₀.isPushout.desc l₁ l₂ hagree
  let base : (Δ[2] : SSet.{u}) ⟶ (ihom (K ⊗ T)).obj S :=
    stdSimplex.σ (1 : Fin 2) ≫ curry h
  have hsq : CommSq hornMap (SSet.horn 2 (0 : Fin 3)).ι ((ihom (K ⊗ T)).map p) base := ⟨by
    apply SSet.horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₀.isPushout.inl_desc,
        ← Category.assoc, SSet.horn.ι_ι]
      have hds : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 Δ[1] :=
        stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))
      rw [show stdSimplex.δ (2 : Fin 3) ≫ base = curry h from by
        dsimp only [base]; rw [← Category.assoc, hds, Category.id_comp]]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, uncurry_curry, hL₁]
    · rw [← Category.assoc, SSet.horn₂₀.isPushout.inr_desc,
        ← Category.assoc, SSet.horn.ι_ι]
      have hds : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 Δ[1] :=
        stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))
      rw [show stdSimplex.δ (1 : Fin 3) ≫ base = curry h from by
        dsimp only [base]; rw [← Category.assoc, hds, Category.id_comp]]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, uncurry_curry, hL₂]⟩
  have hLift : HasLiftingProperty (SSet.horn 2 (0 : Fin 3)).ι ((ihom (K ⊗ T)).map p) :=
    hpKT _ (leftHornInclusions.intro (0 : Fin 3) (by decide))
  obtain ⟨F⟩ := (hLift.sq_hasLift hsq).exists_lift
  let edge12 : (Δ[1] : SSet.{u}) ⟶ (ihom (K ⊗ T)).obj E := stdSimplex.δ (0 : Fin 3) ≫ F.l
  have h12_proj : uncurry edge12 ≫ p = fst (K ⊗ T) Δ[1] ≫ fst K T ≫ g := by
    rw [← uncurry_natural_right, Category.assoc, F.fac_right]
    have hds : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2) := by
      have h0 : (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) : ⦋1⦌ ⟶ ⦋1⦌) =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
        ext i; fin_cases i <;> rfl
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = _
      rw [← stdSimplex.map_comp, h0, stdSimplex.map_comp]
      exact congrArg (· ≫ stdSimplex.δ (0 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [show stdSimplex.δ (0 : Fin 3) ≫ base =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2) ≫ curry h from by
      dsimp only [base]; rw [← Category.assoc, hds, Category.assoc]]
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry]
    have hδ : (K ⊗ T) ◁ stdSimplex.δ (0 : Fin 2) = fst (K ⊗ T) Δ[0] ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, SSet.ι₁_fst, Category.comp_id, CartesianMonoidalCategory.whiskerLeft_fst]
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [hδ, Category.assoc, hh₁, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  have h12_0 : SSet.ι₀ ≫ uncurry edge12 = SSet.ι₁ ≫ L₁ := by
    have hface : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
      (stdSimplex.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)).symm
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ F.l = l₁ := by
      have hEq := congrArg (SSet.horn₂₀.ι₀₁ ≫ ·) F.fac_left
      rw [← Category.assoc, SSet.horn.ι_ι, SSet.horn₂₀.isPushout.inl_desc] at hEq
      exact hEq
    have hδ : SSet.ι₀ = lift (𝟙 (K ⊗ T)) (stdSimplex.isTerminalObj₀.from _) ≫
        (K ⊗ T) ◁ stdSimplex.δ (1 : Fin 2) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst, SSet.ι₀_fst]
      · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hδ, Category.assoc, ← uncurry_natural_left, ← Category.assoc, hface, Category.assoc, h2,
      uncurry_natural_left, uncurry_curry]
    have hδ0 : lift (𝟙 (K ⊗ T)) (stdSimplex.isTerminalObj₀.from _) ≫
        (K ⊗ T) ◁ stdSimplex.δ (0 : Fin 2) = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst, SSet.ι₁_fst]
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [← Category.assoc, hδ0]
  have h12_1 : SSet.ι₁ ≫ uncurry edge12 = SSet.ι₁ ≫ L₂ := by
    have hface : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
      (stdSimplex.δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide)).symm
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ F.l = l₂ := by
      have hEq := congrArg (SSet.horn₂₀.ι₀₂ ≫ ·) F.fac_left
      rw [← Category.assoc, SSet.horn.ι_ι, SSet.horn₂₀.isPushout.inr_desc] at hEq
      exact hEq
    have hδ : SSet.ι₁ = lift (𝟙 (K ⊗ T)) (stdSimplex.isTerminalObj₀.from _) ≫
        (K ⊗ T) ◁ stdSimplex.δ (0 : Fin 2) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst, SSet.ι₁_fst]
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [hδ, Category.assoc, ← uncurry_natural_left, ← Category.assoc, hface, Category.assoc, h1,
      uncurry_natural_left, uncurry_curry]
    rw [← Category.assoc, ← hδ]
  -- Transpose `(α_ K T Δ[1]).inv ≫ uncurry edge12 : K ⊗ (T ⊗ Δ[1]) ⟶ E` into `T ⊗ Δ[1] ⟶ sectionSpace p g`!
  let Hmap : T ⊗ Δ[1] ⟶ sectionSpace p g :=
    (sectionSpaceHomEquiv p g (T ⊗ Δ[1])).symm
      ⟨(α_ K T Δ[1]).inv ≫ uncurry edge12, by
        rw [Category.assoc, h12_proj, ← Category.assoc, ← Category.assoc]
        congr 1⟩
  refine ⟨simplicialHomotopyOfCylinder Hmap ?_ ?_⟩
  · apply (sectionSpaceHomEquiv p g T).injective; apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hα : (K ◁ SSet.ι₀) ≫ (α_ K T Δ[1]).inv = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp
    rw [← Category.assoc, hα, h12_0]
  · apply (sectionSpaceHomEquiv p g T).injective; apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hα : (K ◁ SSet.ι₁) ≫ (α_ K T Δ[1]).inv = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp
    rw [← Category.assoc, hα, h12_1]

variable {S : SSet.{u + 1}}

/-- The total space classified by a family of diagrams `b : K ⟶ (ihom S).obj spaces.{u}`. -/
abbrev classifiedFamilyTotal {K : SSet.{u + 1}} (b : K ⟶ (ihom S).obj spaces.{u}) : SSet.{u + 1} :=
  pullback pointedSpacesProjection.{u} (uncurry b)

/-- The projection `classifiedFamilyTotal b ⟶ S` to the indexing shape. -/
abbrev classifiedFamilyBaseProj {K : SSet.{u + 1}} (b : K ⟶ (ihom S).obj spaces.{u}) :
    classifiedFamilyTotal b ⟶ S :=
  pullback.snd pointedSpacesProjection.{u} (uncurry b) ≫ fst S K

/-- Induced map on classified total spaces along a reindexing `i : K' ⟶ K`. -/
def classifiedFamilyRestrict {K' K : SSet.{u + 1}} (i : K' ⟶ K)
    (b : K ⟶ (ihom S).obj spaces.{u}) :
    classifiedFamilyTotal (i ≫ b) ⟶ classifiedFamilyTotal b :=
  pullback.lift
    (pullback.fst pointedSpacesProjection.{u} (uncurry (i ≫ b)))
    (pullback.snd pointedSpacesProjection.{u} (uncurry (i ≫ b)) ≫ (S ◁ i)) (by
      rw [Category.assoc, ← uncurry_natural_left, pullback.condition])

@[reassoc]
theorem classifiedFamilyRestrict_baseProj {K' K : SSet.{u + 1}} (i : K' ⟶ K)
    (b : K ⟶ (ihom S).obj spaces.{u}) :
    classifiedFamilyRestrict i b ≫ classifiedFamilyBaseProj b =
      classifiedFamilyBaseProj (i ≫ b) := by
  rw [classifiedFamilyRestrict, classifiedFamilyBaseProj, pullback.lift_snd_assoc,
    Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]

/-- The fat section space `sectionSpace (fatOvercategoryProjection (const G)) b` of cones from `b`
to `G` in `(ihom S).obj spaces.{u}`. -/
abbrev diagramFatSections {K : SSet.{u + 1}} (b : K ⟶ (ihom S).obj spaces.{u})
    (G : S ⟶ spaces.{u}) : SSet.{u + 1} :=
  sectionSpace (fatOvercategoryProjection
    (SSet.const (functionSpaceVertexEquiv S spaces.{u} G) : Δ[0] ⟶ (ihom S).obj spaces.{u})) b

/-- The universal prism `(classifiedFamilyTotal b ⊗ T) ⊗ Δ[1] ⟶ spaces.{u}` attached to a
`T`-parameterized family `f : T ⟶ diagramFatSections b G`. -/
def diagramFatSectionPrism {K T : SSet.{u + 1}} (b : K ⟶ (ihom S).obj spaces.{u})
    (G : S ⟶ spaces.{u}) (f : T ⟶ diagramFatSections b G) :
    (classifiedFamilyTotal b ⊗ T) ⊗ Δ[1] ⟶ spaces.{u} :=
  let cyl : (K ⊗ T) ⊗ Δ[1] ⟶ (ihom S).obj spaces.{u} :=
    (insertPoint (K ⊗ T) ▷ Δ[1]) ≫ fatJoinCylinder (K ⊗ T) Δ[0] ≫
      (fatPointSectionTests b (functionSpaceVertexEquiv S spaces.{u} G) T f).val
  let uCyl : (S ⊗ (K ⊗ T)) ⊗ Δ[1] ⟶ spaces.{u} :=
    (α_ S (K ⊗ T) Δ[1]).hom ≫ uncurry cyl
  ((((pullback.snd pointedSpacesProjection.{u} (uncurry b) ▷ T) ≫
    (α_ S K T).hom) ▷ Δ[1]) ≫ uCyl)

private theorem diagramFatSectionPrism_zero {K T : SSet.{u + 1}} (b : K ⟶ (ihom S).obj spaces.{u})
    (G : S ⟶ spaces.{u}) (f : T ⟶ diagramFatSections b G) :
    SSet.ι₀ ≫ diagramFatSectionPrism b G f =
      fst (classifiedFamilyTotal b) T ≫ pullback.fst pointedSpacesProjection.{u} (uncurry b) ≫
        pointedSpacesProjection.{u} := by
  dsimp only [diagramFatSectionPrism]
  rw [SSet.ι₀_comp_assoc,
    reassoc_of% (show SSet.ι₀ ≫ (α_ S (K ⊗ T) Δ[1]).hom = S ◁ SSet.ι₀ from by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp)]
  rw [← uncurry_natural_left, SSet.ι₀_comp_assoc, ι₀_fatJoinCylinder_assoc,
    (fatPointSectionTests b (functionSpaceVertexEquiv S spaces.{u} G) T f).property.1,
    ← Category.assoc, insertPoint_comp_fst, Category.id_comp, uncurry_natural_left,
    ← Category.assoc, ← Category.assoc,
    show ((pullback.snd pointedSpacesProjection.{u} (uncurry b) ▷ T) ≫ (α_ S K T).hom) ≫
        (S ◁ fst K T) = fst (classifiedFamilyTotal b) T ≫ pullback.snd _ _ from by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp]
  rw [Category.assoc, Category.assoc, pullback.condition]

private theorem diagramFatSectionPrism_one {K T : SSet.{u + 1}} (b : K ⟶ (ihom S).obj spaces.{u})
    (G : S ⟶ spaces.{u}) (f : T ⟶ diagramFatSections b G) :
    SSet.ι₁ ≫ diagramFatSectionPrism b G f =
      fst (classifiedFamilyTotal b) T ≫ classifiedFamilyBaseProj b ≫ G := by
  dsimp only [diagramFatSectionPrism]
  rw [SSet.ι₁_comp_assoc,
    reassoc_of% (show SSet.ι₁ ≫ (α_ S (K ⊗ T) Δ[1]).hom = S ◁ SSet.ι₁ from by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp)]
  rw [← uncurry_natural_left, SSet.ι₁_comp_assoc, ι₁_fatJoinCylinder_assoc,
    (fatPointSectionTests b (functionSpaceVertexEquiv S spaces.{u} G) T f).property.2,
    SSet.comp_const, SSet.comp_const,
    show uncurry (SSet.const (functionSpaceVertexEquiv S spaces.{u} G) :
        K ⊗ T ⟶ (ihom S).obj spaces.{u}) = fst S (K ⊗ T) ≫ G from by
      simpa only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
        uncurry_functionSpaceDiagramPoint G (K ⊗ T)]
  simp only [classifiedFamilyBaseProj, Category.assoc,
    CartesianMonoidalCategory.associator_hom_fst_assoc,
    CartesianMonoidalCategory.whiskerRight_fst_assoc]

private theorem diagramFatSectionPrism_parameter {K T' T : SSet.{u + 1}}
    (b : K ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u})
    (f : T ⟶ diagramFatSections b G) (k : T' ⟶ T) :
    ((classifiedFamilyTotal b ◁ k) ▷ Δ[1]) ≫ diagramFatSectionPrism b G f =
      diagramFatSectionPrism b G (k ≫ f) := by
  dsimp only [diagramFatSectionPrism]
  have htest : (fatPointSectionTests b (functionSpaceVertexEquiv S spaces.{u} G) T' (k ≫ f)).val =
      fatJoin.map (K ◁ k) (𝟙 Δ[0]) ≫
        (fatPointSectionTests b (functionSpaceVertexEquiv S spaces.{u} G) T f).val := by
    simp only [fatPointSectionTests, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
      sectionSpaceHomEquiv_comp_parameter]
    exact fatOvercategoryHomEquiv_naturality _ (K ◁ k) _
  let rhs : (K ⊗ T) ⊗ Δ[1] ⟶ (ihom S).obj spaces.{u} :=
    (insertPoint (K ⊗ T) ▷ Δ[1]) ≫ fatJoinCylinder (K ⊗ T) Δ[0] ≫
      (fatPointSectionTests b (functionSpaceVertexEquiv S spaces.{u} G) T f).val
  have hcyl : (insertPoint (K ⊗ T') ▷ Δ[1]) ≫ fatJoinCylinder (K ⊗ T') Δ[0] ≫
        (fatPointSectionTests b (functionSpaceVertexEquiv S spaces.{u} G) T' (k ≫ f)).val =
      ((K ◁ k) ▷ Δ[1]) ≫ rhs := by
    dsimp only [rhs]
    rw [htest, fatJoin.cylinder_map_assoc, ← comp_whiskerRight_assoc,
      show insertPoint (K ⊗ T') ≫ ((K ◁ k) ⊗ₘ 𝟙 Δ[0]) = (K ◁ k) ≫ insertPoint (K ⊗ T) from by
        rw [tensorHom_id]; exact insertPoint_naturality (K ◁ k),
      comp_whiskerRight_assoc]
  rw [hcyl, show uncurry (((K ◁ k) ▷ Δ[1]) ≫ rhs) =
      (S ◁ ((K ◁ k) ▷ Δ[1])) ≫ uncurry rhs from uncurry_natural_left _ _]
  change ((classifiedFamilyTotal b ◁ k) ▷ Δ[1]) ≫
      (((pullback.snd _ _ ▷ T) ≫ (α_ S K T).hom) ▷ Δ[1]) ≫
      (α_ S (K ⊗ T) Δ[1]).hom ≫ uncurry rhs =
    (((pullback.snd _ _ ▷ T') ≫ (α_ S K T').hom) ▷ Δ[1]) ≫
      (α_ S (K ⊗ T') Δ[1]).hom ≫ (S ◁ ((K ◁ k) ▷ Δ[1])) ≫ uncurry rhs
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ uncurry rhs) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp

private theorem diagramFatSectionPrism_restrict {K' K T : SSet.{u + 1}} (i : K' ⟶ K)
    (b : K ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u}) (f : T ⟶ diagramFatSections b G) :
    ((classifiedFamilyRestrict i b ▷ T) ▷ Δ[1]) ≫ diagramFatSectionPrism b G f =
      diagramFatSectionPrism (i ≫ b) G (f ≫ sectionSpaceRestriction i _ b) := by
  dsimp only [diagramFatSectionPrism]
  have htest : (fatPointSectionTests (i ≫ b) (functionSpaceVertexEquiv S spaces.{u} G) T
      (f ≫ sectionSpaceRestriction i _ b)).val =
      fatJoin.map (i ▷ T) (𝟙 Δ[0]) ≫
        (fatPointSectionTests b (functionSpaceVertexEquiv S spaces.{u} G) T f).val := by
    simp only [fatPointSectionTests, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
      sectionSpaceHomEquiv_comp_restriction]
    exact fatOvercategoryHomEquiv_naturality _ (i ▷ T) _
  let rhs : (K ⊗ T) ⊗ Δ[1] ⟶ (ihom S).obj spaces.{u} :=
    (insertPoint (K ⊗ T) ▷ Δ[1]) ≫ fatJoinCylinder (K ⊗ T) Δ[0] ≫
      (fatPointSectionTests b (functionSpaceVertexEquiv S spaces.{u} G) T f).val
  have hcyl : (insertPoint (K' ⊗ T) ▷ Δ[1]) ≫ fatJoinCylinder (K' ⊗ T) Δ[0] ≫
        (fatPointSectionTests (i ≫ b) (functionSpaceVertexEquiv S spaces.{u} G) T
          (f ≫ sectionSpaceRestriction i _ b)).val =
      ((i ▷ T) ▷ Δ[1]) ≫ rhs := by
    dsimp only [rhs]
    rw [htest, fatJoin.cylinder_map_assoc, ← comp_whiskerRight_assoc,
      show insertPoint (K' ⊗ T) ≫ ((i ▷ T) ⊗ₘ 𝟙 Δ[0]) = (i ▷ T) ≫ insertPoint (K ⊗ T) from by
        rw [tensorHom_id]; exact insertPoint_naturality (i ▷ T),
      comp_whiskerRight_assoc]
  rw [hcyl, show uncurry (((i ▷ T) ▷ Δ[1]) ≫ rhs) =
      (S ◁ ((i ▷ T) ▷ Δ[1])) ≫ uncurry rhs from uncurry_natural_left _ _]
  change ((classifiedFamilyRestrict i b ▷ T) ▷ Δ[1]) ≫
      (((pullback.snd _ _ ▷ T) ≫ (α_ S K T).hom) ▷ Δ[1]) ≫
      (α_ S (K ⊗ T) Δ[1]).hom ≫ uncurry rhs =
    (((pullback.snd _ _ ▷ T) ≫ (α_ S K' T).hom) ▷ Δ[1]) ≫
      (α_ S (K' ⊗ T) Δ[1]).hom ≫ (S ◁ ((i ▷ T) ▷ Δ[1])) ≫ uncurry rhs
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ uncurry rhs) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp [classifiedFamilyRestrict]
  · apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [classifiedFamilyRestrict]
      · simp
    · simp

private theorem exists_diagramFatSectionPrismLift {K : SSet.{u + 1}}
    (b : K ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u}) :
    ∃ L : (classifiedFamilyTotal b ⊗ diagramFatSections b G) ⊗ Δ[1] ⟶
        simplicialUndercategory onePointSpaceVertex.{u},
      SSet.ι₀ ≫ L = fst _ _ ≫ pullback.fst pointedSpacesProjection.{u} (uncurry b) ∧
      L ≫ pointedSpacesProjection.{u} = diagramFatSectionPrism b G (𝟙 _) := by
  have hp := leftFibrations_ihom_map (classifiedFamilyTotal b ⊗ diagramFatSections b G)
    leftFibrations_pointedSpacesProjection.{u}
  let j₀ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  have hj₀ : leftAnodyneExtensions j₀ := by
    have heq : SSet.ι₀ ≫ snd (Δ[0] : SSet.{u + 1}) Δ[1] = j₀ :=
      (SSet.ι₀_snd Δ[0]).trans stdSimplex.δ_one_eq_const.symm
    have : IsIso (snd (Δ[0] : SSet.{u + 1}) Δ[1]) :=
      ⟨lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
        by apply CartesianMonoidalCategory.hom_ext
           · exact stdSimplex.isTerminalObj₀.hom_ext _ _
           · simp,
        by simp⟩
    intro _ _ q hq
    rw [← heq]
    have : HasLiftingProperty (SSet.ι₀ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1]) q :=
      leftAnodyneExtensions_initialCylinderEndpoint Δ[0] q hq
    infer_instance
  let initMap : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (classifiedFamilyTotal b ⊗ diagramFatSections b G)).obj _ :=
    curry (fst _ _ ≫ fst _ _ ≫ pullback.fst pointedSpacesProjection.{u} (uncurry b))
  have hsq : CommSq initMap j₀ ((ihom _).map pointedSpacesProjection.{u})
      (curry (diagramFatSectionPrism b G (𝟙 _))) := ⟨by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry]
    have hδ : (classifiedFamilyTotal b ⊗ diagramFatSections b G) ◁ j₀ =
        fst _ Δ[0] ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, SSet.ι₀_fst, Category.comp_id, CartesianMonoidalCategory.whiskerLeft_fst]
      · simp [j₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hδ]
    conv_rhs => rw [Category.assoc, diagramFatSectionPrism_zero]
    simp only [Category.assoc]⟩
  obtain ⟨F⟩ := ((hj₀ _ hp).sq_hasLift hsq).exists_lift
  refine ⟨uncurry F.l, ?_, ?_⟩
  · have hδ : SSet.ι₀ = lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
        (classifiedFamilyTotal b ⊗ diagramFatSections b G) ◁ j₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst, SSet.ι₀_fst]
      · simp [j₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hδ, Category.assoc, ← uncurry_natural_left, F.fac_left, uncurry_curry,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · rw [← uncurry_natural_right, F.fac_right, uncurry_curry]

/-- Universal prism-lifting map from fat sections `diagramFatSections b G` to pointed sections
`sectionSpace pointedSpacesProjection (classifiedFamilyBaseProj b ≫ G)`. -/
def diagramFatSectionToPointedSections {K : SSet.{u + 1}} (b : K ⟶ (ihom S).obj spaces.{u})
    (G : S ⟶ spaces.{u}) :
    diagramFatSections b G ⟶
      sectionSpace pointedSpacesProjection.{u} (classifiedFamilyBaseProj b ≫ G) :=
  let hL := exists_diagramFatSectionPrismLift b G
  (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj b ≫ G) _).symm
    ⟨SSet.ι₁ ≫ hL.choose, by
      rw [Category.assoc, hL.choose_spec.2, diagramFatSectionPrism_one]⟩

/-- Naturality up to simplicial homotopy of `diagramFatSectionToPointedSections` under reindexing
`i : K' ⟶ K`. -/
theorem diagramFatSectionToPointedSections_naturality {K' K : SSet.{u + 1}} (i : K' ⟶ K)
    (b : K ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u}) :
    Nonempty (SSet.Homotopy
      (diagramFatSectionToPointedSections b G ≫
        sectionSpaceRestriction (classifiedFamilyRestrict i b) pointedSpacesProjection.{u}
          (classifiedFamilyBaseProj b ≫ G) ≫
        eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u})
          (by rw [← Category.assoc, classifiedFamilyRestrict_baseProj])))
      (sectionSpaceRestriction i _ b ≫ diagramFatSectionToPointedSections (i ≫ b) G)) := by
  let hK := exists_diagramFatSectionPrismLift b G
  let hK' := exists_diagramFatSectionPrismLift (i ≫ b) G
  let L₁ : (classifiedFamilyTotal (i ≫ b) ⊗ diagramFatSections b G) ⊗ Δ[1] ⟶
      simplicialUndercategory onePointSpaceVertex.{u} :=
    ((classifiedFamilyRestrict i b ▷ diagramFatSections b G) ▷ Δ[1]) ≫ hK.choose
  let L₂ : (classifiedFamilyTotal (i ≫ b) ⊗ diagramFatSections b G) ⊗ Δ[1] ⟶
      simplicialUndercategory onePointSpaceVertex.{u} :=
    ((classifiedFamilyTotal (i ≫ b) ◁ sectionSpaceRestriction i _ b) ▷ Δ[1]) ≫ hK'.choose
  have hL₁ : L₁ ≫ pointedSpacesProjection.{u} =
      diagramFatSectionPrism (i ≫ b) G (sectionSpaceRestriction i _ b) := by
    dsimp only [L₁]
    rw [Category.assoc, hK.choose_spec.2, diagramFatSectionPrism_restrict, Category.id_comp]
  have hL₂ : L₂ ≫ pointedSpacesProjection.{u} =
      diagramFatSectionPrism (i ≫ b) G (sectionSpaceRestriction i _ b) := by
    dsimp only [L₂]
    rw [Category.assoc, hK'.choose_spec.2, diagramFatSectionPrism_parameter, Category.comp_id]
  have hinit : SSet.ι₀ ≫ L₁ = SSet.ι₀ ≫ L₂ := by
    dsimp only [L₁, L₂]
    rw [SSet.ι₀_comp_assoc, hK.choose_spec.1, SSet.ι₀_comp_assoc, hK'.choose_spec.1,
      CartesianMonoidalCategory.whiskerRight_fst_assoc,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc,
      show classifiedFamilyRestrict i b ≫ pullback.fst pointedSpacesProjection.{u} (uncurry b) =
        pullback.fst pointedSpacesProjection.{u} (uncurry (i ≫ b)) from pullback.lift_fst _ _ _]
  have hhom := homotopic_of_same_prismLift pointedSpacesProjection.{u}
    leftFibrations_pointedSpacesProjection.{u} (classifiedFamilyBaseProj (i ≫ b) ≫ G)
    (diagramFatSectionPrism (i ≫ b) G (sectionSpaceRestriction i _ b))
    (diagramFatSectionPrism_one (i ≫ b) G (sectionSpaceRestriction i _ b))
    L₁ L₂ hL₁ hL₂ hinit
  have hs₁ : diagramFatSectionToPointedSections b G ≫
      sectionSpaceRestriction (classifiedFamilyRestrict i b) pointedSpacesProjection.{u}
        (classifiedFamilyBaseProj b ≫ G) ≫
      eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u})
        (by rw [← Category.assoc, classifiedFamilyRestrict_baseProj])) =
      (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj (i ≫ b) ≫ G) _).symm
        ⟨SSet.ι₁ ≫ L₁, by rw [Category.assoc, hL₁, diagramFatSectionPrism_one]⟩ := by
    apply (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj (i ≫ b) ≫ G) _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_restriction_eqToHom
      (hw := by rw [← Category.assoc, classifiedFamilyRestrict_baseProj]), Equiv.apply_symm_apply]
    dsimp only [diagramFatSectionToPointedSections, L₁]
    rw [Equiv.apply_symm_apply, SSet.ι₁_comp_assoc]
  have hs₂ : sectionSpaceRestriction i _ b ≫ diagramFatSectionToPointedSections (i ≫ b) G =
      (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj (i ≫ b) ≫ G) _).symm
        ⟨SSet.ι₁ ≫ L₂, by rw [Category.assoc, hL₂, diagramFatSectionPrism_one]⟩ := by
    apply (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj (i ≫ b) ≫ G) _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    dsimp only [diagramFatSectionToPointedSections, L₂]
    rw [Equiv.apply_symm_apply, SSet.ι₁_comp_assoc]
  rwa [← hs₁, ← hs₂] at hhom

end PrismTransport

/-! ### Section 3: Pointwise covariant equivalences and the right fibration of pointed sections -/

section PointedSectionsRightFibration

/-- Helper: `SSet.yonedaEquiv.symm (X.map α x) = stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm x`. -/
private theorem yonedaEquiv_symm_map_eq {X : SSet.{u}} {m n : SimplexCategoryᵒᵖ}
    (α : m ⟶ n) (x : X.obj m) :
    SSet.yonedaEquiv.symm (X.map α x) = stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  have h := SSet.yonedaEquiv_naturality α.unop (SSet.yonedaEquiv.symm x)
  rw [Equiv.apply_symm_apply] at h ⊢
  exact h

/-- Helper: `X.map α (SSet.yonedaEquiv g) = SSet.yonedaEquiv (stdSimplex.map α.unop ≫ g)`. -/
private theorem map_yonedaEquiv_eq {X : SSet.{u}} {m n : SimplexCategoryᵒᵖ}
    (α : m ⟶ n) (g : stdSimplex.obj m.unop ⟶ X) :
    X.map α (SSet.yonedaEquiv g) = SSet.yonedaEquiv (stdSimplex.map α.unop ≫ g) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_map_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Right anodyne maps are stable under right whiskering `- ▷ T`. -/
private theorem rightAnodyneExtensions_whiskerRight {C D : SSet.{u}}
    {j : C ⟶ D} (hj : rightAnodyneExtensions j) (T : SSet.{u}) :
    rightAnodyneExtensions (j ▷ T) := by
  have hL := rightAnodyneExtensions_whiskerLeft T hj
  have hArrow : Arrow.mk (T ◁ j) ≅ Arrow.mk (j ▷ T) :=
    Arrow.isoMk (β_ T C) (β_ T D) (by
      apply CartesianMonoidalCategory.hom_ext <;> simp)
  intro X Y q hq
  exact (HasLiftingProperty.iff_of_arrow_iso_left hArrow q).1 (hL q hq)

/-- Every right anodyne morphism is a geometric weak equivalence. -/
private theorem simplicialGeometricWeakEquivalences_of_rightAnodyne {X Y : SSet.{u}}
    {f : X ⟶ Y} (hf : rightAnodyneExtensions f) : simplicialGeometricWeakEquivalences f :=
  simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (rightAnodyneExtensions_le_anodyneExtensions _ hf)

/-- Pulling back a right anodyne morphism along a left fibration yields a geometric weak
equivalence. -/
private theorem simplicialGeometricWeakEquivalences_pullback_fst_of_rightAnodyne
    {E B A : SSet.{u}} {p : E ⟶ B} (hp : leftFibrations p) {i : A ⟶ B}
    (hi : rightAnodyneExtensions i) :
    simplicialGeometricWeakEquivalences (pullback.fst p i) := by
  let k : Over.mk i ⟶ Over.mk (𝟙 B) := Over.homMk i (Category.comp_id i)
  have hR : rightAnodyneExtensions ((Over.pullback p).map k).left :=
    smoothMaps_of_leftFibrations hp k hi
  have hEq : (pullbackSymmetry p i).hom ≫ ((Over.pullback p).map k).left ≫
      pullback.snd (𝟙 B) p = pullback.fst p i := by
    simp [k, pullbackSymmetry]
  have : IsIso (pullback.snd (𝟙 B) p) :=
    ⟨pullback.lift p (𝟙 E) (by simp),
      by apply pullback.hom_ext
         · simpa using (pullback.condition (f := 𝟙 B) (g := p)).symm
         · simp,
      by simp⟩
  rw [← hEq]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_of_rightAnodyne hR) (MorphismProperty.of_isIso _ _))

/-- Variant of `classifiedFamilyRestrict` accepting an explicit diagram equality, avoiding
`eqToHom` casts in simplex maps. -/
def classifiedFamilyRestrictEq {S K' K : SSet.{u + 1}} (i : K' ⟶ K)
    {b' : K' ⟶ (ihom S).obj spaces.{u}} {b : K ⟶ (ihom S).obj spaces.{u}} (h : b' = i ≫ b) :
    classifiedFamilyTotal b' ⟶ classifiedFamilyTotal b :=
  pullback.lift
    (pullback.fst pointedSpacesProjection.{u} (uncurry b'))
    (pullback.snd pointedSpacesProjection.{u} (uncurry b') ≫ (S ◁ i)) (by
      rw [Category.assoc, ← uncurry_natural_left, ← h, pullback.condition])

@[reassoc]
theorem classifiedFamilyRestrictEq_baseProj {S K' K : SSet.{u + 1}} (i : K' ⟶ K)
    {b' : K' ⟶ (ihom S).obj spaces.{u}} {b : K ⟶ (ihom S).obj spaces.{u}} (h : b' = i ≫ b) :
    classifiedFamilyRestrictEq i h ≫ classifiedFamilyBaseProj b = classifiedFamilyBaseProj b' := by
  rw [classifiedFamilyRestrictEq, classifiedFamilyBaseProj, pullback.lift_snd_assoc,
    Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]

private theorem classifiedFamilyRestrictEq_id {S K : SSet.{u + 1}}
    (b : K ⟶ (ihom S).obj spaces.{u}) :
    classifiedFamilyRestrictEq (𝟙 K) (Category.id_comp b).symm = 𝟙 (classifiedFamilyTotal b) := by
  apply pullback.hom_ext
  · simp [classifiedFamilyRestrictEq]
  · simp [classifiedFamilyRestrictEq]

private theorem classifiedFamilyRestrictEq_comp {S K'' K' K : SSet.{u + 1}}
    (i₁ : K'' ⟶ K') (i₂ : K' ⟶ K)
    {b'' : K'' ⟶ (ihom S).obj spaces.{u}} {b' : K' ⟶ (ihom S).obj spaces.{u}}
    {b : K ⟶ (ihom S).obj spaces.{u}} (h₁ : b'' = i₁ ≫ b') (h₂ : b' = i₂ ≫ b) :
    classifiedFamilyRestrictEq i₁ h₁ ≫ classifiedFamilyRestrictEq i₂ h₂ =
      classifiedFamilyRestrictEq (i₁ ≫ i₂) (by rw [h₁, h₂, Category.assoc]) := by
  apply pullback.hom_ext
  · simp [classifiedFamilyRestrictEq]
  · simp [classifiedFamilyRestrictEq, MonoidalCategory.whiskerLeft_comp]

private theorem mono_classifiedFamilyRestrict {S K' K : SSet.{u + 1}}
    (i : K' ⟶ K) [Mono i] (b : K ⟶ (ihom S).obj spaces.{u}) :
    Mono (classifiedFamilyRestrict i b) := by
  constructor
  intro Z f g hfg
  apply pullback.hom_ext
  · simpa [classifiedFamilyRestrict] using
      congrArg (· ≫ pullback.fst pointedSpacesProjection.{u} (uncurry b)) hfg
  · apply CartesianMonoidalCategory.hom_ext
    · simpa [classifiedFamilyRestrict] using
        congrArg (· ≫ pullback.snd pointedSpacesProjection.{u} (uncurry b) ≫ fst S K) hfg
    · apply (cancel_mono i).1
      simpa [classifiedFamilyRestrict] using
        congrArg (· ≫ pullback.snd pointedSpacesProjection.{u} (uncurry b) ≫ snd S K) hfg

/-- Pullback of `classifiedFamilyBaseProj b : classifiedFamilyTotal b ⟶ S` along `u : T ⟶ S` is
canonically isomorphic to `pullback pointedSpacesProjection ((u ▷ K) ≫ uncurry b)`. -/
private def pullbackClassifiedFamilyIso {S T K : SSet.{u + 1}}
    (b : K ⟶ (ihom S).obj spaces.{u}) (u : T ⟶ S) :
    pullback (classifiedFamilyBaseProj b) u ≅
      pullback pointedSpacesProjection.{u} ((u ▷ K) ≫ uncurry b) where
  hom :=
    pullback.lift
      (pullback.fst (classifiedFamilyBaseProj b) u ≫
        pullback.fst pointedSpacesProjection.{u} (uncurry b))
      (lift (pullback.snd (classifiedFamilyBaseProj b) u)
        (pullback.fst (classifiedFamilyBaseProj b) u ≫
          pullback.snd pointedSpacesProjection.{u} (uncurry b) ≫ snd S K))
      (by
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        have hlift : lift (pullback.snd (classifiedFamilyBaseProj b) u)
              (pullback.fst (classifiedFamilyBaseProj b) u ≫
                pullback.snd pointedSpacesProjection.{u} (uncurry b) ≫ snd S K) ≫ (u ▷ K) =
            pullback.fst (classifiedFamilyBaseProj b) u ≫
              pullback.snd pointedSpacesProjection.{u} (uncurry b) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
              CartesianMonoidalCategory.lift_fst_assoc]
            exact (pullback.condition (f := classifiedFamilyBaseProj b) (g := u)).symm
          · simp
        rw [← Category.assoc, hlift])
  inv :=
    pullback.lift
      (pullback.lift
        (pullback.fst pointedSpacesProjection.{u} ((u ▷ K) ≫ uncurry b))
        (pullback.snd pointedSpacesProjection.{u} ((u ▷ K) ≫ uncurry b) ≫ (u ▷ K))
        (by rw [Category.assoc, pullback.condition]))
      (pullback.snd pointedSpacesProjection.{u} ((u ▷ K) ≫ uncurry b) ≫ fst T K)
      (by
        rw [classifiedFamilyBaseProj, pullback.lift_snd_assoc, Category.assoc,
          CartesianMonoidalCategory.whiskerRight_fst, Category.assoc])
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc,
            CartesianMonoidalCategory.whiskerRight_fst, Category.id_comp,
            pullback.lift_snd_assoc, CartesianMonoidalCategory.lift_fst_assoc]
          exact (pullback.condition (f := classifiedFamilyBaseProj b) (g := u)).symm
        · simp
    · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem pullbackClassifiedFamilyIso_naturality {S T K' K : SSet.{u + 1}}
    (i : K' ⟶ K) (b : K ⟶ (ihom S).obj spaces.{u}) (u : T ⟶ S) :
    ((Over.pullback u).map (Over.homMk (classifiedFamilyRestrict i b)
        (classifiedFamilyRestrict_baseProj i b) :
        Over.mk (classifiedFamilyBaseProj (i ≫ b)) ⟶
          Over.mk (classifiedFamilyBaseProj b))).left ≫
      (pullbackClassifiedFamilyIso b u).hom =
    (pullbackClassifiedFamilyIso (i ≫ b) u).hom ≫
      pullback.lift
        (pullback.fst pointedSpacesProjection.{u} ((u ▷ K') ≫ uncurry (i ≫ b)))
        (pullback.snd pointedSpacesProjection.{u} ((u ▷ K') ≫ uncurry (i ≫ b)) ≫ (T ◁ i))
        (by
          rw [Category.assoc, show (T ◁ i) ≫ (u ▷ K) ≫ uncurry b =
            (u ▷ K') ≫ uncurry (i ≫ b) from by
            rw [← Category.assoc, show (T ◁ i) ≫ (u ▷ K) = (u ▷ K') ≫ (S ◁ i) from by
              apply CartesianMonoidalCategory.hom_ext <;> simp,
              Category.assoc, ← uncurry_natural_left]]
          exact pullback.condition) := by
  apply pullback.hom_ext
  · simp [pullbackClassifiedFamilyIso, classifiedFamilyRestrict]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [pullbackClassifiedFamilyIso]
    · simp [pullbackClassifiedFamilyIso, classifiedFamilyRestrict]

/-- Over a nerve `nerve C`, `classifiedFamilyRestrict i b` is a covariant equivalence if for every
object `c : C`, the induced map on the vertex fibre over `c` is a geometric weak equivalence. -/
private theorem covariantHEquivalences_classifiedFamilyRestrict_of_pointwise
    {C : Type (u + 1)} [SmallCategory C] {K' K : SSet.{u + 1}}
    (i : K' ⟶ K) (b : K ⟶ (ihom (nerve C)).obj spaces.{u})
    (hpt : ∀ c : C, simplicialGeometricWeakEquivalences
      (pullback.fst
        (pullback.snd pointedSpacesProjection.{u}
          (b ≫ evalAtVertex (nerveEquiv.symm c : (nerve C) _⦋0⦌) spaces.{u})) i)) :
    covariantHEquivalences (nerve C)
      (Over.homMk (classifiedFamilyRestrict i b) (classifiedFamilyRestrict_baseProj i b) :
        Over.mk (classifiedFamilyBaseProj (i ≫ b)) ⟶ Over.mk (classifiedFamilyBaseProj b)) := by
  apply covariantHEquivalences_of_over_nerve_slice_fibres
  intro c
  let u : nerve (Over c) ⟶ nerve C := nerveMap (Over.forget c)
  let vOver : (nerve (Over c)) _⦋0⦌ := nerveEquiv.symm (Over.mk (𝟙 c))
  let vC : (nerve C) _⦋0⦌ := nerveEquiv.symm c
  let t₀ : (Δ[0] : SSet.{u + 1}) ⟶ nerve (Over c) := SSet.const vOver
  have ht₀ : rightAnodyneExtensions t₀ := by
    have hfin : IsFinal (nerve (Over c)) vOver :=
      (isFinal_nerve_iff_nonempty_isTerminal _).2 ⟨Over.mkIdTerminal⟩
    exact hfin.rightAnodyneExtensions_point
  have ht₀u : t₀ ≫ u = SSet.const vC := by
    dsimp only [t₀]
    rw [SSet.const_comp]
    rfl
  let pK := pullback.snd pointedSpacesProjection.{u} ((u ▷ K) ≫ uncurry b)
  let pK' := pullback.snd pointedSpacesProjection.{u} ((u ▷ K') ≫ uncurry (i ≫ b))
  have hpK : leftFibrations pK :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection.{u}
  have hpK' : leftFibrations pK' :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection.{u}
  let fSlice : pullback pointedSpacesProjection.{u} ((u ▷ K') ≫ uncurry (i ≫ b)) ⟶
      pullback pointedSpacesProjection.{u} ((u ▷ K) ≫ uncurry b) :=
    pullback.lift
      (pullback.fst pointedSpacesProjection.{u} ((u ▷ K') ≫ uncurry (i ≫ b)))
      (pK' ≫ (nerve (Over c) ◁ i))
      (by
        rw [Category.assoc, show (nerve (Over c) ◁ i) ≫ (u ▷ K) ≫ uncurry b =
          (u ▷ K') ≫ uncurry (i ≫ b) from by
          rw [← Category.assoc, show (nerve (Over c) ◁ i) ≫ (u ▷ K) =
            (u ▷ K') ≫ (nerve C ◁ i) from by apply CartesianMonoidalCategory.hom_ext <;> simp,
            Category.assoc, ← uncurry_natural_left]]
        exact pullback.condition)
  suffices hF : simplicialGeometricWeakEquivalences fSlice by
    apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
      (pullbackClassifiedFamilyIso b u).hom).1
    rw [pullbackClassifiedFamilyIso_naturality]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (MorphismProperty.of_isIso _ _) hF
  let incK : pullback pK (t₀ ▷ K) ⟶ pullback pointedSpacesProjection.{u} ((u ▷ K) ≫ uncurry b) :=
    pullback.fst pK (t₀ ▷ K)
  let incK' : pullback pK' (t₀ ▷ K') ⟶ pullback pointedSpacesProjection.{u} ((u ▷ K') ≫ uncurry (i ≫ b)) :=
    pullback.fst pK' (t₀ ▷ K')
  have hincK : simplicialGeometricWeakEquivalences incK :=
    simplicialGeometricWeakEquivalences_pullback_fst_of_rightAnodyne hpK
      (rightAnodyneExtensions_whiskerRight ht₀ K)
  have hincK' : simplicialGeometricWeakEquivalences incK' :=
    simplicialGeometricWeakEquivalences_pullback_fst_of_rightAnodyne hpK'
      (rightAnodyneExtensions_whiskerRight ht₀ K')
  let unitIso (L : SSet.{u + 1}) : (Δ[0] : SSet.{u + 1}) ⊗ L ≅ L :=
    { hom := snd Δ[0] L
      inv := lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp
      inv_hom_id := by simp }
  have hev (L : SSet.{u + 1}) (d : L ⟶ (ihom (nerve C)).obj spaces.{u}) :
      (unitIso L).inv ≫ (t₀ ▷ L) ≫ (u ▷ L) ≫ uncurry d =
        d ≫ evalAtVertex vC spaces.{u} := by
    rw [← comp_whiskerRight_assoc, ht₀u, comp_evalAtVertex, ← Category.assoc]
    refine congrArg (· ≫ uncurry d) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp only [unitIso, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]
      exact SSet.comp_const _ _
    · simp [unitIso]
  let fTop : pullback pK' (t₀ ▷ K') ⟶ pullback pK (t₀ ▷ K) :=
    pullback.lift
      (incK' ≫ fSlice)
      (pullback.snd pK' (t₀ ▷ K') ≫ (Δ[0] ◁ i))
      (by
        simp only [incK', fSlice, pK, Category.assoc, pullback.lift_snd,
          ← Category.assoc (pullback.fst pK' (t₀ ▷ K')), pullback.condition]
        refine congrArg (pullback.snd pK' (t₀ ▷ K') ≫ ·) ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp)
  have hsq : incK' ≫ fSlice = fTop ≫ incK := (pullback.lift_fst _ _ _).symm
  suffices hfTop : simplicialGeometricWeakEquivalences fTop by
    exact simplicialGeometricWeakEquivalences.of_precomp incK' fSlice hincK'
      (hsq ▸ simplicialGeometricWeakEquivalences.comp_mem fTop incK hfTop hincK)
  let evB := b ≫ evalAtVertex vC spaces.{u}
  let pbK : IsPullback (incK ≫ pullback.fst _ _) (pullback.snd pK (t₀ ▷ K) ≫ (unitIso K).hom)
      pointedSpacesProjection.{u} evB := by
    have h := (IsPullback.of_hasPullback pK (t₀ ▷ K)).paste_horiz
      (IsPullback.of_hasPullback pointedSpacesProjection.{u} ((u ▷ K) ≫ uncurry b))
    refine h.of_iso (Iso.refl _) (Iso.refl _) (unitIso K) (Iso.refl _)
      (by simp [incK]) (by simp) (by simp) ?_
    dsimp only [Iso.refl_hom]
    rw [Category.comp_id, ← Iso.inv_comp_eq (unitIso K)]
    exact hev K b
  let pbK' : IsPullback (incK' ≫ pullback.fst _ _) (pullback.snd pK' (t₀ ▷ K') ≫ (unitIso K').hom)
      pointedSpacesProjection.{u} (i ≫ evB) := by
    have h := (IsPullback.of_hasPullback pK' (t₀ ▷ K')).paste_horiz
      (IsPullback.of_hasPullback pointedSpacesProjection.{u} ((u ▷ K') ≫ uncurry (i ≫ b)))
    refine h.of_iso (Iso.refl _) (Iso.refl _) (unitIso K') (Iso.refl _)
      (by simp [incK']) (by simp) (by simp) ?_
    dsimp only [Iso.refl_hom]
    rw [Category.comp_id, ← Iso.inv_comp_eq (unitIso K'), ← Category.assoc]
    exact hev K' (i ≫ b)
  let eK : pullback pK (t₀ ▷ K) ≅ pullback pointedSpacesProjection.{u} evB := pbK.isoPullback
  let eK' : pullback pK' (t₀ ▷ K') ≅ pullback (pullback.snd pointedSpacesProjection.{u} evB) i :=
    pbK'.isoPullback ≪≫ (pullbackLeftPullbackSndIso pointedSpacesProjection.{u} evB i).symm
  have hcomp : fTop ≫ eK.hom = eK'.hom ≫ pullback.fst (pullback.snd pointedSpacesProjection.{u} evB) i := by
    have hL1 : (pullbackLeftPullbackSndIso pointedSpacesProjection.{u} evB i).inv ≫
        pullback.fst (pullback.snd pointedSpacesProjection.{u} evB) i ≫
        pullback.fst pointedSpacesProjection.{u} evB =
        pullback.fst pointedSpacesProjection.{u} (i ≫ evB) :=
      (Iso.inv_comp_eq _).2 (pullbackLeftPullbackSndIso_hom_fst _ _ _).symm
    have hL2 : (pullbackLeftPullbackSndIso pointedSpacesProjection.{u} evB i).inv ≫
        pullback.fst (pullback.snd pointedSpacesProjection.{u} evB) i ≫
        pullback.snd pointedSpacesProjection.{u} evB =
        pullback.snd pointedSpacesProjection.{u} (i ≫ evB) ≫ i :=
      (Iso.inv_comp_eq _).2 (by
        rw [pullbackLeftPullbackSndIso_hom_snd_assoc]
        exact pullback.condition (f := pullback.snd pointedSpacesProjection.{u} evB) (g := i))
    apply pullback.hom_ext
    · simp only [eK, eK', Iso.trans_hom, Iso.symm_hom, Category.assoc,
        IsPullback.isoPullback_hom_fst, fTop, fSlice, incK, incK', pullback.lift_fst_assoc,
        pullback.lift_fst, hL1]
    · simp only [eK, eK', Iso.trans_hom, Iso.symm_hom, Category.assoc,
        IsPullback.isoPullback_hom_snd, fTop, pullback.lift_snd_assoc, unitIso,
        CartesianMonoidalCategory.whiskerLeft_snd, hL2]
      rw [← Category.assoc pbK'.isoPullback.hom, IsPullback.isoPullback_hom_snd, Category.assoc]
  apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso fTop eK.hom).1
  rw [hcomp, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact hpt c

/-- Over a nerve `nerve C`, `classifiedFamilyRestrict i b` is a covariant equivalence whenever
`i : K' ⟶ K` is right anodyne. -/
private theorem covariantHEquivalences_classifiedFamilyRestrict_of_rightAnodyne
    {C : Type (u + 1)} [SmallCategory C] {K' K : SSet.{u + 1}}
    {i : K' ⟶ K} (hi : rightAnodyneExtensions i) (b : K ⟶ (ihom (nerve C)).obj spaces.{u}) :
    covariantHEquivalences (nerve C)
      (Over.homMk (classifiedFamilyRestrict i b) (classifiedFamilyRestrict_baseProj i b) :
        Over.mk (classifiedFamilyBaseProj (i ≫ b)) ⟶ Over.mk (classifiedFamilyBaseProj b)) := by
  apply covariantHEquivalences_classifiedFamilyRestrict_of_pointwise i b
  intro c
  have hp : leftFibrations (pullback.snd pointedSpacesProjection.{u}
      (b ≫ evalAtVertex (nerveEquiv.symm c : (nerve C) _⦋0⦌) spaces.{u})) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection.{u}
  exact simplicialGeometricWeakEquivalences_pullback_fst_of_rightAnodyne hp hi

/-- Transport `covariantHEquivalences` along a base isomorphism `e : S ≅ S'`. -/
private theorem covariantHEquivalences_of_baseIso {S S' : SSet.{u}} (e : S ≅ S')
    {X Y : Over S} (f : X ⟶ Y)
    (hf : covariantHEquivalences S' ((Over.map e.hom).map f)) :
    covariantHEquivalences S f := by
  let isoZ (Z : Over S) : (simplicialRelativeLeftConeFunctor S).obj Z ≅
      (simplicialRelativeLeftConeFunctor S').obj ((Over.map e.hom).obj Z) :=
    (show pushout (simplicialJoinInr Δ[0] Z.left) Z.hom ≅
        pushout (simplicialJoinInr Δ[0] Z.left) (Z.hom ≫ e.hom) from
    { hom := pushout.desc
        (pushout.inl (simplicialJoinInr Δ[0] Z.left) (Z.hom ≫ e.hom))
        (e.hom ≫ pushout.inr (simplicialJoinInr Δ[0] Z.left) (Z.hom ≫ e.hom))
        (by
          rw [← Category.assoc]
          exact pushout.condition (f := simplicialJoinInr Δ[0] Z.left) (g := Z.hom ≫ e.hom))
      inv := pushout.desc
        (pushout.inl (simplicialJoinInr Δ[0] Z.left) Z.hom)
        (e.inv ≫ pushout.inr (simplicialJoinInr Δ[0] Z.left) Z.hom)
        (by
          rw [Category.assoc, Iso.hom_inv_id_assoc]
          exact pushout.condition (f := simplicialJoinInr Δ[0] Z.left) (g := Z.hom))
      hom_inv_id := by
        apply pushout.hom_ext
        · rw [pushout.inl_desc_assoc, pushout.inl_desc, Category.comp_id]
        · rw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc, Iso.hom_inv_id_assoc,
            Category.comp_id]
      inv_hom_id := by
        apply pushout.hom_ext
        · rw [pushout.inl_desc_assoc, pushout.inl_desc, Category.comp_id]
        · rw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc, Iso.inv_hom_id_assoc,
            Category.comp_id] })
  have hnat : (simplicialRelativeLeftConeFunctor S).map f ≫ (isoZ Y).hom =
      (isoZ X).hom ≫ (simplicialRelativeLeftConeFunctor S').map ((Over.map e.hom).map f) := by
    apply pushout.hom_ext
    · simp [isoZ, simplicialRelativeLeftConeFunctor, simplicialRelativeLeftConeMap,
        simplicialRelativeLeftConeLeg]
    · simp [isoZ, simplicialRelativeLeftConeFunctor, simplicialRelativeLeftConeMap,
        simplicialRelativeLeftConeBase]
  rw [covariantHEquivalences] at hf ⊢
  have : IsIso (isoZ Y).hom := Iso.isIso_hom (isoZ Y)
  have : IsIso (isoZ X).hom := Iso.isIso_hom (isoZ X)
  have h2 : SSet.categoricalEquivalences ((simplicialRelativeLeftConeFunctor S).map f) := by
    apply (SSet.categoricalEquivalences.cancel_right_of_respectsIso _ (isoZ Y).hom).1
    rw [hnat, SSet.categoricalEquivalences.cancel_left_of_respectsIso]
    exact hf.categoricalEquivalences
  exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ h2

/-- Pointwise criterion for `covariantHEquivalences (classifiedFamilyRestrict i b)` over any base
`S` isomorphic to `nerve C`. -/
private theorem covariantHEquivalences_classifiedFamilyRestrict_of_baseIso_pointwise
    {S : SSet.{u + 1}} {C : Type (u + 1)} [SmallCategory C] (e : S ≅ nerve C)
    {K' K : SSet.{u + 1}} (i : K' ⟶ K) (b : K ⟶ (ihom S).obj spaces.{u})
    (hpt : ∀ s : S _⦋0⦌, simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd pointedSpacesProjection.{u} (b ≫ evalAtVertex s spaces.{u})) i)) :
    covariantHEquivalences S
      (Over.homMk (classifiedFamilyRestrict i b) (classifiedFamilyRestrict_baseProj i b) :
        Over.mk (classifiedFamilyBaseProj (i ≫ b)) ⟶ Over.mk (classifiedFamilyBaseProj b)) := by
  let b' : K ⟶ (ihom (nerve C)).obj spaces.{u} := b ≫ (pre e.inv).app spaces.{u}
  have hun (L : SSet.{u + 1}) (d : L ⟶ (ihom S).obj spaces.{u}) :
      uncurry (d ≫ (pre e.inv).app spaces.{u}) = (e.inv ▷ L) ≫ uncurry d := by
    have hpre : uncurry ((pre e.inv).app spaces.{u}) = (e.inv ▷ _) ≫ (ihom.ev S).app spaces.{u} := by
      rw [uncurry_eq]
      exact conjugateEquiv_counit (ihom.adjunction S) (ihom.adjunction (nerve C))
        ((tensoringLeft SSet).map e.inv) spaces.{u}
    rw [uncurry_natural_left, hpre, ← Category.assoc, whisker_exchange, Category.assoc,
      ← uncurry_eq]
  have hcov' : covariantHEquivalences (nerve C)
      (Over.homMk (classifiedFamilyRestrict i b') (classifiedFamilyRestrict_baseProj i b') :
        Over.mk (classifiedFamilyBaseProj (i ≫ b')) ⟶ Over.mk (classifiedFamilyBaseProj b')) := by
    apply covariantHEquivalences_classifiedFamilyRestrict_of_pointwise i b'
    intro c
    let vC : (nerve C) _⦋0⦌ := nerveEquiv.symm c
    have hev : b' ≫ evalAtVertex vC spaces.{u} =
        b ≫ evalAtVertex (e.inv.app (op ⦋0⦌) vC) spaces.{u} := by
      dsimp only [b']
      rw [comp_evalAtVertex, comp_evalAtVertex, hun K b, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.const_comp]
      · simp
    let isoPb0 := pullback.congrHom (f₁ := pointedSpacesProjection.{u}) rfl hev
    let isoPb : pullback (pullback.snd pointedSpacesProjection.{u} (b' ≫ evalAtVertex vC spaces.{u})) i ≅
        pullback (pullback.snd pointedSpacesProjection.{u} (b ≫ evalAtVertex (e.inv.app (op ⦋0⦌) vC) spaces.{u})) i :=
      { hom := pullback.lift
          (pullback.fst _ _ ≫ isoPb0.hom)
          (pullback.snd _ _)
          (by simp [isoPb0, pullback.condition])
        inv := pullback.lift
          (pullback.fst _ _ ≫ isoPb0.inv)
          (pullback.snd _ _)
          (by simp [isoPb0, pullback.condition])
        hom_inv_id := by apply pullback.hom_ext <;> simp
        inv_hom_id := by apply pullback.hom_ext <;> simp }
    have hsq : pullback.fst (pullback.snd pointedSpacesProjection.{u} (b' ≫ evalAtVertex vC spaces.{u})) i ≫
        isoPb0.hom = isoPb.hom ≫
        pullback.fst (pullback.snd pointedSpacesProjection.{u} (b ≫ evalAtVertex (e.inv.app (op ⦋0⦌) vC) spaces.{u})) i := by
      simp [isoPb]
    change simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd pointedSpacesProjection.{u} (b' ≫ evalAtVertex vC spaces.{u})) i)
    have : IsIso isoPb0.hom := Iso.isIso_hom isoPb0
    have : IsIso isoPb.hom := Iso.isIso_hom isoPb
    apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ isoPb0.hom).1
    rw [hsq]
    exact (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso isoPb.hom _).2
      (hpt (e.inv.app (op ⦋0⦌) vC))
  apply covariantHEquivalences_of_baseIso e
  let isoL (L : SSet.{u + 1}) (d : L ⟶ (ihom S).obj spaces.{u}) :
      (Over.map e.hom).obj (Over.mk (classifiedFamilyBaseProj d)) ≅
        Over.mk (classifiedFamilyBaseProj (d ≫ (pre e.inv).app spaces.{u})) :=
    Over.isoMk
      { hom := pullback.lift
          (pullback.fst pointedSpacesProjection.{u} (uncurry d))
          (pullback.snd pointedSpacesProjection.{u} (uncurry d) ≫ (e.hom ▷ L))
          (by rw [Category.assoc, hun L d, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
            id_whiskerRight, Category.id_comp, pullback.condition])
        inv := pullback.lift
          (pullback.fst pointedSpacesProjection.{u} (uncurry (d ≫ (pre e.inv).app spaces.{u})))
          (pullback.snd pointedSpacesProjection.{u} (uncurry (d ≫ (pre e.inv).app spaces.{u})) ≫ (e.inv ▷ L))
          (by rw [Category.assoc, ← hun L d, pullback.condition])
        hom_inv_id := by
          apply pullback.hom_ext
          · simp
          · simp [← comp_whiskerRight]
        inv_hom_id := by
          apply pullback.hom_ext
          · simp
          · simp [← comp_whiskerRight] }
      (by
        change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ fst (nerve C) L =
          (pullback.snd _ _ ≫ fst S L) ≫ e.hom
        simp)
  let isoAssoc : Over.mk (classifiedFamilyBaseProj ((i ≫ b) ≫ (pre e.inv).app spaces.{u})) ≅
      Over.mk (classifiedFamilyBaseProj (i ≫ b')) :=
    Over.isoMk
      { hom := classifiedFamilyRestrictEq (𝟙 K') (by rw [Category.id_comp, Category.assoc])
        inv := classifiedFamilyRestrictEq (𝟙 K') (by rw [Category.id_comp, Category.assoc])
        hom_inv_id := by rw [classifiedFamilyRestrictEq_comp]; simp [classifiedFamilyRestrictEq_id]
        inv_hom_id := by rw [classifiedFamilyRestrictEq_comp]; simp [classifiedFamilyRestrictEq_id] }
      (classifiedFamilyRestrictEq_baseProj (𝟙 K') (by rw [Category.id_comp, Category.assoc]))
  have hnat : ((Over.map e.hom).map (Over.homMk (classifiedFamilyRestrict i b)
      (classifiedFamilyRestrict_baseProj i b) :
      Over.mk (classifiedFamilyBaseProj (i ≫ b)) ⟶ Over.mk (classifiedFamilyBaseProj b))) ≫
      (isoL K b).hom =
      (isoL K' (i ≫ b)).hom ≫ isoAssoc.hom ≫
        (Over.homMk (classifiedFamilyRestrict i b') (classifiedFamilyRestrict_baseProj i b') :
          Over.mk (classifiedFamilyBaseProj (i ≫ b')) ⟶ Over.mk (classifiedFamilyBaseProj b')) := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp only [Over.comp_left, Over.homMk_left, Over.map_map_left, Category.assoc,
        isoL, isoAssoc, b', Over.isoMk_hom_left, classifiedFamilyRestrict, classifiedFamilyRestrictEq,
        pullback.lift_fst]
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Over.comp_left, Over.homMk_left, Over.map_map_left, Category.assoc,
          isoL, isoAssoc, b', Over.isoMk_hom_left, classifiedFamilyRestrict, classifiedFamilyRestrictEq,
          pullback.lift_snd, pullback.lift_snd_assoc, MonoidalCategory.whiskerLeft_id,
          Category.comp_id, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
      · simp only [Over.comp_left, Over.homMk_left, Over.map_map_left, Category.assoc,
          isoL, isoAssoc, b', Over.isoMk_hom_left, classifiedFamilyRestrict, classifiedFamilyRestrictEq,
          pullback.lift_snd, pullback.lift_snd_assoc, MonoidalCategory.whiskerLeft_id,
          Category.comp_id, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.whiskerRight_snd_assoc]
  rw [covariantHEquivalences] at hcov' ⊢
  have h1 : SSet.categoricalEquivalences ((simplicialRelativeLeftConeFunctor (nerve C)).map
      ((Over.map e.hom).map (Over.homMk (classifiedFamilyRestrict i b)
        (classifiedFamilyRestrict_baseProj i b) :
        Over.mk (classifiedFamilyBaseProj (i ≫ b)) ⟶ Over.mk (classifiedFamilyBaseProj b)))) := by
    apply (SSet.categoricalEquivalences.cancel_right_of_respectsIso _
      ((simplicialRelativeLeftConeFunctor (nerve C)).map (isoL K b).hom)).1
    rw [← Functor.map_comp, hnat, Functor.map_comp, Functor.map_comp,
      SSet.categoricalEquivalences.cancel_left_of_respectsIso,
      SSet.categoricalEquivalences.cancel_left_of_respectsIso]
    exact hcov'.categoricalEquivalences
  exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ h1

/-- Isomorphism between `(SSet.uliftFunctor.obj (nerve C).op)` and `nerve (AsSmall Cᵒᵖ)`. -/
def uliftNerveOpIso (C : Type u) [SmallCategory C] :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op ≅ nerve (AsSmall.{u + 1} Cᵒᵖ) :=
  SSet.uliftFunctor.mapIso (nerveOpIso C).symm ≪≫
    NatIso.ofComponents
      (fun _ ↦ Equiv.toIso
        { toFun x := x.down ⋙ AsSmall.up
          invFun y := ULift.up (y ⋙ AsSmall.down)
          left_inv _ := rfl
          right_inv _ := rfl })
      (fun _ ↦ rfl)

/-- An `n`-simplex of `pointedSectionsOver j G` is a simplex `σ : Δ[n] ⟶ B` together with a
section of `pointedSpacesProjection` over `classifiedFamilyTotal (σ ≫ j) ⟶ S ──G──▶ spaces`. -/
structure PointedSectionSimplex {B S : SSet.{u + 1}} (j : B ⟶ (ihom S).obj spaces.{u})
    (G : S ⟶ spaces.{u}) (n : SimplexCategoryᵒᵖ) where
  σ : stdSimplex.obj n.unop ⟶ B
  sec : classifiedFamilyTotal (σ ≫ j) ⟶ simplicialUndercategory onePointSpaceVertex.{u}
  proj : sec ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj (σ ≫ j) ≫ G

private theorem PointedSectionSimplex.ext {B S : SSet.{u + 1}}
    {j : B ⟶ (ihom S).obj spaces.{u}} {G : S ⟶ spaces.{u}} {n : SimplexCategoryᵒᵖ}
    {x y : PointedSectionSimplex j G n} (hσ : x.σ = y.σ)
    (hsec : HEq x.sec y.sec) : x = y := by
  cases x; cases y
  dsimp only at hσ hsec
  subst hσ
  cases hsec
  rfl

/-- Helper to compare two `classifiedFamilyRestrictEq`-precomposed sections up to `HEq`. -/
private theorem heq_classifiedFamilyRestrictEq_comp {S K' K : SSet.{u + 1}}
    {i₁ i₂ : K' ⟶ K} (hi : i₁ = i₂)
    {b₁' b₂' : K' ⟶ (ihom S).obj spaces.{u}} {b : K ⟶ (ihom S).obj spaces.{u}}
    (h₁ : b₁' = i₁ ≫ b) (h₂ : b₂' = i₂ ≫ b)
    (s : classifiedFamilyTotal b ⟶ simplicialUndercategory onePointSpaceVertex.{u}) :
    HEq (classifiedFamilyRestrictEq i₁ h₁ ≫ s) (classifiedFamilyRestrictEq i₂ h₂ ≫ s) := by
  subst hi
  have hb : b₁' = b₂' := h₁.trans h₂.symm
  subst hb
  rfl

/-- The simplicial set over `B` whose simplices over `σ : Δ[n] ⟶ B` are sections of
`pointedSpacesProjection` over `classifiedFamilyTotal (σ ≫ j) ⟶ S ──G──▶ spaces`. -/
def pointedSectionsOver {B S : SSet.{u + 1}} (j : B ⟶ (ihom S).obj spaces.{u})
    (G : S ⟶ spaces.{u}) : SSet.{u + 1} where
  obj n := PointedSectionSimplex j G n
  map {m n} f := TypeCat.ofHom fun x ↦
    { σ := stdSimplex.map f.unop ≫ x.σ
      sec := classifiedFamilyRestrictEq (stdSimplex.map f.unop) (Category.assoc _ _ _) ≫ x.sec
      proj := (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) x.proj).trans
        (by rw [← Category.assoc, classifiedFamilyRestrictEq_baseProj])) }
  map_id n := by
    ext x
    apply PointedSectionSimplex.ext
    · simp
    · simp only [TypeCat.Fun.toFun_apply]
      have h1 : HEq (classifiedFamilyRestrictEq (stdSimplex.map (𝟙 n.unop))
          (Category.assoc (stdSimplex.map (𝟙 n.unop)) x.σ j) ≫ x.sec)
          (classifiedFamilyRestrictEq (𝟙 (stdSimplex.obj n.unop)) (Category.id_comp (x.σ ≫ j)).symm ≫ x.sec) :=
        heq_classifiedFamilyRestrictEq_comp (stdSimplex.map_id n.unop) _ _ x.sec
      rw [classifiedFamilyRestrictEq_id, Category.id_comp] at h1
      exact h1
  map_comp {l m n} f g := by
    ext x
    apply PointedSectionSimplex.ext
    · simp [Category.assoc]
    · change classifiedFamilyRestrictEq (stdSimplex.map (g.unop ≫ f.unop)) _ ≫ x.sec ≍
        classifiedFamilyRestrictEq (stdSimplex.map g.unop) _ ≫
          classifiedFamilyRestrictEq (stdSimplex.map f.unop) _ ≫ x.sec
      rw [← Category.assoc, classifiedFamilyRestrictEq_comp]
      exact heq_classifiedFamilyRestrictEq_comp (stdSimplex.map_comp g.unop f.unop) _ _ x.sec

/-- Projection from `pointedSectionsOver j G` to the base `B`. -/
def pointedSectionsOverProj {B S : SSet.{u + 1}} (j : B ⟶ (ihom S).obj spaces.{u})
    (G : S ⟶ spaces.{u}) : pointedSectionsOver j G ⟶ B where
  app n := TypeCat.ofHom fun x ↦ SSet.yonedaEquiv x.σ
  naturality m n f := by
    ext x
    change SSet.yonedaEquiv (stdSimplex.map f.unop ≫ x.σ) = B.map f (SSet.yonedaEquiv x.σ)
    exact (map_yonedaEquiv_eq f x.σ).symm

/-- Helper to rewrite a `PointedSectionSimplex` inside `pullback.lift a b h ≫ z.sec`. -/
private theorem pullback_lift_comp_sec_congr {B S : SSet.{u + 1}}
    {j : B ⟶ (ihom S).obj spaces.{u}} {G : S ⟶ spaces.{u}} {n : SimplexCategoryᵒᵖ}
    {z₁ z₂ : PointedSectionSimplex j G n} (hz : z₁ = z₂)
    (a : stdSimplex.obj n.unop ⟶ simplicialUndercategory onePointSpaceVertex.{u})
    (b : stdSimplex.obj n.unop ⟶ S ⊗ stdSimplex.obj n.unop)
    (h₁ : a ≫ pointedSpacesProjection.{u} = b ≫ uncurry (z₁.σ ≫ j)) :
    pullback.lift a b h₁ ≫ z₁.sec = pullback.lift a b (hz ▸ h₁) ≫ z₂.sec := by
  subst hz; rfl

private def pointedSectionsOverToSec {B S X : SSet.{u + 1}}
    (j : B ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u}) (φ : X ⟶ pointedSectionsOver j G) :
    { s : classifiedFamilyTotal ((φ ≫ pointedSectionsOverProj j G) ≫ j) ⟶
        simplicialUndercategory onePointSpaceVertex.{u} //
      s ≫ pointedSpacesProjection.{u} =
        classifiedFamilyBaseProj ((φ ≫ pointedSectionsOverProj j G) ≫ j) ≫ G } :=
  let f : X ⟶ B := φ ≫ pointedSectionsOverProj j G
  ⟨{ app n := TypeCat.ofHom fun y ↦
      let x : X.obj n := ((pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j))).app n y).2
      let z : PointedSectionSimplex j G n := φ.app n x
      have hzσ : z.σ = SSet.yonedaEquiv.symm x ≫ f := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      let y₀ : stdSimplex.obj n.unop ⟶ classifiedFamilyTotal (z.σ ≫ j) :=
        pullback.lift
          (SSet.yonedaEquiv.symm y ≫ pullback.fst pointedSpacesProjection.{u} (uncurry (f ≫ j)))
          (lift (SSet.yonedaEquiv.symm y ≫ pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j)) ≫ fst S X)
            (𝟙 (stdSimplex.obj n.unop)))
          (by
            have hlift : lift (SSet.yonedaEquiv.symm y ≫
                  pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j)) ≫ fst S X)
                  (𝟙 (stdSimplex.obj n.unop)) ≫ (S ◁ SSet.yonedaEquiv.symm x) =
                SSet.yonedaEquiv.symm y ≫ pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j)) := by
              apply CartesianMonoidalCategory.hom_ext
              · simp
              · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
                  CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
                apply SSet.yonedaEquiv.injective
                rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp,
                  SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
                rfl
            have hR : lift (SSet.yonedaEquiv.symm y ≫
                  pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j)) ≫ fst S X)
                  (𝟙 (stdSimplex.obj n.unop)) ≫ uncurry (z.σ ≫ j) =
                SSet.yonedaEquiv.symm y ≫ pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j)) ≫
                  uncurry (f ≫ j) := by
              rw [hzσ, show uncurry ((SSet.yonedaEquiv.symm x ≫ f) ≫ j) =
                  (S ◁ SSet.yonedaEquiv.symm x) ≫ uncurry (f ≫ j) from by
                rw [Category.assoc, uncurry_natural_left],
                ← Category.assoc, hlift, Category.assoc]
            rw [hR, Category.assoc, ← pullback.condition])
      SSet.yonedaEquiv (y₀ ≫ z.sec)
     naturality m n α := by
      ext y
      dsimp only [TypeCat.Fun.toFun_apply]
      let π₂ := pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j))
      let x := (π₂.app m y).2
      let x' := (π₂.app n ((classifiedFamilyTotal (f ≫ j)).map α y)).2
      have hx' : x' = X.map α x := by
        have hn := ConcreteCategory.congr_hom (π₂.naturality α) y
        exact congrArg Prod.snd hn
      have hφ : φ.app n x' = (pointedSectionsOver j G).map α (φ.app m x) := by
        rw [hx']
        exact ConcreteCategory.congr_hom (φ.naturality α) x
      change SSet.yonedaEquiv (pullback.lift _ _ _ ≫ (φ.app n x').sec) =
        (simplicialUndercategory onePointSpaceVertex.{u}).map α (SSet.yonedaEquiv (_ ≫ (φ.app m x).sec))
      rw [map_yonedaEquiv_eq]
      congr 1
      refine (pullback_lift_comp_sec_congr hφ _ _ _).trans ?_
      change pullback.lift _ _ _ ≫ classifiedFamilyRestrictEq (stdSimplex.map α.unop) _ ≫ (φ.app m x).sec =
        stdSimplex.map α.unop ≫ pullback.lift _ _ _ ≫ (φ.app m x).sec
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (φ.app m x).sec) ?_).trans (Category.assoc _ _ _))
      have hyMap : SSet.yonedaEquiv.symm (((classifiedFamilyTotal ((φ ≫ pointedSectionsOverProj j G) ≫ j)).map α) y) =
          stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm y :=
        yonedaEquiv_symm_map_eq α y
      apply pullback.hom_ext
      · simp only [classifiedFamilyRestrictEq, Category.assoc, pullback.lift_fst]
        change SSet.yonedaEquiv.symm (((classifiedFamilyTotal ((φ ≫ pointedSectionsOverProj j G) ≫ j)).map α) y) ≫
            pullback.fst pointedSpacesProjection.{u} (uncurry (f ≫ j)) = _
        rw [hyMap, Category.assoc]
      · apply CartesianMonoidalCategory.hom_ext
        · simp only [classifiedFamilyRestrictEq, Category.assoc, pullback.lift_snd,
            pullback.lift_snd_assoc, CartesianMonoidalCategory.whiskerLeft_fst,
            CartesianMonoidalCategory.lift_fst]
          change SSet.yonedaEquiv.symm (((classifiedFamilyTotal ((φ ≫ pointedSectionsOverProj j G) ≫ j)).map α) y) ≫
              pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j)) ≫ fst S X = _
          rw [hyMap, Category.assoc]
        · simp [classifiedFamilyRestrictEq] },
   by
    apply SSet.hom_ext; intro n; ext y
    let π₂ := pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j))
    let z : PointedSectionSimplex j G n := φ.app n (π₂.app n y).2
    change pointedSpacesProjection.{u}.app n (SSet.yonedaEquiv (pullback.lift _ _ _ ≫ z.sec)) =
      (classifiedFamilyBaseProj (f ≫ j) ≫ G).app n y
    rw [← SSet.yonedaEquiv_comp, Category.assoc, z.proj, ← Category.assoc,
      classifiedFamilyBaseProj, pullback.lift_snd_assoc,
      CartesianMonoidalCategory.lift_fst]
    rw [show (SSet.yonedaEquiv.symm y ≫ pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j)) ≫ fst S X) ≫ G =
        SSet.yonedaEquiv.symm y ≫ classifiedFamilyBaseProj (f ≫ j) ≫ G from by
      simp [classifiedFamilyBaseProj, Category.assoc]]
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]⟩

private def pointedSectionsOverOfSec {B S X : SSet.{u + 1}}
    (j : B ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u})
    (f : X ⟶ B)
    (s : { s : classifiedFamilyTotal (f ≫ j) ⟶ simplicialUndercategory onePointSpaceVertex.{u} //
      s ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj (f ≫ j) ≫ G }) :
    X ⟶ pointedSectionsOver j G where
  app n := TypeCat.ofHom fun x ↦
    { σ := SSet.yonedaEquiv.symm x ≫ f
      sec := classifiedFamilyRestrictEq (SSet.yonedaEquiv.symm x) (Category.assoc _ _ _) ≫ s.val
      proj := (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) s.property).trans
        (by rw [← Category.assoc, classifiedFamilyRestrictEq_baseProj])) }
  naturality m n α := by
    ext x
    apply PointedSectionSimplex.ext
    · change SSet.yonedaEquiv.symm (X.map α x) ≫ f = stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm x ≫ f
      rw [yonedaEquiv_symm_map_eq, Category.assoc]
    · change classifiedFamilyRestrictEq (SSet.yonedaEquiv.symm (X.map α x)) _ ≫ s.val ≍
        classifiedFamilyRestrictEq (stdSimplex.map α.unop) _ ≫
          classifiedFamilyRestrictEq (SSet.yonedaEquiv.symm x) _ ≫ s.val
      rw [← Category.assoc, classifiedFamilyRestrictEq_comp]
      exact heq_classifiedFamilyRestrictEq_comp (yonedaEquiv_symm_map_eq α x) _ _ s.val

/-- Universal property of `pointedSectionsOver j G`: morphisms `X ⟶ pointedSectionsOver j G`
correspond bijectively to pairs `(f : X ⟶ B, s : classifiedFamilyTotal (f ≫ j) ⟶ E)` over `G`. -/
def pointedSectionsOverHomEquiv {B S : SSet.{u + 1}} (j : B ⟶ (ihom S).obj spaces.{u})
    (G : S ⟶ spaces.{u}) (X : SSet.{u + 1}) :
    (X ⟶ pointedSectionsOver j G) ≃
      Σ f : X ⟶ B,
        { s : classifiedFamilyTotal (f ≫ j) ⟶ simplicialUndercategory onePointSpaceVertex.{u} //
          s ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj (f ≫ j) ≫ G } where
  toFun φ := ⟨φ ≫ pointedSectionsOverProj j G, pointedSectionsOverToSec j G φ⟩
  invFun p := pointedSectionsOverOfSec j G p.1 p.2
  left_inv φ := by
    apply SSet.hom_ext; intro n; ext x
    have hσ : SSet.yonedaEquiv.symm x ≫ (φ ≫ pointedSectionsOverProj j G) = (φ.app n x).σ := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    apply PointedSectionSimplex.ext hσ
    let f := φ ≫ pointedSectionsOverProj j G
    have hEqSec : ∀ (z : PointedSectionSimplex j G n) (hz : φ.app n x = z)
        (hzσ : SSet.yonedaEquiv.symm x ≫ f = z.σ),
        HEq (classifiedFamilyRestrictEq (SSet.yonedaEquiv.symm x) (Category.assoc _ f j) ≫
            (pointedSectionsOverToSec j G φ).val) z.sec := by
      rintro ⟨σ, s, pr⟩ hz hzσ
      dsimp only at hzσ ⊢
      subst hzσ
      apply heq_of_eq
      apply SSet.hom_ext; intro k; ext w
      dsimp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app]
      let y := (classifiedFamilyRestrictEq (SSet.yonedaEquiv.symm x) (Category.assoc _ f j)).app k w
      let π₂ := pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j))
      let xw := (π₂.app k y).2
      let a : stdSimplex.obj k.unop ⟶ stdSimplex.obj n.unop :=
        SSet.yonedaEquiv.symm w ≫ pullback.snd pointedSpacesProjection.{u} _ ≫ snd S _
      let α : k.unop ⟶ n.unop := stdSimplex.objEquiv (SSet.yonedaEquiv a)
      have hα : stdSimplex.map α = a := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective
        change 𝟙 k.unop ≫ α = stdSimplex.objEquiv (SSet.yonedaEquiv a)
        rw [Category.id_comp]
      have hy : SSet.yonedaEquiv.symm y = SSet.yonedaEquiv.symm w ≫
          classifiedFamilyRestrictEq (SSet.yonedaEquiv.symm x) (Category.assoc _ f j) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hxw : xw = X.map α.op x := by
        have h1 : SSet.yonedaEquiv.symm xw = SSet.yonedaEquiv.symm y ≫ π₂ ≫ snd S X := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp,
            SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          rfl
        apply SSet.yonedaEquiv.symm.injective
        rw [h1, yonedaEquiv_symm_map_eq]
        change SSet.yonedaEquiv.symm y ≫ π₂ ≫ snd S X = stdSimplex.map α ≫ SSet.yonedaEquiv.symm x
        rw [hα, hy, Category.assoc, classifiedFamilyRestrictEq,
          pullback.lift_snd_assoc,
          show (pullback.snd pointedSpacesProjection.{u} (uncurry ((SSet.yonedaEquiv.symm x ≫ f) ≫ j)) ≫
              (S ◁ SSet.yonedaEquiv.symm x)) ≫ snd S X =
            (pullback.snd pointedSpacesProjection.{u} (uncurry ((SSet.yonedaEquiv.symm x ≫ f) ≫ j)) ≫
              snd S (stdSimplex.obj n.unop)) ≫ SSet.yonedaEquiv.symm x from by
            simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd],
          ← Category.assoc]
      have hnat : φ.app k xw = (pointedSectionsOver j G).map α.op (φ.app n x) := by
        rw [hxw]
        exact ConcreteCategory.congr_hom (φ.naturality α.op) x
      rw [hz] at hnat
      change SSet.yonedaEquiv (pullback.lift _ _ _ ≫ (φ.app k xw).sec) = s.app k w
      refine (congrArg SSet.yonedaEquiv (pullback_lift_comp_sec_congr hnat _ _ _)).trans ?_
      change SSet.yonedaEquiv (pullback.lift _ _ _ ≫
        classifiedFamilyRestrictEq (stdSimplex.map α) (Category.assoc _ _ _) ≫ s) = s.app k w
      refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ s) ?_))).trans (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
      apply pullback.hom_ext
      · simp only [classifiedFamilyRestrictEq, Category.assoc, pullback.lift_fst]
        change SSet.yonedaEquiv.symm y ≫ pullback.fst pointedSpacesProjection.{u} (uncurry (f ≫ j)) = _
        rw [hy, Category.assoc, classifiedFamilyRestrictEq, pullback.lift_fst]
      · apply CartesianMonoidalCategory.hom_ext
        · simp only [classifiedFamilyRestrictEq, Category.assoc, pullback.lift_snd,
            pullback.lift_snd_assoc, CartesianMonoidalCategory.whiskerLeft_fst,
            CartesianMonoidalCategory.lift_fst]
          change SSet.yonedaEquiv.symm y ≫ π₂ ≫ fst S X = _
          rw [hy, Category.assoc, classifiedFamilyRestrictEq, pullback.lift_snd_assoc]
          exact congrArg (SSet.yonedaEquiv.symm w ≫ ·)
            (by simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst])
        · simp [classifiedFamilyRestrictEq, hα, a]
    exact hEqSec (φ.app n x) rfl hσ
  right_inv p := by
    cases p with | mk f sp =>
    cases sp with | mk s hs =>
    have hf : pointedSectionsOverOfSec j G f ⟨s, hs⟩ ≫ pointedSectionsOverProj j G = f := by
      apply SSet.hom_ext; intro n; ext x
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ f) = f.app n x
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine Sigma.ext hf ?_
    have hheq : ∀ {f₁ f₂ : X ⟶ B} (h : f₁ = f₂)
        (s₁ : { s : classifiedFamilyTotal (f₁ ≫ j) ⟶ simplicialUndercategory onePointSpaceVertex.{u} //
          s ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj (f₁ ≫ j) ≫ G })
        (s₂ : { s : classifiedFamilyTotal (f₂ ≫ j) ⟶ simplicialUndercategory onePointSpaceVertex.{u} //
          s ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj (f₂ ≫ j) ≫ G }),
        s₁.val = classifiedFamilyRestrictEq (𝟙 X) (by rw [Category.id_comp, h]) ≫ s₂.val →
        HEq s₁ s₂ := by
      rintro f₁ f₂ rfl s₁ s₂ hEq
      apply heq_of_eq; apply Subtype.ext
      rw [hEq, classifiedFamilyRestrictEq_id, Category.id_comp]
    apply hheq hf
    apply SSet.hom_ext; intro n; ext y
    change SSet.yonedaEquiv ((pullback.lift _ _ _) ≫ classifiedFamilyRestrictEq _ _ ≫ s) =
      s.app n ((classifiedFamilyRestrictEq (𝟙 X) (by rw [Category.id_comp, hf])).app n y)
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    congr 1
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    have hyEq : SSet.yonedaEquiv.symm ((classifiedFamilyRestrictEq (𝟙 X) (by rw [Category.id_comp, hf])).app n y) =
        SSet.yonedaEquiv.symm y ≫ classifiedFamilyRestrictEq (𝟙 X) (by rw [Category.id_comp, hf]) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hyEq]
    apply pullback.hom_ext
    · simp [classifiedFamilyRestrictEq]
    · apply CartesianMonoidalCategory.hom_ext
      · simp [classifiedFamilyRestrictEq]
      · simp only [classifiedFamilyRestrictEq, Category.assoc, pullback.lift_snd_assoc,
          CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_snd_assoc,
          Category.id_comp, MonoidalCategory.whiskerLeft_id]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl

/-- Naturality of `pointedSectionsOverHomEquiv` in the probe `X`. -/
private theorem pointedSectionsOverHomEquiv_naturality {B S X' X : SSet.{u + 1}}
    (j : B ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u})
    (k : X' ⟶ X) (φ : X ⟶ pointedSectionsOver j G) :
    (pointedSectionsOverHomEquiv j G X' (k ≫ φ)).1 =
      k ≫ (pointedSectionsOverHomEquiv j G X φ).1 ∧
    (pointedSectionsOverHomEquiv j G X' (k ≫ φ)).2.val =
      classifiedFamilyRestrictEq k (by
        change ((k ≫ φ) ≫ pointedSectionsOverProj j G) ≫ j = k ≫ ((φ ≫ pointedSectionsOverProj j G) ≫ j)
        rw [Category.assoc, Category.assoc, Category.assoc]) ≫ (pointedSectionsOverHomEquiv j G X φ).2.val := by
  refine ⟨Category.assoc k φ _, ?_⟩
  let f := φ ≫ pointedSectionsOverProj j G
  let f' := (k ≫ φ) ≫ pointedSectionsOverProj j G
  have hkEq : f' ≫ j = k ≫ (f ≫ j) := by dsimp only [f', f]; rw [Category.assoc, Category.assoc, Category.assoc]
  apply SSet.hom_ext; intro n; ext y
  change SSet.yonedaEquiv (_ ≫ ((k ≫ φ).app n _).sec) =
    SSet.yonedaEquiv (_ ≫ (φ.app n _).sec)
  let y' := (classifiedFamilyRestrictEq k hkEq).app n y
  have hy' : SSet.yonedaEquiv.symm y' = SSet.yonedaEquiv.symm y ≫
      classifiedFamilyRestrictEq k hkEq := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hxEq : ((pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j))).app n y').2 =
      k.app n ((pullback.snd pointedSpacesProjection.{u} (uncurry (f' ≫ j))).app n y).2 := by
    apply SSet.yonedaEquiv.symm.injective
    have h1 : SSet.yonedaEquiv.symm ((pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j))).app n y').2 =
        SSet.yonedaEquiv.symm y' ≫ pullback.snd _ _ ≫ snd S X := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have h2 : SSet.yonedaEquiv.symm (k.app n ((pullback.snd pointedSpacesProjection.{u}
          (uncurry (f' ≫ j))).app n y).2) =
        SSet.yonedaEquiv.symm y ≫ pullback.snd _ _ ≫ snd S X' ≫ k := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← Category.assoc, ← Category.assoc,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have h3 : classifiedFamilyRestrictEq k hkEq ≫ pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j)) ≫
        snd S X = pullback.snd pointedSpacesProjection.{u} (uncurry (f' ≫ j)) ≫ snd S X' ≫ k := by
      rw [classifiedFamilyRestrictEq, pullback.lift_snd_assoc]
      exact (Category.assoc _ _ _).trans (congrArg (pullback.snd _ _ ≫ ·)
        (CartesianMonoidalCategory.whiskerLeft_snd S k))
    rw [h1, h2, hy', Category.assoc]
    exact congrArg (SSet.yonedaEquiv.symm y ≫ ·) h3
  have hcomp : ∀ (x' : X'.obj n) (x : X.obj n) (hx : x = k.app n x')
      (g₁ : stdSimplex.obj n.unop ⟶ classifiedFamilyTotal (((k ≫ φ).app n x').σ ≫ j))
      (g₂ : stdSimplex.obj n.unop ⟶ classifiedFamilyTotal ((φ.app n x).σ ≫ j))
      (hg1 : g₁ ≫ pullback.fst _ _ = g₂ ≫ pullback.fst _ _)
      (hg2 : g₁ ≫ pullback.snd _ _ = g₂ ≫ pullback.snd _ _),
      SSet.yonedaEquiv (g₁ ≫ ((k ≫ φ).app n x').sec) = SSet.yonedaEquiv (g₂ ≫ (φ.app n x).sec) := by
    intro x' x hx g₁ g₂ hg1 hg2
    subst hx
    congr 1
    have hg : g₁ = g₂ := pullback.hom_ext hg1 hg2
    rw [hg]
    rfl
  apply hcomp _ _ hxEq
  · change (pullback.lift _ _ _ ≫ pullback.fst _ _) = (pullback.lift _ _ _ ≫ pullback.fst _ _)
    simp only [pullback.lift_fst]
    change SSet.yonedaEquiv.symm y ≫ pullback.fst pointedSpacesProjection.{u} (uncurry (f' ≫ j)) =
      SSet.yonedaEquiv.symm y' ≫ pullback.fst pointedSpacesProjection.{u} (uncurry (f ≫ j))
    rw [hy']
    exact (congrArg (SSet.yonedaEquiv.symm y ≫ ·)
      (pullback.lift_fst (pullback.fst pointedSpacesProjection.{u} (uncurry (f' ≫ j))) _ _).symm).trans
      (Category.assoc _ _ _).symm
  · change (pullback.lift _ _ _ ≫ pullback.snd _ _) = (pullback.lift _ _ _ ≫ pullback.snd _ _)
    simp only [pullback.lift_snd]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [CartesianMonoidalCategory.lift_fst]
      change SSet.yonedaEquiv.symm y ≫ classifiedFamilyBaseProj (f' ≫ j) =
        SSet.yonedaEquiv.symm y' ≫ classifiedFamilyBaseProj (f ≫ j)
      rw [hy']
      exact (congrArg (SSet.yonedaEquiv.symm y ≫ ·) (classifiedFamilyRestrictEq_baseProj k hkEq).symm).trans
        (Category.assoc _ _ _).symm
    · simp

/-- When `S ≅ nerve C`, `pointedSectionsOverProj j G` is a right fibration over `B`. -/
private theorem rightFibrations_pointedSectionsOverProj {B S : SSet.{u + 1}}
    {C : Type (u + 1)} [SmallCategory C] (e : S ≅ nerve C)
    (j : B ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u}) :
    rightFibrations (pointedSectionsOverProj j G) := by
  rintro _ _ _ @⟨n, k, hk⟩
  refine ⟨fun {t σ} sq ↦ ?_⟩
  let i : (Λ[n + 1, k] : SSet.{u + 1}) ⟶ Δ[n + 1] := (SSet.horn (n + 1) k).ι
  have hi_right : rightAnodyneExtensions i := fun _ _ q hq ↦ hq _ (rightHornInclusions.intro k hk)
  have hi_mono : Mono i := inferInstance
  have htf : (pointedSectionsOverHomEquiv j G _ t).1 = i ≫ σ := sq.w
  let s₀ : classifiedFamilyTotal (i ≫ (σ ≫ j)) ⟶
      simplicialUndercategory onePointSpaceVertex.{u} :=
    classifiedFamilyRestrictEq (𝟙 _) (by rw [Category.id_comp, htf, Category.assoc]) ≫
      (pointedSectionsOverHomEquiv j G _ t).2.val
  have hs₀_proj : s₀ ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj (i ≫ (σ ≫ j)) ≫ G :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointedSectionsOverHomEquiv j G _ t).2.property).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G) (classifiedFamilyRestrictEq_baseProj (𝟙 _) _))))
  let iOver : Over.mk (classifiedFamilyBaseProj (i ≫ (σ ≫ j))) ⟶
      Over.mk (classifiedFamilyBaseProj (σ ≫ j)) :=
    Over.homMk (classifiedFamilyRestrict i (σ ≫ j)) (classifiedFamilyRestrict_baseProj i (σ ≫ j))
  have hiOver_cof : covariantCofibrations S iOver :=
    (covariantCofibrations_iff iOver).2 (mono_classifiedFamilyRestrict i (σ ≫ j))
  have hiOver_eq : covariantHEquivalences S iOver := by
    apply covariantHEquivalences_classifiedFamilyRestrict_of_baseIso_pointwise e i (σ ≫ j)
    intro s
    have hp := leftFibrations.of_isPullback
      (IsPullback.of_hasPullback pointedSpacesProjection.{u} ((σ ≫ j) ≫ evalAtVertex s spaces.{u}))
      leftFibrations_pointedSpacesProjection.{u}
    exact simplicialGeometricWeakEquivalences_pullback_fst_of_rightAnodyne hp hi_right
  let qObj : Over S := Over.mk (pullback.snd pointedSpacesProjection.{u} G)
  have hqOver : covariantHFibrations S (Over.homMk qObj.hom (Category.comp_id _) : qObj ⟶ Over.mk (𝟙 S)) :=
    covariantHFibrations_terminal_of_leftFibrations qObj
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        leftFibrations_pointedSpacesProjection.{u})
  let topOver : Over.mk (classifiedFamilyBaseProj (i ≫ (σ ≫ j))) ⟶ qObj :=
    Over.homMk (pullback.lift s₀ (classifiedFamilyBaseProj (i ≫ (σ ≫ j))) hs₀_proj)
      (pullback.lift_snd _ _ _)
  let botOver : Over.mk (classifiedFamilyBaseProj (σ ≫ j)) ⟶ Over.mk (𝟙 S) :=
    Over.homMk (classifiedFamilyBaseProj (σ ≫ j)) (Category.comp_id _)
  have hsqOver : CommSq topOver iOver
      (Over.homMk qObj.hom (Category.comp_id _) : qObj ⟶ Over.mk (𝟙 S)) botOver := ⟨by
    apply Over.OverMorphism.ext
    simp [topOver, iOver, qObj, botOver, classifiedFamilyRestrict_baseProj]⟩
  obtain ⟨F⟩ := ((hqOver iOver ⟨hiOver_cof, hiOver_eq⟩).sq_hasLift hsqOver).exists_lift
  let s : classifiedFamilyTotal (σ ≫ j) ⟶ simplicialUndercategory onePointSpaceVertex.{u} :=
    F.l.left ≫ pullback.fst pointedSpacesProjection.{u} G
  have hs_proj : s ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj (σ ≫ j) ≫ G := by
    dsimp only [s]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ G) F.l.w
  let l : (Δ[n + 1] : SSet.{u + 1}) ⟶ pointedSectionsOver j G :=
    (pointedSectionsOverHomEquiv j G Δ[n + 1]).symm ⟨σ, ⟨s, hs_proj⟩⟩
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply (pointedSectionsOverHomEquiv j G _).injective
    have hnat := pointedSectionsOverHomEquiv_naturality j G i l
    have hinv := (pointedSectionsOverHomEquiv j G Δ[n + 1]).apply_symm_apply ⟨σ, ⟨s, hs_proj⟩⟩
    have h1 : (pointedSectionsOverHomEquiv j G _ (i ≫ l)).1 = (pointedSectionsOverHomEquiv j G _ t).1 := by
      rw [hnat.1, hinv]; exact htf.symm
    refine Sigma.ext h1 ?_
    have hfac := congrArg (·.left ≫ pullback.fst pointedSpacesProjection.{u} G) F.fac_left
    simp only [iOver, topOver, Over.comp_left, Over.homMk_left, Category.assoc,
      pullback.lift_fst] at hfac
    have hheq : ∀ {f₁ f₂ : (Λ[n + 1, k] : SSet.{u + 1}) ⟶ B} (hf : f₁ = f₂)
        (s₁ : { s : classifiedFamilyTotal (f₁ ≫ j) ⟶ simplicialUndercategory onePointSpaceVertex.{u} //
          s ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj (f₁ ≫ j) ≫ G })
        (s₂ : { s : classifiedFamilyTotal (f₂ ≫ j) ⟶ simplicialUndercategory onePointSpaceVertex.{u} //
          s ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj (f₂ ≫ j) ≫ G }),
        classifiedFamilyRestrictEq (𝟙 _) (by rw [Category.id_comp, hf]) ≫ s₂.val = s₁.val →
        HEq s₁ s₂ := by
      rintro f₁ f₂ rfl s₁ s₂ hEq
      apply heq_of_eq; apply Subtype.ext
      rw [← hEq, classifiedFamilyRestrictEq_id, Category.id_comp]
    apply hheq h1
    rw [hnat.2]
    have hl_sec : (pointedSectionsOverHomEquiv j G Δ[n + 1] l).2.val =
        classifiedFamilyRestrictEq (𝟙 Δ[n + 1]) (by
          rw [Category.id_comp]; exact congrArg (· ≫ j) (congrArg Sigma.fst hinv)) ≫ s := by
      have h : ∀ (p q : Σ f : (Δ[n + 1] : SSet.{u + 1}) ⟶ B,
            { s : classifiedFamilyTotal (f ≫ j) ⟶ simplicialUndercategory onePointSpaceVertex.{u} //
              s ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj (f ≫ j) ≫ G })
          (hpq : p = q),
          p.2.val = classifiedFamilyRestrictEq (𝟙 Δ[n + 1]) (by
            rw [Category.id_comp]; exact congrArg (· ≫ j) (congrArg Sigma.fst hpq)) ≫ q.2.val := by
        rintro p _ rfl
        rw [classifiedFamilyRestrictEq_id, Category.id_comp]
      exact h _ _ hinv
    rw [hl_sec]
    have heq1 : ∀ (hp₁ : ((pointedSectionsOverHomEquiv j G _ (i ≫ l)).1) ≫ j =
            i ≫ (((pointedSectionsOverHomEquiv j G Δ[n + 1] l).1) ≫ j))
          (hp₂ : ((pointedSectionsOverHomEquiv j G Δ[n + 1] l).1) ≫ j = 𝟙 Δ[n + 1] ≫ (σ ≫ j)),
        classifiedFamilyRestrictEq i hp₁ ≫ classifiedFamilyRestrictEq (𝟙 Δ[n + 1]) hp₂ =
        classifiedFamilyRestrictEq (𝟙 _) (by
          rw [Category.id_comp, hnat.1, congrArg Sigma.fst hinv, Category.assoc]) ≫
          classifiedFamilyRestrict i (σ ≫ j) := by
      intro hp₁ hp₂
      apply pullback.hom_ext
      · simp [classifiedFamilyRestrictEq, classifiedFamilyRestrict]
      · apply CartesianMonoidalCategory.hom_ext
        · simp [classifiedFamilyRestrictEq, classifiedFamilyRestrict]
        · simp [classifiedFamilyRestrictEq, classifiedFamilyRestrict]
    symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) (heq1 _ _)).trans ?_)
    rw [Category.assoc]
    dsimp only [s]
    rw [hfac]
    dsimp only [s₀]
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp [classifiedFamilyRestrictEq]
    · simp [classifiedFamilyRestrictEq]
  · change (pointedSectionsOverHomEquiv j G Δ[n + 1] l).1 = σ
    rw [Equiv.apply_symm_apply]

/-- Canonical isomorphism `classifiedFamilyTotal b ⊗ T ≅ classifiedFamilyTotal (fst K T ≫ b)`. -/
private def classifiedFamilyTensorIso {S K : SSet.{u + 1}}
    (b : K ⟶ (ihom S).obj spaces.{u}) (T : SSet.{u + 1}) :
    classifiedFamilyTotal b ⊗ T ≅ classifiedFamilyTotal (fst K T ≫ b) where
  hom :=
    pullback.lift
      (fst (classifiedFamilyTotal b) T ≫ pullback.fst pointedSpacesProjection.{u} (uncurry b))
      ((pullback.snd pointedSpacesProjection.{u} (uncurry b) ▷ T) ≫ (α_ S K T).hom)
      (by
        rw [Category.assoc, pullback.condition, uncurry_natural_left, ← Category.assoc,
          ← Category.assoc ((pullback.snd _ _ ▷ T) ≫ _)]
        refine congrArg (· ≫ uncurry b) ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp)
  inv :=
    lift
      (pullback.lift
        (pullback.fst pointedSpacesProjection.{u} (uncurry (fst K T ≫ b)))
        (pullback.snd pointedSpacesProjection.{u} (uncurry (fst K T ≫ b)) ≫ (S ◁ fst K T))
        (by rw [Category.assoc, ← uncurry_natural_left, pullback.condition]))
      (pullback.snd pointedSpacesProjection.{u} (uncurry (fst K T ≫ b)) ≫ snd S (K ⊗ T) ≫ snd K T)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply pullback.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem classifiedFamilyTensorIso_hom_baseProj {S K : SSet.{u + 1}}
    (b : K ⟶ (ihom S).obj spaces.{u}) (T : SSet.{u + 1}) :
    (classifiedFamilyTensorIso b T).hom ≫ classifiedFamilyBaseProj (fst K T ≫ b) =
      fst (classifiedFamilyTotal b) T ≫ classifiedFamilyBaseProj b := by
  simp [classifiedFamilyTensorIso, classifiedFamilyBaseProj]

private theorem classifiedFamilyTensorIso_inv_baseProj {S K : SSet.{u + 1}}
    (b : K ⟶ (ihom S).obj spaces.{u}) (T : SSet.{u + 1}) :
    (classifiedFamilyTensorIso b T).inv ≫ fst (classifiedFamilyTotal b) T ≫ classifiedFamilyBaseProj b =
      classifiedFamilyBaseProj (fst K T ≫ b) := by
  simp [classifiedFamilyTensorIso, classifiedFamilyBaseProj]

private theorem pointedSectionsOverHomEquiv_fst {B S X : SSet.{u + 1}}
    (j : B ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u}) (φ : X ⟶ pointedSectionsOver j G) :
    (pointedSectionsOverHomEquiv j G X φ).1 = φ ≫ pointedSectionsOverProj j G := rfl

private def pointedSectionsOverSectionTo {B S K : SSet.{u + 1}}
    (j : B ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u}) (f : K ⟶ B) (T : SSet.{u + 1})
    (h : T ⟶ sectionSpace (pointedSectionsOverProj j G) f) :
    T ⟶ sectionSpace pointedSpacesProjection.{u} (classifiedFamilyBaseProj (f ≫ j) ≫ G) :=
  let g := sectionSpaceHomEquiv (pointedSectionsOverProj j G) f T h
  let p := pointedSectionsOverHomEquiv j G (K ⊗ T) g.val
  have hpf : p.1 = fst K T ≫ f := (pointedSectionsOverHomEquiv_fst j G g.val).trans g.property
  let s : classifiedFamilyTotal (f ≫ j) ⊗ T ⟶ simplicialUndercategory onePointSpaceVertex.{u} :=
    (classifiedFamilyTensorIso (f ≫ j) T).hom ≫
      classifiedFamilyRestrictEq (𝟙 (K ⊗ T)) (by rw [Category.id_comp, hpf, Category.assoc]) ≫
      p.2.val
  (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj (f ≫ j) ≫ G) T).symm
    ⟨s, by
      dsimp only [s]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) p.2.property).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ G) (classifiedFamilyRestrictEq_baseProj _ _)))))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G)
          (classifiedFamilyTensorIso_hom_baseProj (f ≫ j) T)).trans (Category.assoc _ _ _))))⟩

private def pointedSectionsOverSectionOf {B S K : SSet.{u + 1}}
    (j : B ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u}) (f : K ⟶ B) (T : SSet.{u + 1})
    (h : T ⟶ sectionSpace pointedSpacesProjection.{u} (classifiedFamilyBaseProj (f ≫ j) ≫ G)) :
    T ⟶ sectionSpace (pointedSectionsOverProj j G) f :=
  let g := sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj (f ≫ j) ≫ G) T h
  let s' : classifiedFamilyTotal ((fst K T ≫ f) ≫ j) ⟶
      simplicialUndercategory onePointSpaceVertex.{u} :=
    classifiedFamilyRestrictEq (𝟙 (K ⊗ T)) (by rw [Category.id_comp, Category.assoc]) ≫
      (classifiedFamilyTensorIso (f ≫ j) T).inv ≫ g.val
  let φ : K ⊗ T ⟶ pointedSectionsOver j G :=
    (pointedSectionsOverHomEquiv j G (K ⊗ T)).symm
      ⟨fst K T ≫ f, ⟨s', by
        dsimp only [s']
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) g.property).trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ G) (classifiedFamilyTensorIso_inv_baseProj (f ≫ j) T)))))).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G)
            (classifiedFamilyRestrictEq_baseProj _ _))))⟩⟩
  (sectionSpaceHomEquiv (pointedSectionsOverProj j G) f T).symm
    ⟨φ, by
      change (pointedSectionsOverHomEquiv j G (K ⊗ T) φ).1 = fst K T ≫ f
      rw [Equiv.apply_symm_apply]⟩

private theorem classifiedFamilyRestrictEq_eq_of_eq {S K K' : SSet.{u + 1}}
    {i₁ i₂ : K' ⟶ K} {b' : K' ⟶ (ihom S).obj spaces.{u}} {b : K ⟶ (ihom S).obj spaces.{u}}
    (h₁ : b' = i₁ ≫ b) (h₂ : b' = i₂ ≫ b) (hi : i₁ = i₂) :
    classifiedFamilyRestrictEq i₁ h₁ = classifiedFamilyRestrictEq i₂ h₂ := by
  subst hi; rfl

private def pointedSectionsOverSectionEquiv {B S K : SSet.{u + 1}}
    (j : B ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u}) (f : K ⟶ B) (T : SSet.{u + 1}) :
    (T ⟶ sectionSpace (pointedSectionsOverProj j G) f) ≃
      (T ⟶ sectionSpace pointedSpacesProjection.{u} (classifiedFamilyBaseProj (f ≫ j) ≫ G)) where
  toFun := pointedSectionsOverSectionTo j G f T
  invFun := pointedSectionsOverSectionOf j G f T
  left_inv h := by
    apply (sectionSpaceHomEquiv (pointedSectionsOverProj j G) f T).injective
    apply Subtype.ext
    dsimp only [pointedSectionsOverSectionOf]
    rw [Equiv.apply_symm_apply]
    apply (pointedSectionsOverHomEquiv j G (K ⊗ T)).injective
    rw [Equiv.apply_symm_apply]
    let g := sectionSpaceHomEquiv (pointedSectionsOverProj j G) f T h
    have h1 : fst K T ≫ f = (pointedSectionsOverHomEquiv j G (K ⊗ T) g.val).1 := g.property.symm
    refine Sigma.ext h1 ?_
    have hheq : ∀ {f₁ f₂ : K ⊗ T ⟶ B} (hf : f₁ = f₂)
        (s₁ : { s : classifiedFamilyTotal (f₁ ≫ j) ⟶ simplicialUndercategory onePointSpaceVertex.{u} //
          s ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj (f₁ ≫ j) ≫ G })
        (s₂ : { s : classifiedFamilyTotal (f₂ ≫ j) ⟶ simplicialUndercategory onePointSpaceVertex.{u} //
          s ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj (f₂ ≫ j) ≫ G }),
        s₁.val = classifiedFamilyRestrictEq (𝟙 _) (by rw [Category.id_comp, hf]) ≫ s₂.val →
        HEq s₁ s₂ := by
      rintro f₁ f₂ rfl s₁ s₂ hEq
      apply heq_of_eq; apply Subtype.ext
      rw [hEq, classifiedFamilyRestrictEq_id, Category.id_comp]
    apply hheq h1
    dsimp only [pointedSectionsOverSectionTo]
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [Iso.inv_hom_id_assoc, ← Category.assoc, classifiedFamilyRestrictEq_comp]
    exact congrArg (· ≫ _) (classifiedFamilyRestrictEq_eq_of_eq _ _ (Category.id_comp _))
  right_inv h := by
    apply (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj (f ≫ j) ≫ G) T).injective
    apply Subtype.ext
    dsimp only [pointedSectionsOverSectionTo, pointedSectionsOverSectionOf]
    rw [Equiv.apply_symm_apply]
    dsimp only
    let g := sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj (f ≫ j) ≫ G) T h
    let s' : classifiedFamilyTotal ((fst K T ≫ f) ≫ j) ⟶
        simplicialUndercategory onePointSpaceVertex.{u} :=
      classifiedFamilyRestrictEq (𝟙 (K ⊗ T)) (by rw [Category.id_comp, Category.assoc]) ≫
        (classifiedFamilyTensorIso (f ≫ j) T).inv ≫ g.val
    have hs' : s' ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj ((fst K T ≫ f) ≫ j) ≫ G :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) g.property).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ G) (classifiedFamilyTensorIso_inv_baseProj (f ≫ j) T)))))).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G)
          (classifiedFamilyRestrictEq_baseProj _ _))))
    have hinv : pointedSectionsOverHomEquiv j G (K ⊗ T)
        ((sectionSpaceHomEquiv (pointedSectionsOverProj j G) f T
          ((sectionSpaceHomEquiv (pointedSectionsOverProj j G) f T).symm
            ⟨(pointedSectionsOverHomEquiv j G (K ⊗ T)).symm ⟨fst K T ≫ f, ⟨s', hs'⟩⟩, by
              change (pointedSectionsOverHomEquiv j G (K ⊗ T) _).1 = fst K T ≫ f
              rw [Equiv.apply_symm_apply]⟩)).val) =
        ⟨fst K T ≫ f, ⟨s', hs'⟩⟩ := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h_val : ∀ (p q : Σ g : K ⊗ T ⟶ B,
          { s : classifiedFamilyTotal (g ≫ j) ⟶ simplicialUndercategory onePointSpaceVertex.{u} //
            s ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj (g ≫ j) ≫ G })
        (hpq : p = q) (hp : fst K T ≫ (f ≫ j) = 𝟙 (K ⊗ T) ≫ (p.1 ≫ j)),
        classifiedFamilyRestrictEq (𝟙 (K ⊗ T)) hp ≫ p.2.val =
          classifiedFamilyRestrictEq (𝟙 (K ⊗ T)) (by rw [hp, congrArg Sigma.fst hpq]) ≫ q.2.val := by
      rintro p _ rfl _; rfl
    rw [h_val _ _ hinv _]
    dsimp only [s']
    rw [← Category.assoc (classifiedFamilyRestrictEq (𝟙 (K ⊗ T)) _), classifiedFamilyRestrictEq_comp,
      classifiedFamilyRestrictEq_eq_of_eq _ (Category.id_comp _).symm (Category.id_comp _),
      classifiedFamilyRestrictEq_id, Category.id_comp, Iso.hom_inv_id_assoc]

private theorem classifiedFamilyTensorIso_whiskerLeft {S K T' T : SSet.{u + 1}}
    (b : K ⟶ (ihom S).obj spaces.{u}) (k : T' ⟶ T) :
    (classifiedFamilyTotal b ◁ k) ≫ (classifiedFamilyTensorIso b T).hom =
      (classifiedFamilyTensorIso b T').hom ≫
        classifiedFamilyRestrictEq (K ◁ k) (by rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]) := by
  dsimp only [classifiedFamilyTensorIso, classifiedFamilyRestrictEq]
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
      pullback.lift_snd_assoc]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
        CartesianMonoidalCategory.associator_hom_fst,
        CartesianMonoidalCategory.whiskerRight_fst_assoc,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.associator_hom_snd_fst,
          CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.whiskerRight_fst_assoc,
          CartesianMonoidalCategory.whiskerLeft_fst_assoc]
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.associator_hom_snd_snd,
          CartesianMonoidalCategory.whiskerRight_snd]
        rw [CartesianMonoidalCategory.associator_hom_snd_snd_assoc,
          CartesianMonoidalCategory.whiskerRight_snd_assoc]

private theorem pointedSectionsOverSectionTo_val {B S K : SSet.{u + 1}}
    (j : B ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u}) (f : K ⟶ B) (T : SSet.{u + 1})
    (h : T ⟶ sectionSpace (pointedSectionsOverProj j G) f) :
    (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj (f ≫ j) ≫ G) T
      (pointedSectionsOverSectionTo j G f T h)).val =
    (classifiedFamilyTensorIso (f ≫ j) T).hom ≫
      classifiedFamilyRestrictEq (𝟙 (K ⊗ T)) (by
        rw [Category.id_comp, pointedSectionsOverHomEquiv_fst,
          (sectionSpaceHomEquiv (pointedSectionsOverProj j G) f T h).property, Category.assoc]) ≫
      (pointedSectionsOverHomEquiv j G (K ⊗ T)
        (sectionSpaceHomEquiv (pointedSectionsOverProj j G) f T h).val).2.val := by
  dsimp only [pointedSectionsOverSectionTo]
  rw [Equiv.apply_symm_apply]

private theorem pointedSectionsOverSectionEquiv_naturality {B S K : SSet.{u + 1}}
    (j : B ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u}) (f : K ⟶ B)
    {T' T : SSet.{u + 1}} (k : T' ⟶ T)
    (h : T ⟶ sectionSpace (pointedSectionsOverProj j G) f) :
    pointedSectionsOverSectionEquiv j G f T' (k ≫ h) =
      k ≫ pointedSectionsOverSectionEquiv j G f T h := by
  apply (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj (f ≫ j) ≫ G) T').injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter]
  change (sectionSpaceHomEquiv pointedSpacesProjection.{u}
      (classifiedFamilyBaseProj (f ≫ j) ≫ G) T' (pointedSectionsOverSectionTo j G f T' (k ≫ h))).val =
    (classifiedFamilyTotal (f ≫ j) ◁ k) ≫
      (sectionSpaceHomEquiv pointedSpacesProjection.{u}
        (classifiedFamilyBaseProj (f ≫ j) ≫ G) T (pointedSectionsOverSectionTo j G f T h)).val
  rw [pointedSectionsOverSectionTo_val, pointedSectionsOverSectionTo_val]
  have hk : (sectionSpaceHomEquiv (pointedSectionsOverProj j G) f T' (k ≫ h)).val =
      (K ◁ k) ≫ (sectionSpaceHomEquiv (pointedSectionsOverProj j G) f T h).val := by
    rw [sectionSpaceHomEquiv_comp_parameter]
  have hnat := pointedSectionsOverHomEquiv_naturality j G (K ◁ k)
    (sectionSpaceHomEquiv (pointedSectionsOverProj j G) f T h).val
  have hval : ∀ (φ₁ φ₂ : K ⊗ T' ⟶ pointedSectionsOver j G) (hφ : φ₁ = φ₂)
      (hp : fst K T' ≫ (f ≫ j) = 𝟙 (K ⊗ T') ≫ ((pointedSectionsOverHomEquiv j G (K ⊗ T') φ₁).1 ≫ j)),
      classifiedFamilyRestrictEq (𝟙 (K ⊗ T')) hp ≫ (pointedSectionsOverHomEquiv j G (K ⊗ T') φ₁).2.val =
      classifiedFamilyRestrictEq (𝟙 (K ⊗ T')) (by rw [hp, hφ]) ≫
        (pointedSectionsOverHomEquiv j G (K ⊗ T') φ₂).2.val := by
    rintro φ _ rfl _; rfl
  rw [← Category.assoc (classifiedFamilyTotal (f ≫ j) ◁ k),
    classifiedFamilyTensorIso_whiskerLeft (f ≫ j) k,
    Category.assoc (classifiedFamilyTensorIso (f ≫ j) T').hom]
  refine congrArg ((classifiedFamilyTensorIso (f ≫ j) T').hom ≫ ·) ?_
  rw [hval _ _ hk _, hnat.2]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ((classifiedFamilyRestrictEq_comp _ _ _ _).trans
      ((classifiedFamilyRestrictEq_eq_of_eq _ _ ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
        (classifiedFamilyRestrictEq_comp _ _ _ _).symm))).trans (Category.assoc _ _ _))

/-- Universal identification of `sectionSpace (pointedSectionsOverProj j G) f` with
`sectionSpace pointedSpacesProjection (classifiedFamilyBaseProj (f ≫ j) ≫ G)`. -/
private def pointedSectionsOverSectionIso {B S K : SSet.{u + 1}}
    (j : B ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u}) (f : K ⟶ B) :
    sectionSpace (pointedSectionsOverProj j G) f ≅
      sectionSpace pointedSpacesProjection.{u} (classifiedFamilyBaseProj (f ≫ j) ≫ G) where
  hom := pointedSectionsOverSectionEquiv j G f _ (𝟙 _)
  inv := (pointedSectionsOverSectionEquiv j G f _).symm (𝟙 _)
  hom_inv_id := by
    apply (pointedSectionsOverSectionEquiv j G f _).injective
    rw [pointedSectionsOverSectionEquiv_naturality, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← pointedSectionsOverSectionEquiv_naturality, Category.comp_id, Equiv.apply_symm_apply]

private theorem comp_pointedSectionsOverSectionIso_hom {B S K T : SSet.{u + 1}}
    (j : B ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u}) (f : K ⟶ B)
    (φ : T ⟶ sectionSpace (pointedSectionsOverProj j G) f) :
    φ ≫ (pointedSectionsOverSectionIso j G f).hom =
      pointedSectionsOverSectionEquiv j G f T φ := by
  rw [pointedSectionsOverSectionIso, ← pointedSectionsOverSectionEquiv_naturality, Category.comp_id]

/-- The morphism of right fibrations over `B` from `pullback (fatOvercategoryProjection (const G_v)) j`
to `pointedSectionsOver j G` induced by lifting the universal fat-join prism. -/
private def fatSectionsToPointedSectionsOver {B S : SSet.{u + 1}}
    (j : B ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u}) :
    Over.mk (pullback.snd (fatOvercategoryProjection
      (SSet.const (functionSpaceVertexEquiv S spaces.{u} G) : Δ[0] ⟶ (ihom S).obj spaces.{u})) j) ⟶
      Over.mk (pointedSectionsOverProj j G) := by
  let vG := functionSpaceVertexEquiv S spaces.{u} G
  let P := pullback (fatOvercategoryProjection (SSet.const vG : Δ[0] ⟶ (ihom S).obj spaces.{u})) j
  let πP : P ⟶ B := pullback.snd (fatOvercategoryProjection (SSet.const vG)) j
  let secP : (Δ[0] : SSet.{u + 1}) ⟶ diagramFatSections (πP ≫ j) G :=
    (sectionSpaceHomEquiv (fatOvercategoryProjection (SSet.const vG)) (πP ≫ j) Δ[0]).symm
      ⟨fst P Δ[0] ≫ pullback.fst (fatOvercategoryProjection (SSet.const vG)) j,
        by rw [Category.assoc, pullback.condition]⟩
  let sP_map : (Δ[0] : SSet.{u + 1}) ⟶
      sectionSpace pointedSpacesProjection.{u} (classifiedFamilyBaseProj (πP ≫ j) ≫ G) :=
    secP ≫ diagramFatSectionToPointedSections (πP ≫ j) G
  let sP : classifiedFamilyTotal (πP ≫ j) ⟶ simplicialUndercategory onePointSpaceVertex.{u} :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
      (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj (πP ≫ j) ≫ G) Δ[0] sP_map).val
  have hsP : sP ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj (πP ≫ j) ≫ G := by
    dsimp only [sP]
    rw [Category.assoc, (sectionSpaceHomEquiv _ _ _ sP_map).property,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  let Ψ : P ⟶ pointedSectionsOver j G :=
    (pointedSectionsOverHomEquiv j G P).symm ⟨πP, ⟨sP, hsP⟩⟩
  exact Over.homMk Ψ (by
    change (pointedSectionsOverHomEquiv j G P Ψ).1 = πP
    rw [Equiv.apply_symm_apply])

/-- Compatibility of the universal prism over `pullback pFat j` with the prism over `f ≫ j`. -/
private theorem fatSectionsToPointedSectionsOver_prism_eq {B S K : SSet.{u + 1}}
    (j : B ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u}) (f : K ⟶ B) :
    let vG := functionSpaceVertexEquiv S spaces.{u} G
    let P := pullback (fatOvercategoryProjection (SSet.const vG : Δ[0] ⟶ (ihom S).obj spaces.{u})) j
    let πP : P ⟶ B := pullback.snd (fatOvercategoryProjection (SSet.const vG)) j
    let T := diagramFatSections (f ≫ j) G
    let bc := sectionSpaceBaseChange (fatOvercategoryProjection (SSet.const vG)) j f (f ≫ j) rfl
    let secP : (Δ[0] : SSet.{u + 1}) ⟶ diagramFatSections (πP ≫ j) G :=
      (sectionSpaceHomEquiv (fatOvercategoryProjection (SSet.const vG)) (πP ≫ j) Δ[0]).symm
        ⟨fst P Δ[0] ≫ pullback.fst (fatOvercategoryProjection (SSet.const vG)) j,
          by rw [Category.assoc, pullback.condition]⟩
    let fP : K ⊗ T ⟶ P := (sectionSpaceHomEquiv πP f T bc).val
    let uP : classifiedFamilyTotal (f ≫ j) ⊗ T ⟶ classifiedFamilyTotal (πP ≫ j) :=
      (classifiedFamilyTensorIso (f ≫ j) T).hom ≫
        classifiedFamilyRestrictEq fP ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ j) (sectionSpaceHomEquiv πP f T bc).property.symm).trans (Category.assoc _ _ _)))
    let uP_lift : (classifiedFamilyTotal (f ≫ j) ⊗ T) ⟶
        classifiedFamilyTotal (πP ≫ j) ⊗ diagramFatSections (πP ≫ j) G :=
      lift uP (stdSimplex.isTerminalObj₀.from _ ≫ secP)
    (uP_lift ▷ Δ[1]) ≫ diagramFatSectionPrism (πP ≫ j) G (𝟙 (diagramFatSections (πP ≫ j) G)) =
      diagramFatSectionPrism (f ≫ j) G (𝟙 T) := by
  intro vG P πP T bc secP fP uP uP_lift
  have hfP_fst : fP ≫ pullback.fst (fatOvercategoryProjection (SSet.const vG)) j =
      (sectionSpaceHomEquiv (fatOvercategoryProjection (SSet.const vG)) (f ≫ j) T (𝟙 T)).val := by
    dsimp only [fP, bc, sectionSpaceBaseChange]
    rw [Equiv.apply_symm_apply]
    exact pullback.lift_fst _ _ _
  rw [show uP_lift ▷ Δ[1] =
      (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ▷ Δ[1]) ≫
      ((uP ▷ Δ[0]) ▷ Δ[1]) ≫ ((classifiedFamilyTotal (πP ≫ j) ◁ secP) ▷ Δ[1]) from by
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    refine congrArg (· ▷ Δ[1]) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp [uP_lift]]
  rw [Category.assoc, Category.assoc, diagramFatSectionPrism_parameter, Category.comp_id]
  have htest : (fatPointSectionTests (πP ≫ j) vG Δ[0] secP).val =
      fatJoin.map (fst P Δ[0]) (𝟙 Δ[0]) ≫
        (fatOvercategoryHomEquiv (SSet.const vG) P (pullback.fst _ j)).val := by
    change (fatOvercategoryHomEquiv (SSet.const vG) (P ⊗ Δ[0])
      (sectionSpaceHomEquiv (fatOvercategoryProjection (SSet.const vG)) (πP ≫ j) Δ[0] secP).val).val = _
    dsimp only [secP]
    rw [Equiv.apply_symm_apply]
    exact fatOvercategoryHomEquiv_naturality _ (fst P Δ[0]) _
  have htest2 : (fatPointSectionTests (f ≫ j) vG T (𝟙 T)).val =
      fatJoin.map fP (𝟙 Δ[0]) ≫
        (fatOvercategoryHomEquiv (SSet.const vG) P (pullback.fst _ j)).val := by
    change (fatOvercategoryHomEquiv (SSet.const vG) (K ⊗ T)
      (sectionSpaceHomEquiv (fatOvercategoryProjection (SSet.const vG)) (f ≫ j) T (𝟙 T)).val).val = _
    rw [← hfP_fst]
    exact fatOvercategoryHomEquiv_naturality _ fP _
  dsimp only [diagramFatSectionPrism]
  rw [htest, htest2]
  let baseMap := (fatOvercategoryHomEquiv (SSet.const vG) P (pullback.fst _ j)).val
  have hcyl1 : (insertPoint (P ⊗ Δ[0]) ▷ Δ[1]) ≫ fatJoinCylinder (P ⊗ Δ[0]) Δ[0] ≫
      fatJoin.map (fst P Δ[0]) (𝟙 Δ[0]) ≫ baseMap =
      ((fst P Δ[0]) ▷ Δ[1]) ≫ (insertPoint P ▷ Δ[1]) ≫ fatJoinCylinder P Δ[0] ≫ baseMap := by
    rw [fatJoin.cylinder_map_assoc, ← comp_whiskerRight_assoc,
      show insertPoint (P ⊗ Δ[0]) ≫ ((fst P Δ[0]) ⊗ₘ 𝟙 Δ[0]) = (fst P Δ[0]) ≫ insertPoint P from by
        rw [tensorHom_id]; exact insertPoint_naturality (fst P Δ[0]),
      comp_whiskerRight_assoc]
  have hcyl2 : (insertPoint (K ⊗ T) ▷ Δ[1]) ≫ fatJoinCylinder (K ⊗ T) Δ[0] ≫
      fatJoin.map fP (𝟙 Δ[0]) ≫ baseMap =
      (fP ▷ Δ[1]) ≫ (insertPoint P ▷ Δ[1]) ≫ fatJoinCylinder P Δ[0] ≫ baseMap := by
    rw [fatJoin.cylinder_map_assoc, ← comp_whiskerRight_assoc,
      show insertPoint (K ⊗ T) ≫ (fP ⊗ₘ 𝟙 Δ[0]) = fP ≫ insertPoint P from by
        rw [tensorHom_id]; exact insertPoint_naturality fP,
      comp_whiskerRight_assoc]
  rw [hcyl1, hcyl2]
  let rhs := (insertPoint P ▷ Δ[1]) ≫ fatJoinCylinder P Δ[0] ≫ baseMap
  rw [show uncurry (((fst P Δ[0]) ▷ Δ[1]) ≫ rhs) = (S ◁ ((fst P Δ[0]) ▷ Δ[1])) ≫ uncurry rhs from
      uncurry_natural_left _ _,
    show uncurry ((fP ▷ Δ[1]) ≫ rhs) = (S ◁ (fP ▷ Δ[1])) ≫ uncurry rhs from
      uncurry_natural_left _ _]
  have huP_snd : uP ≫ pullback.snd pointedSpacesProjection.{u} (uncurry (πP ≫ j)) =
      ((pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j)) ▷ T) ≫ (α_ S K T).hom) ≫
        (S ◁ fP) := by
    dsimp only [uP, classifiedFamilyTensorIso, classifiedFamilyRestrictEq]
    rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  have hcoord :
      (lift (𝟙 (classifiedFamilyTotal (f ≫ j) ⊗ T))
        (stdSimplex.isTerminalObj₀.from (classifiedFamilyTotal (f ≫ j) ⊗ T)) ▷ Δ[1]) ≫
      ((uP ▷ Δ[0]) ▷ Δ[1]) ≫
      ((pullback.snd pointedSpacesProjection.{u} (uncurry (πP ≫ j)) ▷ Δ[0] ≫ (α_ S P Δ[0]).hom) ▷ Δ[1]) ≫
      (α_ S (P ⊗ Δ[0]) Δ[1]).hom ≫
      (S ◁ ((fst P Δ[0]) ▷ Δ[1])) =
      ((pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j)) ▷ T ≫ (α_ S K T).hom) ▷ Δ[1]) ≫
      (α_ S (K ⊗ T) Δ[1]).hom ≫ (S ◁ (fP ▷ Δ[1])) := by
    rw [comp_whiskerRight (pullback.snd pointedSpacesProjection.{u} (uncurry (πP ≫ j)) ▷ Δ[0]),
      comp_whiskerRight (pullback.snd pointedSpacesProjection.{u} (uncurry (f ≫ j)) ▷ T),
      Category.assoc (pullback.snd _ _ ▷ Δ[0] ▷ Δ[1]),
      ← comp_whiskerRight_assoc (uP ▷ Δ[0]), ← comp_whiskerRight uP, huP_snd]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp
  simp only [← Category.assoc]
  exact congrArg (· ≫ uncurry rhs) (by simpa only [← Category.assoc] using hcoord)

/-- On any diagram `f : K ⟶ B`, postcomposing sections with `fatSectionsToPointedSectionsOver j G`
is simplicially homotopic (up to the canonical isomorphisms) to
`diagramFatSectionToPointedSections (f ≫ j) G`. -/
private theorem fatSectionsToPointedSectionsOver_section_homotopic {B S K : SSet.{u + 1}}
    (j : B ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u}) (f : K ⟶ B) :
    let vG := functionSpaceVertexEquiv S spaces.{u} G
    let πP := pullback.snd (fatOvercategoryProjection (SSet.const vG : Δ[0] ⟶ (ihom S).obj spaces.{u})) j
    let bc := sectionSpaceBaseChange (fatOvercategoryProjection (SSet.const vG)) j f (f ≫ j) rfl
    Nonempty (SSet.Homotopy
      (bc ≫ sectionSpacePostcompose πP (pointedSectionsOverProj j G)
          (fatSectionsToPointedSectionsOver j G).left (fatSectionsToPointedSectionsOver j G).w f ≫
        (pointedSectionsOverSectionIso j G f).hom)
      (diagramFatSectionToPointedSections (f ≫ j) G)) := by
  intro vG πP bc
  let T := diagramFatSections (f ≫ j) G
  let P := pullback (fatOvercategoryProjection (SSet.const vG : Δ[0] ⟶ (ihom S).obj spaces.{u})) j
  let secP : (Δ[0] : SSet.{u + 1}) ⟶ diagramFatSections (πP ≫ j) G :=
    (sectionSpaceHomEquiv (fatOvercategoryProjection (SSet.const vG)) (πP ≫ j) Δ[0]).symm
      ⟨fst P Δ[0] ≫ pullback.fst (fatOvercategoryProjection (SSet.const vG)) j,
        by rw [Category.assoc, pullback.condition]⟩
  let hLP := exists_diagramFatSectionPrismLift (πP ≫ j) G
  let hLf := exists_diagramFatSectionPrismLift (f ≫ j) G
  let fP : K ⊗ T ⟶ P := (sectionSpaceHomEquiv πP f T bc).val
  have hfP_snd : fP ≫ πP = fst K T ≫ f := (sectionSpaceHomEquiv πP f T bc).property
  let uP : classifiedFamilyTotal (f ≫ j) ⊗ T ⟶ classifiedFamilyTotal (πP ≫ j) :=
    (classifiedFamilyTensorIso (f ≫ j) T).hom ≫
      classifiedFamilyRestrictEq fP ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ j) hfP_snd.symm).trans (Category.assoc _ _ _)))
  let uP_lift : (classifiedFamilyTotal (f ≫ j) ⊗ T) ⟶
      classifiedFamilyTotal (πP ≫ j) ⊗ diagramFatSections (πP ≫ j) G :=
    lift uP (stdSimplex.isTerminalObj₀.from _ ≫ secP)
  let L₁ : (classifiedFamilyTotal (f ≫ j) ⊗ T) ⊗ Δ[1] ⟶
      simplicialUndercategory onePointSpaceVertex.{u} :=
    (uP_lift ▷ Δ[1]) ≫ hLP.choose
  let L₂ : (classifiedFamilyTotal (f ≫ j) ⊗ T) ⊗ Δ[1] ⟶
      simplicialUndercategory onePointSpaceVertex.{u} := hLf.choose
  have hL₂ : L₂ ≫ pointedSpacesProjection.{u} = diagramFatSectionPrism (f ≫ j) G (𝟙 T) :=
    hLf.choose_spec.2
  have hL₁ : L₁ ≫ pointedSpacesProjection.{u} = diagramFatSectionPrism (f ≫ j) G (𝟙 T) := by
    dsimp only [L₁]
    rw [Category.assoc, hLP.choose_spec.2]
    exact fatSectionsToPointedSectionsOver_prism_eq j G f
  have hinit : SSet.ι₀ ≫ L₁ = SSet.ι₀ ≫ L₂ := by
    dsimp only [L₁, L₂]
    rw [SSet.ι₀_comp_assoc, hLP.choose_spec.1, hLf.choose_spec.1]
    simp only [uP_lift, uP, classifiedFamilyTensorIso, classifiedFamilyRestrictEq,
      CartesianMonoidalCategory.lift_fst_assoc, Category.assoc, pullback.lift_fst]
    rfl
  have hhom := homotopic_of_same_prismLift pointedSpacesProjection.{u}
    leftFibrations_pointedSpacesProjection.{u} (classifiedFamilyBaseProj (f ≫ j) ≫ G)
    (diagramFatSectionPrism (f ≫ j) G (𝟙 T)) (diagramFatSectionPrism_one (f ≫ j) G (𝟙 T))
    L₁ L₂ hL₁ hL₂ hinit
  have hs₁ : bc ≫ sectionSpacePostcompose πP (pointedSectionsOverProj j G)
        (fatSectionsToPointedSectionsOver j G).left (fatSectionsToPointedSectionsOver j G).w f ≫
        (pointedSectionsOverSectionIso j G f).hom =
      (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj (f ≫ j) ≫ G) T).symm
        ⟨SSet.ι₁ ≫ L₁, by rw [Category.assoc, hL₁, diagramFatSectionPrism_one]⟩ := by
    apply (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj (f ≫ j) ≫ G) T).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, ← Category.assoc bc, comp_pointedSectionsOverSectionIso_hom]
    change (sectionSpaceHomEquiv _ _ T (pointedSectionsOverSectionTo j G f T _)).val = _
    rw [pointedSectionsOverSectionTo_val]
    dsimp only
    have hpost : (sectionSpaceHomEquiv (pointedSectionsOverProj j G) f T
        (bc ≫ sectionSpacePostcompose πP (pointedSectionsOverProj j G)
          (fatSectionsToPointedSectionsOver j G).left
          (fatSectionsToPointedSectionsOver j G).w f)).val =
        fP ≫ (fatSectionsToPointedSectionsOver j G).left := by
      rw [sectionSpaceHomEquiv_comp_postcompose]
    have hval : ∀ (φ₁ φ₂ : K ⊗ T ⟶ pointedSectionsOver j G) (hφ : φ₁ = φ₂)
        (hp : fst K T ≫ (f ≫ j) = 𝟙 (K ⊗ T) ≫ ((pointedSectionsOverHomEquiv j G (K ⊗ T) φ₁).1 ≫ j)),
        classifiedFamilyRestrictEq (𝟙 (K ⊗ T)) hp ≫ (pointedSectionsOverHomEquiv j G (K ⊗ T) φ₁).2.val =
        classifiedFamilyRestrictEq (𝟙 (K ⊗ T)) (by rw [hp, hφ]) ≫
          (pointedSectionsOverHomEquiv j G (K ⊗ T) φ₂).2.val := by
      rintro φ _ rfl _; rfl
    rw [hval _ _ hpost _, (pointedSectionsOverHomEquiv_naturality j G fP _).2]
    have hΨ_sec : (pointedSectionsOverHomEquiv j G P (fatSectionsToPointedSectionsOver j G).left).2.val =
        classifiedFamilyRestrictEq (𝟙 P) (by
          rw [Category.id_comp]; exact congrArg (· ≫ j) (fatSectionsToPointedSectionsOver j G).w) ≫
        lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
        (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj (πP ≫ j) ≫ G) Δ[0]
          (secP ≫ diagramFatSectionToPointedSections (πP ≫ j) G)).val := by
      let sP : classifiedFamilyTotal (πP ≫ j) ⟶ simplicialUndercategory onePointSpaceVertex.{u} :=
        lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
          (sectionSpaceHomEquiv pointedSpacesProjection.{u}
            (classifiedFamilyBaseProj (πP ≫ j) ≫ G) Δ[0]
            (secP ≫ diagramFatSectionToPointedSections (πP ≫ j) G)).val
      have hsP : sP ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj (πP ≫ j) ≫ G := by
        dsimp only [sP]
        rw [Category.assoc, (sectionSpaceHomEquiv _ _ _ _).property,
          CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
      have hinv : pointedSectionsOverHomEquiv j G P (fatSectionsToPointedSectionsOver j G).left =
          ⟨πP, ⟨sP, hsP⟩⟩ :=
        (pointedSectionsOverHomEquiv j G P).apply_symm_apply ⟨πP, ⟨sP, hsP⟩⟩
      have h : ∀ (p q : Σ g : P ⟶ B,
            { s : classifiedFamilyTotal (g ≫ j) ⟶ simplicialUndercategory onePointSpaceVertex.{u} //
              s ≫ pointedSpacesProjection.{u} = classifiedFamilyBaseProj (g ≫ j) ≫ G })
          (hpq : p = q),
          p.2.val = classifiedFamilyRestrictEq (𝟙 P) (by
            rw [Category.id_comp]; exact congrArg (· ≫ j) (congrArg Sigma.fst hpq)) ≫ q.2.val := by
        rintro p _ rfl; rw [classifiedFamilyRestrictEq_id, Category.id_comp]
      exact h _ _ hinv
    have hsec_eq : (sectionSpaceHomEquiv pointedSpacesProjection.{u}
        (classifiedFamilyBaseProj (πP ≫ j) ≫ G) Δ[0]
        (secP ≫ diagramFatSectionToPointedSections (πP ≫ j) G)).val =
        (classifiedFamilyTotal (πP ≫ j) ◁ secP) ≫ SSet.ι₁ ≫ hLP.choose := by
      rw [sectionSpaceHomEquiv_comp_parameter]
      dsimp only [diagramFatSectionToPointedSections]
      rw [Equiv.apply_symm_apply]
    rw [hΨ_sec, hsec_eq]
    have h3 : ∀ {a b c d e : SSet.{u + 1}} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {f₃ : c ⟶ d} {g : d ⟶ e}
        {h : a ⟶ d}, (f₁ ≫ f₂) ≫ f₃ = h → f₁ ≫ f₂ ≫ f₃ ≫ g = h ≫ g := by
      intro _ _ _ _ _ _ _ _ _ _ hh; rw [← hh, Category.assoc, Category.assoc]
    refine Eq.trans (congrArg ((classifiedFamilyTensorIso (f ≫ j) T).hom ≫ ·)
      (h3 (h := classifiedFamilyRestrictEq fP ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ j) hfP_snd.symm).trans (Category.assoc _ _ _)))) ?_)) ?_
    · apply pullback.hom_ext
      · simp [classifiedFamilyRestrictEq]
      · simp [classifiedFamilyRestrictEq]
    · dsimp only [L₁]
      rw [SSet.ι₁_comp_assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ SSet.ι₁ ≫ hLP.choose) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp only [uP_lift, uP, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst, Category.comp_id]
      · simp only [uP_lift, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc]
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ secP) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hs₂ : diagramFatSectionToPointedSections (f ≫ j) G =
      (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj (f ≫ j) ≫ G) T).symm
        ⟨SSet.ι₁ ≫ L₂, by rw [Category.assoc, hL₂, diagramFatSectionPrism_one]⟩ := rfl
  rwa [← hs₁, ← hs₂] at hhom

theorem simplicialGeometricWeakEquivalences_iff_of_homotopy {X Y : SSet.{u}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) :
    simplicialGeometricWeakEquivalences f ↔ simplicialGeometricWeakEquivalences g := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
      (fun _ _ _ h ↦ (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (simplicialGeometricWeakEquivalences_of_anodyneExtensions h)) H]

private theorem pointSectionSpaceIso_naturality_local {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q)
    (v : (Δ[0] : SSet.{u}) ⟶ S) :
    sectionSpacePostcompose P.hom Q.hom f.left f.w v ≫ (pointSectionSpaceIso Q.hom v).hom =
      (pointSectionSpaceIso P.hom v).hom ≫ vertexFiberMap P.hom Q.hom f.left f.w v := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pointSectionSpaceIso_hom_fst, vertexFiberMap, pullback.lift_fst,
      pointSectionSpaceIso_hom_fst_assoc]
    have h := pointCotensorNatIso.hom.naturality f.left
    change (ihom (Δ[0] : SSet.{u})).map f.left ≫ pointCotensorNatIso.hom.app Q.left =
      pointCotensorNatIso.hom.app P.left ≫ f.left at h
    rw [sectionSpacePostcompose, pullback.lift_fst_assoc, Category.assoc, h]
  · simp only [Category.assoc, pointSectionSpaceIso_hom_snd, vertexFiberMap, pullback.lift_snd,
      sectionSpacePostcompose]

/-- Reduction of `diagramFatSectionToPointedSections (f ≫ j) G` to the vertex fibres over `B`:
when `S ≅ nerve C`, if `diagramFatSectionToPointedSections (const (j x)) G` is a geometric weak
equivalence for every vertex `x : B _⦋0⦌`, then `diagramFatSectionToPointedSections (f ≫ j) G`
is a geometric weak equivalence for every diagram `f : K ⟶ B`. -/
private theorem diagramFatSectionToPointedSections_geometric_of_vertexFibres
    {B S : SSet.{u + 1}} {C : Type (u + 1)} [SmallCategory C] (e : S ≅ nerve C)
    (j : B ⟶ (ihom S).obj spaces.{u}) (G : S ⟶ spaces.{u})
    (hvert : ∀ x : B _⦋0⦌, simplicialGeometricWeakEquivalences
      (diagramFatSectionToPointedSections ((SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ B) ≫ j) G))
    {K : SSet.{u + 1}} (f : K ⟶ B) :
    simplicialGeometricWeakEquivalences (diagramFatSectionToPointedSections (f ≫ j) G) := by
  let vG := functionSpaceVertexEquiv S spaces.{u} G
  let pFat := fatOvercategoryProjection (SSet.const vG : Δ[0] ⟶ (ihom S).obj spaces.{u})
  let πP := pullback.snd pFat j
  have hpFat : rightFibrations pFat :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection _)
  have hπP : rightFibrations πP :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback pFat j) hpFat
  have hπQ : rightFibrations (pointedSectionsOverProj j G) :=
    rightFibrations_pointedSectionsOverProj e j G
  let Ψ := fatSectionsToPointedSectionsOver j G
  have hpt : RightFibrationPointwiseEquivalence Ψ := by
    intro v
    obtain ⟨x, rfl⟩ : ∃ x : B _⦋0⦌, (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ B) = v :=
      ⟨SSet.yonedaEquiv v, (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)⟩
    let vx : (Δ[0] : SSet.{u + 1}) ⟶ B := SSet.const x
    let bc := sectionSpaceBaseChange pFat j vx (vx ≫ j) rfl
    let post := sectionSpacePostcompose πP (pointedSectionsOverProj j G) Ψ.left Ψ.w vx
    let isoQ := pointedSectionsOverSectionIso j G vx
    obtain ⟨H⟩ := fatSectionsToPointedSectionsOver_section_homotopic j G vx
    have hcomp : simplicialGeometricWeakEquivalences (bc ≫ post ≫ isoQ.hom) :=
      (simplicialGeometricWeakEquivalences_iff_of_homotopy H).2 (hvert x)
    have hpost_weq : simplicialGeometricWeakEquivalences post := by
      have h1 : simplicialGeometricWeakEquivalences (post ≫ isoQ.hom) :=
        (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso bc _).1 hcomp
      exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso post isoQ.hom).1 h1
    let eP := pointSectionSpaceIso πP vx
    let eQ := pointSectionSpaceIso (pointedSectionsOverProj j G) vx
    have hsq : post ≫ eQ.hom = eP.hom ≫ vertexFiberMap πP (pointedSectionsOverProj j G) Ψ.left Ψ.w vx :=
      pointSectionSpaceIso_naturality_local Ψ vx
    have hv_weq : simplicialGeometricWeakEquivalences
        (vertexFiberMap πP (pointedSectionsOverProj j G) Ψ.left Ψ.w vx) := by
      have h1 : simplicialGeometricWeakEquivalences (eP.hom ≫ vertexFiberMap πP (pointedSectionsOverProj j G) Ψ.left Ψ.w vx) := by
        rw [← hsq]
        exact simplicialGeometricWeakEquivalences.comp_mem _ _ hpost_weq (MorphismProperty.of_isIso _ _)
      exact (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso eP.hom _).1 h1
    let _ := kanComplex_standardPoint.{u + 1}
    let : (pullback πP vx).KanComplex :=
      kanComplex_pullback_of_rightFibrations πP hπP vx
    let : (pullback (pointedSectionsOverProj j G) vx).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hπQ vx
    change HasSimplicialHomotopyInverse
      (vertexFiberMap πP (pointedSectionsOverProj j G) Ψ.left Ψ.w vx)
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hv_weq)
  have hsec : RightFibrationSectionEquivalence Ψ :=
    ((rightFibrationPointwiseEquivalence_tfae Ψ hπP hπQ).out 1 3).1 hpt
  obtain ⟨_, _, hpost_htpy⟩ := hsec (Over.mk f)
  have hpost_weq : simplicialGeometricWeakEquivalences
      (sectionSpacePostcompose πP (pointedSectionsOverProj j G) Ψ.left Ψ.w f) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse hpost_htpy
  let bc := sectionSpaceBaseChange pFat j f (f ≫ j) rfl
  let isoQ := pointedSectionsOverSectionIso j G f
  obtain ⟨H⟩ := fatSectionsToPointedSectionsOver_section_homotopic j G f
  refine (simplicialGeometricWeakEquivalences_iff_of_homotopy H).1 ?_
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ hpost_weq (MorphismProperty.of_isIso _ _))

end PointedSectionsRightFibration

/-! ### Section 3C: Poset representable base case -/

section PosetRepresentableBaseCase

/-- Every morphism between final objects in a quasicategory is an equivalence. -/
private theorem isIso_homMk_of_isFinal_local {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (hx : IsFinal C x) (hy : IsFinal C y) (e : Edge x y) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  obtain ⟨tx⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
  obtain ⟨ty⟩ := ((SimplicialMap.isHFinal_iff_isFinal y).2 hy).isTerminal_homotopyCategory
  exact isIso_of_isTerminal tx ty _

private theorem sectionSpaceFunctor_map_op_eq {S E : SSet.{u}} (q : E ⟶ S)
    {P Q : Over S} (f : P ⟶ Q) :
    (sectionSpaceFunctor q).map f.op =
      sectionSpaceRestriction f.left q Q.hom ≫ eqToHom (congrArg (sectionSpace q) f.w) := by
  apply (sectionSpaceHomEquiv q P.hom (sectionSpace q Q.hom)).injective
  apply Subtype.ext
  have h1 : (sectionSpaceHomEquiv q P.hom (sectionSpace q Q.hom)
      ((sectionSpaceFunctor q).map f.op)).val =
      (f.left ▷ sectionSpace q Q.hom) ≫ (sectionSpaceHomEquiv q Q.hom (sectionSpace q Q.hom) (𝟙 _)).val := by
    have h := sectionSpaceHomEquiv_comp_map q f (𝟙 ((sectionSpaceFunctor q).obj (op Q)))
    have hid : 𝟙 ((sectionSpaceFunctor q).obj (op Q)) ≫ (sectionSpaceFunctor q).map f.op =
        (sectionSpaceFunctor q).map f.op := Category.id_comp _
    exact (congrArg (fun g ↦ (sectionSpaceHomEquiv q P.hom (sectionSpace q Q.hom) g).val) hid).symm.trans h
  rw [h1, sectionFamily_cast _ f.w _, ← Category.id_comp (sectionSpaceRestriction f.left q Q.hom),
    sectionSpaceHomEquiv_comp_restriction]

/-- Any covariant equivalence `f : P ⟶ Q` in `Over S` induces a geometric weak equivalence on
sections of any left fibration `q : E ⟶ S`. -/
theorem simplicialGeometricWeakEquivalences_sectionSpaceRestriction_of_covariantHEquivalences
    {S E : SSet.{u}} {q : E ⟶ S} (hq : leftFibrations q)
    {P Q : Over S} (f : P ⟶ Q) (hf : covariantHEquivalences S f) :
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction f.left q Q.hom ≫
        eqToHom (congrArg (sectionSpace q) f.w)) := by
  obtain ⟨M, _, _, hCof, hWeq, hFib, _, _⟩ := exists_covariantModelCategory S
  let _ : ModelCategory (Over S) := M
  let F := MorphismProperty.factorizationData (cofibrations (Over S))
    (trivialFibrations (Over S)) f
  have hi_cof : covariantCofibrations S F.i := hCof ▸ F.hi
  have hr_tfib : covariantHFibrations S F.p ∧ covariantHEquivalences S F.p :=
    ⟨hFib ▸ F.hp.1, hWeq ▸ F.hp.2⟩
  have h23 : (covariantHEquivalences S).HasTwoOutOfThreeProperty := by
    rw [← hWeq]; infer_instance
  have hId : (covariantHEquivalences S).ContainsIdentities := by
    rw [← hWeq]; infer_instance
  have hi_eq : covariantHEquivalences S F.i :=
    h23.of_postcomp F.i F.p hr_tfib.2 (F.fac.symm ▸ hf)
  -- `Over.mk (⊥ : S.Subcomplex).ι` is initial in `Over S`, and every map out of it is a mono!
  let I₀ : Over S := Over.mk (⊥ : S.Subcomplex).ι
  have hI₀_init : IsInitial I₀ :=
    { desc s := Over.homMk
        { app n := TypeCat.ofHom fun x ↦ False.elim x.property
          naturality _ _ _ := by ext x; exact False.elim x.property }
        (by ext n x; exact False.elim x.property)
      fac _ j := by cases j with | mk j => exact PEmpty.elim j
      uniq _ _ _ := by ext n x; exact False.elim x.property }
  have hQ_cof : cofibrations (Over S) (initial.to Q) := by
    rw [hCof, covariantCofibrations_iff]
    let eI : (⊥_ (Over S)) ≅ I₀ := initialIsInitial.uniqueUpToIso hI₀_init
    have hmono : Mono (eI.inv.left ≫ (initial.to Q).left) := by
      have : ∀ n, Mono ((eI.inv.left ≫ (initial.to Q).left).app n) := fun n ↦
        (mono_iff_injective _).2 fun x _ _ ↦ False.elim x.property
      exact NatTrans.mono_of_mono_app _
    have : Mono (eI.hom.left ≫ eI.inv.left ≫ (initial.to Q).left) := mono_comp _ _
    rwa [← Category.assoc, ← Over.comp_left, eI.hom_inv_id, Over.id_left, Category.id_comp] at this
  have : Cofibration (initial.to Q) := (cofibration_iff _).2 hQ_cof
  have : Fibration F.p := (fibration_iff _).2 F.hp.1
  have : WeakEquivalence F.p := (weakEquivalence_iff _).2 F.hp.2
  have hL : HasLiftingProperty (initial.to Q) F.p := inferInstance
  let sq : CommSq (initial.to F.Z) (initial.to Q) F.p (𝟙 Q) :=
    ⟨initial.hom_ext _ _⟩
  obtain ⟨liftS⟩ := (hL.sq_hasLift sq).exists_lift
  let s : Q ⟶ F.Z := liftS.l
  have hs_fac : s ≫ F.p = 𝟙 Q := liftS.fac_right
  have hs_cof : covariantCofibrations S s := by
    rw [covariantCofibrations_iff]
    have hmono : Mono (s.left ≫ F.p.left) := by
      rw [← Over.comp_left, hs_fac]; exact inferInstanceAs (Mono (𝟙 Q.left))
    exact mono_of_mono s.left F.p.left
  have hs_eq : covariantHEquivalences S s :=
    h23.of_postcomp s F.p hr_tfib.2 (hs_fac.symm ▸ hId.id_mem Q)
  have hri : simplicialGeometricWeakEquivalences ((sectionSpaceFunctor q).map F.i.op) := by
    have hmono : Mono F.i.left := (covariantCofibrations_iff F.i).1 hi_cof
    rw [sectionSpaceFunctor_map_op_eq q F.i]
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (rlp_monomorphisms_sectionSpaceRestriction_of_covariant F.i hmono hi_eq q hq))
  have hrs : simplicialGeometricWeakEquivalences ((sectionSpaceFunctor q).map s.op) := by
    have hmono : Mono s.left := (covariantCofibrations_iff s).1 hs_cof
    rw [sectionSpaceFunctor_map_op_eq q s]
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (rlp_monomorphisms_sectionSpaceRestriction_of_covariant s hmono hs_eq q hq))
  have hrp : simplicialGeometricWeakEquivalences ((sectionSpaceFunctor q).map F.p.op) := by
    have hcomp : (sectionSpaceFunctor q).map F.p.op ≫ (sectionSpaceFunctor q).map s.op =
        𝟙 ((sectionSpaceFunctor q).obj (Opposite.op Q)) := by
      rw [← Functor.map_comp, ← op_comp, hs_fac]
      exact (sectionSpaceFunctor q).map_id _
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hrs
      (hcomp.symm ▸ simplicialGeometricWeakEquivalences.id_mem _)
  have hrf : simplicialGeometricWeakEquivalences ((sectionSpaceFunctor q).map f.op) := by
    rw [← F.fac, op_comp, Functor.map_comp]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hrp hri
  rwa [sectionSpaceFunctor_map_op_eq q f] at hrf

/-- For any right fibration `q : E ⟶ coherentIso` and any vertex `v : coherentIso _⦋0⦌`, the
fibre inclusion `pullback.fst q (SSet.const v)` is a geometric weak equivalence. -/
private theorem simplicialGeometricWeakEquivalences_pullback_fst_coherentIso_right
    {E : SSet.{u}} {q : E ⟶ SSet.coherentIso.{u}} (hq : rightFibrations q)
    (v : SSet.coherentIso.{u} _⦋0⦌) :
    simplicialGeometricWeakEquivalences (pullback.fst q (SSet.const v : Δ[0] ⟶ SSet.coherentIso.{u})) := by
  let _ : SSet.coherentIso.{u}.Quasicategory := inferInstance
  let _ : SSet.coherentIso.{u}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let j : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u} := SSet.const v
  have hj_cat : SSet.categoricalEquivalences j := coherentIso_endpoint_categoricalEquivalence v
  have hjop_cat : SSet.categoricalEquivalences (SSet.opFunctor.map j) :=
    (categoricalEquivalences_op_iff j).2 hj_cat
  have hjop_cof : IsCofinal (SSet.opFunctor.map j) :=
    isCofinal_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hjop_cat)
  have hqop : leftFibrations (SSet.opFunctor.map q) :=
    (leftFibrations_iff_op_rightFibrations _).2 (by
      have h := SSet.opFunctorCompOpFunctorIso.{u}
      exact (rightFibrations.arrow_mk_iso_iff
        (Arrow.isoMk (h.app E) (h.app SSet.coherentIso.{u}) (h.hom.naturality q).symm)).2 hq)
  let b : Over.mk (SSet.opFunctor.map j) ⟶ Over.mk (𝟙 SSet.coherentIso.{u}.op) :=
    Over.homMk (SSet.opFunctor.map j) (Category.comp_id _)
  have hpb := geometric_pullbackMap_of_cofinal (SSet.opFunctor.map q) hqop b hjop_cof
  let _ : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hpres : IsPullback (SSet.opFunctor.map (pullback.fst q j))
      (SSet.opFunctor.map (pullback.snd q j))
      (SSet.opFunctor.map q) (SSet.opFunctor.map j) :=
    (IsPullback.of_hasPullback q j).map SSet.opFunctor
  have hsq : ((Over.pullback (SSet.opFunctor.map q)).map b).left ≫
      pullback.snd (𝟙 SSet.coherentIso.{u}.op) (SSet.opFunctor.map q) =
      (pullbackSymmetry (SSet.opFunctor.map j) (SSet.opFunctor.map q)).hom ≫
        hpres.isoPullback.inv ≫ SSet.opFunctor.map (pullback.fst q j) := by
    have hl : ((Over.pullback (SSet.opFunctor.map q)).map b).left ≫
        pullback.snd (𝟙 SSet.coherentIso.{u}.op) (SSet.opFunctor.map q) =
        pullback.snd (SSet.opFunctor.map j) (SSet.opFunctor.map q) := by
      simp [Over.pullback]
    rw [hl, hpres.isoPullback_inv_fst, pullbackSymmetry_hom_comp_fst]
  have hop : simplicialGeometricWeakEquivalences (SSet.opFunctor.map (pullback.fst q j)) := by
    have h1 : simplicialGeometricWeakEquivalences
        (((Over.pullback (SSet.opFunctor.map q)).map b).left ≫
          pullback.snd (𝟙 SSet.coherentIso.{u}.op) (SSet.opFunctor.map q)) :=
      simplicialGeometricWeakEquivalences.comp_mem _ _ hpb (MorphismProperty.of_isIso _ _)
    rw [hsq, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso,
      simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso] at h1
    exact h1
  exact (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).1 hop

/-- For any left fibration `q : E ⟶ coherentIso` and any vertex `v : coherentIso _⦋0⦌`, the
fibre inclusion `pullback.fst q (SSet.const v)` is a geometric weak equivalence. -/
private theorem simplicialGeometricWeakEquivalences_pullback_fst_coherentIso_left
    {E : SSet.{u}} {q : E ⟶ SSet.coherentIso.{u}} (hq : leftFibrations q)
    (v : SSet.coherentIso.{u} _⦋0⦌) :
    simplicialGeometricWeakEquivalences (pullback.fst q (SSet.const v : Δ[0] ⟶ SSet.coherentIso.{u})) := by
  let j : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u} := SSet.const v
  have hj_cof : IsCofinal j :=
    isCofinal_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (coherentIso_endpoint_categoricalEquivalence v))
  let b : Over.mk j ⟶ Over.mk (𝟙 SSet.coherentIso.{u}) := Over.homMk j (Category.comp_id _)
  have hpb := geometric_pullbackMap_of_cofinal q hq b hj_cof
  have hsq : ((Over.pullback q).map b).left ≫ pullback.snd (𝟙 SSet.coherentIso.{u}) q =
      (pullbackSymmetry j q).hom ≫ pullback.fst q j := by
    have hl : ((Over.pullback q).map b).left ≫ pullback.snd (𝟙 SSet.coherentIso.{u}) q =
        pullback.snd j q := by simp [Over.pullback]
    rw [hl, pullbackSymmetry_hom_comp_fst]
  have h1 : simplicialGeometricWeakEquivalences
      (((Over.pullback q).map b).left ≫ pullback.snd (𝟙 SSet.coherentIso.{u}) q) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ hpb (MorphismProperty.of_isIso _ _)
  rw [hsq, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso] at h1
  exact h1

/-- Invariance of `simplicialGeometricWeakEquivalences (rightMappingSpaceMap f x y)` under
isomorphism in the source vertex `x`. -/
private theorem simplicialGeometricWeakEquivalences_rightMappingSpaceMap_of_iso_left
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D)
    {x x' y : C _⦋0⦌} (iso : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk x') :
    simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap f x y) ↔
      simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap f x' y) := by
  obtain ⟨J, hJ₀, hJ₁⟩ := LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices iso
  let pC := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let pD := simplicialOvercategoryProjection (SSet.const (f.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ D)
  have hpC : rightFibrations pC :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hpD : rightFibrations pD :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  let ch : simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      simplicialOvercategory (SSet.const (f.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ D) :=
    simplicialOvercategoryChange (SSet.const y) (𝟙 Δ[0]) f (by rw [Category.id_comp, SSet.const_comp])
  have hch : ch ≫ pD = pC ≫ f := simplicialOvercategoryChange_projection _ _ _ _
  let qC := pullback.snd pC J
  let qD := pullback.snd pD (J ≫ f)
  have hqC : rightFibrations qC := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hpC
  have hqD : rightFibrations qD := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hpD
  let Φ : pullback pC J ⟶ pullback pD (J ≫ f) :=
    pullback.lift (pullback.fst pC J ≫ ch) qC (by
      rw [Category.assoc, hch, ← Category.assoc, pullback.condition, Category.assoc])
  have hΦ_snd : Φ ≫ qD = qC := pullback.lift_snd _ _ _
  have key (v : SSet.coherentIso.{u} _⦋0⦌) (z : C _⦋0⦌) (hv : J.app (op ⦋0⦌) v = z) :
      simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap f z y) ↔
        simplicialGeometricWeakEquivalences Φ := by
    have hvC : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u}) ≫ J = SSet.const z := by
      rw [SSet.const_comp, hv]
    have hvD : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u}) ≫ (J ≫ f) =
        SSet.const (f.app (op ⦋0⦌) z) := by
      rw [← Category.assoc, hvC, SSet.const_comp]
    let eC : pullback qC (SSet.const v) ≅ rightMappingSpace z y :=
      pullbackLeftPullbackSndIso pC J (SSet.const v) ≪≫ pullback.congrHom rfl hvC
    let eD : pullback qD (SSet.const v) ≅ rightMappingSpace (f.app (op ⦋0⦌) z) (f.app (op ⦋0⦌) y) :=
      pullbackLeftPullbackSndIso pD (J ≫ f) (SSet.const v) ≪≫ pullback.congrHom rfl hvD
    have hcomm : eC.inv ≫ pullback.fst qC (SSet.const v) ≫ Φ =
        HigherToposTheory.rightMappingSpaceMap f z y ≫ eD.inv ≫ pullback.fst qD (SSet.const v) := by
      have hL : eC.inv ≫ pullback.fst qC (SSet.const v) ≫ pullback.fst pC J =
          pullback.fst pC (SSet.const z) := by
        rw [Iso.inv_comp_eq]
        dsimp only [eC]
        rw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.map,
          pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]
      have hR : eD.inv ≫ pullback.fst qD (SSet.const v) ≫ pullback.fst pD (J ≫ f) =
          pullback.fst pD (SSet.const (f.app (op ⦋0⦌) z)) := by
        rw [Iso.inv_comp_eq]
        dsimp only [eD]
        rw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.map,
          pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.assoc]
        apply (simplicialOvercategoryHomEquiv (SSet.const (f.app (op ⦋0⦌) y)) _).injective
        apply Subtype.ext
        rw [← Category.assoc (pullback.fst qC _), ← Category.assoc eC.inv, hL,
          simplicialOvercategoryHomEquiv_change,
          Category.assoc eD.inv (pullback.fst qD _), hR]
        have hm := rightMappingSpaceMap_homEquiv f z y (𝟙 (rightMappingSpace z y))
        rw [Category.id_comp] at hm
        rw [rightMappingSpaceHomEquiv_val, rightMappingSpaceHomEquiv_val] at hm
        rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
        simpa only [simplicialOvercategoryFiberHomEquiv, Equiv.trans_apply,
          Equiv.coe_fn_mk, Category.id_comp] using hm.symm
      · rw [Category.assoc, Category.assoc, hΦ_snd, pullback.condition,
          Category.assoc (HigherToposTheory.rightMappingSpaceMap f z y),
          Category.assoc eD.inv,
          show pullback.fst qD (SSet.const v) ≫ pullback.snd pD (J ≫ f) =
            pullback.snd qD (SSet.const v) ≫ SSet.const v from pullback.condition,
          ← Category.assoc, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ SSet.const v) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have h1 := simplicialGeometricWeakEquivalences_pullback_fst_coherentIso_right hqC v
    have h2 := simplicialGeometricWeakEquivalences_pullback_fst_coherentIso_right hqD v
    have hL : simplicialGeometricWeakEquivalences (eC.inv ≫ pullback.fst qC (SSet.const v) ≫ Φ) ↔
        simplicialGeometricWeakEquivalences Φ := by
      rw [simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso,
        simplicialGeometricWeakEquivalences.precomp_iff _ _ h1]
    have hR : simplicialGeometricWeakEquivalences
        (HigherToposTheory.rightMappingSpaceMap f z y ≫ eD.inv ≫ pullback.fst qD (SSet.const v)) ↔
        simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap f z y) := by
      have heD2 : simplicialGeometricWeakEquivalences (eD.inv ≫ pullback.fst qD (SSet.const v)) :=
        simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _) h2
      exact simplicialGeometricWeakEquivalences.postcomp_iff _ _ heD2
    exact hR.symm.trans ((by rw [hcomm] : simplicialGeometricWeakEquivalences _ ↔ _).trans hL)
  exact (key SSet.coherentIso.x₀ x hJ₀).trans (key SSet.coherentIso.x₁ x' hJ₁).symm

/-- Invariance of `simplicialGeometricWeakEquivalences (rightMappingSpaceMap f x y)` under
isomorphism in the target vertex `y`. -/
private theorem simplicialGeometricWeakEquivalences_rightMappingSpaceMap_of_iso_right
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D)
    {x y y' : C _⦋0⦌} (iso : SSet.HomotopyCategory.mk y ≅ SSet.HomotopyCategory.mk y') :
    simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap f x y) ↔
      simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap f x y') := by
  have hLR (z : C _⦋0⦌) :
      simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap f x z) ↔
        simplicialGeometricWeakEquivalences (leftMappingSpacePostcomp f x z) := by
    let _ : (rightMappingSpace x z).KanComplex := rightMappingSpace_kanComplex x z
    let _ : (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) z)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let _ : (leftMappingSpace x z).KanComplex := leftMappingSpace_kanComplex x z
    let _ : (leftMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) z)).KanComplex :=
      leftMappingSpace_kanComplex _ _
    let _ : (LeanFormalizations.Quasicategories.rightMappingSpace x z).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x z
    let _ : (LeanFormalizations.Quasicategories.rightMappingSpace (f.app (op ⦋0⦌) x)
        (f.app (op ⦋0⦌) z)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
      isIso_toKanHomotopyCategory_map_iff_of_kan,
      simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
      isIso_toKanHomotopyCategory_map_iff_of_kan,
      leftMappingSpacePostcomp_eq_leftMappingSpaceMap]
    have h1 : HasSimplicialHomotopyInverse (HigherToposTheory.rightMappingSpaceMap f x z) ↔
        HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x z) := by
      rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, ← isIso_toKanHomotopyCategory_map_iff_of_kan,
        ← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
        ← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
        ← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
          (rightMappingSpaceIso (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) z)).hom,
        rightMappingSpaceIso_naturality,
        simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    exact h1.trans (hasSimplicialHomotopyInverse_leftMappingSpaceMap_iff_rightMappingSpaceMap f x z).symm
  rw [hLR y, hLR y']
  obtain ⟨J, hJ₀, hJ₁⟩ := LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices iso
  let pC := simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  let pD := simplicialUndercategoryProjection (SSet.const (f.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D)
  have hpC : leftFibrations pC :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hpD : leftFibrations pD :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  let ch : simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      simplicialUndercategory (SSet.const (f.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D) :=
    simplicialUndercategoryChange (SSet.const x) (𝟙 Δ[0]) f (by rw [Category.id_comp, SSet.const_comp])
  have hch : ch ≫ pD = pC ≫ f := simplicialUndercategoryChange_projection _ _ _ _
  let qC := pullback.snd pC J
  let qD := pullback.snd pD (J ≫ f)
  have hqC : leftFibrations qC := leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hpC
  have hqD : leftFibrations qD := leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hpD
  let Φ : pullback pC J ⟶ pullback pD (J ≫ f) :=
    pullback.lift (pullback.fst pC J ≫ ch) qC (by
      rw [Category.assoc, hch, ← Category.assoc, pullback.condition, Category.assoc])
  have hΦ_snd : Φ ≫ qD = qC := pullback.lift_snd _ _ _
  have key (v : SSet.coherentIso.{u} _⦋0⦌) (z : C _⦋0⦌) (hv : J.app (op ⦋0⦌) v = z) :
      simplicialGeometricWeakEquivalences (leftMappingSpacePostcomp f x z) ↔
        simplicialGeometricWeakEquivalences Φ := by
    have hvC : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u}) ≫ J = SSet.const z := by
      rw [SSet.const_comp, hv]
    have hvD : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u}) ≫ (J ≫ f) =
        SSet.const (f.app (op ⦋0⦌) z) := by
      rw [← Category.assoc, hvC, SSet.const_comp]
    let eC : pullback qC (SSet.const v) ≅ pullback pC (SSet.const z) :=
      pullbackLeftPullbackSndIso pC J (SSet.const v) ≪≫ pullback.congrHom rfl hvC
    let eD : pullback qD (SSet.const v) ≅ pullback pD (SSet.const (f.app (op ⦋0⦌) z)) :=
      pullbackLeftPullbackSndIso pD (J ≫ f) (SSet.const v) ≪≫ pullback.congrHom rfl hvD
    have hcomm : eC.inv ≫ pullback.fst qC (SSet.const v) ≫ Φ =
        simplicialUndercategoryFiberChange (SSet.const x) (𝟙 Δ[0]) f
          (by rw [Category.id_comp, SSet.const_comp]) (SSet.const z) (SSet.const_comp _ _) ≫
        eD.inv ≫ pullback.fst qD (SSet.const v) := by
      have hL : eC.inv ≫ pullback.fst qC (SSet.const v) ≫ pullback.fst pC J =
          pullback.fst pC (SSet.const z) := by
        rw [Iso.inv_comp_eq]
        dsimp only [eC]
        rw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.map,
          pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]
      have hR : eD.inv ≫ pullback.fst qD (SSet.const v) ≫ pullback.fst pD (J ≫ f) =
          pullback.fst pD (SSet.const (f.app (op ⦋0⦌) z)) := by
        rw [Iso.inv_comp_eq]
        dsimp only [eD]
        rw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.map,
          pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.assoc,
          ← Category.assoc (pullback.fst qC _), ← Category.assoc eC.inv, hL,
          Category.assoc eD.inv (pullback.fst qD _), hR, simplicialUndercategoryFiberChange_fst]
      · rw [Category.assoc, Category.assoc, hΦ_snd, pullback.condition,
          Category.assoc (simplicialUndercategoryFiberChange _ _ _ _ _ _),
          Category.assoc eD.inv,
          show pullback.fst qD (SSet.const v) ≫ pullback.snd pD (J ≫ f) =
            pullback.snd qD (SSet.const v) ≫ SSet.const v from pullback.condition,
          ← Category.assoc, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ SSet.const v) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have h1 := simplicialGeometricWeakEquivalences_pullback_fst_coherentIso_left hqC v
    have h2 := simplicialGeometricWeakEquivalences_pullback_fst_coherentIso_left hqD v
    have hfc : simplicialGeometricWeakEquivalences (leftMappingSpacePostcomp f x z) ↔
        simplicialGeometricWeakEquivalences (simplicialUndercategoryFiberChange (SSet.const x) (𝟙 Δ[0]) f
          (by rw [Category.id_comp, SSet.const_comp]) (SSet.const z) (SSet.const_comp _ _)) := by
      let _ : (leftMappingSpace x z).KanComplex := leftMappingSpace_kanComplex x z
      let _ : (leftMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) z)).KanComplex :=
        leftMappingSpace_kanComplex _ _
      let _ := kanComplex_standardPoint.{u}
      let _ : (pullback pC (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)).KanComplex :=
        kanComplex_pullback_of_leftFibrations pC hpC (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)
      let _ : (pullback pD (SSet.const (f.app (op ⦋0⦌) z) : (Δ[0] : SSet.{u}) ⟶ D)).KanComplex :=
        kanComplex_pullback_of_leftFibrations pD hpD (SSet.const (f.app (op ⦋0⦌) z) : (Δ[0] : SSet.{u}) ⟶ D)
      rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
        isIso_toKanHomotopyCategory_map_iff_of_kan,
        simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
        isIso_toKanHomotopyCategory_map_iff_of_kan]
      exact (simplicialUndercategoryPointFiberChange_hasSimplicialHomotopyInverse_iff_leftMappingSpace
        f x z).symm
    rw [hfc]
    have hL : simplicialGeometricWeakEquivalences (eC.inv ≫ pullback.fst qC (SSet.const v) ≫ Φ) ↔
        simplicialGeometricWeakEquivalences Φ := by
      rw [simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso,
        simplicialGeometricWeakEquivalences.precomp_iff _ _ h1]
    have hR : simplicialGeometricWeakEquivalences
        (simplicialUndercategoryFiberChange (SSet.const x) (𝟙 Δ[0]) f
          (by rw [Category.id_comp, SSet.const_comp]) (SSet.const z) (SSet.const_comp _ _) ≫
          eD.inv ≫ pullback.fst qD (SSet.const v)) ↔
        simplicialGeometricWeakEquivalences
          (simplicialUndercategoryFiberChange (SSet.const x) (𝟙 Δ[0]) f
            (by rw [Category.id_comp, SSet.const_comp]) (SSet.const z) (SSet.const_comp _ _)) := by
      have heD2 : simplicialGeometricWeakEquivalences (eD.inv ≫ pullback.fst qD (SSet.const v)) :=
        simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _) h2
      exact simplicialGeometricWeakEquivalences.postcomp_iff _ _ heD2
    exact hR.symm.trans ((by rw [hcomm] : simplicialGeometricWeakEquivalences _ ↔ _).trans hL)
  exact (key SSet.coherentIso.x₀ y hJ₀).trans (key SSet.coherentIso.x₁ y' hJ₁).symm

/-- For a poset `P`, the endomorphism space of a vertex `x` in `nerve P` is contractible, so the
diagonal value `(printedYonedaPresheaf x) (v(x))` is a final object of `spaces`. -/
private theorem isFinal_printedYonedaPresheaf_diag_of_partialOrder
    {P : Type u} [PartialOrder P] (x : (nerve P) _⦋0⦌) :
    IsFinal spaces.{u}
      ((printedYonedaPresheaf x).app (op ⦋0⦌) (printedYonedaEvaluationVertex x)) := by
  let A : SSet.{u} := nerve P
  let _ : A.Quasicategory := inferInstance
  let W := (printedYonedaPresheaf x).app (op ⦋0⦌) (printedYonedaEvaluationVertex x)
  let K := spaces.vertexEquiv W
  have hWK : spaces.ofKan K = W := spaces.ofKan_vertexEquiv W
  let F₀ := pullback (printedYonedaStrictProjection x)
    (SSet.const (X := Δ[0]) (printedYonedaEvaluationVertex x))
  have hIsoF₀ : IsIso (stdSimplex.isTerminalObj₀.from F₀) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun n ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · intro a b _
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply (simplicialUndercategoryHomEquiv (SSet.const (printedYonedaEvaluationVertex x))
          (stdSimplex.obj n.unop)).injective
        apply Subtype.ext
        have ha1 := (simplicialUndercategoryHomEquiv _ _ (SSet.yonedaEquiv.symm a ≫ pullback.fst _ _)).property
        have hb1 := (simplicialUndercategoryHomEquiv _ _ (SSet.yonedaEquiv.symm b ≫ pullback.fst _ _)).property
        have ha2 : simplicialJoinInr Δ[0] (stdSimplex.obj n.unop) ≫
            (simplicialUndercategoryHomEquiv _ _ (SSet.yonedaEquiv.symm a ≫ pullback.fst _ _)).val =
            SSet.const (printedYonedaEvaluationVertex x) := by
          rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition,
            ← Category.assoc, SSet.comp_const]
        have hb2 : simplicialJoinInr Δ[0] (stdSimplex.obj n.unop) ≫
            (simplicialUndercategoryHomEquiv _ _ (SSet.yonedaEquiv.symm b ≫ pullback.fst _ _)).val =
            SSet.const (printedYonedaEvaluationVertex x) := by
          rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition,
            ← Category.assoc, SSet.comp_const]
        let eN := uliftNerveOpIso P
        apply (cancel_mono eN.hom).1
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro s
        have hobj : ∀ i : Fin (m.unop.len + 1),
            (((simplicialUndercategoryHomEquiv _ _ (SSet.yonedaEquiv.symm a ≫ pullback.fst _ _)).val ≫
              eN.hom).app m s).obj i =
            (((simplicialUndercategoryHomEquiv _ _ (SSet.yonedaEquiv.symm b ≫ pullback.fst _ _)).val ≫
              eN.hom).app m s).obj i := by
          intro i
          let vi : (Δ[0] : SSet.{u + 1}) ⟶ simplicialJoin Δ[0] (stdSimplex.obj n.unop) :=
            stdSimplex.map (SimplexCategory.const ⦋0⦌ m.unop i) ≫ SSet.yonedaEquiv.symm s
          have hvertex : ∀ (w : simplicialJoin Δ[0] (stdSimplex.obj n.unop) ⟶
                (SSet.uliftFunctor.{u + 1, u}).obj A.op),
              simplicialJoinInl Δ[0] (stdSimplex.obj n.unop) ≫ w = SSet.const (printedYonedaEvaluationVertex x) →
              simplicialJoinInr Δ[0] (stdSimplex.obj n.unop) ≫ w = SSet.const (printedYonedaEvaluationVertex x) →
              ((w ≫ eN.hom).app m s).obj i =
                (eN.hom.app (op ⦋0⦌) (printedYonedaEvaluationVertex x)).obj ⟨0, Nat.zero_lt_one⟩ := by
            intro w hw1 hw2
            have hv0 := simplicialJoin_vertex_mem_range Δ[0] (stdSimplex.obj n.unop) (SSet.yonedaEquiv vi)
            have hwi : vi ≫ w = SSet.const (printedYonedaEvaluationVertex x) := by
              rcases hv0 with ⟨u, hu⟩ | ⟨u, hu⟩
              · have : vi = SSet.const u ≫ simplicialJoinInl Δ[0] (stdSimplex.obj n.unop) := by
                  apply SSet.yonedaEquiv.injective
                  conv_rhs => rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
                  exact hu.symm
                rw [this, Category.assoc, hw1, SSet.comp_const]
              · have : vi = SSet.const u ≫ simplicialJoinInr Δ[0] (stdSimplex.obj n.unop) := by
                  apply SSet.yonedaEquiv.injective
                  conv_rhs => rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
                  exact hu.symm
                rw [this, Category.assoc, hw2, SSet.comp_const]
            have hstep := congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ nerve (AsSmall.{u + 1} Pᵒᵖ) ↦
                (SSet.yonedaEquiv g).obj ⟨0, Nat.zero_lt_one⟩) (congrArg (· ≫ eN.hom) hwi)
            have hL : (SSet.yonedaEquiv (vi ≫ w ≫ eN.hom)).obj ⟨0, Nat.zero_lt_one⟩ =
                ((w ≫ eN.hom).app m s).obj i := by
              dsimp only [vi]
              rw [Category.assoc, SSet.yonedaEquiv_comp]
              have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm s ≫ w ≫ eN.hom)
                (SimplexCategory.const ⦋0⦌ m.unop i).op (SSet.yonedaEquiv (𝟙 (stdSimplex.obj m.unop)))
              have h1 : (SSet.yonedaEquiv.symm s ≫ w ≫ eN.hom).app (op ⦋0⦌)
                  (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ m.unop i))) =
                  (nerve (AsSmall.{u + 1} Pᵒᵖ)).map (SimplexCategory.const ⦋0⦌ m.unop i).op
                    ((w ≫ eN.hom).app m s) := by
                have h2 : (stdSimplex.obj m.unop).map (SimplexCategory.const ⦋0⦌ m.unop i).op
                    (SSet.yonedaEquiv (𝟙 (stdSimplex.obj m.unop))) =
                    SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ m.unop i)) := by
                  rw [← Category.comp_id (stdSimplex.map (SimplexCategory.const ⦋0⦌ m.unop i)),
                    SSet.yonedaEquiv_naturality]
                rw [← h2, hnat]
                congr 1
                change (w ≫ eN.hom).app m ((SSet.yonedaEquiv.symm s).app m
                  (SSet.yonedaEquiv (𝟙 (stdSimplex.obj m.unop)))) = (w ≫ eN.hom).app m s
                have hs : (SSet.yonedaEquiv.symm s).app m (SSet.yonedaEquiv (𝟙 (stdSimplex.obj m.unop))) = s := by
                  change SSet.yonedaEquiv (𝟙 (stdSimplex.obj m.unop) ≫ SSet.yonedaEquiv.symm s) = s
                  rw [Category.id_comp, Equiv.apply_symm_apply]
                rw [hs]
              change ((SSet.yonedaEquiv.symm s ≫ w ≫ eN.hom).app (op ⦋0⦌)
                (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ m.unop i)))).obj ⟨0, Nat.zero_lt_one⟩ = _
              rw [h1]
              rfl
            have hR : (SSet.yonedaEquiv (SSet.const (printedYonedaEvaluationVertex x) ≫ eN.hom)).obj ⟨0, Nat.zero_lt_one⟩ =
                (eN.hom.app (op ⦋0⦌) (printedYonedaEvaluationVertex x)).obj ⟨0, Nat.zero_lt_one⟩ := by
              rw [SSet.const_comp, SSet.yonedaEquiv_const]
            exact hL.symm.trans ((Category.assoc vi w eN.hom ▸ hstep).trans hR)
          exact (hvertex _ ha1 ha2).trans (hvertex _ hb1 hb2).symm
        have : ∀ (u v : AsSmall.{u + 1} Pᵒᵖ), Subsingleton (u ⟶ v) := fun u v ↦
          ⟨fun f g ↦ ULift.ext (Subsingleton.elim f.down g.down)⟩
        exact ComposableArrows.ext hobj fun _ _ ↦ Subsingleton.elim _ _
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · intro y
      let pt : (Δ[0] : SSet.{u + 1}) ⟶ F₀ :=
        pullback.lift (printedYonedaStrictIdentity x) (𝟙 Δ[0]) (by
          rw [printedYonedaStrictIdentity_projection, Category.id_comp])
      refine ⟨(stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫ pt).app n
        (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop))), ?_⟩
      exact SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hweq_F₀ : simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from F₀) :=
    MorphismProperty.of_isIso _ _
  have hweq_cmp : simplicialGeometricWeakEquivalences (printedYonedaStrictTargetFiberComparison x x) :=
    printedYonedaStrictTargetFiberComparison_geometric x x
  have hweq_pf : simplicialGeometricWeakEquivalences
      (stdSimplex.isTerminalObj₀.from (pointedSpaceFiber W)) := by
    let eSym := pullbackSymmetry pointedSpacesProjection.{u} (SSet.const (X := Δ[0]) W)
    have hfac : printedYonedaStrictTargetFiberComparison x x ≫ eSym.hom ≫
        stdSimplex.isTerminalObj₀.from (pointedSpaceFiber W) =
        stdSimplex.isTerminalObj₀.from F₀ := stdSimplex.isTerminalObj₀.hom_ext _ _
    have h1 : simplicialGeometricWeakEquivalences
        (eSym.hom ≫ stdSimplex.isTerminalObj₀.from (pointedSpaceFiber W)) :=
      simplicialGeometricWeakEquivalences.of_precomp _ _ hweq_cmp (hfac.symm ▸ hweq_F₀)
    exact (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso eSym.hom _).1 h1
  have hweq_lift : simplicialGeometricWeakEquivalences
      (stdSimplex.isTerminalObj₀.from ((SSet.uliftFunctor.{u + 1, u}).obj K.obj)) := by
    have hfib := simplicialGeometricWeakEquivalences_of_homotopyInverse
      (liftedSpaceToPointedFiber_inverse K)
    have hfac : liftedSpaceToPointedFiber K ≫
        eqToHom (congrArg pointedSpaceFiber hWK) ≫
        stdSimplex.isTerminalObj₀.from (pointedSpaceFiber W) =
        stdSimplex.isTerminalObj₀.from ((SSet.uliftFunctor.{u + 1, u}).obj K.obj) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hfac]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hfib
      (simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _) hweq_pf)
  have hweq_K : simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from K.obj) := by
    apply (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, u + 1} _).1
    have hfac : (SSet.uliftFunctor.{u + 1, u}).map (stdSimplex.isTerminalObj₀.from K.obj) ≫
        (uliftStdIso.{u, u + 1} ⦋0⦌).hom =
        stdSimplex.isTerminalObj₀.from ((SSet.uliftFunctor.{u + 1, u}).obj K.obj) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
      (uliftStdIso.{u, u + 1} ⦋0⦌).hom).1 (hfac.symm ▸ hweq_lift)
  let : K.obj.KanComplex := K.property
  let _ := kanComplex_standardPoint.{u}
  have htrunc : IsHomotopyTruncated (-2) K.obj :=
    isHomotopyTruncated_neg_two_iff.2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).1
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hweq_K))
  change IsFinal spaces.{u} W
  rw [← hWK]
  exact (isTruncatedObject_neg_two_iff_isFinal _).1 ((isTruncatedObject_spaces_iff (-2) K.obj).2 htrunc)

/-- Helper: given a homotopy equivalence on right mapping spaces induced by `i : C ⟶ D`, if
`i a = i b`, there exists an edge `e' : Edge a b` whose image `e'.map i` is an isomorphism in
`D.HomotopyCategory`. -/
private theorem exists_edge_map_isIso_of_rightMappingSpaceMap_weq
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (i : C ⟶ D)
    {a b : C _⦋0⦌} (hab : i.app (op ⦋0⦌) a = i.app (op ⦋0⦌) b)
    (hweq : simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap i a b)) :
    ∃ e' : Edge a b, IsIso (SSet.HomotopyCategory.homMk (e'.map i)) := by
  let _ : (rightMappingSpace a b).KanComplex := rightMappingSpace_kanComplex _ _
  let _ : (rightMappingSpace (i.app (op ⦋0⦌) a) (i.app (op ⦋0⦌) b)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  obtain ⟨gInv, _, hInvR⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hweq)
  let z₀ := i.app (op ⦋0⦌) a
  let idEdge : Edge (i.app (op ⦋0⦌) a) (i.app (op ⦋0⦌) b) :=
    (Edge.id z₀).ofEq rfl hab
  have h_inl0 : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
      (simplicialJoinStdIso.{u} 0 0).hom = stdSimplex.δ (1 : Fin 2) := by
    refine (simplicialJoinStdIso_inl.{u} 0 0).trans ?_
    apply congrArg stdSimplex.map; ext k; fin_cases k; rfl
  have h_inr0 : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
      (simplicialJoinStdIso.{u} 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
    refine (simplicialJoinStdIso_inr.{u} 0 0).trans ?_
    apply congrArg stdSimplex.map; ext k; fin_cases k; rfl
  let idVert : (rightMappingSpace (i.app (op ⦋0⦌) a) (i.app (op ⦋0⦌) b)) _⦋0⦌ :=
    SSet.yonedaEquiv ((rightMappingSpaceHomEquiv Δ[0] _ _).symm
      ⟨(simplicialJoinStdIso.{u} 0 0).hom ≫ SSet.yonedaEquiv.symm idEdge.edge,
        by rw [← Category.assoc, h_inl0]; exact idEdge.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _),
        by rw [← Category.assoc, h_inr0]; exact idEdge.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)⟩)
  let uVert : (rightMappingSpace a b) _⦋0⦌ := gInv.app (op ⦋0⦌) idVert
  let eMap : (Δ[1] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso.{u} 0 0).inv ≫
      (rightMappingSpaceHomEquiv Δ[0] a b (SSet.yonedaEquiv.symm uVert)).val
  have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl Δ[0] Δ[0] := by
    rw [← h_inl0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr Δ[0] Δ[0] := by
    rw [← h_inr0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have he_src : stdSimplex.δ (1 : Fin 2) ≫ eMap = SSet.const a := by
    have h0 := (rightMappingSpaceHomEquiv Δ[0] a b (SSet.yonedaEquiv.symm uVert)).property.1
    rw [← Category.assoc, hδ1, h0]
  have he_tgt : stdSimplex.δ (0 : Fin 2) ≫ eMap = SSet.const b := by
    have h1 := (rightMappingSpaceHomEquiv Δ[0] a b (SSet.yonedaEquiv.symm uVert)).property.2
    rw [← Category.assoc, hδ0, h1]
  let e' : Edge a b :=
    ⟨SSet.yonedaEquiv eMap,
      by
        change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv eMap)) = a
        rw [Equiv.symm_apply_apply, he_src, SSet.yonedaEquiv_const],
      by
        change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv eMap)) = b
        rw [Equiv.symm_apply_apply, he_tgt, SSet.yonedaEquiv_const]⟩
  refine ⟨e', ?_⟩
  obtain ⟨H⟩ := hInvR
  let α : (Δ[1] : SSet.{u}) ⟶ rightMappingSpace (i.app (op ⦋0⦌) a) (i.app (op ⦋0⦌) b) :=
    lift (SSet.const idVert) (𝟙 Δ[1]) ≫ H.h
  have hα0 : stdSimplex.δ (1 : Fin 2) ≫ α =
      SSet.yonedaEquiv.symm ((HigherToposTheory.rightMappingSpaceMap i a b).app (op ⦋0⦌) uVert) := by
    have hstep : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const idVert) (𝟙 Δ[1]) =
        SSet.const idVert ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
          SSet.ι₀_fst, Category.comp_id, SSet.comp_const]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id,
          Category.assoc, SSet.ι₀_snd, SSet.comp_const]
        exact stdSimplex.δ_one_eq_const
    have : stdSimplex.δ (1 : Fin 2) ≫ α = SSet.const idVert ≫ gInv ≫ HigherToposTheory.rightMappingSpaceMap i a b := by
      dsimp only [α]; rw [← Category.assoc, hstep, Category.assoc, H.h₀]
    rw [this, ← SSet.yonedaEquiv_symm_zero, ← SSet.yonedaEquiv_symm_comp, ← Category.assoc,
      ← SSet.yonedaEquiv_symm_comp]
  have hα1 : stdSimplex.δ (0 : Fin 2) ≫ α = SSet.yonedaEquiv.symm idVert := by
    have hstep : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const idVert) (𝟙 Δ[1]) =
        SSet.const idVert ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
          SSet.ι₁_fst, Category.comp_id, SSet.comp_const]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id,
          Category.assoc, SSet.ι₁_snd, SSet.comp_const]
        exact stdSimplex.δ_zero_eq_const
    have : stdSimplex.δ (0 : Fin 2) ≫ α = SSet.const idVert := by
      dsimp only [α]; rw [← Category.assoc, hstep, Category.assoc, H.h₁, Category.comp_id]
    rw [this, SSet.yonedaEquiv_symm_zero]
  let σ : (Δ[2] : SSet.{u}) ⟶ D :=
    (simplicialJoinStdIso.{u} 1 0).inv ≫ (rightMappingSpaceHomEquiv Δ[1] _ _ α).val
  have h_inl1 : simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫
      (simplicialJoinStdIso.{u} 1 0).hom = stdSimplex.δ (2 : Fin 3) := by
    refine (simplicialJoinStdIso_inl.{u} 1 0).trans ?_
    apply congrArg stdSimplex.map; ext k; fin_cases k <;> rfl
  have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
      simplicialJoinInl Δ[1] Δ[0] := by
    rw [← h_inl1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hd2 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (Edge.id (i.app (op ⦋0⦌) a)).edge := by
    have hprop := (rightMappingSpaceHomEquiv Δ[1] _ _ α).property.1
    dsimp only [σ]
    rw [← Category.assoc, hδ2, hprop]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply,
      show (SSet.const (i.app (op ⦋0⦌) a) : (Δ[1] : SSet.{u}) ⟶ D) =
        stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm (i.app (op ⦋0⦌) a) from by
          rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const],
      ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ ↦ D.map k.op (i.app (op ⦋0⦌) a))
      (by ext k; fin_cases k <;> rfl)
  have hnat_δ (k : Fin 2) : stdSimplex.δ k.castSucc ≫ (simplicialJoinStdIso.{u} 1 0).inv =
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ k ×ₘ 𝟙 Δ[0]) := by
    have hnat : simplicialJoinBifunctor.map (stdSimplex.δ k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso.{u} 1 0).hom =
        (simplicialJoinStdIso.{u} 0 0).hom ≫ stdSimplex.δ k.castSucc := by
      rw [← stdSimplex.map_id ⦋0⦌]
      refine (simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ k) (𝟙 ⦋0⦌)).trans ?_
      congr 1; apply congrArg stdSimplex.map; ext j; fin_cases k <;> fin_cases j <;> rfl
    rw [Iso.comp_inv_eq, Category.assoc, hnat, Iso.inv_hom_id_assoc]
  have hd0 : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm idEdge.edge := by
    have hnat0 := rightMappingSpaceHomEquiv_naturality _ _ (stdSimplex.δ (0 : Fin 2)) α
    rw [hα1] at hnat0
    dsimp only [σ]
    rw [← Category.assoc, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, hnat_δ 0,
      Category.assoc, ← hnat0]
    dsimp only [idVert]
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
  have hd1 : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (e'.map i).edge := by
    have hnat1 := rightMappingSpaceHomEquiv_naturality _ _ (stdSimplex.δ (1 : Fin 2)) α
    rw [hα0] at hnat1
    dsimp only [σ]
    rw [← Category.assoc, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, hnat_δ 1,
      Category.assoc, ← hnat1]
    have hm := rightMappingSpaceMap_homEquiv i a b (SSet.yonedaEquiv.symm uVert)
    rw [← SSet.yonedaEquiv_symm_comp] at hm
    rw [show SSet.yonedaEquiv.symm ((HigherToposTheory.rightMappingSpaceMap i a b).app (op ⦋0⦌) uVert) =
        SSet.yonedaEquiv.symm uVert ≫ HigherToposTheory.rightMappingSpaceMap i a b from
        (SSet.yonedaEquiv_symm_comp _ _).symm,
      rightMappingSpaceMap_homEquiv, ← Category.assoc]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl
  have hcomp : SSet.HomotopyCategory.homMk (Edge.id (i.app (op ⦋0⦌) a)) ≫
      SSet.HomotopyCategory.homMk idEdge = SSet.HomotopyCategory.homMk (e'.map i) :=
    SSet.HomotopyCategory.homMk_comp_homMk
      ⟨SSet.yonedaEquiv σ,
        by
          change SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv σ)) = _
          rw [Equiv.symm_apply_apply, hd2, Equiv.apply_symm_apply]; rfl,
        by
          change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv σ)) = _
          rw [Equiv.symm_apply_apply, hd0, Equiv.apply_symm_apply]; rfl,
        by
          change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv σ)) = _
          rw [Equiv.symm_apply_apply, hd1, Equiv.apply_symm_apply]; rfl⟩
  rw [SSet.HomotopyCategory.homMk_id, Category.id_comp] at hcomp
  rw [← hcomp]
  have hid_iso : ∀ {z₁ : D _⦋0⦌} (hz : z₀ = z₁),
      IsIso (SSet.HomotopyCategory.homMk ((Edge.id z₀).ofEq rfl hz)) := by
    rintro _ rfl
    change IsIso (SSet.HomotopyCategory.homMk (Edge.id z₀))
    rw [SSet.HomotopyCategory.homMk_id]
    infer_instance
  exact hid_iso hab

/-- For a poset `P`, in the enriched collage for `x : (nerve P) _⦋0⦌`, the extended representable
is isomorphic to the retracted model representable. -/
private theorem collage_extendedRepresentable_iso_retracted
    {P : Type u} [PartialOrder P] (x : (nerve P) _⦋0⦌) :
    let A : SSet.{u} := nerve P
    let s : D A := op (printedYonedaObject x)
    let hD := RSop A
    let _ : (collageModel s).Quasicategory := liftedCollageQuasicategory s hD
    Nonempty (SSet.HomotopyCategory.mk (extendedRepresentable s hD) ≅
      SSet.HomotopyCategory.mk ((retractionRestriction s).app (op ⦋0⦌) (modelRepresentable s hD))) := by
  intro A s hD _
  let _ : (model (D := D A)).Quasicategory :=
    (quasicategory_ulift_iff _).2 (nerve_quasicategory_of_locallyKan _ hD)
  let a := extendedRepresentable s hD
  let z₀ := modelRepresentable s hD
  let i := oldRestriction s
  let r := retractionRestriction s
  let evNew := newEvaluation s
  have hOld₀ : simplicialGeometricWeakEquivalences
      (HigherToposTheory.rightMappingSpaceMap i a (r.app (op ⦋0⦌) z₀)) := by
    obtain ⟨H, hH⟩ := (functionSpaceVertexEquiv _ _).surjective z₀
    rw [← hH, functionSpaceVertexEquiv_pre]
    exact geometric_collageRightMapping_old s hD H
  have hia : i.app (op ⦋0⦌) a = z₀ := oldRestriction_representable s hD
  have hirz₀ : i.app (op ⦋0⦌) (r.app (op ⦋0⦌) z₀) = z₀ :=
    congrArg (fun k : modelPresheaves (D := D A) ⟶ modelPresheaves (D := D A) ↦
      k.app (op ⦋0⦌) z₀) (retractionRestriction_comp_oldRestriction s)
  obtain ⟨e', he'_i_iso⟩ :=
    exists_edge_map_isIso_of_rightMappingSpaceMap_weq i (hia.trans hirz₀.symm) hOld₀
  have he'_iso : IsIso (SSet.HomotopyCategory.homMk e') := by
    rw [PointwiseIsomorphisms.isIso_homMk_iff]
    intro w
    rcases hc : coherentNerveVertexEquiv (simplicialCollage (pointLabel s)) w.down with u | y
    · have hw : w = collageSourceVertex s := by
        apply ULift.ext
        apply (coherentNerveVertexEquiv (simplicialCollage (pointLabel s))).injective
        rw [hc, sourceObj_eq s]
        cases u with | up u =>
          cases sourceObj with | up u0 =>
            exact congrArg (fun k : Fin 1 ↦ SimplicialEnrichedCollage.source (pointLabel s) (ULift.up k))
              (Subsingleton.elim u u0)
      subst hw
      have hsrc_fin : IsFinal spaces.{u} (evNew.app (op ⦋0⦌) a) := by
        rw [newEvaluation_representable s hD]; exact isFinal_onePointSpace.{u}
      have htgt_fin : IsFinal spaces.{u} (evNew.app (op ⦋0⦌) (r.app (op ⦋0⦌) z₀)) := by
        have h1 : evNew.app (op ⦋0⦌) (r.app (op ⦋0⦌) z₀) =
            (evalAtVertex (modelVertex s) spaces.{u}).app (op ⦋0⦌) z₀ :=
          congrArg (fun k : modelPresheaves (D := D A) ⟶ spaces.{u} ↦ k.app (op ⦋0⦌) z₀)
            (retractionRestriction_comp_newEvaluation s)
        have h2 : (evalAtVertex (modelVertex s) spaces.{u}).app (op ⦋0⦌) z₀ =
            (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌)
              (printedYonedaVertex x) := by
          rw [← restriction_modelRepresentable x]
          have hpre : (pre (oldPresentation A)).app spaces.{u} ≫
              evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} =
              evalAtVertex (modelVertex s) spaces.{u} := by
            rw [ParametrizedFatOvercategory.pre_eval, oldPresentation_at_vertex]
          exact congrArg (fun k : modelPresheaves (D := D A) ⟶ spaces.{u} ↦ k.app (op ⦋0⦌) z₀)
            hpre.symm
        have h3 : (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌)
              (printedYonedaVertex x) =
            (printedYonedaPresheaf x).app (op ⦋0⦌) (printedYonedaEvaluationVertex x) := by
          have hv : printedYonedaVertex x =
              functionSpaceVertexEquiv _ spaces.{u} (printedYonedaPresheaf x) :=
            printedYonedaPresheaf_asVertex x
          rw [hv, eval_functionSpaceVertex]
        rw [h1, h2, h3]
        exact isFinal_printedYonedaPresheaf_diag_of_partialOrder x
      have hev_eq : PointwiseIsomorphisms.evaluation (collageModel s) spaces.{u} (collageSourceVertex s) = evNew := rfl
      rw [hev_eq]
      exact isIso_homMk_of_isFinal_local hsrc_fin htgt_fin (e'.map evNew)
    · let v : (model (D := D A)) _⦋0⦌ := ULift.up ((coherentNerveVertexEquiv (D A)).symm y)
      have hw : w = (includeOld s).app (op ⦋0⦌) v := by
        apply ULift.ext
        apply (coherentNerveVertexEquiv (simplicialCollage (pointLabel s))).injective
        rw [hc]
        change SimplicialEnrichedCollage.target (pointLabel s) y =
          coherentNerveVertexEquiv (simplicialCollage (pointLabel s))
            ((simplicialNerveFunctor.map (collageTarget (pointLabel s))).app (op ⦋0⦌)
              ((coherentNerveVertexEquiv (D A)).symm y))
        rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]
        rfl
      subst hw
      have hfac : PointwiseIsomorphisms.evaluation (collageModel s) spaces.{u} ((includeOld s).app (op ⦋0⦌) v) =
          i ≫ PointwiseIsomorphisms.evaluation (model (D := D A)) spaces.{u} v := by
        change evalAtVertex ((includeOld s).app (op ⦋0⦌) v) spaces.{u} = i ≫ evalAtVertex v spaces.{u}
        exact (ParametrizedFatOvercategory.pre_eval (includeOld s) v).symm
      have he_eq : e'.map (PointwiseIsomorphisms.evaluation (collageModel s) spaces.{u}
            ((includeOld s).app (op ⦋0⦌) v)) =
          ((e'.map i).map (PointwiseIsomorphisms.evaluation (model (D := D A)) spaces.{u} v)).ofEq
            (congrArg (fun k ↦ k.app (op ⦋0⦌) a) hfac.symm)
            (congrArg (fun k ↦ k.app (op ⦋0⦌) (r.app (op ⦋0⦌) z₀)) hfac.symm) := by
        apply Edge.ext
        change (PointwiseIsomorphisms.evaluation (collageModel s) spaces.{u}
            ((includeOld s).app (op ⦋0⦌) v)).app (op ⦋1⦌) e'.edge =
          (i ≫ PointwiseIsomorphisms.evaluation (model (D := D A)) spaces.{u} v).app (op ⦋1⦌) e'.edge
        rw [hfac]
      have hiso_v := (PointwiseIsomorphisms.isIso_homMk_iff (e'.map i)).1 he'_i_iso v
      have h1 := congrArg (fun k : collagePresheaves s ⟶ spaces.{u} ↦ k.app (op ⦋0⦌) a) hfac.symm
      have h2 := congrArg (fun k : collagePresheaves s ⟶ spaces.{u} ↦ k.app (op ⦋0⦌) (r.app (op ⦋0⦌) z₀)) hfac.symm
      rw [he_eq]
      have hhom : ∀ {x₁ y₁ x₂ y₂ : spaces.{u} _⦋0⦌} (e : Edge x₁ y₁) (hx : x₁ = x₂) (hy : y₁ = y₂),
          SSet.HomotopyCategory.homMk (e.ofEq hx hy) =
            eqToHom (congrArg SSet.HomotopyCategory.mk hx.symm) ≫
              SSet.HomotopyCategory.homMk e ≫
              eqToHom (congrArg SSet.HomotopyCategory.mk hy) := by
        rintro x₁ y₁ _ _ e rfl rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      rw [hhom _ h1 h2]
      infer_instance
  exact ⟨asIso (SSet.HomotopyCategory.homMk e')⟩

/-- For a poset `P`, evaluation at `printedYonedaEvaluationVertex x` induces a geometric weak
equivalence on right mapping spaces out of `printedYonedaVertex x` into ANY presheaf `G`. -/
private theorem simplicialGeometricWeakEquivalences_rightMappingSpaceMap_evalAtVertex_printedYoneda
    {P : Type u} [PartialOrder P] (x : (nerve P) _⦋0⦌)
    (G : (SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op ⟶ spaces.{u}) :
    simplicialGeometricWeakEquivalences
      (HigherToposTheory.rightMappingSpaceMap
        (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u})
        (printedYonedaVertex x)
        (functionSpaceVertexEquiv _ spaces.{u} G)) := by
  let A : SSet.{u} := nerve P
  let s : D A := op (printedYonedaObject x)
  let hD := RSop A
  let _ : (model (D := D A)).Quasicategory :=
    (quasicategory_ulift_iff _).2 (nerve_quasicategory_of_locallyKan _ hD)
  let _ : (collageModel s).Quasicategory := liftedCollageQuasicategory s hD
  let a := extendedRepresentable s hD
  let z₀ := modelRepresentable s hD
  let i := oldRestriction s
  let r := retractionRestriction s
  let evNew := newEvaluation s
  have hOld (z : (modelPresheaves (D := D A)) _⦋0⦌) :
      simplicialGeometricWeakEquivalences
        (HigherToposTheory.rightMappingSpaceMap i a (r.app (op ⦋0⦌) z)) := by
    obtain ⟨H, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective z
    rw [functionSpaceVertexEquiv_pre]
    exact geometric_collageRightMapping_old s hD H
  have hNew (z : (modelPresheaves (D := D A)) _⦋0⦌) :
      simplicialGeometricWeakEquivalences
        (HigherToposTheory.rightMappingSpaceMap evNew a (r.app (op ⦋0⦌) z)) := by
    obtain ⟨H, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective z
    rw [functionSpaceVertexEquiv_pre]
    exact geometric_collageRightMapping_point s hD H
  obtain ⟨iso_ar⟩ := collage_extendedRepresentable_iso_retracted x
  have hModelEval (z : (modelPresheaves (D := D A)) _⦋0⦌) :
      simplicialGeometricWeakEquivalences
        (HigherToposTheory.rightMappingSpaceMap (evalAtVertex (modelVertex s) spaces.{u}) z₀ z) := by
    have hOld' : simplicialGeometricWeakEquivalences
        (HigherToposTheory.rightMappingSpaceMap i (r.app (op ⦋0⦌) z₀) (r.app (op ⦋0⦌) z)) :=
      (simplicialGeometricWeakEquivalences_rightMappingSpaceMap_of_iso_left i iso_ar).1 (hOld z)
    have hNew' : simplicialGeometricWeakEquivalences
        (HigherToposTheory.rightMappingSpaceMap evNew (r.app (op ⦋0⦌) z₀) (r.app (op ⦋0⦌) z)) :=
      (simplicialGeometricWeakEquivalences_rightMappingSpaceMap_of_iso_left evNew iso_ar).1 (hNew z)
    have hr : simplicialGeometricWeakEquivalences
        (HigherToposTheory.rightMappingSpaceMap r z₀ z) := by
      have hri : simplicialGeometricWeakEquivalences
          (HigherToposTheory.rightMappingSpaceMap (r ≫ i) z₀ z) := by
        rw [retractionRestriction_comp_oldRestriction s]
        let : IsIso (HigherToposTheory.rightMappingSpaceMap (𝟙 (modelPresheaves (D := D A))) z₀ z) :=
          isIso_rightMappingSpaceMap_of_iso (Iso.refl _) z₀ z
        exact MorphismProperty.of_isIso _ _
      rw [rightMappingMap_comp] at hri
      exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hOld' hri
    have hcomp : simplicialGeometricWeakEquivalences
        (HigherToposTheory.rightMappingSpaceMap (r ≫ evNew) z₀ z) := by
      rw [rightMappingMap_comp]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _ hr hNew'
    rwa [retractionRestriction_comp_newEvaluation s] at hcomp
  let j := (pre (oldPresentation A)).app spaces.{u}
  have hj : SSet.categoricalEquivalences j :=
    (SSet.categoricalEquivalences_iff_pre (oldPresentation A)).1
      (oldPresentation_isCategoricalEquivalence A) spaces.{u}
  let _ : (SSet.mapHomotopyCategory j).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hj
  obtain ⟨z, ⟨hz⟩⟩ := Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory j)
    (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ spaces.{u} G))
  obtain ⟨z, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective z
  have hjz₀ : j.app (op ⦋0⦌) z₀ = printedYonedaVertex x := restriction_modelRepresentable x
  have hcomp_j : j ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} =
      evalAtVertex (modelVertex s) spaces.{u} := by
    rw [ParametrizedFatOvercategory.pre_eval, oldPresentation_at_vertex]
  have heval_jz : simplicialGeometricWeakEquivalences
      (HigherToposTheory.rightMappingSpaceMap
        (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u})
        (j.app (op ⦋0⦌) z₀) (j.app (op ⦋0⦌) z)) := by
    have h1 : simplicialGeometricWeakEquivalences
        (HigherToposTheory.rightMappingSpaceMap (j ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}) z₀ z) := by
      rw [hcomp_j]; exact hModelEval z
    rw [rightMappingMap_comp] at h1
    exact simplicialGeometricWeakEquivalences.of_precomp _ _
      (geometric_rightMap_of_categorical j hj z₀ z) h1
  have heval_jz' : simplicialGeometricWeakEquivalences
      (HigherToposTheory.rightMappingSpaceMap
        (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u})
        (printedYonedaVertex x) (j.app (op ⦋0⦌) z)) := by
    have hcast : ∀ (u v : (printedPresheaves A) _⦋0⦌) (huv : u = v),
        simplicialGeometricWeakEquivalences
          (HigherToposTheory.rightMappingSpaceMap (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}) u
            (j.app (op ⦋0⦌) z)) →
        simplicialGeometricWeakEquivalences
          (HigherToposTheory.rightMappingSpaceMap (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}) v
            (j.app (op ⦋0⦌) z)) := by
      rintro u _ rfl h; exact h
    exact hcast _ _ hjz₀ heval_jz
  exact (simplicialGeometricWeakEquivalences_rightMappingSpaceMap_of_iso_right
    (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}) hz).1 heval_jz'

/-- Canonical isomorphism between `pullback pointedSpacesProjection (printedYonedaPresheaf x)` and
`classifiedFamilyTotal (const (printedYonedaVertex x))`. -/
private def printedYonedaClassifiedIso {A : SSet.{u}} (x : A _⦋0⦌) :
    pullback pointedSpacesProjection.{u} (printedYonedaPresheaf x) ≅
      classifiedFamilyTotal (SSet.const (X := Δ[0]) (printedYonedaVertex x)) := by
  have h_uncurry : uncurry (SSet.const (X := Δ[0]) (printedYonedaVertex x)) =
      fst ((SSet.uliftFunctor.{u + 1, u}).obj A.op) Δ[0] ≫ printedYonedaPresheaf x := by
    rw [printedYonedaPresheaf_asVertex x]
    simpa only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
      uncurry_functionSpaceDiagramPoint (printedYonedaPresheaf x) (Δ[0] : SSet.{u + 1})
  exact
    { hom := pullback.lift (pullback.fst pointedSpacesProjection.{u} (printedYonedaPresheaf x))
        (lift (pullback.snd pointedSpacesProjection.{u} (printedYonedaPresheaf x))
          (stdSimplex.isTerminalObj₀.from _))
        (by rw [h_uncurry, CartesianMonoidalCategory.lift_fst_assoc, pullback.condition])
      inv := pullback.lift
        (pullback.fst pointedSpacesProjection.{u} (uncurry (SSet.const (X := Δ[0]) (printedYonedaVertex x))))
        (classifiedFamilyBaseProj (SSet.const (X := Δ[0]) (printedYonedaVertex x)))
        (by rw [classifiedFamilyBaseProj, Category.assoc, ← h_uncurry, pullback.condition])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · simp [classifiedFamilyBaseProj]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · apply CartesianMonoidalCategory.hom_ext
          · simp [classifiedFamilyBaseProj]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }

private theorem printedYonedaClassifiedIso_hom_baseProj {A : SSet.{u}} (x : A _⦋0⦌) :
    (printedYonedaClassifiedIso x).hom ≫
        classifiedFamilyBaseProj (SSet.const (X := Δ[0]) (printedYonedaVertex x)) =
      pullback.snd pointedSpacesProjection.{u} (printedYonedaPresheaf x) := by
  simp [printedYonedaClassifiedIso, classifiedFamilyBaseProj]

private theorem printedYonedaClassifiedIso_inv_snd {A : SSet.{u}} (x : A _⦋0⦌) :
    (printedYonedaClassifiedIso x).inv ≫
        pullback.snd pointedSpacesProjection.{u} (printedYonedaPresheaf x) =
      classifiedFamilyBaseProj (SSet.const (X := Δ[0]) (printedYonedaVertex x)) := by
  simp [printedYonedaClassifiedIso, classifiedFamilyBaseProj]

/-- The strict slice comparison into `classifiedFamilyTotal (const (printedYonedaVertex x))`. -/
private def printedYonedaStrictToClassified {A : SSet.{u}} (x : A _⦋0⦌) :
    Over.mk (printedYonedaStrictProjection x) ⟶
      Over.mk (classifiedFamilyBaseProj (SSet.const (X := Δ[0]) (printedYonedaVertex x))) :=
  Over.homMk (printedYonedaStrictToPullback x ≫ (printedYonedaClassifiedIso x).hom)
    (by
      dsimp only [Over.mk_hom]
      rw [Category.assoc, printedYonedaClassifiedIso_hom_baseProj,
        printedYonedaStrictToPullback_projection])

private theorem sectionSpaceBaseChange_fst {S E B : SSet.{u}} (p : E ⟶ S) (G : B ⟶ S)
    {K : SSet.{u}} (f : K ⟶ B) :
    (sectionSpaceHomEquiv (pullback.snd p G) f (sectionSpace p (f ≫ G))
      (sectionSpaceBaseChange p G f (f ≫ G) rfl)).val ≫ pullback.fst p G =
    (sectionSpaceHomEquiv p (f ≫ G) (sectionSpace p (f ≫ G)) (𝟙 _)).val := by
  dsimp only [sectionSpaceBaseChange]
  rw [Equiv.apply_symm_apply, pullback.lift_fst]

/-- Any covariant equivalence `f : P ⟶ Q` in `Over S` induces a geometric weak equivalence on
sections of `pointedSpacesProjection` over `Q.hom ≫ G` restricted along `f.left`. -/
theorem simplicialGeometricWeakEquivalences_sectionSpaceRestriction_pointed_of_covariantHEquivalences
    {S : SSet.{u + 1}} {P Q : Over S} (f : P ⟶ Q) (hf : covariantHEquivalences S f)
    (G : S ⟶ spaces.{u}) :
    have hw_G : f.left ≫ Q.hom ≫ G = P.hom ≫ G := by
      rw [← Category.assoc]; exact congrArg (· ≫ G) f.w
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction f.left pointedSpacesProjection.{u} (Q.hom ≫ G) ≫
        eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hw_G)) := by
  intro hw_G
  have hqG : leftFibrations (pullback.snd pointedSpacesProjection.{u} G) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection.{u}
  have hbase := simplicialGeometricWeakEquivalences_sectionSpaceRestriction_of_covariantHEquivalences
    hqG f hf
  let bc1 := asIso (sectionSpaceBaseChange pointedSpacesProjection.{u} G Q.hom _ rfl)
  let bc2 := asIso (sectionSpaceBaseChange pointedSpacesProjection.{u} G P.hom _ rfl)
  have hsq : bc1.hom ≫ sectionSpaceRestriction f.left (pullback.snd pointedSpacesProjection.{u} G) Q.hom ≫
      eqToHom (congrArg (sectionSpace (pullback.snd pointedSpacesProjection.{u} G)) f.w) =
      (sectionSpaceRestriction f.left pointedSpacesProjection.{u} (Q.hom ≫ G) ≫
        eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hw_G)) ≫ bc2.hom := by
    apply (sectionSpaceHomEquiv (pullback.snd pointedSpacesProjection.{u} G) P.hom _).injective
    apply Subtype.ext
    apply pullback.hom_ext
    · have hL : ((sectionSpaceHomEquiv (pullback.snd pointedSpacesProjection.{u} G) P.hom _
          (bc1.hom ≫ sectionSpaceRestriction f.left (pullback.snd pointedSpacesProjection.{u} G) Q.hom ≫
            eqToHom (congrArg (sectionSpace (pullback.snd pointedSpacesProjection.{u} G)) f.w))).val) ≫
          pullback.fst pointedSpacesProjection.{u} G =
          (f.left ▷ _) ≫ (sectionSpaceHomEquiv pointedSpacesProjection.{u} (Q.hom ≫ G) _ (𝟙 _)).val := by
        rw [← Category.assoc bc1.hom, sectionFamily_cast _ f.w _,
          sectionSpaceHomEquiv_comp_restriction, Category.assoc (f.left ▷ _)]
        dsimp only [bc1]
        rw [asIso_hom, sectionSpaceBaseChange_fst]
      have hR : ((sectionSpaceHomEquiv (pullback.snd pointedSpacesProjection.{u} G) P.hom _
          ((sectionSpaceRestriction f.left pointedSpacesProjection.{u} (Q.hom ≫ G) ≫
            eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hw_G)) ≫ bc2.hom)).val) ≫
          pullback.fst pointedSpacesProjection.{u} G =
          (f.left ▷ _) ≫ (sectionSpaceHomEquiv pointedSpacesProjection.{u} (Q.hom ≫ G) _ (𝟙 _)).val := by
        rw [sectionSpaceHomEquiv_comp_parameter, Category.assoc (_ ◁ _)]
        dsimp only [bc2]
        rw [asIso_hom, sectionSpaceBaseChange_fst]
        let gR := sectionSpaceRestriction f.left pointedSpacesProjection.{u} (Q.hom ≫ G) ≫
          eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hw_G)
        have hcomp_id : (P.left ◁ gR) ≫
            (sectionSpaceHomEquiv pointedSpacesProjection.{u} (P.hom ≫ G) _
              (𝟙 (sectionSpace pointedSpacesProjection.{u} (P.hom ≫ G)))).val =
            (sectionSpaceHomEquiv pointedSpacesProjection.{u} (P.hom ≫ G) _ gR).val := by
          have h := (sectionSpaceHomEquiv_comp_parameter pointedSpacesProjection.{u}
            (P.hom ≫ G) (𝟙 (sectionSpace pointedSpacesProjection.{u} (P.hom ≫ G))) gR).symm
          rwa [Category.comp_id] at h
        refine hcomp_id.trans ?_
        dsimp only [gR]
        rw [sectionFamily_cast _ hw_G _,
          ← Category.id_comp (sectionSpaceRestriction f.left pointedSpacesProjection.{u} _),
          sectionSpaceHomEquiv_comp_restriction]
      exact hL.trans hR.symm
    · exact ((sectionSpaceHomEquiv (pullback.snd pointedSpacesProjection.{u} G) P.hom _ _).property).trans
        ((sectionSpaceHomEquiv (pullback.snd pointedSpacesProjection.{u} G) P.hom _ _).property).symm
  have h1 : simplicialGeometricWeakEquivalences
      ((sectionSpaceRestriction f.left pointedSpacesProjection.{u} (Q.hom ≫ G) ≫
        eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hw_G)) ≫ bc2.hom) := by
    rw [← hsq]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _) hbase
  exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ bc2.hom).1 h1

private theorem printedYonedaStrictToClassified_rest_weq {A : SSet.{u}} [A.Quasicategory]
    (x : A _⦋0⦌) (G : (SSet.uliftFunctor.{u + 1, u}).obj A.op ⟶ spaces.{u}) :
    let strToCls := printedYonedaStrictToClassified x
    have hstrW_G : strToCls.left ≫
        classifiedFamilyBaseProj (SSet.const (X := Δ[0]) (printedYonedaVertex x)) ≫ G =
        printedYonedaStrictProjection x ≫ G := by
      rw [← Category.assoc]; exact congrArg (· ≫ G) strToCls.w
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction strToCls.left pointedSpacesProjection.{u}
        (classifiedFamilyBaseProj (SSet.const (X := Δ[0]) (printedYonedaVertex x)) ≫ G) ≫
        eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hstrW_G)) := by
  intro strToCls hstrW_G
  let S := (SSet.uliftFunctor.{u + 1, u}).obj A.op
  let F := printedYonedaPresheaf x
  let vF := printedYonedaVertex x
  let eCls := printedYonedaClassifiedIso x
  let _ : A.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let _ : S.Quasicategory := (quasicategory_ulift_iff A.op).2 inferInstance
  have hstrToCls_eq : covariantHEquivalences S strToCls := by
    have hP : leftFibrations (printedYonedaStrictProjection x) :=
      (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
    have hQ : leftFibrations (classifiedFamilyBaseProj (SSet.const (X := Δ[0]) vF)) := by
      have h1 : leftFibrations (eCls.inv ≫ pullback.snd pointedSpacesProjection.{u} F) :=
        leftFibrations.comp_mem _ _ (leftFibrations.of_isIso eCls.inv)
          (leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection.{u} F)
            leftFibrations_pointedSpacesProjection.{u})
      rwa [printedYonedaClassifiedIso_inv_snd x] at h1
    apply (covariantHEquivalences_iff_geometric_vertexFibres strToCls hP hQ).2
    intro v
    let z : A _⦋0⦌ := SSet.opObjEquiv (SSet.yonedaEquiv v).down
    have hv : v = SSet.const (printedYonedaEvaluationVertex z) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]; exact ULift.ext (Equiv.symm_apply_apply _ _).symm
    rw [hv]
    let t : (Δ[0] : SSet.{u + 1}) ⟶ S := SSet.const (printedYonedaEvaluationVertex z)
    let w : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.const (F.app (op ⦋0⦌) (printedYonedaEvaluationVertex z))
    let H : IsPullback (pullback.fst (pullback.snd pointedSpacesProjection.{u} F) t ≫
          pullback.fst pointedSpacesProjection.{u} F)
        (pullback.snd (pullback.snd pointedSpacesProjection.{u} F) t)
        pointedSpacesProjection.{u} w := by
      have h := (IsPullback.of_hasPullback (pullback.snd pointedSpacesProjection.{u} F) t).paste_horiz
        (IsPullback.of_hasPullback pointedSpacesProjection.{u} F)
      simpa only [t, w, SSet.const_comp] using h
    let eFib : pullback (classifiedFamilyBaseProj (SSet.const (X := Δ[0]) vF)) t ≅
        pullback (pullback.snd pointedSpacesProjection.{u} F) t :=
      { hom := pullback.lift
          (pullback.fst (classifiedFamilyBaseProj (SSet.const (X := Δ[0]) vF)) t ≫ eCls.inv)
          (pullback.snd _ _)
          (by rw [Category.assoc, printedYonedaClassifiedIso_inv_snd x, pullback.condition])
        inv := pullback.lift
          (pullback.fst (pullback.snd pointedSpacesProjection.{u} F) t ≫ eCls.hom)
          (pullback.snd _ _)
          (by rw [Category.assoc, printedYonedaClassifiedIso_hom_baseProj x, pullback.condition])
        hom_inv_id := by apply pullback.hom_ext <;> simp
        inv_hom_id := by apply pullback.hom_ext <;> simp }
    have hfac : vertexFiberMap _ _ strToCls.left strToCls.w t ≫ eFib.hom ≫ H.isoPullback.hom =
        printedYonedaStrictTargetFiberComparison z x := by
      apply pullback.hom_ext
      · unfold printedYonedaStrictTargetFiberComparison
        rw [pullback.lift_fst, Category.assoc, Category.assoc, H.isoPullback_hom_fst]
        dsimp only [vertexFiberMap, eFib, strToCls, printedYonedaStrictToClassified, Over.mk_hom]
        rw [pullback.lift_fst_assoc, ← Category.assoc, pullback.lift_fst_assoc]
        change (pullback.fst (printedYonedaStrictProjection x) t ≫
            (printedYonedaStrictToPullback x ≫ eCls.hom)) ≫ eCls.inv ≫
            pullback.fst pointedSpacesProjection.{u} F = _
        rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have : IsIso eFib.hom := Iso.isIso_hom eFib
    have : IsIso H.isoPullback.hom := Iso.isIso_hom H.isoPullback
    have : IsIso (eFib.hom ≫ H.isoPullback.hom) := IsIso.comp_isIso
    rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ (eFib.hom ≫ H.isoPullback.hom),
      ← Category.assoc]
    change simplicialGeometricWeakEquivalences
      (vertexFiberMap _ _ strToCls.left strToCls.w t ≫ eFib.hom ≫ H.isoPullback.hom)
    rw [hfac]
    exact printedYonedaStrictTargetFiberComparison_geometric z x
  exact simplicialGeometricWeakEquivalences_sectionSpaceRestriction_pointed_of_covariantHEquivalences
    strToCls hstrToCls_eq G

/-- When `WK` is contractible (so `spaces.ofKan WK` is final), transporting any point
`e₀K : Δ[0] ⟶ pointedSpaceFiber (spaces.ofKan WK)` along `pointedMappingYonedaFiberMap WK YK`
is a geometric weak equivalence. -/
private theorem simplicialGeometricWeakEquivalences_pointedYonedaTransport_of_isFinal
    (WK YK : KanCat.{u}) (hW_fin : IsFinal spaces.{u} (spaces.ofKan WK))
    (e₀K : (Δ[0] : SSet.{u + 1}) ⟶ pointedSpaceFiber (spaces.ofKan WK)) :
    let fibIso := mappingRightFibrationFiberIso pointedSpacesProjection.{u}
      (pointedSpaceFiber (spaces.ofKan YK)) (SSet.const (spaces.ofKan WK))
    simplicialGeometricWeakEquivalences
      (pointedMappingYonedaFiberMap WK YK ≫ fibIso.hom ≫
        (pre e₀K).app (pointedSpaceFiber (spaces.ofKan YK)) ≫
        (pointEvalIso (pointedSpaceFiber (spaces.ofKan YK))).hom) := by
  intro fibIso
  have h1 : simplicialGeometricWeakEquivalences (pointedMappingYonedaFiberMap WK YK) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse (pointedMappingYonedaFiberMap_inverse WK YK)
  let _ := kanComplex_standardPoint.{u + 1}
  let _ := pointedSpaceFiber_kan (spaces.ofKan WK)
  let _ := pointedSpaceFiber_kan (spaces.ofKan YK)
  let _ : WK.obj.KanComplex := WK.property
  let _ := kanComplex_standardPoint.{u}
  have hWK_contr : IsHomotopyTruncated (-2) WK.obj :=
    (isTruncatedObject_spaces_iff (-2) WK.obj).1 ((isTruncatedObject_neg_two_iff_isFinal _).2 hW_fin)
  have hWK_weq : simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from WK.obj) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse (isHomotopyTruncated_neg_two_iff.1 hWK_contr)
  have hpf_weq : simplicialGeometricWeakEquivalences
      (stdSimplex.isTerminalObj₀.from (pointedSpaceFiber (spaces.ofKan WK))) := by
    have hlift : simplicialGeometricWeakEquivalences
        (stdSimplex.isTerminalObj₀.from ((SSet.uliftFunctor.{u + 1, u}).obj WK.obj)) := by
      have hfac : (SSet.uliftFunctor.{u + 1, u}).map (stdSimplex.isTerminalObj₀.from WK.obj) ≫
          (uliftStdIso.{u, u + 1} ⦋0⦌).hom =
          stdSimplex.isTerminalObj₀.from ((SSet.uliftFunctor.{u + 1, u}).obj WK.obj) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← hfac]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, u + 1} _).2 hWK_weq)
        (MorphismProperty.of_isIso _ _)
    have hfac : liftedSpaceToPointedFiber WK ≫
        stdSimplex.isTerminalObj₀.from (pointedSpaceFiber (spaces.ofKan WK)) =
        stdSimplex.isTerminalObj₀.from ((SSet.uliftFunctor.{u + 1, u}).obj WK.obj) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact simplicialGeometricWeakEquivalences.of_precomp _ _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse (liftedSpaceToPointedFiber_inverse WK))
      (hfac.symm ▸ hlift)
  have he₀K_weq : simplicialGeometricWeakEquivalences e₀K := by
    have hfac : e₀K ≫ stdSimplex.isTerminalObj₀.from (pointedSpaceFiber (spaces.ofKan WK)) = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hpf_weq
      (hfac.symm ▸ simplicialGeometricWeakEquivalences.id_mem _)
  have he₀K_inv : HasSimplicialHomotopyInverse e₀K :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan e₀K).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map e₀K).1 he₀K_weq)
  have hpre_weq : simplicialGeometricWeakEquivalences
      ((pre e₀K).app (pointedSpaceFiber (spaces.ofKan YK))) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_pre_app (pointedSpaceFiber (spaces.ofKan YK)) he₀K_inv)
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ h1
    (simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hpre_weq (MorphismProperty.of_isIso _ _)))

/-- Helper coordinate lemma for `posetRepresentable_fatSectionPrism_eq`. -/
private theorem posetRepresentable_fatSectionPrism_coord
    {P : Type u} [PartialOrder P] (x : (nerve P) _⦋0⦌)
    (G : (SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op ⟶ spaces.{u}) :
    let S := (SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op
    let vF := printedYonedaVertex x
    let vG := functionSpaceVertexEquiv S spaces.{u} G
    let M := rightMappingSpace vF vG
    let strToCls := printedYonedaStrictToClassified x
    ((lift (stdSimplex.isTerminalObj₀.from M ≫ printedYonedaStrictIdentity x ≫ strToCls.left) (𝟙 M) ▷ Δ[1]) ≫
      ((pullback.snd pointedSpacesProjection.{u} (uncurry (SSet.const (X := Δ[0]) vF)) ▷ M ≫
        (α_ S Δ[0] M).hom) ▷ Δ[1]) ≫
      (α_ S (Δ[0] ⊗ M) Δ[1]).hom ≫ (S ◁ ((snd Δ[0] M) ▷ Δ[1])) ≫ (S ◁ appendPointPrism M)) =
      appendPointPrism M ≫ lift (SSet.const (printedYonedaEvaluationVertex x)) (𝟙 (simplicialJoin M Δ[0])) := by
  intro S vF vG M strToCls
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
      CartesianMonoidalCategory.associator_hom_fst,
      CartesianMonoidalCategory.whiskerRight_fst_assoc,
      CartesianMonoidalCategory.lift_fst]
    have hwf : (lift (stdSimplex.isTerminalObj₀.from M ≫ printedYonedaStrictIdentity x ≫ strToCls.left) (𝟙 M) ▷ Δ[1]) ≫
        fst (pullback pointedSpacesProjection.{u} (uncurry (SSet.const (X := Δ[0]) vF)) ⊗ M) Δ[1] =
        fst M Δ[1] ≫ lift (stdSimplex.isTerminalObj₀.from M ≫ printedYonedaStrictIdentity x ≫ strToCls.left) (𝟙 M) :=
      CartesianMonoidalCategory.whiskerRight_fst _ _
    have hlf : lift (stdSimplex.isTerminalObj₀.from M ≫ printedYonedaStrictIdentity x ≫ strToCls.left) (𝟙 M) ≫
        fst (pullback pointedSpacesProjection.{u} (uncurry (SSet.const (X := Δ[0]) vF))) M =
        stdSimplex.isTerminalObj₀.from M ≫ printedYonedaStrictIdentity x ≫ strToCls.left :=
      CartesianMonoidalCategory.lift_fst _ _
    rw [← Category.assoc (lift _ (𝟙 M) ▷ Δ[1]), hwf, Category.assoc (fst M Δ[1]),
      CartesianMonoidalCategory.whiskerRight_fst_assoc,
      ← Category.assoc (lift _ (𝟙 M)), hlf]
    have hsrc_v : printedYonedaStrictIdentity x ≫ strToCls.left ≫
        pullback.snd pointedSpacesProjection.{u} (uncurry (SSet.const (X := Δ[0]) vF)) ≫
        fst S Δ[0] = SSet.const (printedYonedaEvaluationVertex x) := by
      change printedYonedaStrictIdentity x ≫ strToCls.left ≫
        classifiedFamilyBaseProj (SSet.const (X := Δ[0]) vF) = _
      rw [show strToCls.left ≫ classifiedFamilyBaseProj (SSet.const (X := Δ[0]) vF) =
        printedYonedaStrictProjection x from strToCls.w,
        printedYonedaStrictIdentity_projection]
    rw [Category.assoc (stdSimplex.isTerminalObj₀.from M),
      Category.assoc (printedYonedaStrictIdentity x), hsrc_v,
      SSet.comp_const, SSet.comp_const, SSet.comp_const]
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc]
    let fA : M ⟶ pullback pointedSpacesProjection.{u} (uncurry (SSet.const (X := Δ[0]) vF)) ⊗ M :=
      lift (stdSimplex.isTerminalObj₀.from M ≫ printedYonedaStrictIdentity x ≫ strToCls.left) (𝟙 M)
    let fB : pullback pointedSpacesProjection.{u} (uncurry (SSet.const (X := Δ[0]) vF)) ⊗ M ⟶
        S ⊗ (Δ[0] ⊗ M) :=
      pullback.snd pointedSpacesProjection.{u} (uncurry (SSet.const (X := Δ[0]) vF)) ▷ M ≫
        (α_ S Δ[0] M).hom
    have hsnd : (fA ▷ Δ[1]) ≫ (fB ▷ Δ[1]) ≫ (α_ S (Δ[0] ⊗ M) Δ[1]).hom ≫
        CartesianMonoidalCategory.snd S ((Δ[0] ⊗ M) ⊗ Δ[1]) ≫ (snd Δ[0] M ▷ Δ[1]) = 𝟙 (M ⊗ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · have h1 : (α_ S (Δ[0] ⊗ M) Δ[1]).hom ≫
            CartesianMonoidalCategory.snd S ((Δ[0] ⊗ M) ⊗ Δ[1]) ≫
            (snd Δ[0] M ▷ Δ[1]) ≫ fst M Δ[1] =
            fst (S ⊗ (Δ[0] ⊗ M)) Δ[1] ≫ snd S (Δ[0] ⊗ M) ≫ snd Δ[0] M := by
          simp [CartesianMonoidalCategory.associator_hom_snd_fst_assoc]
        have h2 : fB ≫ snd S (Δ[0] ⊗ M) ≫ snd Δ[0] M =
            snd (pullback pointedSpacesProjection.{u} (uncurry (SSet.const (X := Δ[0]) vF))) M := by
          dsimp only [fB]
          rw [Category.assoc, CartesianMonoidalCategory.associator_hom_snd_snd,
            CartesianMonoidalCategory.whiskerRight_snd]
        have hls : fA ≫ snd (pullback pointedSpacesProjection.{u} (uncurry (SSet.const (X := Δ[0]) vF))) M = 𝟙 M :=
          CartesianMonoidalCategory.lift_snd _ _
        simp only [Category.assoc]
        rw [h1, CartesianMonoidalCategory.whiskerRight_fst_assoc,
          CartesianMonoidalCategory.whiskerRight_fst_assoc,
          h2, hls, Category.comp_id, Category.id_comp]
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.associator_hom_snd_snd, Category.id_comp]
    have hsnd' := congrArg (· ≫ appendPointPrism M) hsnd
    rw [Category.id_comp] at hsnd'
    rw [CartesianMonoidalCategory.lift_snd, Category.comp_id]
    simpa only [fA, fB, Category.assoc] using hsnd'

/-- Helper lemma for the prism comparison in `diagramFatSectionToPointedSections` on a
representable presheaf over a poset. -/
private theorem posetRepresentable_fatSectionPrism_eq
    {P : Type u} [PartialOrder P] (x : (nerve P) _⦋0⦌)
    (G : (SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op ⟶ spaces.{u}) :
    let S := (SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op
    let F := printedYonedaPresheaf x
    let vF := printedYonedaVertex x
    let vG := functionSpaceVertexEquiv S spaces.{u} G
    let W := F.app (op ⦋0⦌) (printedYonedaEvaluationVertex x)
    let Y := G.app (op ⦋0⦌) (printedYonedaEvaluationVertex x)
    let WK := spaces.vertexEquiv W
    let YK := spaces.vertexEquiv Y
    let pFat := fatOvercategoryProjection (SSet.const vG : (Δ[0] : SSet.{u + 1}) ⟶ (ihom S).obj spaces.{u})
    let M := rightMappingSpace vF vG
    let κ : M ⟶ diagramFatSections (SSet.const (X := Δ[0]) vF) G :=
      fatOvercategoryFiberComparison (SSet.const vG) (SSet.const vF) ≫
        (pointSectionSpaceIso pFat (SSet.const vF)).inv
    let strToCls := printedYonedaStrictToClassified x
    let u₁ : M ⟶ classifiedFamilyTotal (SSet.const (X := Δ[0]) vF) ⊗
        diagramFatSections (SSet.const (X := Δ[0]) vF) G :=
      lift (stdSimplex.isTerminalObj₀.from M ≫ printedYonedaStrictIdentity x ≫ strToCls.left) κ
    let evW := evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}
    have hW_eq : evW.app (op ⦋0⦌) vF = W := by
      dsimp only [evW, vF, W]
      rw [printedYonedaPresheaf_asVertex x]
      exact eval_functionSpaceVertex _ _
    have hY_eq : evW.app (op ⦋0⦌) vG = Y := eval_functionSpaceVertex _ _
    let evMapK : M ⟶ rightMappingSpace (spaces.ofKan WK) (spaces.ofKan YK) :=
      HigherToposTheory.rightMappingSpaceMap evW vF vG ≫
        eqToHom (by rw [hW_eq, hY_eq, spaces.ofKan_vertexEquiv, spaces.ofKan_vertexEquiv])
    (u₁ ▷ Δ[1]) ≫ diagramFatSectionPrism (SSet.const (X := Δ[0]) vF) G (𝟙 _) =
      ((evMapK ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const (spaces.ofKan YK)))
        (SSet.const (spaces.ofKan WK))) ▷ Δ[1]) ≫ pointOvercategoryArrowPrism (spaces.ofKan YK) := by
  intro S F vF vG W Y WK YK pFat M κ strToCls u₁ evW hW_eq hY_eq evMapK
  have hWK : spaces.ofKan WK = W := spaces.ofKan_vertexEquiv W
  have hYK : spaces.ofKan YK = Y := spaces.ofKan_vertexEquiv Y
  have hκ_test : (fatPointSectionTests (SSet.const (X := Δ[0]) vF) vG M κ).val =
      fatJoin.map (snd Δ[0] M) (𝟙 Δ[0]) ≫ fatJoinComparison M Δ[0] ≫
        (rightMappingSpaceHomEquiv M vF vG (𝟙 M)).val := by
    change (fatOvercategoryHomEquiv (SSet.const vG) (Δ[0] ⊗ M)
      (sectionSpaceHomEquiv pFat (SSet.const vF) M κ).val).val = _
    have hsec_κ : (sectionSpaceHomEquiv pFat (SSet.const vF) M κ).val =
        snd Δ[0] M ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const vG)) (SSet.const vF) ≫
          fatOvercategoryComparison (SSet.const vG) := by
      dsimp only [κ]
      have h1 : (sectionSpaceHomEquiv pFat (SSet.const vF) M
          (fatOvercategoryFiberComparison (SSet.const vG) (SSet.const vF) ≫
            (pointSectionSpaceIso pFat (SSet.const vF)).inv)).val =
          snd Δ[0] M ≫ fatOvercategoryFiberComparison (SSet.const vG) (SSet.const vF) ≫
            pullback.fst pFat (SSet.const vF) := by
        rw [sectionSpaceHomEquiv_comp_parameter]
        have hinv : (sectionSpaceHomEquiv pFat (SSet.const vF) (pullback pFat (SSet.const vF))
            (pointSectionSpaceIso pFat (SSet.const vF)).inv).val =
            snd Δ[0] (pullback pFat (SSet.const vF)) ≫ pullback.fst pFat (SSet.const vF) := by
          have h := pointSectionSpaceIso_hom_fst pFat (SSet.const vF)
          have h2 := congrArg (fun g ↦ (pointSectionSpaceIso pFat (SSet.const vF)).inv ≫ g) h
          rw [Iso.inv_hom_id_assoc] at h2
          let g := (pointSectionSpaceIso pFat (SSet.const vF)).inv ≫
            pullback.fst ((ihom Δ[0]).map pFat) (functionSpaceDiagramPoint (SSet.const vF))
          have hg : g ≫ pointCotensorNatIso.hom.app (fatOvercategory (SSet.const vG)) =
              lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ uncurry g := by
            rw [pointCotensorNatIso_hom_app, uncurry_eq, ← Category.assoc, ← Category.assoc]
            refine congrArg (· ≫ (ihom.ev Δ[0]).app _) ?_
            apply CartesianMonoidalCategory.hom_ext
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
            · simp
          change uncurry g = snd Δ[0] (pullback pFat (SSet.const vF)) ≫ pullback.fst pFat (SSet.const vF)
          rw [h2, show (pointSectionSpaceIso pFat (SSet.const vF)).inv ≫
              pullback.fst ((ihom Δ[0]).map pFat) (functionSpaceDiagramPoint (SSet.const vF)) ≫
              pointCotensorNatIso.hom.app (fatOvercategory (SSet.const vG)) =
              g ≫ pointCotensorNatIso.hom.app (fatOvercategory (SSet.const vG)) from (Category.assoc _ _ _).symm,
            hg, ← Category.assoc]
          let Z : SSet.{u + 1} := pullback pFat (SSet.const (X := (Δ[0] : SSet.{u + 1})) vF)
          have hid : CartesianMonoidalCategory.snd (Δ[0] : SSet.{u + 1}) Z ≫
              CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from Z) (𝟙 Z) =
              𝟙 ((Δ[0] : SSet.{u + 1}) ⊗ Z) := by
            apply CartesianMonoidalCategory.hom_ext
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
            · simp
          rw [hid, Category.id_comp]
        rw [hinv, CartesianMonoidalCategory.whiskerLeft_snd_assoc]
      rw [h1, fatOvercategoryFiberComparison_fst]
    rw [hsec_κ, fatOvercategoryHomEquiv_naturality, ← Category.assoc (fatJoin.map _ _),
      fatOvercategoryHomEquiv_comparison]
    rfl
  have hLHS : (u₁ ▷ Δ[1]) ≫ diagramFatSectionPrism (SSet.const (X := Δ[0]) vF) G (𝟙 _) =
      appendPointPrism M ≫ (rightMappingSpaceHomEquiv M vF vG (𝟙 M)).val ≫ evW := by
    have hstep : u₁ ▷ Δ[1] =
        ((lift (stdSimplex.isTerminalObj₀.from M ≫ printedYonedaStrictIdentity x ≫ strToCls.left) (𝟙 M)) ▷ Δ[1]) ≫
        ((classifiedFamilyTotal (SSet.const (X := Δ[0]) vF) ◁ κ) ▷ Δ[1]) := by
      rw [← comp_whiskerRight]; refine congrArg (· ▷ Δ[1]) ?_
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [u₁]
        rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
      · dsimp only [u₁]
        rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          ← Category.assoc (lift _ (𝟙 M)), CartesianMonoidalCategory.lift_snd]
        have hls : lift (stdSimplex.isTerminalObj₀.from M ≫ printedYonedaStrictIdentity x ≫ strToCls.left) (𝟙 M) ≫
            CartesianMonoidalCategory.snd (classifiedFamilyTotal (SSet.const (X := Δ[0]) vF)) M = 𝟙 M :=
          CartesianMonoidalCategory.lift_snd _ _
        rw [hls, Category.id_comp]
    rw [hstep, Category.assoc, diagramFatSectionPrism_parameter, Category.comp_id]
    dsimp only [diagramFatSectionPrism]
    rw [hκ_test]
    have hcyl : (insertPoint (Δ[0] ⊗ M) ▷ Δ[1]) ≫ fatJoinCylinder (Δ[0] ⊗ M) Δ[0] ≫
        fatJoin.map (snd Δ[0] M) (𝟙 Δ[0]) ≫ fatJoinComparison M Δ[0] =
        ((snd Δ[0] M) ▷ Δ[1]) ≫ appendPointPrism M := by
      rw [fatJoin.cylinder_map_assoc, ← comp_whiskerRight_assoc,
        show insertPoint (Δ[0] ⊗ M) ≫ ((snd Δ[0] M) ⊗ₘ 𝟙 Δ[0]) = snd Δ[0] M ≫ insertPoint M from by
          rw [tensorHom_id]; exact insertPoint_naturality (snd Δ[0] M),
        comp_whiskerRight_assoc, fatJoinCylinder_comparison]
      rfl
    rw [← Category.assoc (fatJoin.map _ _), ← Category.assoc (fatJoinCylinder _ _),
      ← Category.assoc (insertPoint _ ▷ Δ[1]), hcyl, Category.assoc,
      show uncurry (((snd Δ[0] M) ▷ Δ[1]) ≫ appendPointPrism M ≫
          (rightMappingSpaceHomEquiv M vF vG (𝟙 M)).val) =
        (S ◁ ((snd Δ[0] M) ▷ Δ[1])) ≫ uncurry (appendPointPrism M ≫
          (rightMappingSpaceHomEquiv M vF vG (𝟙 M)).val) from uncurry_natural_left _ _]
    rw [comp_evalAtVertex, uncurry_natural_left]
    let R := uncurry (rightMappingSpaceHomEquiv M vF vG (𝟙 M)).val
    have hcoord' := congrArg (· ≫ R) (posetRepresentable_fatSectionPrism_coord x G)
    simpa only [R, Category.assoc] using hcoord'
  rw [hLHS]
  have hprism : ((evMapK ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const (spaces.ofKan YK)))
        (SSet.const (spaces.ofKan WK))) ▷ Δ[1]) ≫ pointOvercategoryArrowPrism (spaces.ofKan YK) =
      appendPointPrism M ≫ (rightMappingSpaceHomEquiv M (spaces.ofKan WK) (spaces.ofKan YK) evMapK).val := by
    rw [pointOvercategoryArrowPrism_probe]
    rfl
  rw [hprism]
  have hev_val : (rightMappingSpaceHomEquiv M (spaces.ofKan WK) (spaces.ofKan YK) evMapK).val =
      (rightMappingSpaceHomEquiv M vF vG (𝟙 M)).val ≫ evW := by
    have hcast : ∀ {a b a' b' : spaces.{u} _⦋0⦌} (ha : a = a') (hb : b = b')
        (g : M ⟶ rightMappingSpace a b),
        (rightMappingSpaceHomEquiv M a' b' (g ≫ eqToHom (by rw [ha, hb]))).val =
        (rightMappingSpaceHomEquiv M a b g).val := by
      rintro a b _ _ rfl rfl g; simp
    dsimp only [evMapK]
    rw [hcast (hW_eq.trans hWK.symm) (hY_eq.trans hYK.symm),
      ← Category.id_comp (HigherToposTheory.rightMappingSpaceMap evW vF vG),
      rightMappingSpaceMap_homEquiv]
  rw [hev_val]

/-- For a poset `P`, `diagramFatSectionToPointedSections` is a geometric weak equivalence on every
representable presheaf `printedYonedaVertex x`. -/
private theorem simplicialGeometricWeakEquivalences_diagramFatSectionToPointedSections_posetRepresentable
    {P : Type u} [PartialOrder P] (x : (nerve P) _⦋0⦌)
    (G : (SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op ⟶ spaces.{u}) :
    simplicialGeometricWeakEquivalences
      (diagramFatSectionToPointedSections
        (SSet.const (X := Δ[0]) (printedYonedaVertex x)) G) := by
  let A : SSet.{u} := nerve P
  let _ : A.Quasicategory := inferInstance
  let S : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj A.op
  let _ : A.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let _ : S.Quasicategory := (quasicategory_ulift_iff A.op).2 inferInstance
  let F : S ⟶ spaces.{u} := printedYonedaPresheaf x
  let vF : ((ihom S).obj spaces.{u}) _⦋0⦌ := printedYonedaVertex x
  let vG : ((ihom S).obj spaces.{u}) _⦋0⦌ := functionSpaceVertexEquiv S spaces.{u} G
  have hvF : functionSpaceVertexEquiv S spaces.{u} F = vF := (printedYonedaPresheaf_asVertex x).symm
  let W : spaces.{u} _⦋0⦌ := F.app (op ⦋0⦌) (printedYonedaEvaluationVertex x)
  let Y : spaces.{u} _⦋0⦌ := G.app (op ⦋0⦌) (printedYonedaEvaluationVertex x)
  let WK : KanCat.{u} := spaces.vertexEquiv W
  let YK : KanCat.{u} := spaces.vertexEquiv Y
  have hWK : spaces.ofKan WK = W := spaces.ofKan_vertexEquiv W
  have hYK : spaces.ofKan YK = Y := spaces.ofKan_vertexEquiv Y
  let pFat := fatOvercategoryProjection (SSet.const vG : (Δ[0] : SSet.{u + 1}) ⟶ (ihom S).obj spaces.{u})
  let κ : rightMappingSpace vF vG ⟶ diagramFatSections (SSet.const (X := Δ[0]) vF) G :=
    fatOvercategoryFiberComparison (SSet.const vG) (SSet.const vF) ≫
      (pointSectionSpaceIso pFat (SSet.const vF)).inv
  have hκ : simplicialGeometricWeakEquivalences κ :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison (SSet.const vG) (SSet.const vF)))
      (MorphismProperty.of_isIso _ _)
  let strToCls := printedYonedaStrictToClassified x
  have hstrW_G : strToCls.left ≫ classifiedFamilyBaseProj (SSet.const (X := Δ[0]) vF) ≫ G =
      printedYonedaStrictProjection x ≫ G := by
    rw [← Category.assoc]; exact congrArg (· ≫ G) strToCls.w
  have hstrToCls_rest := printedYonedaStrictToClassified_rest_weq x G
  let evId : sectionSpace pointedSpacesProjection.{u} (printedYonedaStrictProjection x ≫ G) ⟶
      pullback pointedSpacesProjection.{u} (SSet.const (X := Δ[0]) Y) :=
    pointSectionEvaluation pointedSpacesProjection.{u} (printedYonedaStrictProjection x ≫ G)
      (printedYonedaStrictIdentity x) ≫
    eqToHom (congrArg (fun a : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} ↦ pullback pointedSpacesProjection.{u} a)
      (by rw [← Category.assoc, printedYonedaStrictIdentity_projection, SSet.const_comp]))
  have hevId : simplicialGeometricWeakEquivalences evId :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
          (rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne _
            leftFibrations_pointedSpacesProjection.{u} _ _
            (printedYonedaStrictIdentity_leftAnodyne x))))
      (MorphismProperty.of_isIso _ _)
  let ρ : sectionSpace pointedSpacesProjection.{u}
        (classifiedFamilyBaseProj (SSet.const (X := Δ[0]) vF) ≫ G) ⟶
        pullback pointedSpacesProjection.{u} (SSet.const (X := Δ[0]) Y) :=
    sectionSpaceRestriction strToCls.left pointedSpacesProjection.{u}
      (classifiedFamilyBaseProj (SSet.const (X := Δ[0]) vF) ≫ G) ≫
    eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hstrW_G) ≫ evId
  have hρ : simplicialGeometricWeakEquivalences ρ := by
    dsimp only [ρ]
    rw [← Category.assoc]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hstrToCls_rest hevId
  have h_uncurry : uncurry (SSet.const (X := Δ[0]) vF) = fst S Δ[0] ≫ F := by
    rw [← hvF]
    simpa only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
      uncurry_functionSpaceDiagramPoint F (Δ[0] : SSet.{u + 1})
  let e₀ : (Δ[0] : SSet.{u + 1}) ⟶ pointedSpaceFiber W :=
    pullback.lift (𝟙 Δ[0])
      (printedYonedaStrictIdentity x ≫ strToCls.left ≫
        pullback.fst pointedSpacesProjection.{u} (uncurry (SSet.const vF)))
      (by
        rw [Category.assoc, Category.assoc, pullback.condition, Category.id_comp]
        refine Eq.trans ?_
          (congrArg (printedYonedaStrictIdentity x ≫ strToCls.left ≫ pullback.snd _ _ ≫ ·) h_uncurry.symm)
        rw [← Category.assoc (pullback.snd _ _), ← Category.assoc strToCls.left,
          ← Category.assoc (printedYonedaStrictIdentity x)]
        change SSet.const W = (printedYonedaStrictIdentity x ≫ strToCls.left ≫
            classifiedFamilyBaseProj (SSet.const (X := Δ[0]) vF)) ≫ F
        rw [show strToCls.left ≫ classifiedFamilyBaseProj (SSet.const (X := Δ[0]) vF) =
            printedYonedaStrictProjection x from strToCls.w,
          printedYonedaStrictIdentity_projection, SSet.const_comp])
  let evW := evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}
  have hW_eq : evW.app (op ⦋0⦌) vF = W := by
    rw [← hvF]; exact eval_functionSpaceVertex _ _
  have hY_eq : evW.app (op ⦋0⦌) vG = Y := eval_functionSpaceVertex _ _
  let evMapK : rightMappingSpace vF vG ⟶ rightMappingSpace (spaces.ofKan WK) (spaces.ofKan YK) :=
    HigherToposTheory.rightMappingSpaceMap evW vF vG ≫
      eqToHom (by rw [hW_eq, hY_eq, hWK, hYK])
  have hevMapK : simplicialGeometricWeakEquivalences evMapK :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_rightMappingSpaceMap_evalAtVertex_printedYoneda x G)
      (MorphismProperty.of_isIso _ _)
  let e₀K : (Δ[0] : SSet.{u + 1}) ⟶ pointedSpaceFiber (spaces.ofKan WK) :=
    e₀ ≫ eqToHom (by rw [hWK])
  let fibIso := mappingRightFibrationFiberIso pointedSpacesProjection.{u}
    (pointedSpaceFiber (spaces.ofKan YK)) (SSet.const (spaces.ofKan WK))
  let tr : rightMappingSpace (spaces.ofKan WK) (spaces.ofKan YK) ⟶
      pointedSpaceFiber (spaces.ofKan YK) :=
    pointedMappingYonedaFiberMap WK YK ≫ fibIso.hom ≫
      (pre e₀K).app (pointedSpaceFiber (spaces.ofKan YK)) ≫
      (pointEvalIso (pointedSpaceFiber (spaces.ofKan YK))).hom
  have htr : simplicialGeometricWeakEquivalences tr :=
    simplicialGeometricWeakEquivalences_pointedYonedaTransport_of_isFinal WK YK
      (hWK.symm ▸ isFinal_printedYonedaPresheaf_diag_of_partialOrder x) e₀K
  let eSym : pullback pointedSpacesProjection.{u} (SSet.const (X := Δ[0]) Y) ≅
      pointedSpaceFiber (spaces.ofKan YK) :=
    pullbackSymmetry pointedSpacesProjection.{u} (SSet.const (X := Δ[0]) Y) ≪≫
      eqToIso (by rw [hYK])
  have hcomp_weq : simplicialGeometricWeakEquivalences
      (κ ≫ diagramFatSectionToPointedSections (SSet.const (X := Δ[0]) vF) G ≫ ρ) := by
    let M := rightMappingSpace vF vG
    let bFam : M ⟶ pointOvercategoryTotal pointedSpacesProjection.{u} (spaces.ofKan YK) :=
      lift (stdSimplex.isTerminalObj₀.from M) (𝟙 M) ≫
        (e₀K ▷ M) ≫
        mappingRightFiberFamily pointedSpacesProjection.{u}
          (simplicialOvercategoryProjection (SSet.const (spaces.ofKan YK)))
          (SSet.const (spaces.ofKan WK)) evMapK
    have hbFam_adj : bFam ≫ pointedMappingYonedaAdjoint (spaces.ofKan YK) = evMapK ≫ tr := by
      have hunc := mappingRightFibrationFiberIso_uncurry pointedSpacesProjection.{u}
        (simplicialOvercategoryProjection (SSet.const (spaces.ofKan YK)))
        (SSet.const (spaces.ofKan WK)) (pointedMappingYoneda (spaces.ofKan YK)) evMapK
      dsimp only [bFam, pointedMappingYonedaAdjoint]
      rw [Category.assoc, Category.assoc, ← hunc]
      let F0 : M ⟶ (ihom (pointedSpaceFiber (spaces.ofKan WK))).obj (pointedSpaceFiber (spaces.ofKan YK)) :=
        evMapK ≫ pointedMappingYonedaFiberMap WK YK ≫ fibIso.hom
      have hpt : lift (stdSimplex.isTerminalObj₀.from M) (𝟙 M) ≫ (e₀K ▷ M) ≫ uncurry F0 =
          F0 ≫ (pre e₀K).app (pointedSpaceFiber (spaces.ofKan YK)) ≫
            (pointEvalIso (pointedSpaceFiber (spaces.ofKan YK))).hom := by
        rw [← Category.assoc F0, pointEvalIso_hom, comp_evalAtVertex, uncurry_pre_app,
          ← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ uncurry F0) ?_
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
            CartesianMonoidalCategory.lift_fst_assoc]
          exact congrArg (· ≫ e₀K) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
            CartesianMonoidalCategory.lift_snd]
      have hpt' : lift (stdSimplex.isTerminalObj₀.from M) (𝟙 M) ≫ (e₀K ▷ M) ≫ uncurry F0 =
          evMapK ≫ tr := by
        refine hpt.trans ?_
        dsimp only [F0, tr]
        simp only [Category.assoc]
      simpa only [F0, fibIso, pointedMappingYonedaFiberMap, Over.mk_hom] using hpt'
    let hLf := exists_diagramFatSectionPrismLift (SSet.const (X := Δ[0]) vF) G
    let u₁ : M ⟶ classifiedFamilyTotal (SSet.const (X := Δ[0]) vF) ⊗
        diagramFatSections (SSet.const (X := Δ[0]) vF) G :=
      lift (stdSimplex.isTerminalObj₀.from M ≫ printedYonedaStrictIdentity x ≫ strToCls.left) κ
    let L₁_arr : M ⊗ Δ[1] ⟶ simplicialUndercategory onePointSpaceVertex.{u} :=
      (u₁ ▷ Δ[1]) ≫ hLf.choose
    have hL₁_src : SSet.ι₀ ≫ L₁_arr =
        bFam ≫ pullback.snd (simplicialOvercategoryProjection (SSet.const (spaces.ofKan YK)))
          pointedSpacesProjection.{u} := by
      dsimp only [L₁_arr, bFam]
      rw [SSet.ι₀_comp_assoc, hLf.choose_spec.1, Category.assoc, Category.assoc,
        mappingRightFiberFamily_snd, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst_assoc]
      dsimp only [e₀K, e₀]
      have hcast : ∀ {a b : spaces.{u} _⦋0⦌} (hab : a = b),
          eqToHom (congrArg pointedSpaceFiber hab) ≫
            pullback.snd (SSet.const (X := Δ[0]) b) pointedSpacesProjection.{u} =
          pullback.snd (SSet.const (X := Δ[0]) a) pointedSpacesProjection.{u} := by
        rintro a _ rfl; simp
      rw [Category.assoc (pullback.lift _ _ _), hcast hWK.symm, pullback.lift_snd,
        Category.assoc, Category.assoc]
    have hL₁_over : L₁_arr ≫ pointedSpacesProjection.{u} =
        ((bFam ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const (spaces.ofKan YK)))
          pointedSpacesProjection.{u}) ▷ Δ[1]) ≫ pointOvercategoryArrowPrism (spaces.ofKan YK) := by
      have hbFam_fst : bFam ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const (spaces.ofKan YK)))
            pointedSpacesProjection.{u} =
          evMapK ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const (spaces.ofKan YK)))
            (SSet.const (spaces.ofKan WK)) := by
        dsimp only [bFam]
        rw [Category.assoc, Category.assoc, mappingRightFiberFamily_fst,
          CartesianMonoidalCategory.whiskerRight_snd_assoc,
          CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
      rw [hbFam_fst]
      dsimp only [L₁_arr]
      rw [Category.assoc, hLf.choose_spec.2]
      exact posetRepresentable_fatSectionPrism_eq x G
    let L₁ : PointOvercategoryPrismLift bFam := ⟨L₁_arr, hL₁_over, hL₁_src⟩
    have hL₁_end : L₁.endpoint =
        κ ≫ diagramFatSectionToPointedSections (SSet.const (X := Δ[0]) vF) G ≫ ρ ≫ eSym.hom := by
      apply pullback.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [PointOvercategoryPrismLift.endpoint_snd]
        have hsym_snd : ∀ {a b : spaces.{u} _⦋0⦌} (hab : a = b),
            (pullbackSymmetry pointedSpacesProjection.{u} (SSet.const (X := Δ[0]) a) ≪≫
              eqToIso (by rw [hab])).hom ≫ pullback.snd (SSet.const (X := Δ[0]) b) pointedSpacesProjection.{u} =
            pullback.fst pointedSpacesProjection.{u} (SSet.const (X := Δ[0]) a) := by
          rintro a _ rfl; simp
        rw [Category.assoc κ, Category.assoc (diagramFatSectionToPointedSections _ _),
          Category.assoc ρ, hsym_snd hYK.symm]
        dsimp only [ρ, evId]
        rw [Category.assoc (sectionSpaceRestriction _ _ _),
          Category.assoc (eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hstrW_G)),
          Category.assoc (pointSectionEvaluation _ _ _),
          pullback_fst_after_point_cast pointedSpacesProjection.{u}
            (by rw [← Category.assoc, printedYonedaStrictIdentity_projection, SSet.const_comp]),
          ← Category.assoc (sectionSpaceRestriction _ _ _),
          ← Category.assoc (diagramFatSectionToPointedSections _ _),
          ← Category.assoc κ,
          pointSectionEvaluation_fst_eq_family]
        have harg : κ ≫ diagramFatSectionToPointedSections (SSet.const (X := Δ[0]) vF) G ≫
            sectionSpaceRestriction strToCls.left pointedSpacesProjection.{u}
              (classifiedFamilyBaseProj (SSet.const (X := Δ[0]) vF) ≫ G) ≫
            eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hstrW_G) =
            ((κ ≫ diagramFatSectionToPointedSections (SSet.const (X := Δ[0]) vF) G) ≫
              sectionSpaceRestriction strToCls.left pointedSpacesProjection.{u}
                (classifiedFamilyBaseProj (SSet.const (X := Δ[0]) vF) ≫ G)) ≫
            eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hstrW_G) := by
          simp only [Category.assoc]
        rw [harg, sectionFamily_cast _ hstrW_G _, sectionSpaceHomEquiv_comp_restriction,
          sectionSpaceHomEquiv_comp_parameter]
        dsimp only [diagramFatSectionToPointedSections]
        rw [Equiv.apply_symm_apply]
        dsimp only [L₁, L₁_arr]
        rw [SSet.ι₁_comp_assoc]
        have hu : u₁ =
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 M) ≫
              (printedYonedaStrictIdentity x ▷ M) ≫
              (strToCls.left ▷ M) ≫
              (classifiedFamilyTotal (SSet.const (X := Δ[0]) vF) ◁ κ) := by
          apply CartesianMonoidalCategory.hom_ext
          · dsimp only [u₁]
            rw [CartesianMonoidalCategory.lift_fst, Category.assoc, Category.assoc, Category.assoc,
              CartesianMonoidalCategory.whiskerLeft_fst]
            have h1 : strToCls.left ▷ M ≫ fst (classifiedFamilyTotal (SSet.const (X := Δ[0]) vF)) M =
                fst (printedYonedaStrictSlice x) M ≫ strToCls.left :=
              CartesianMonoidalCategory.whiskerRight_fst _ _
            rw [h1, CartesianMonoidalCategory.whiskerRight_fst_assoc,
              CartesianMonoidalCategory.lift_fst_assoc]
            exact congrArg (· ≫ printedYonedaStrictIdentity x ≫ strToCls.left)
              (stdSimplex.isTerminalObj₀.hom_ext _ _)
          · dsimp only [u₁]
            rw [CartesianMonoidalCategory.lift_snd, Category.assoc, Category.assoc, Category.assoc,
              CartesianMonoidalCategory.whiskerLeft_snd]
            have h1 : strToCls.left ▷ M ≫ snd (classifiedFamilyTotal (SSet.const (X := Δ[0]) vF)) M =
                snd (printedYonedaStrictSlice x) M :=
              CartesianMonoidalCategory.whiskerRight_snd _ _
            rw [← Category.assoc (strToCls.left ▷ M), h1,
              ← Category.assoc (printedYonedaStrictIdentity x ▷ M),
              CartesianMonoidalCategory.whiskerRight_snd,
              ← Category.assoc (lift _ _), CartesianMonoidalCategory.lift_snd, Category.id_comp]
        have hu' := congrArg (· ≫ SSet.ι₁ ≫ hLf.choose) hu
        change u₁ ≫ SSet.ι₁ ≫ hLf.choose =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 M) ≫
            (printedYonedaStrictIdentity x ▷ M) ≫
            (strToCls.left ▷ M) ≫
            (classifiedFamilyTotal (SSet.const (X := Δ[0]) vF) ◁ κ) ≫ SSet.ι₁ ≫ hLf.choose
        simpa only [Category.assoc] using hu'
    obtain ⟨H⟩ := pointedMappingYonedaAdjoint_homotopic_transport L₁
    rw [hbFam_adj, hL₁_end] at H
    have h1 : simplicialGeometricWeakEquivalences
        (κ ≫ diagramFatSectionToPointedSections (SSet.const (X := Δ[0]) vF) G ≫ ρ ≫ eSym.hom) :=
      (simplicialGeometricWeakEquivalences_iff_of_homotopy H).1
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hevMapK htr)
    have h1' : simplicialGeometricWeakEquivalences
        ((κ ≫ diagramFatSectionToPointedSections (SSet.const (X := Δ[0]) vF) G ≫ ρ) ≫ eSym.hom) := by
      simpa only [Category.assoc] using h1
    exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ eSym.hom).1 h1'
  have h1 : simplicialGeometricWeakEquivalences
      (diagramFatSectionToPointedSections (SSet.const (X := Δ[0]) vF) G ≫ ρ) :=
    simplicialGeometricWeakEquivalences.of_precomp _ _ hκ hcomp_weq
  exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hρ h1

end PosetRepresentableBaseCase

/-! ### Section 4: Density colimit deduction for all presheaves on a poset -/

section PosetDensityTheorem

theorem rlp_monomorphisms_sectionSpaceRestriction_of_rightAnodyne {E S A B : SSet.{u}}
    {p : E ⟶ S} (hp : rightFibrations p) {i : A ⟶ B} (hi : rightAnodyneExtensions i)
    (b : B ⟶ S) :
    (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction i p b) := by
  intro M N j hj
  let _ : Mono j := hj
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback (MonoidalClosed.internalHom (C := SSet.{u})) i p
  have hrlp := LeanFormalizations.Quasicategories.rlp_monomorphisms_internalHomComparison_of_rightAnodyne
    hi hp sq₁₃ j hj
  constructor
  intro top bot sq
  have hpt : functionSpaceDiagramPoint b ≫ (pre i).app S = functionSpaceDiagramPoint (i ≫ b) := by
    have huf : ∀ {C : SSet.{u}} (f : C ⟶ S),
        uncurry (functionSpaceDiagramPoint f) = fst C (Δ[0] : SSet.{u}) ≫ f := fun {C} f ↦ by
      simpa only [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 Δ[0] from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] using
        uncurry_functionSpaceDiagramPoint f (Δ[0] : SSet.{u})
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_pre_app, huf b, huf (i ≫ b),
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
  let top' : M ⟶ (MonoidalClosed.internalHom.obj (op B)).obj E :=
    top ≫ pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b)
  let bot' : N ⟶ sq₁₃.pt :=
    sq₁₃.isPullback.lift (bot ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint (i ≫ b)))
      (stdSimplex.isTerminalObj₀.from N ≫ functionSpaceDiagramPoint b)
      (by
        change (bot ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint (i ≫ b))) ≫
            (ihom A).map p =
          (stdSimplex.isTerminalObj₀.from N ≫ functionSpaceDiagramPoint b) ≫ (pre i).app S
        rw [Category.assoc, pullback.condition, Category.assoc, hpt, ← Category.assoc]
        exact congrArg (· ≫ functionSpaceDiagramPoint (i ≫ b)) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hsq' : CommSq top' j sq₁₃.π bot' := ⟨by
    apply sq₁₃.isPullback.hom_ext
    · rw [Category.assoc, sq₁₃.π_fst, Category.assoc, sq₁₃.isPullback.lift_fst]
      change top ≫ pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b) ≫ (pre i).app E =
        j ≫ bot ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint (i ≫ b))
      rw [← Category.assoc j, ← sq.w, Category.assoc]
      dsimp only [sectionSpaceRestriction]
      rw [pullback.lift_fst]
    · rw [Category.assoc, sq₁₃.π_snd, Category.assoc, sq₁₃.isPullback.lift_snd]
      change top ≫ pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b) ≫ (ihom B).map p =
        j ≫ stdSimplex.isTerminalObj₀.from N ≫ functionSpaceDiagramPoint b
      rw [pullback.condition, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ functionSpaceDiagramPoint b) (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  obtain ⟨l'⟩ := (hrlp.sq_hasLift hsq').exists_lift
  let l_map : N ⟶ (ihom B).obj E := l'.l
  have hl'_p : l_map ≫ (ihom B).map p = stdSimplex.isTerminalObj₀.from N ≫ functionSpaceDiagramPoint b := by
    have h := congrArg (· ≫ sq₁₃.snd) l'.fac_right
    rw [Category.assoc, sq₁₃.π_snd, sq₁₃.isPullback.lift_snd] at h
    exact h
  let l : N ⟶ sectionSpace p b := pullback.lift l_map (stdSimplex.isTerminalObj₀.from N) hl'_p
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · dsimp only [l]
      rw [Category.assoc, pullback.lift_fst]
      exact l'.fac_left
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · have h := congrArg (· ≫ sq₁₃.fst) l'.fac_right
      rw [Category.assoc, sq₁₃.π_fst, sq₁₃.isPullback.lift_fst] at h
      dsimp only [sectionSpaceRestriction, l]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact h
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- For any poset `P`, any presheaf vertex `X : (printedPresheaves (nerve P)) _⦋0⦌`, and any
`G : ULift (nerve P).op ⟶ spaces.{u}`, `diagramFatSectionToPointedSections (const X) G` is a
geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_diagramFatSectionToPointedSections_poset_vertex
    {P : Type u} [PartialOrder P]
    (X : (printedPresheaves (nerve P)) _⦋0⦌)
    (G : (SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op ⟶ spaces.{u}) :
    simplicialGeometricWeakEquivalences
      (diagramFatSectionToPointedSections (SSet.const (X := Δ[0]) X) G) := by
  let A : SSet.{u} := nerve P
  let S : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj A.op
  let vG : (printedPresheaves A) _⦋0⦌ := functionSpaceVertexEquiv S spaces.{u} G
  let pFat := fatOvercategoryProjection (SSet.const vG : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves A)
  have hpFat : rightFibrations pFat :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection _)
  let K := printedYonedaDensityIndex A X
  let c := printedYonedaDensityCone A X
  let iBase := simplicialRightConeDiagram.app K
  let iPt := simplicialRightConePoint.app K
  -- Step 1: On the density base diagram `iBase ≫ c = linkProjection ≫ printedYonedaEmbedding A`,
  -- the comparison is a geometric weak equivalence by the representable vertex case.
  have hBase_cmp : simplicialGeometricWeakEquivalences (diagramFatSectionToPointedSections (iBase ≫ c) G) := by
    rw [printedYonedaDensityCone_diagram]
    refine diagramFatSectionToPointedSections_geometric_of_vertexFibres (uliftNerveOpIso P)
      (printedYonedaEmbedding A) G (fun y ↦ ?_) _
    let x : A _⦋0⦌ := y.down
    have hconst : (SSet.const (X := (Δ[0] : SSet.{u + 1})) y) ≫ printedYonedaEmbedding A =
        SSet.const (X := (Δ[0] : SSet.{u + 1})) (printedYonedaVertex x) := by
      rw [SSet.const_comp]; rfl
    rw [hconst]
    exact simplicialGeometricWeakEquivalences_diagramFatSectionToPointedSections_posetRepresentable x G
  -- Step 2: Along `iBase`, both vertical restrictions are geometric weak equivalences.
  have hBase_lhs : simplicialGeometricWeakEquivalences (sectionSpaceRestriction iBase pFat c) := by
    have hcolim : IsColimitDiagram c := isColimitDiagram_printedYonedaDensityCone A X
    have hrep := (isColimitDiagram_iff_representableSectionRestriction c).1 hcolim vG
    have hfat := (sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence _
      (pointOvercategoryComparison_sectionEquivalence vG) c iBase).1 hrep
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse hfat
  have hBase_cov : covariantHEquivalences S
      (Over.homMk (classifiedFamilyRestrict iBase c) (classifiedFamilyRestrict_baseProj iBase c) :
        Over.mk (classifiedFamilyBaseProj (iBase ≫ c)) ⟶ Over.mk (classifiedFamilyBaseProj c)) := by
    refine covariantHEquivalences_classifiedFamilyRestrict_of_baseIso_pointwise
      (uliftNerveOpIso P) iBase c fun s ↦ ?_
    obtain ⟨s', rfl⟩ := ULift.up_surjective s
    obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective s'
    let m := printedYonedaDensityToRepresentables A X
    have hm : IsCofinal m := isCofinal_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences_printedYonedaDensityToRepresentables_any A X))
    have hgeo := (geometric_pointedBaseInclusion_iff_cofinal_restriction hm
      (printedYonedaRepresentableCone A X ≫
        evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u})).1
      (printedYonedaRepresentableEvaluation_geometric A X x)
    have heq : simplicialRightConeFunctor.map m ≫
        printedYonedaRepresentableCone A X ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} =
        c ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} := by
      rw [← Category.assoc, printedYonedaDensityToRepresentables_evaluation A X]
    have hcast : ∀ {f g : simplicialRightCone K ⟶ spaces.{u}}, f = g →
        simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd pointedSpacesProjection.{u} f) iBase) →
        simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd pointedSpacesProjection.{u} g) iBase) := by
      rintro f _ rfl h; exact h
    exact hcast heq hgeo
  have hBase_rhs : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (classifiedFamilyRestrict iBase c) pointedSpacesProjection.{u}
        (classifiedFamilyBaseProj c ≫ G) ≫
        eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u})
          (by rw [← Category.assoc, classifiedFamilyRestrict_baseProj]))) := by
    have h := simplicialGeometricWeakEquivalences_sectionSpaceRestriction_pointed_of_covariantHEquivalences
      (Over.homMk (classifiedFamilyRestrict iBase c) (classifiedFamilyRestrict_baseProj iBase c) :
        Over.mk (classifiedFamilyBaseProj (iBase ≫ c)) ⟶ Over.mk (classifiedFamilyBaseProj c))
      hBase_cov G
    exact h
  obtain ⟨Hbase⟩ := diagramFatSectionToPointedSections_naturality iBase c G
  have hCone_cmp : simplicialGeometricWeakEquivalences (diagramFatSectionToPointedSections c G) := by
    have hcomp : simplicialGeometricWeakEquivalences
        (diagramFatSectionToPointedSections c G ≫
          sectionSpaceRestriction (classifiedFamilyRestrict iBase c) pointedSpacesProjection.{u}
            (classifiedFamilyBaseProj c ≫ G) ≫
          eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u})
            (by rw [← Category.assoc, classifiedFamilyRestrict_baseProj]))) :=
      (simplicialGeometricWeakEquivalences_iff_of_homotopy Hbase).2
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hBase_lhs hBase_cmp)
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hBase_rhs hcomp
  -- Step 3: Along `iPt`, both vertical restrictions are geometric weak equivalences (right anodyne).
  have hiPt_ra : rightAnodyneExtensions iPt :=
    (isRightAnodyne_iff_rightAnodyneExtensions iPt).1 (isRightAnodyne_simplicialRightConePoint K)
  have hPt_lhs : simplicialGeometricWeakEquivalences (sectionSpaceRestriction iPt pFat c) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (rlp_monomorphisms_sectionSpaceRestriction_of_rightAnodyne hpFat hiPt_ra c))
  have hPt_cov : covariantHEquivalences S
      (Over.homMk (classifiedFamilyRestrict iPt c) (classifiedFamilyRestrict_baseProj iPt c) :
        Over.mk (classifiedFamilyBaseProj (iPt ≫ c)) ⟶ Over.mk (classifiedFamilyBaseProj c)) := by
    refine covariantHEquivalences_classifiedFamilyRestrict_of_baseIso_pointwise
      (uliftNerveOpIso P) iPt c fun s ↦ ?_
    have hiPt_cof : IsCofinal iPt :=
      isCofinal_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint K)
    let q := pullback.snd pointedSpacesProjection.{u} (c ≫ evalAtVertex s spaces.{u})
    have hq : leftFibrations q :=
      leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection.{u}
    let b : Over.mk iPt ⟶ Over.mk (𝟙 (simplicialRightCone K)) := Over.homMk iPt (Category.comp_id _)
    have hpb := geometric_pullbackMap_of_cofinal q hq b hiPt_cof
    have hsq : ((Over.pullback q).map b).left ≫ pullback.snd (𝟙 (simplicialRightCone K)) q =
        (pullbackSymmetry iPt q).hom ≫ pullback.fst q iPt := by
      have hl : ((Over.pullback q).map b).left ≫ pullback.snd (𝟙 (simplicialRightCone K)) q =
          pullback.snd iPt q := by simp [Over.pullback]
      rw [hl, pullbackSymmetry_hom_comp_fst]
    have h1 : simplicialGeometricWeakEquivalences
        (((Over.pullback q).map b).left ≫ pullback.snd (𝟙 (simplicialRightCone K)) q) :=
      simplicialGeometricWeakEquivalences.comp_mem _ _ hpb (MorphismProperty.of_isIso _ _)
    rw [hsq, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso] at h1
    exact h1
  have hPt_rhs : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (classifiedFamilyRestrict iPt c) pointedSpacesProjection.{u}
        (classifiedFamilyBaseProj c ≫ G) ≫
        eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u})
          (by rw [← Category.assoc, classifiedFamilyRestrict_baseProj]))) :=
    simplicialGeometricWeakEquivalences_sectionSpaceRestriction_pointed_of_covariantHEquivalences
      (Over.homMk (classifiedFamilyRestrict iPt c) (classifiedFamilyRestrict_baseProj iPt c) :
        Over.mk (classifiedFamilyBaseProj (iPt ≫ c)) ⟶ Over.mk (classifiedFamilyBaseProj c))
      hPt_cov G
  obtain ⟨Hpt⟩ := diagramFatSectionToPointedSections_naturality iPt c G
  have hPt_cmp : simplicialGeometricWeakEquivalences (diagramFatSectionToPointedSections (iPt ≫ c) G) := by
    have hcomp : simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction iPt pFat c ≫ diagramFatSectionToPointedSections (iPt ≫ c) G) :=
      (simplicialGeometricWeakEquivalences_iff_of_homotopy Hpt).1
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hCone_cmp hPt_rhs)
    exact simplicialGeometricWeakEquivalences.of_precomp _ _ hPt_lhs hcomp
  have hapex : iPt ≫ c = SSet.const (X := Δ[0]) X := printedYonedaDensityCone_apex A X
  exact hapex ▸ hPt_cmp

/-- **Main Theorem of `PosetPresheafMappingSections`**: For any small poset `P`, any diagram
`b : K ⟶ Fun(ULift (nerve P).op, spaces.{u})`, and any presheaf `G : ULift (nerve P).op ⟶ spaces.{u}`,
the natural prism-lifting map `diagramFatSectionToPointedSections b G` from fat sections over `b`
into `G` to pointed-space sections over the classified left fibration of `b` is a geometric weak
equivalence. -/
theorem simplicialGeometricWeakEquivalences_diagramFatSectionToPointedSections_poset
    {P : Type u} [PartialOrder P] {K : SSet.{u + 1}}
    (b : K ⟶ (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op)).obj spaces.{u})
    (G : (SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op ⟶ spaces.{u}) :
    simplicialGeometricWeakEquivalences (diagramFatSectionToPointedSections b G) := by
  have h := diagramFatSectionToPointedSections_geometric_of_vertexFibres (uliftNerveOpIso P)
    (𝟙 ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op)).obj spaces.{u})) G
    (fun X ↦ by
      rw [Category.comp_id]
      exact simplicialGeometricWeakEquivalences_diagramFatSectionToPointedSections_poset_vertex X G) b
  rwa [Category.comp_id] at h

end PosetDensityTheorem

end

end HigherToposTheory
