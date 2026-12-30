module

import all Examples.PostnikovTowerExtension
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.InitialSectionEvaluation
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.TruncationTowerFibration
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import HigherToposTheory.Chapter7.PostnikovTowerExtension

/-!
# Examples for HTT Remark 5.5.6.24 (`TruncationTowerFibration`)

Reuses the shared `{Δ[0], B(ℤ/2)}` and `{B(ℤ/2)}` fixtures from `Examples.PostnikovTowerExtension`.

1. **Unconditional ∞-topos witness (`spaces.{0}`) and convergence bridge (`Δ[0]`)**:
   Since `spaces.{0}` is an ∞-topos (`isInfinityTopos_spaces`), both the extended truncation tower
   fibration `proj spaces.{0} : total spaces.{0} ⟶ N(ℤ_{≥ 0}^∞)^op` and the pretower fibration
   `pretowerProj spaces.{0} : pretowerTotal spaces.{0} ⟶ N(ℤ_{≥ 0})^op` are simultaneously
   Cartesian and coCartesian fibrations, every interval correspondence
   `topToNatCorrespondence spaces.{0} n` and `natToNatCorrespondence spaces.{0} hnm` is a
   coCartesian fibration, and `cocartesianSectionsEvaluation (proj spaces.{0}) postnikovTopVertex`
   is a categorical equivalence. On `Δ[0]`, `PostnikovTowers.hasConvergentPostnikovTowers_point`
   transfers via `hasConvergentPostnikovTowers_iff_categoricalEquivalences_cocartesianSectionsToPretower`
   to `SSet.categoricalEquivalences (cocartesianSectionsToPretower Δ[0])`.

2. **Non-trivial strictly non-constant witness (`XPos = {Δ[0], B(ℤ/2)} ⊆ spaces.{0}`)**:
   Reusing `XPos`, `xPt`, `xB2`, and `XPos_truncation_reflective` from
   `Examples.PostnikovTowerExtension`:
   * `XPos` is **not** an ∞-topos, yet every `τ≤n XPos ⊆ XPos` is reflective, exercising the
     strictly weaker truncation-reflection hypothesis of `isCocartesianFibration_proj` and
     `isCocartesianFibration_pretowerProj`.
   * Strict fiber separation: `B2` lies in `p⁻¹(∞)` and `p⁻¹(1)`, is strictly excluded from
     `p⁻¹(0)`, and every vertex of `p⁻¹(0)` projects to `Δ[0]`.
   * Both `proj XPos` and `pretowerProj XPos` are Cartesian and coCartesian fibrations, and all
     interval correspondences `topToNatCorrespondence XPos n` and `natToNatCorrespondence XPos hnm`
     are coCartesian fibrations with right-associated truncated inclusions.
   * There is a **strictly non-constant coCartesian section** of `proj XPos` and its restriction
     to a **strictly non-constant coCartesian section** of `pretowerProj XPos` whose values are
     `B2` at `∞` and every `n ≥ 1`, and `Δ[0] ≠ B2` at `0`.

3. **Negative control and sharp levelwise contrast (`XNeg = {B(ℤ/2)} ⊆ spaces.{0}`)**:
   Reusing `XNeg`, `xB2Neg`, and `not_isTruncatedObject_zero_xB2Neg` from
   `Examples.PostnikovTowerExtension`:
   * The `0`-fiber `p⁻¹(0)` is empty while `p⁻¹(1)` and `p⁻¹(∞)` are nonempty.
   * Without a `0`-truncation reflection, `proj XNeg`, `pretowerProj XNeg`, and
     `(topToNatCorrespondence XNeg 0).projection` are **not** coCartesian fibrations, and both
     `cocartesianSections (proj XNeg)` and `cocartesianSections (pretowerProj XNeg)` have no
     vertices.
   * Contrastingly, on the exact same `XNeg`, every `τ≤n XNeg ⊆ XNeg` (`n ≥ 1`) **is** reflective,
     so `(topToNatCorrespondence XNeg n).projection` (`n ≥ 1`) and
     `(natToNatCorrespondence XNeg hnm).projection` (`1 ≤ n ≤ m`) **are** coCartesian fibrations.
-/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.TruncationTowerFibration
open HigherToposTheory.Examples.PostnikovTowerExtension
open HigherToposTheory.PointwiseKanExtension
  (strictSectionVertexEquiv strictSectionVertexEquiv_parameter sectionSpaceParameterFamily_eq)
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

namespace HigherToposTheory.Examples.TruncationTowerFibration

/-! ### 1. Unconditional ∞-topos witness (`spaces.{0}`) and convergence bridge (`Δ[0]`) -/

/-- **Unconditional ∞-topos witness (HTT Remark 5.5.6.24)**:
For `spaces.{0}`, both `proj spaces.{0} : total spaces.{0} ⟶ N(ℤ_{≥ 0}^∞)^op` and
`pretowerProj spaces.{0} : pretowerTotal spaces.{0} ⟶ N(ℤ_{≥ 0})^op` are Cartesian and
coCartesian fibrations, every interval correspondence classifying `τ≤n` or `τ≤n ∘ ι_{m,n}` is a
coCartesian fibration, evaluation of coCartesian sections at `∞` is a categorical equivalence, and
on `Δ[0]` convergence of Postnikov towers gives a categorical equivalence on
`cocartesianSectionsToPretower Δ[0]`. -/
theorem spaces_truncation_tower_fibration :
    IsCartesianFibration (proj spaces.{0}) ∧
      IsCocartesianFibration (proj spaces.{0}) ∧
      IsCartesianFibration (pretowerProj spaces.{0}) ∧
      IsCocartesianFibration (pretowerProj spaces.{0}) ∧
      (∀ n : ℕ, IsCocartesianFibration (topToNatCorrespondence spaces.{0} n).projection) ∧
      (∀ {n m : ℕ} (hnm : n ≤ m),
        IsCocartesianFibration (natToNatCorrespondence spaces.{0} hnm).projection) ∧
      SSet.categoricalEquivalences
        (cocartesianSectionsEvaluation (proj spaces.{0}) postnikovTopVertex.{1}) ∧
      SSet.categoricalEquivalences (cocartesianSectionsToPretower (Δ[0] : SSet.{0})) := by
  have hTopos : IsInfinityTopos.{0, 1} spaces.{0} := isInfinityTopos_spaces.{0}
  refine ⟨isCartesianFibration_proj,
    isCocartesianFibration_proj_of_isInfinityTopos hTopos,
    isCartesianFibration_pretowerProj,
    isCocartesianFibration_pretowerProj_of_isInfinityTopos hTopos,
    fun n ↦ isCocartesianFibration_topToNatCorrespondence n
      (hTopos.isReflectiveSubcategory_truncated (by omega : (-2 : ℤ) ≤ n)),
    fun {n m} hnm ↦ isCocartesianFibration_natToNatCorrespondence hnm
      (hTopos.isReflectiveSubcategory_truncated (by omega : (-2 : ℤ) ≤ n)),
    isCategoricalEquivalence_cocartesianSectionsEvaluation_top (fun n ↦
      hTopos.isReflectiveSubcategory_truncated (by omega : (-2 : ℤ) ≤ n)),
    (hasConvergentPostnikovTowers_iff_categoricalEquivalences_cocartesianSectionsToPretower
      (Δ[0] : SSet.{0})).1 PostnikovTowers.hasConvergentPostnikovTowers_point⟩

/-! ### 2. Positive witness: `XPos = {Δ[0], B(ℤ/2)} ⊆ spaces.{0}` -/

/-- **Positive non-trivial witness (HTT Remark 5.5.6.24)**:
On `XPos = {Δ[0], B(ℤ/2)} ⊆ spaces.{0}` (reused from `Examples.PostnikovTowerExtension`):
1. Both `proj XPos` and `pretowerProj XPos` are Cartesian and coCartesian fibrations.
2. Every interval correspondence `topToNatCorrespondence XPos n` and
   `natToNatCorrespondence XPos hnm` is a coCartesian fibration with right-associated inclusion.
3. Strict fiber separation holds: `B2` lies in `p⁻¹(∞)` and `p⁻¹(1)` but is strictly excluded from
   `p⁻¹(0)`, while every vertex of `p⁻¹(0)` projects to `Δ[0]`.
4. There exists a strictly non-constant coCartesian section `s : Index.{1} ⟶ total XPos` of
   `proj XPos` and its restriction `s' : PretowerIndex.{1} ⟶ pretowerTotal XPos` to a strictly
   non-constant coCartesian section of `pretowerProj XPos` whose `XPos`-coordinates are `xB2` at
   `∞` and every `n ≥ 1`, and `xPt ≠ xB2` at `0`. -/
theorem positive_nonconstant_truncation_tower_fibration :
    IsCartesianFibration (proj XPos) ∧
      IsCocartesianFibration (proj XPos) ∧
      IsCartesianFibration (pretowerProj XPos) ∧
      IsCocartesianFibration (pretowerProj XPos) ∧
      (∀ n : ℕ, IsCocartesianFibration (topToNatCorrespondence XPos n).projection ∧
        (topToNatCorrespondence XPos n).IsAssociatedRight (truncatedObjects (n : ℤ) XPos).ι) ∧
      (∀ {n m : ℕ} (hnm : n ≤ m),
        IsCocartesianFibration (natToNatCorrespondence XPos hnm).projection ∧
        (natToNatCorrespondence XPos hnm).IsAssociatedRight (truncatedInclusion hnm XPos)) ∧
      (¬ postnikovTotalProp XPos (SSet.HomotopyCategory.mk (xB2, postnikovNatVertex.{1} 0))) ∧
      (∀ v : (pullback (proj XPos)
          (SSet.const (X := (Δ[0] : SSet.{1})) (postnikovNatVertex.{1} 0))) _⦋0⦌,
        ((pullback.fst (proj XPos) (SSet.const (X := (Δ[0] : SSet.{1})) (postnikovNatVertex.{1} 0)) ≫
            (totalSubcomplex XPos).ι ≫ fst XPos Index.{1}).app (op ⦋0⦌) v) = xPt) ∧
      (∃ s : Index.{1} ⟶ total XPos,
        ∃ s' : PretowerIndex.{1} ⟶ pretowerTotal XPos,
          s ≫ proj XPos = 𝟙 Index.{1} ∧
          (∀ e : (Δ[1] : SSet.{1}) ⟶ Index.{1}, IsCocartesianEdge (proj XPos) (e ≫ s)) ∧
          s' ≫ pretowerProj XPos = 𝟙 PretowerIndex.{1} ∧
          (∀ e : (Δ[1] : SSet.{1}) ⟶ PretowerIndex.{1},
            IsCocartesianEdge (pretowerProj XPos) (e ≫ s')) ∧
          s' ≫ pullback.fst (proj XPos) pretowerInclusion.{1} = pretowerInclusion.{1} ≫ s ∧
          ((s ≫ (totalSubcomplex XPos).ι ≫ fst XPos Index.{1}).app (op ⦋0⦌)
            postnikovTopVertex.{1} = xB2) ∧
          ((s ≫ (totalSubcomplex XPos).ι ≫ fst XPos Index.{1}).app (op ⦋0⦌)
            (postnikovNatVertex.{1} 0) = xPt) ∧
          ((s' ≫ pullback.fst (proj XPos) pretowerInclusion.{1} ≫
              (totalSubcomplex XPos).ι ≫ fst XPos Index.{1}).app (op ⦋0⦌)
            (pretowerVertex.{1} 0) = xPt) ∧
          (∀ n : ℕ, 1 ≤ n →
            ((s' ≫ pullback.fst (proj XPos) pretowerInclusion.{1} ≫
                (totalSubcomplex XPos).ι ≫ fst XPos Index.{1}).app (op ⦋0⦌)
              (pretowerVertex.{1} n) = xB2)) ∧
          (((s' ≫ pullback.fst (proj XPos) pretowerInclusion.{1} ≫
              (totalSubcomplex XPos).ι ≫ fst XPos Index.{1}).app (op ⦋0⦌)
            (pretowerVertex.{1} 0)) ≠
           ((s' ≫ pullback.fst (proj XPos) pretowerInclusion.{1} ≫
              (totalSubcomplex XPos).ι ≫ fst XPos Index.{1}).app (op ⦋0⦌)
            (pretowerVertex.{1} 1)))) := by
  refine ⟨isCartesianFibration_proj,
    isCocartesianFibration_proj XPos_truncation_reflective,
    isCartesianFibration_pretowerProj,
    isCocartesianFibration_pretowerProj XPos_truncation_reflective,
    fun n ↦ ⟨isCocartesianFibration_topToNatCorrespondence n (XPos_truncation_reflective n),
      isAssociatedRight_topToNatCorrespondence n⟩,
    fun {n m} hnm ↦ ⟨isCocartesianFibration_natToNatCorrespondence hnm (XPos_truncation_reflective n),
      isAssociatedRight_natToNatCorrespondence hnm⟩,
    ?_, ?_, ?_⟩
  · -- `xB2` is excluded from `p⁻¹(0)`
    change ¬ match postnikovIndexVertex (postnikovNatVertex.{1} 0) with
      | none => True
      | some m => IsTruncatedObject (m.down : ℤ) xB2
    rw [postnikovIndexVertex_nat]
    exact not_isTruncatedObject_zero_xB2
  · -- Every vertex in `p⁻¹(0)` maps to `xPt`
    intro v
    have hv : IsTruncatedObject 0
        ((pullback.fst (proj XPos) (SSet.const (X := (Δ[0] : SSet.{1})) (postnikovNatVertex.{1} 0)) ≫
            (totalSubcomplex XPos).ι ≫ fst XPos Index.{1}).app (op ⦋0⦌) v) := by
      let w : (total XPos) _⦋0⦌ :=
        (pullback.fst (proj XPos)
          (SSet.const (X := (Δ[0] : SSet.{1})) (postnikovNatVertex.{1} 0))).app (op ⦋0⦌) v
      have hwMem := (mem_fullSubcategory_obj_zero (postnikovTotalProp XPos) w.val).1 w.property
      have hwSnd : w.val.2 = postnikovNatVertex.{1} 0 := by
        have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := proj XPos)
            (g := SSet.const (X := (Δ[0] : SSet.{1})) (postnikovNatVertex.{1} 0))) (op ⦋0⦌)) v
        change w.val.2 = (SSet.const (X := (Δ[0] : SSet.{1})) (postnikovNatVertex.{1} 0)).app
          (op ⦋0⦌) ((pullback.snd (proj XPos)
            (SSet.const (X := (Δ[0] : SSet.{1})) (postnikovNatVertex.{1} 0))).app (op ⦋0⦌) v) at hcond
        rw [hcond, SSet.const_app]
        have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
        change Index.{1}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
        rw [h0, op_id, CategoryTheory.Functor.map_id]
        rfl
      change match postnikovIndexVertex w.val.2 with
        | none => True
        | some m => IsTruncatedObject (m.down : ℤ) w.val.1 at hwMem
      rw [hwSnd, postnikovIndexVertex_nat] at hwMem
      exact hwMem
    rcases XPos_vertex_cases _ with h | h
    · exact h
    · rw [h] at hv
      exact absurd hv not_isTruncatedObject_zero_xB2
  · -- Construct the strictly non-constant coCartesian section `s` via
    -- `postnikovTowersIsoCocartesianSections` and its pretower restriction `s'`
    have hTriv := trivialKanFibrations_postnikovEvalTop XPos_truncation_reflective
    have hLift0 := (trivialKanFibrations_iff _).1 hTriv 0
    have hBdyEmpty : IsEmpty ((SSet.boundary (0 : ℕ) : SSet.{1}) _⦋0⦌) :=
      ⟨fun ⟨val, h⟩ ↦ h (fun y ↦
        ⟨0, (Fin.eq_zero ((stdSimplex.asOrderHom val) 0)).trans (Fin.eq_zero y).symm⟩)⟩
    let topMap : (SSet.boundary (0 : ℕ) : SSet.{1}) ⟶ (postnikovTowers XPos : SSet.{1}) :=
      { app := fun n ↦ TypeCat.ofHom fun y ↦ False.elim (hBdyEmpty.false
          ((SSet.boundary (0 : ℕ) : SSet.{1}).map (SimplexCategory.const ⦋0⦌ n.unop 0).op y))
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro y
          exact False.elim (hBdyEmpty.false ((SSet.boundary (0 : ℕ) : SSet.{1}).map
            (SimplexCategory.const ⦋0⦌ _ 0).op y)) }
    have sq0 : CommSq topMap (SSet.boundary 0).ι (postnikovEvalTop XPos) (SSet.const xB2) :=
      ⟨by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro y
        exact False.elim (hBdyEmpty.false ((SSet.boundary (0 : ℕ) : SSet.{1}).map
          (SimplexCategory.const ⦋0⦌ _ 0).op y))⟩
    obtain ⟨⟨lLift⟩⟩ := hLift0.sq_hasLift sq0
    let vTower : (postnikovTowers XPos : SSet.{1}) _⦋0⦌ := SSet.yonedaEquiv lLift.l
    let w : (cocartesianSections (proj XPos) : SSet.{1}) _⦋0⦌ :=
      (postnikovTowersIsoCocartesianSections XPos).hom.app (op ⦋0⦌) vTower
    let s : Index.{1} ⟶ total XPos :=
      (strictSectionVertexEquiv (proj XPos) (𝟙 Index.{1}) w.val).val
    have hsProj : s ≫ proj XPos = 𝟙 Index.{1} :=
      (strictSectionVertexEquiv (proj XPos) (𝟙 Index.{1}) w.val).property
    have hsCoc : ∀ e : (Δ[1] : SSet.{1}) ⟶ Index.{1}, IsCocartesianEdge (proj XPos) (e ≫ s) :=
      (mem_cocartesianSections_vertex (proj XPos) w.val).1 w.property
    let F : Index.{1} ⟶ XPos := s ≫ (totalSubcomplex XPos).ι ≫ fst XPos Index.{1}
    have hF : IsPostnikovTower F :=
      (isCocartesianSection_proj_iff_isPostnikovTower s hsProj).1 hsCoc
    have hTop : F.app (op ⦋0⦌) postnikovTopVertex.{1} = xB2 := by
      have hTopMap : SSet.const (X := (Δ[0] : SSet.{1})) postnikovTopVertex.{1} ≫ F =
          SSet.const (X := (Δ[0] : SSet.{1})) xB2 := by
        have hvConst : SSet.const (X := (Δ[0] : SSet.{1})) vTower = lLift.l := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        have hwMap : SSet.const (X := (Δ[0] : SSet.{1})) w =
            SSet.const (X := (Δ[0] : SSet.{1})) vTower ≫
              (postnikovTowersIsoCocartesianSections XPos).hom := by
          rw [SSet.const_comp]
        have hEq := congrArg (SSet.const (X := (Δ[0] : SSet.{1})) vTower ≫ ·)
          (postnikovEvalTop_comm_cocartesianSections XPos)
        rw [← Category.assoc, ← hwMap, hvConst, lLift.fac_right] at hEq
        have hFst : SSet.const (X := (Δ[0] : SSet.{1})) w ≫ (cocartesianSections (proj XPos)).ι ≫
            strictFiberSectionEvaluation (proj XPos) postnikovTopVertex.{1} ≫
              pullback.fst (proj XPos)
                (SSet.const (X := (Δ[0] : SSet.{1})) postnikovTopVertex.{1}) =
            SSet.const (X := (Δ[0] : SSet.{1})) postnikovTopVertex.{1} ≫ s := by
          rw [← Category.assoc, SSet.const_comp, comp_strictFiberSectionEvaluation_fst]
          have hwVal : ((cocartesianSections (proj XPos)).ι.app (op ⦋0⦌)) w = w.val := rfl
          have hwApp : w.val =
              (SSet.const (X := (Δ[0] : SSet.{1})) w.val).app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm 0) := by
            rw [SSet.const_app]
            have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
            change _ = (LeanFormalizations.Quasicategories.sectionSpace (proj XPos) (𝟙 Index.{1})).map
              (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op w.val
            rw [h0, op_id, CategoryTheory.Functor.map_id]
            rfl
          rw [hwVal]
          dsimp only [s]
          nth_rw 2 [hwApp]
          rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq,
            ← Category.assoc, ← Category.assoc]
          refine congrArg (· ≫ (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv
            (proj XPos) (𝟙 Index.{1}) (Δ[0] : SSet.{1})
            (SSet.const (X := (Δ[0] : SSet.{1})) w.val)).val) ?_
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
              CartesianMonoidalCategory.braiding_hom_fst, CartesianMonoidalCategory.lift_snd,
              Category.comp_id]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        dsimp only [F]
        rw [← Category.assoc, ← hFst, ← hEq]
        simp only [cocartesianSectionsEvaluation, topFiberIso_hom, Category.assoc]
      have hYon := congrArg SSet.yonedaEquiv hTopMap
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hYon
      exact hYon
    have h0 : F.app (op ⦋0⦌) (postnikovNatVertex.{1} 0) = xPt := by
      have htr := hF.isTruncatedObject 0
      rcases XPos_vertex_cases (F.app (op ⦋0⦌) (postnikovNatVertex.{1} 0)) with h | h
      · exact h
      · rw [h] at htr
        exact absurd htr not_isTruncatedObject_zero_xB2
    have hGe1 : ∀ n : ℕ, 1 ≤ n → F.app (op ⦋0⦌) (postnikovNatVertex.{1} n) = xB2 := by
      intro n hn
      rcases XPos_vertex_cases (F.app (op ⦋0⦌) (postnikovNatVertex.{1} n)) with h | h
      · exfalso
        let u : (Δ[1] : SSet.{1}) ⟶ XPos := postnikovTopToNatEdge.{1} n ≫ F
        have hsrc : u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = xB2 := by
          dsimp only [u, postnikovTopToNatEdge]
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply, postnikovIndexEdge_zero]
          exact hTop
        have htgt : u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = xPt := by
          dsimp only [u, postnikovTopToNatEdge]
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply, postnikovIndexEdge_one]
          exact h
        have hLoc := (isLocalizationMorphism_iff (truncatedObjectProperty (n : ℤ) XPos) u).1 (hF n)
        have hB2Trunc : IsTruncatedObject (n : ℤ) xB2 :=
          IsTruncatedObject.mono (by omega) isTruncatedObject_one_xB2
        have hPtTrunc : IsTruncatedObject (n : ℤ) xPt :=
          IsTruncatedObject.mono (by omega) isTruncatedObject_neg_two_xPt
        let H := SimplicialGeometricHomotopyCategory.{1}
        let fE := ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge u)
        have hpreAll (e : XPos _⦋0⦌) :
            IsIso (eHomWhiskerRight H fE
              (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex XPos e))) := by
          refine hLoc.2 e ?_
          rcases XPos_vertex_cases e with rfl | rfl
          · exact hPtTrunc
          · exact hB2Trunc
        have hIsoF : IsIso fE :=
          isIso_of_isIso_eHomWhiskerRight fE
            (hpreAll (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
            (hpreAll (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
        have hxPtFinal : SimplicialMap.IsHFinal xPt :=
          (isTruncatedObject_neg_two_iff_isHFinal xPt).1 isTruncatedObject_neg_two_xPt
        have hxB2Final : SimplicialMap.IsHFinal xB2 := by
          intro z
          have hTerm : IsTerminal
              (z ⟶[H] SimplicialMap.homotopyEnrichmentVertex XPos xPt) := (hxPtFinal z).some
          have eHom :
              (z ⟶[H] SimplicialMap.homotopyEnrichmentVertex XPos xB2) ≅
                (z ⟶[H] SimplicialMap.homotopyEnrichmentVertex XPos xPt) := by
            rw [← hsrc, ← htgt]
            exact
              { hom := eHomWhiskerLeft H (ForgetEnrichment.of H z) fE
                inv := eHomWhiskerLeft H (ForgetEnrichment.of H z) (@inv _ _ _ _ _ hIsoF)
                hom_inv_id := by
                  change eHomWhiskerLeft H (ForgetEnrichment.of H z) fE ≫
                    eHomWhiskerLeft H (ForgetEnrichment.of H z) (@inv _ _ _ _ _ hIsoF) = 𝟙 _
                  erw [← eHomWhiskerLeft_comp, @IsIso.hom_inv_id _ _ _ _ _ hIsoF,
                    eHomWhiskerLeft_id]
                inv_hom_id := by
                  change eHomWhiskerLeft H (ForgetEnrichment.of H z) (@inv _ _ _ _ _ hIsoF) ≫
                    eHomWhiskerLeft H (ForgetEnrichment.of H z) fE = 𝟙 _
                  erw [← eHomWhiskerLeft_comp, @IsIso.inv_hom_id _ _ _ _ _ hIsoF,
                    eHomWhiskerLeft_id] }
          exact ⟨IsTerminal.ofIso hTerm eHom.symm⟩
        have h0B2 : IsTruncatedObject 0 xB2 :=
          IsTruncatedObject.mono (by omega) ((isTruncatedObject_neg_two_iff_isHFinal xB2).2 hxB2Final)
        exact not_isTruncatedObject_zero_xB2 h0B2
      · exact h
    let s' : PretowerIndex.{1} ⟶ pretowerTotal XPos :=
      pullback.lift (pretowerInclusion.{1} ≫ s) (𝟙 PretowerIndex.{1})
        (by rw [Category.assoc, hsProj, Category.comp_id, Category.id_comp])
    have hs'Proj : s' ≫ pretowerProj XPos = 𝟙 PretowerIndex.{1} :=
      pullback.lift_snd _ _ _
    have hs'Fst : s' ≫ pullback.fst (proj XPos) pretowerInclusion.{1} =
        pretowerInclusion.{1} ≫ s :=
      pullback.lift_fst _ _ _
    have hs'Coc : ∀ e : (Δ[1] : SSet.{1}) ⟶ PretowerIndex.{1},
        IsCocartesianEdge (pretowerProj XPos) (e ≫ s') := by
      intro e
      rw [isCocartesianEdge_pretowerProj_iff, Category.assoc, hs'Fst, ← Category.assoc]
      exact hsCoc (e ≫ pretowerInclusion.{1})
    have hs'Eval (n : ℕ) :
        (s' ≫ pullback.fst (proj XPos) pretowerInclusion.{1} ≫
            (totalSubcomplex XPos).ι ≫ fst XPos Index.{1}).app (op ⦋0⦌) (pretowerVertex.{1} n) =
          F.app (op ⦋0⦌) (postnikovNatVertex.{1} n) := by
      rw [← Category.assoc s', hs'Fst, Category.assoc]
      change (F.app (op ⦋0⦌)) (pretowerInclusion.{1}.app (op ⦋0⦌) (pretowerVertex.{1} n)) = _
      rw [pretowerInclusion_app_zero]
    refine ⟨s, s', hsProj, hsCoc, hs'Proj, hs'Coc, hs'Fst, hTop, h0, ?_, ?_, ?_⟩
    · rw [hs'Eval 0]; exact h0
    · intro n hn; rw [hs'Eval n]; exact hGe1 n hn
    · rw [hs'Eval 0, hs'Eval 1, h0, hGe1 1 (le_refl 1)]; exact xPt_ne_xB2

/-! ### 3. Negative control and sharp levelwise contrast: `XNeg = {B(ℤ/2)} ⊆ spaces.{0}` -/

private theorem isReflectiveSubcategory_truncated_of_all {C : SSet.{1}} [C.Quasicategory]
    (n : ℕ) (hall : ∀ c : C _⦋0⦌, IsTruncatedObject (n : ℤ) c) :
    IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) C) := by
  rw [isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism]
  intro c
  exact ⟨SSet.const c, by simp [SSet.const_app],
    (PostnikovTowers.isLocalizationMorphism_const_iff _ c).2 (hall c)⟩

private theorem isTruncatedObject_one_xB2Neg : IsTruncatedObject 1 xB2Neg := by
  apply isTruncatedObject_of_fullSubcategory oneObjProp
  let : B2.KanComplex := B2_kanComplex
  exact (isTruncatedObject_spaces_iff 1 B2).2 isHomotopyTruncated_one_B2

private theorem XNeg_no_vertex_over_zero (v : (total XNeg) _⦋0⦌)
    (hv : (proj XNeg).app (op ⦋0⦌) v = postnikovNatVertex.{1} 0) : False := by
  have hmem := (mem_fullSubcategory_obj_zero (postnikovTotalProp XNeg) v.val).1 v.property
  change match postnikovIndexVertex v.val.2 with
    | none => True
    | some m => IsTruncatedObject (m.down : ℤ) v.val.1 at hmem
  have hv2 : v.val.2 = postnikovNatVertex.{1} 0 := hv
  rw [hv2, postnikovIndexVertex_nat, XNeg_vertex_eq v.val.1] at hmem
  exact not_isTruncatedObject_zero_xB2Neg hmem

/-- **Negative control and sharp levelwise contrast (HTT Remark 5.5.6.24)**:
On the one-object full subcategory `XNeg = {B(ℤ/2)} ⊆ spaces.{0}` (reused from
`Examples.PostnikovTowerExtension`):
1. The `0`-fiber `p⁻¹(0)` is empty, while the `1`-fiber `p⁻¹(1)` and `∞`-fiber `p⁻¹(∞)` are
   nonempty.
2. Without a `0`-truncation reflection, `proj XNeg`, `pretowerProj XNeg`, and
   `(topToNatCorrespondence XNeg 0).projection` are **not** coCartesian fibrations, and
   `cocartesianSections (proj XNeg)` and `cocartesianSections (pretowerProj XNeg)` are empty.
3. Contrastingly, on the **same** `XNeg`, every `τ≤n XNeg ⊆ XNeg` (`n ≥ 1`) is reflective, so
   `(topToNatCorrespondence XNeg n).projection` (`n ≥ 1`) and
   `(natToNatCorrespondence XNeg hnm).projection` (`1 ≤ n ≤ m`) **are** coCartesian fibrations. -/
theorem negative_control_and_levelwise_contrast :
    IsEmpty ((pullback (proj XNeg)
        (SSet.const (X := (Δ[0] : SSet.{1})) (postnikovNatVertex.{1} 0))) _⦋0⦌) ∧
      Nonempty ((pullback (proj XNeg)
        (SSet.const (X := (Δ[0] : SSet.{1})) (postnikovNatVertex.{1} 1))) _⦋0⦌) ∧
      Nonempty ((pullback (proj XNeg)
        (SSet.const (X := (Δ[0] : SSet.{1})) postnikovTopVertex.{1})) _⦋0⦌) ∧
      ¬ IsCocartesianFibration (proj XNeg) ∧
      ¬ IsCocartesianFibration (pretowerProj XNeg) ∧
      ¬ IsCocartesianFibration (topToNatCorrespondence XNeg 0).projection ∧
      IsEmpty ((cocartesianSections (proj XNeg) : SSet.{1}) _⦋0⦌) ∧
      IsEmpty ((cocartesianSections (pretowerProj XNeg) : SSet.{1}) _⦋0⦌) ∧
      (∀ n : ℕ, 1 ≤ n → IsCocartesianFibration (topToNatCorrespondence XNeg n).projection) ∧
      (∀ {n m : ℕ}, 1 ≤ n → (hnm : n ≤ m) →
        IsCocartesianFibration (natToNatCorrespondence XNeg hnm).projection) := by
  have hEmpty0 :
      IsEmpty ((pullback (proj XNeg)
        (SSet.const (X := (Δ[0] : SSet.{1})) (postnikovNatVertex.{1} 0))) _⦋0⦌) := by
    refine ⟨fun v ↦ ?_⟩
    have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := proj XNeg)
        (g := SSet.const (X := (Δ[0] : SSet.{1})) (postnikovNatVertex.{1} 0))) (op ⦋0⦌)) v
    apply XNeg_no_vertex_over_zero
      ((pullback.fst (proj XNeg)
        (SSet.const (X := (Δ[0] : SSet.{1})) (postnikovNatVertex.{1} 0))).app (op ⦋0⦌) v)
    change ((pullback.fst (proj XNeg)
        (SSet.const (X := (Δ[0] : SSet.{1})) (postnikovNatVertex.{1} 0)) ≫ proj XNeg).app
      (op ⦋0⦌) v) = _
    rw [hcond]
    change (SSet.const (X := (Δ[0] : SSet.{1})) (postnikovNatVertex.{1} 0)).app (op ⦋0⦌)
      ((pullback.snd (proj XNeg)
        (SSet.const (X := (Δ[0] : SSet.{1})) (postnikovNatVertex.{1} 0))).app (op ⦋0⦌) v) = _
    rw [SSet.const_app]
    have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    change Index.{1}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
    rw [h0, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hNonempty1 :
      Nonempty ((pullback (proj XNeg)
        (SSet.const (X := (Δ[0] : SSet.{1})) (postnikovNatVertex.{1} 1))) _⦋0⦌) := by
    let x1 : (truncatedObjects (1 : ℤ) XNeg : SSet.{1}) _⦋0⦌ :=
      ⟨xB2Neg, (mem_fullSubcategory_obj_zero _ xB2Neg).2 isTruncatedObject_one_xB2Neg⟩
    exact ⟨((natFiberIso XNeg 1).inv.app (op ⦋0⦌)) x1⟩
  have hNonemptyTop :
      Nonempty ((pullback (proj XNeg)
        (SSet.const (X := (Δ[0] : SSet.{1})) postnikovTopVertex.{1})) _⦋0⦌) :=
    ⟨((topFiberIso XNeg).inv.app (op ⦋0⦌)) xB2Neg⟩
  have hδ1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 0 := by
    apply stdSimplex.obj₀Equiv.injective; rfl
  have hδ0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 1 := by
    apply stdSimplex.obj₀Equiv.injective; rfl
  have hNotCocartProj : ¬ IsCocartesianFibration (proj XNeg) := by
    intro hCoc
    have hLift := (isCocartesianFibration_iff_exists_isCocartesianEdge (proj XNeg)).1 hCoc
    let xTop : (Δ[0] : SSet.{1}) ⟶ total XNeg :=
      SSet.const xB2Neg ≫ topFiberInclusion XNeg
    have hxOver : xTop ≫ proj XNeg = stdSimplex.δ (1 : Fin 2) ≫ postnikovTopToNatEdge.{1} 0 := by
      dsimp only [xTop]
      rw [Category.assoc, topFiberInclusion_proj, SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, hδ1]
      exact (postnikovIndexEdge_zero _).symm
    obtain ⟨e, _, heProj, _⟩ := hLift.2 (postnikovTopToNatEdge.{1} 0) xTop hxOver
    apply XNeg_no_vertex_over_zero (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app heProj (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 1)
    exact h1.trans (postnikovIndexEdge_one _)
  have hNotCocartPretower : ¬ IsCocartesianFibration (pretowerProj XNeg) := by
    intro hCoc
    have hLift := (isCocartesianFibration_iff_exists_isCocartesianEdge (pretowerProj XNeg)).1 hCoc
    let x1T : (truncatedObjects (1 : ℤ) XNeg : SSet.{1}) _⦋0⦌ :=
      ⟨xB2Neg, (mem_fullSubcategory_obj_zero _ xB2Neg).2 isTruncatedObject_one_xB2Neg⟩
    let x1 : (Δ[0] : SSet.{1}) ⟶ pretowerTotal XNeg :=
      pullback.lift (SSet.const x1T ≫ natFiberInclusion XNeg 1)
        (SSet.const (pretowerVertex.{1} 1)) (by
          rw [Category.assoc, natFiberInclusion_proj, SSet.comp_const, SSet.const_comp,
            pretowerInclusion_app_zero])
    have hxOver : x1 ≫ pretowerProj XNeg =
        stdSimplex.δ (1 : Fin 2) ≫ pretowerEdge.{1} (Nat.zero_le 1) := by
      dsimp only [x1, pretowerProj]
      rw [pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, hδ1]
      exact (PostnikovTowers.pretowerIndexEdge_zero _).symm
    obtain ⟨e, _, heProj, _⟩ := hLift.2 (pretowerEdge.{1} (Nat.zero_le 1)) x1 hxOver
    let eTot : (Δ[1] : SSet.{1}) ⟶ total XNeg := e ≫ pullback.fst (proj XNeg) pretowerInclusion.{1}
    apply XNeg_no_vertex_over_zero (eTot.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
    have hProjEq : eTot ≫ proj XNeg = pretowerEdge.{1} (Nat.zero_le 1) ≫ pretowerInclusion.{1} := by
      dsimp only [eTot]
      rw [Category.assoc, pullback.condition, ← Category.assoc, heProj]
    rw [pretowerEdge_comp_pretowerInclusion] at hProjEq
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hProjEq (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 1)
    exact h1.trans (postnikovIndexEdge_one _)
  have hNotCocartCorr0 : ¬ IsCocartesianFibration (topToNatCorrespondence XNeg 0).projection := by
    intro hCoc
    let M := topToNatCorrespondence XNeg 0
    have hLift := (isCocartesianFibration_iff_exists_isCocartesianEdge M.projection).1 hCoc
    let xTop : (Δ[0] : SSet.{1}) ⟶ M.total := SSet.const xB2Neg ≫ M.sourceInclusion
    have hxOver : xTop ≫ M.projection = stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{1}) := by
      dsimp only [xTop, IntervalCorrespondence.sourceInclusion]
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const,
        Category.comp_id, SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, hδ1]
    obtain ⟨e, _, heProj, _⟩ := hLift.2 (𝟙 (Δ[1] : SSet.{1})) xTop hxOver
    have he1 : (stdSimplex.δ (0 : Fin 2) ≫ e) ≫ M.projection =
        𝟙 (Δ[0] : SSet.{1}) ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      rw [Category.assoc, heProj, Category.comp_id, Category.id_comp]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, hδ0]
    let yFib : (Δ[0] : SSet.{1}) ⟶ correspondenceFiber M.projection 1 :=
      pullback.lift (stdSimplex.δ (0 : Fin 2) ≫ e) (𝟙 (Δ[0] : SSet.{1})) he1
    have hEqv : (mapHomotopyCategory M.target).IsEquivalence :=
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
        M.target M.targetEquivalence).isEquivalence_mapHomotopyCategory
    let yObj : (correspondenceFiber M.projection 1).HomotopyCategory :=
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv yFib)
    let xObj : (truncatedObjects (0 : ℤ) XNeg : SSet.{1}).HomotopyCategory :=
      (mapHomotopyCategory M.target).objPreimage yObj
    let x0 : (truncatedObjects (0 : ℤ) XNeg : SSet.{1}) _⦋0⦌ :=
      SSet.HomotopyCategory.objEquiv xObj
    have htr : IsTruncatedObject 0 x0.val :=
      (mem_fullSubcategory_obj_zero _ x0.val).1 x0.property
    rw [XNeg_vertex_eq x0.val] at htr
    exact not_isTruncatedObject_zero_xB2Neg htr
  have hNoZero (x : XNeg _⦋0⦌) : ¬ IsTruncatedObject 0 x := by
    rw [XNeg_vertex_eq x]
    exact not_isTruncatedObject_zero_xB2Neg
  have hEmptySecProj : IsEmpty ((cocartesianSections (proj XNeg) : SSet.{1}) _⦋0⦌) := by
    refine ⟨fun v ↦ ?_⟩
    let w := (postnikovTowersIsoCocartesianSections XNeg).inv.app (op ⦋0⦌) v
    exact hNoZero _ (((mem_fullSubcategory_obj_zero (postnikovTowerProperty XNeg) w.val).1
      w.property).isTruncatedObject 0)
  have hEmptySecPretower : IsEmpty ((cocartesianSections (pretowerProj XNeg) : SSet.{1}) _⦋0⦌) := by
    refine ⟨fun v ↦ ?_⟩
    let w := (postnikovPretowersIsoCocartesianSections XNeg).inv.app (op ⦋0⦌) v
    exact hNoZero _ (((mem_fullSubcategory_obj_zero (postnikovPretowerProperty XNeg) w.val).1
      w.property).isTruncatedObject 0)
  have hReflGe1 : ∀ n : ℕ, 1 ≤ n → IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) XNeg) := by
    intro n hn
    refine isReflectiveSubcategory_truncated_of_all n fun c ↦ ?_
    rw [XNeg_vertex_eq c]
    exact IsTruncatedObject.mono (by omega) isTruncatedObject_one_xB2Neg
  exact ⟨hEmpty0, hNonempty1, hNonemptyTop, hNotCocartProj, hNotCocartPretower, hNotCocartCorr0,
    hEmptySecProj, hEmptySecPretower,
    fun n hn ↦ isCocartesianFibration_topToNatCorrespondence n (hReflGe1 n hn),
    fun {n m} hn hnm ↦ isCocartesianFibration_natToNatCorrespondence hnm (hReflGe1 n hn)⟩

end HigherToposTheory.Examples.TruncationTowerFibration
