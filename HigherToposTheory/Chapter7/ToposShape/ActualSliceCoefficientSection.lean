module
public import HigherToposTheory.Chapter7.ToposShape.SpacesSliceClassifier
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter3.CartesianCylinderEndpoint
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter6.GiraudDisjointnessFromDescent
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability

/-!
# Coherent coefficients in the actual slice fibration of spaces

Pullback from the point supplies one coefficient family, with the space of the
slice and the coefficient as independent parameters. Restricting to the diagonal
supplies the canonical section in the actual slice. Holding the coefficient
fixed gives Cartesian transport along every change of slice.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration HigherToposTheory.SliceClassification
open HigherToposTheory.GiraudDisjointness
open scoped Simplicial CategoryTheory.Prod
universe u

namespace HigherToposTheory.ToposShape

noncomputable section
/-- The constant-arrow functor `C ⟶ Fun(Δ¹, C)`. -/
private def constArrow (C : SSet.{u}) : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (snd (Δ[1] : SSet.{u}) C)

private theorem constArrow_arrowEndpoint (C : SSet.{u}) (i : Fin 2) :
    constArrow C ≫ arrowEndpoint C i = 𝟙 C := by
  rw [constArrow, LeanFormalizations.Quasicategories.curry_arrowEndpoint,
    LeanFormalizations.Quasicategories.leftCylinderEndpoint, lift_snd]

private theorem intervalMin_zero_right :
    SSet.ι₀ ≫ intervalMin.{u} = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :=
  lift_intervalMin_const_zero (𝟙 _)

private theorem intervalMin_one_right :
    SSet.ι₁ ≫ intervalMin.{u} = 𝟙 (Δ[1] : SSet.{u}) :=
  lift_intervalMin_const_one (𝟙 _)

/-- The counit cylinder `(ev₀ ≫ constArrow) ⟶ 𝟙 (Fun(Δ¹, C))` induced by `intervalMin`. -/
private def arrowCounitCylinder (C : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj C) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ HigherToposTheory.intervalMin)
    (snd _ _ ≫ fst _ _) ≫ (ihom.ev (Δ[1] : SSet.{u})).app C)

private theorem arrowCounitCylinder_ι₀ (C : SSet.{u}) :
    SSet.ι₀ ≫ arrowCounitCylinder C = arrowEndpoint C 0 ≫ constArrow C := by
  let A := (ihom (Δ[1] : SSet.{u})).obj C
  apply uncurry_injective
  dsimp only [arrowCounitCylinder, constArrow]
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
  have hmin : (Δ[1] ◁ SSet.ι₀) ≫ lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
      HigherToposTheory.intervalMin) (snd _ _ ≫ fst _ _) =
      snd (Δ[1] : SSet.{u}) A ≫ LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 A := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc]
      have h : (Δ[1] ◁ SSet.ι₀) ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) =
          fst (Δ[1] : SSet.{u}) A ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [SSet.ι₀, SSet.comp_const]
      rw [h, Category.assoc, intervalMin_zero_right, SSet.comp_const, Category.assoc,
        LeanFormalizations.Quasicategories.leftCylinderEndpoint, lift_fst, SSet.comp_const]
    · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
  rw [← Category.assoc, hmin, Category.assoc]
  rfl

private theorem arrowCounitCylinder_ι₁ (C : SSet.{u}) :
    SSet.ι₁ ≫ arrowCounitCylinder C = 𝟙 ((ihom (Δ[1] : SSet.{u})).obj C) := by
  let A := (ihom (Δ[1] : SSet.{u})).obj C
  apply uncurry_injective
  dsimp only [arrowCounitCylinder]
  rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
  have hmin : (Δ[1] ◁ SSet.ι₁) ≫ lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
      HigherToposTheory.intervalMin) (snd _ _ ≫ fst _ _) = 𝟙 (Δ[1] ⊗ A) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc]
      have h : (Δ[1] ◁ SSet.ι₁) ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) =
          fst (Δ[1] : SSet.{u}) A ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [SSet.ι₁, SSet.comp_const]
      rw [h, Category.assoc, intervalMin_one_right, Category.comp_id]
      exact (Category.id_comp _).symm
    · simp
  rw [← Category.assoc, hmin, Category.id_comp]

/-- The natural map from the identity arrows at the sources of a family to the
arrows in that family. -/
@[expose] def actualSliceArrowCounit {A C : SSet.{u}}
    (j : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    (Δ[1] : SSet.{u}) ⟶ (ihom A).obj ((ihom (Δ[1] : SSet.{u})).obj C) :=
  curry ((j ▷ Δ[1]) ≫ curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMin)
    (snd _ _ ≫ fst _ _) ≫ (ihom.ev (Δ[1] : SSet.{u})).app C))

private theorem actualSliceArrowCounit_eq {A C : SSet.{u}}
    (j : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    actualSliceArrowCounit j = curry ((j ▷ Δ[1]) ≫ arrowCounitCylinder C) := rfl

private theorem actualSliceArrowCounit_targetEval {A C : SSet.{u}}
    (j : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    actualSliceArrowCounit j ≫ (ihom A).map (arrowEndpoint C 1) = swapFamily j := by
  let I : SSet.{u} := Δ[1]
  let E := (ihom I).obj C
  apply uncurry_injective
  rw [uncurry_natural_right, actualSliceArrowCounit_eq, uncurry_curry, swapFamily, uncurry_curry]
  rw [Category.assoc, arrowCounitCylinder, curry_arrowEndpoint, ← Category.assoc,
    ← Category.assoc]
  have h :
      ((j ▷ I) ≫ leftCylinderEndpoint 1 (E ⊗ I)) ≫
        lift (lift (fst I (E ⊗ I)) (snd I (E ⊗ I) ≫ snd E I) ≫ intervalMin)
          (snd I (E ⊗ I) ≫ fst E I) =
        (β_ A I).hom ≫ (I ◁ j) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc]
      have hMin : ((j ▷ I) ≫ leftCylinderEndpoint 1 (E ⊗ I)) ≫
          lift (fst I (E ⊗ I)) (snd I (E ⊗ I) ≫ snd E I) =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (snd A I) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [leftCylinderEndpoint, SSet.comp_const]
        · simp only [Category.assoc, lift_snd, leftCylinderEndpoint]
          rw [← Category.assoc (lift _ _), lift_snd, Category.id_comp, whiskerRight_snd,
            lift_snd]
      rw [hMin, lift_const_one_intervalMin, Category.assoc, whiskerLeft_fst, braiding_hom_fst]
    · simp only [Category.assoc, lift_snd, leftCylinderEndpoint]
      rw [← Category.assoc (lift _ _), lift_snd, Category.id_comp, whiskerRight_fst,
        ← Category.assoc ((β_ A I).hom), Category.assoc ((β_ A I).hom), whiskerLeft_snd,
        braiding_hom_snd_assoc]
  rw [h, Category.assoc, uncurry_eq]

private theorem actualSliceArrowCounit_initial {A C : SSet.{u}}
    (j : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    stdSimplex.δ 1 ≫ actualSliceArrowCounit j =
      functionSpaceDiagramPoint (j ≫ arrowEndpoint C 0 ≫ constArrow C) := by
  apply uncurry_injective
  rw [actualSliceArrowCounit_eq, uncurry_natural_left, uncurry_curry]
  have hc : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  conv_rhs => rw [← Category.id_comp (functionSpaceDiagramPoint _), ← hc, uncurry_functionSpaceDiagramPoint]
  have h : (A ◁ stdSimplex.δ (1 : Fin 2)) ≫ (j ▷ Δ[1]) =
      fst A (Δ[0] : SSet.{u}) ≫ j ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
  rw [← Category.assoc, h, Category.assoc, Category.assoc, arrowCounitCylinder_ι₀]

private theorem actualSliceArrowCounit_final {A C : SSet.{u}}
    (j : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    stdSimplex.δ 0 ≫ actualSliceArrowCounit j = functionSpaceDiagramPoint j := by
  apply uncurry_injective
  rw [actualSliceArrowCounit_eq, uncurry_natural_left, uncurry_curry]
  have hc : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  conv_rhs => rw [← Category.id_comp (functionSpaceDiagramPoint _), ← hc, uncurry_functionSpaceDiagramPoint]
  have h : (A ◁ stdSimplex.δ (0 : Fin 2)) ≫ (j ▷ Δ[1]) =
      fst A (Δ[0] : SSet.{u}) ≫ j ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  rw [← Category.assoc, h, Category.assoc, Category.assoc, arrowCounitCylinder_ι₁,
    Category.comp_id]

private theorem functionSpaceDiagramPoint_map {A C D : SSet.{u}} (j : A ⟶ C) (p : C ⟶ D) :
    functionSpaceDiagramPoint j ≫ (ihom A).map p = functionSpaceDiagramPoint (j ≫ p) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  exact functionSpaceVertexEquiv_post j p

set_option backward.isDefEq.respectTransparency false in
private theorem exists_spacesTerminalArrowFamily :
    ∃ j : spaces.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u},
      j ≫ arrowEndpoint spaces.{u} 0 = 𝟙 _ ∧
      j ≫ targetEval spaces.{u} = SSet.const (spaces.ofKan onePointSpace.{u}) := by
  let C := spaces.{u}
  let T : C ⟶ C := SSet.const (spaces.ofKan onePointSpace.{u})
  let Q := (ihom C).obj C
  let : Q.Quasicategory := functorSimplicialSet_quasicategory C C
  have hT : IsFinal Q (functionSpaceVertexEquiv C C T) :=
    isFinal_functor_of_pointwise fun t ↦ by
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      exact isFinal_onePointSpace
  obtain ⟨cone, hcone₀, hcone₁⟩ := exists_rightCone_of_isFinal _ hT
    (functionSpaceDiagramPoint (𝟙 C))
  let i := simplicialJoinStdIso.{u + 1} 0 0
  let e : (Δ[1] : SSet.{u + 1}) ⟶ Q := i.inv ≫ cone
  have hi₀ : stdSimplex.δ (1 : Fin 2) ≫ i.inv =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
    rw [Iso.comp_inv_eq]
    rw [show stdSimplex.δ.{u + 1} (1 : Fin 2) =
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) from by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.obj₀Equiv.injective
      rfl]
    exact (simplicialJoinStdIso_inl 0 0).symm
  have hi₁ : stdSimplex.δ (0 : Fin 2) ≫ i.inv =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
    rw [Iso.comp_inv_eq]
    rw [show stdSimplex.δ.{u + 1} (0 : Fin 2) =
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) from by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.obj₀Equiv.injective
      rfl]
    exact (simplicialJoinStdIso_inr 0 0).symm
  have hEval (n : Fin 2) (G : C ⟶ C)
      (he : stdSimplex.δ n.rev ≫ e = functionSpaceDiagramPoint G) :
      swapFamily e ≫ arrowEndpoint C n = G := by
    have hv : SSet.yonedaEquiv (stdSimplex.δ.{u + 1} n.rev) = stdSimplex.obj₀Equiv.symm n := by
      apply stdSimplex.obj₀Equiv.injective
      fin_cases n <;> rfl
    change swapFamily e ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm n) C = G
    rw [swapFamily_evaluation, ← hv, ← SSet.yonedaEquiv_comp, he]
    exact Equiv.symm_apply_apply _ _
  refine ⟨swapFamily e, hEval 0 _ ?_, hEval 1 _ ?_⟩
  · change stdSimplex.δ (1 : Fin 2) ≫ (i.inv ≫ cone) = _
    rw [← Category.assoc, hi₀]
    exact hcone₀
  · change stdSimplex.δ (0 : Fin 2) ≫ (i.inv ≫ cone) = _
    rw [← Category.assoc, hi₁]
    exact hcone₁

private theorem swapFamily_target {A C : SSet.{u}}
    (j : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    stdSimplex.δ (0 : Fin 2) ≫ swapFamily j =
      functionSpaceDiagramPoint (j ≫ arrowEndpoint C 1) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  have he : SSet.yonedaEquiv (stdSimplex.δ.{u} (0 : Fin 2)) = stdSimplex.obj₀Equiv.symm 1 := by
    apply stdSimplex.obj₀Equiv.injective
    rfl
  rw [he, swapFamily_app]
  rfl

private theorem isCartesianEdge_cylinder_initial {A E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsCartesianFibration p) {l : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj E}
    (hl : IsCartesianEdge ((ihom A).map p) l) {e : (Δ[1] : SSet.{u}) ⟶ A}
    (he : IsCartesianEdge p (e ≫ SSet.ι₁ ≫ uncurry l)) :
    IsCartesianEdge p (e ≫ SSet.ι₀ ≫ uncurry l) := by
  apply SimplicialSliceCylinder.isCartesianEdge_timeZero_of_timeOne hp (uncurry l) _ e he
  intro a
  rw [← comp_evalAtVertex]
  exact (isCartesianEdge_ihom_map_iff hp A l).1 hl a

private theorem uncurry_endpoint {A E : SSet.{u}} (r : A ⟶ E)
    (l : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj E)
    (h : stdSimplex.δ (0 : Fin 2) ≫ l = functionSpaceDiagramPoint r) :
    SSet.ι₁ ≫ uncurry l = r := by
  have hc : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hR := congrArg uncurry h
  rw [uncurry_natural_left, ← Category.id_comp (functionSpaceDiagramPoint r), ← hc,
    uncurry_functionSpaceDiagramPoint] at hR
  have hᵢ : A ◁ stdSimplex.δ (0 : Fin 2) = fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  rw [hᵢ, Category.assoc] at hR
  let m : A ⟶ A ⊗ (Δ[0] : SSet.{u}) :=
    lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)
  have hM := congrArg (m ≫ ·) hR
  have hm : m ≫ fst A (Δ[0] : SSet.{u}) = 𝟙 A := lift_fst _ _
  simpa only [← Category.assoc, hm, Category.id_comp] using hM

/-- The section over the actual slice diagram is obtained by restricting a single
family of Cartesian pullbacks in which both the base and the coefficient vary. -/
theorem exists_coherentActualSliceCoefficientSection :
    let C := spaces.{u}
    let E := (ihom (Δ[1] : SSet.{u + 1})).obj C
    let p := targetEval C
    let q := (ihom C).map p
    let diag := lift (𝟙 C) (𝟙 C)
    ∃ (j : C ⟶ E) (l : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (C ⊗ C)).obj E)
        (t : (Δ[2] : SSet.{u + 1}) ⟶ (ihom C).obj E),
      j ≫ arrowEndpoint C 0 = 𝟙 C ∧
      j ≫ p = SSet.const (spaces.ofKan onePointSpace.{u}) ∧
      stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd C C ≫ j) ∧
      l ≫ (ihom (C ⊗ C)).map p = swapFamily (fst C C ≫ j) ∧
      IsCartesianEdge ((ihom (C ⊗ C)).map p) l ∧
      (∀ (k : C _⦋0⦌) (a : (Δ[1] : SSet.{u + 1}) ⟶ C),
        IsCartesianEdge p (lift a (SSet.const k) ≫ SSet.ι₀ ≫ uncurry l)) ∧
      stdSimplex.δ 0 ≫ t = l ≫ (pre diag).app E ∧
      stdSimplex.δ 1 ≫ t = actualSliceArrowCounit j ∧
      stdSimplex.δ 2 ≫ t ≫ q = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint (𝟙 C) := by
  intro C E p q diag
  obtain ⟨j, hj₀, hj₁⟩ := exists_spacesTerminalArrowFamily.{u}
  let A := C ⊗ C
  let K := swapFamily (fst C C ≫ j)
  have hp := isCartesianFibration_targetEval isInfinityTopos_spaces.{u}
  have hMatch : functionSpaceDiagramPoint (snd C C ≫ j) ≫ (ihom A).map p =
      stdSimplex.δ 0 ≫ K := by
    dsimp only [K]
    rw [functionSpaceDiagramPoint_map, swapFamily_target, Category.assoc, Category.assoc,
      show j ≫ p = _ from hj₁, SSet.comp_const, SSet.comp_const]
  obtain ⟨l, hl₀, hlp, hl⟩ := (isCartesianFibration_ihom_map hp A).2 K _ hMatch
  let d := (pre diag).app E
  have hD : l ≫ d ≫ q = actualSliceArrowCounit j ≫ q := by
    change l ≫ d ≫ q = actualSliceArrowCounit j ≫ (ihom C).map (arrowEndpoint C 1)
    rw [actualSliceArrowCounit_targetEval]
    have H : d ≫ q = (ihom A).map p ≫ (pre diag).app C :=
      ((pre diag).naturality p).symm
    rw [H, ← Category.assoc, hlp]
    dsimp only [K]
    rw [swapFamily_pre, ← Category.assoc, lift_fst, Category.id_comp]
  have hT : stdSimplex.δ 0 ≫ (l ≫ d) = stdSimplex.δ 0 ≫ actualSliceArrowCounit j := by
    rw [← Category.assoc, hl₀, actualSliceArrowCounit_final]
    have hDg {B X Y : SSet.{u + 1}} (g : X ⟶ Y) (k : B ⟶ X) :
        functionSpaceDiagramPoint g ≫ (pre k).app Y = functionSpaceDiagramPoint (k ≫ g) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      exact functionSpaceVertexEquiv_pre k g
    rw [hDg, ← Category.assoc, lift_snd, Category.id_comp]
  have hc : IsCartesianEdge q (l ≫ d) := by
    apply (isCartesianEdge_ihom_map_iff hp C _).2
    intro z
    rw [Category.assoc, pre_evaluation]
    exact (isCartesianEdge_ihom_map_iff hp A l).1 hl _
  obtain ⟨t, ht₀, ht₁, ht⟩ := exists_triangle_of_isCartesianEdge q hc hT hD
  refine ⟨j, l, t, hj₀, hj₁, hl₀, hlp, hl, ?_, ht₀, ht₁, ?_⟩
  · intro k a
    apply isCartesianEdge_cylinder_initial hp hl
    rw [uncurry_endpoint _ _ hl₀, ← Category.assoc, lift_snd, SSet.const_comp]
    exact hp.isCartesianEdge_const _
  · rw [ht, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc,
      ← Category.assoc (stdSimplex.δ (1 : Fin 2)), actualSliceArrowCounit_initial]
    change stdSimplex.σ 0 ≫ (functionSpaceDiagramPoint _ ≫ (ihom C).map p) = _
    rw [functionSpaceDiagramPoint_map]
    have h : constArrow C ≫ p = 𝟙 C := constArrow_arrowEndpoint _ 1
    rw [Category.assoc, Category.assoc, h, Category.comp_id, hj₀]

private theorem uncurry_first_endpoint {A E : SSet.{u}}
    (g : A ⟶ (ihom (Δ[1] : SSet.{u})).obj E) :
    SSet.ι₀ ≫ uncurry (swapFamily g) = g ≫ arrowEndpoint E 0 := by
  calc
    SSet.ι₀ ≫ uncurry (swapFamily g) = leftCylinderEndpoint 0 A ≫ uncurry g := by
      rw [swapFamily, uncurry_curry, ← Category.assoc]
      refine congrArg (· ≫ uncurry g) ?_
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [leftCylinderEndpoint, SSet.ι₀]
    _ = g ≫ arrowEndpoint E 0 := by
      rw [← curry_arrowEndpoint, curry_uncurry]

/-- The bivariate space coefficient family, in the actual certified classifier
chart. In the first parameter it uses Cartesian transport, with the coefficient
held fixed. -/
theorem exists_classifiedActualSliceCoefficient
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) :
    let C := spaces.{u}
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let χ := oppositeOfClassifier (ψ ≫ LTop.{u}.ι)
    let q := pullback.snd ambientUniversalProjection.{u + 1}.hom χ
    ∃ f : U.obj (C ⊗ C) ⟶ pullback ambientUniversalProjection.{u + 1}.hom χ,
      f ≫ q = U.map (fst C C) ∧
      ∀ (k : C _⦋0⦌) (a : (Δ[1] : SSet.{u + 1}) ⟶ C),
        IsCartesianEdge q ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
          U.map (lift a (SSet.const k)) ≫ f) := by
  intro C U χ q
  obtain ⟨j, l, t, hj₀, hj₁, hl₀, hlp, hl, hcart, ht₀, ht₁, ht₂⟩ :=
    exists_coherentActualSliceCoefficientSection.{u}
  obtain ⟨hp, f, hf₀, hf₁, hf₂⟩ := hψ
  let F := SSet.ι₀ ≫ uncurry l
  have hF : F ≫ targetEval C = fst C C := by
    change (SSet.ι₀ ≫ uncurry l) ≫ targetEval C = _
    rw [Category.assoc, ← uncurry_natural_right, hlp, uncurry_first_endpoint, Category.assoc,
      hj₀, Category.comp_id]
  refine ⟨U.map F ≫ f, ?_, ?_⟩
  · rw [Category.assoc, hf₀, ← Functor.map_comp, hF]
  · intro k a
    rw [← Category.assoc (U.map (lift a (SSet.const k))), ← Functor.map_comp,
      ← Category.assoc]
    exact hf₁ _ (isCartesianEdge_uliftFunctor_map (hcart k a))

end

end HigherToposTheory.ToposShape
