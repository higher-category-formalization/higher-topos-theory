module

public import HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import all HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter4.LimitConeMorphisms
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
public import HigherToposTheory.Chapter4.LimitDiagramNaturality
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all HigherToposTheory.Chapter5.FullFactorizationSystem

/-!
# Naturality of the supplied diagonal in spaces

The triangle defining an actual diagonal gives a cylinder from the
constant cone to the supplied self-pullback cone. Its restriction to
either leg of the cospan is the canonical minimum cylinder. Naturality of
the limit-space comparison therefore relates the diagonal maps of
isomorphic original arrows.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace HigherToposTheory.PullbackStableSaturation.DiagonalTransport

noncomputable section

private abbrev I := (Δ[1] : SSet.{u})
private abbrev K := (Λ[2, 2] : SSet.{u})
private abbrev CK := LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K.{u}

private def diagonalTime (a t : Fin 2) : Fin 3 :=
  if t = 0 then 0 else a.succ

private theorem monotone_diagonalTime : Monotone (fun p : Fin 2 × Fin 2 ↦ diagonalTime p.1 p.2) := by
  intro a b h
  change a.1 ≤ b.1 ∧ a.2 ≤ b.2 at h
  by_cases ht : a.2 = 0
  · simp [diagonalTime, ht]
  · have hb : b.2 ≠ 0 := fun hb ↦ ht (le_antisymm (hb ▸ h.2) (Fin.zero_le _))
    simp [diagonalTime, ht, hb, h.1]

private def diagonalClock : I.{u} ⊗ I ⟶ (Δ[2] : SSet.{u}) where
  app d := ↾fun x ↦ ULift.up (SimplexCategory.Hom.mk
    ⟨fun i ↦ diagonalTime (x.1.down.toOrderHom i) (x.2.down.toOrderHom i),
      fun i j hij ↦ @monotone_diagonalTime
        (x.1.down.toOrderHom i, x.2.down.toOrderHom i)
        (x.1.down.toOrderHom j, x.2.down.toOrderHom j)
        ⟨x.1.down.toOrderHom.monotone hij, x.2.down.toOrderHom.monotone hij⟩⟩)
  naturality {_ _} f := by rfl

private def diagonalPrismChart : (I.{u} ⊗ I) ⊗ I ⟶ Δ[2] ⊗ I :=
  lift ((lift (fst (I ⊗ I) I ≫ fst I I) (snd (I ⊗ I) I)) ≫ diagonalClock)
    (fst (I ⊗ I) I ≫ snd I I)

private def chartAtSource : (I.{u} ⊗ I) ⟶ I ⊗ I :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (snd I I)

@[reassoc] private theorem diagonalPrismChart_zero :
    SSet.ι₀ ≫ diagonalPrismChart.{u} = chartAtSource ≫ (stdSimplex.δ (1 : Fin 3) ▷ I) := by
  apply SSet.hom_ext
  intro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply Prod.ext
  · apply stdSimplex.ext
    intro i
    change diagonalTime (x.1 i) 0 = (SimplexCategory.δ (1 : Fin 3)).toOrderHom 0
    rfl
  · rfl

@[reassoc] private theorem diagonalPrismChart_one :
    SSet.ι₁ ≫ diagonalPrismChart.{u} = stdSimplex.δ (0 : Fin 3) ▷ I := by
  apply SSet.hom_ext
  intro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply Prod.ext
  · apply stdSimplex.ext
    intro i
    change diagonalTime (x.1 i) 1 = (SimplexCategory.δ (0 : Fin 3)).toOrderHom (x.1 i)
    simp [diagonalTime, SimplexCategory.δ]
  · rfl

private abbrev productSquareTarget :
    (I.{u} ⊗ I) ⟶ I :=
  HigherToposTheory.minEdge

private def originalCospanChart : K.{u} ⟶ I :=
  productSquareCospan ≫ productSquareTarget

private def originalCospanPrism : K.{u} ⊗ I ⟶ I :=
  (originalCospanChart ▷ I) ≫ HigherToposTheory.minEdge

private def diagonalConeCylinder {C : SSet.{u}} (t : (Δ[2] : SSet.{u}) ⟶ (ihom I).obj C) :
    CK.{u} ⊗ I ⟶ C :=
  (cospanConeProductIso.hom ▷ I) ≫ diagonalPrismChart ≫
    (β_ (Δ[2] : SSet.{u}) I).hom ≫ uncurry t

private theorem chartAtSource_min :
    chartAtSource.{u} ≫ HigherToposTheory.minEdge = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.hom_ext
  intro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro i
  change min 0 (x.2 i) = 0
  exact min_eq_left (Fin.zero_le _)

@[reassoc] private theorem braid_minEdge :
    (β_ I.{u} I).hom ≫ HigherToposTheory.minEdge = HigherToposTheory.minEdge := by
  apply SSet.hom_ext
  intro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro i
  exact min_comm (x.2 i) (x.1 i)

set_option backward.isDefEq.respectTransparency false in
private theorem diagonalConeCylinder_one {C : SSet.{u}}
    {F : I.{u} ⟶ (ihom I).obj C} {t : (Δ[2] : SSet.{u}) ⟶ (ihom I).obj C}
    (h : stdSimplex.δ (0 : Fin 3) ≫ t = F) :
    SSet.ι₁ ≫ diagonalConeCylinder t = arrowCoherentSquare F := by
  rw [diagonalConeCylinder, SSet.ι₁_comp_assoc, diagonalPrismChart_one_assoc, arrowCoherentSquare_eq, ← h,
    uncurry_natural_left]
  simp only [BraidedCategory.braiding_naturality_left_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem diagonalConeCylinder_zero {C : SSet.{u}}
    {f : I.{u} ⟶ C} {t : (Δ[2] : SSet.{u}) ⟶ (ihom I).obj C}
    (h : stdSimplex.δ (1 : Fin 3) ≫ t = selfPullbackComparison f) :
    SSet.ι₀ ≫ diagonalConeCylinder t = SSet.const (endpoint f 0) := by
  rw [diagonalConeCylinder, SSet.ι₀_comp_assoc, diagonalPrismChart_zero_assoc,
    BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, h,
    selfPullbackComparison, uncurry_curry]
  simp only [braid_minEdge_assoc]
  rw [← Category.assoc chartAtSource, chartAtSource_min, SSet.const_comp, SSet.comp_const]

@[reassoc] private theorem diagonalClock_collapse :
    diagonalClock.{u} ≫ stdSimplex.σ (0 : Fin 2) = HigherToposTheory.minEdge := by
  apply SSet.hom_ext
  intro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro i
  change (SimplexCategory.σ (0 : Fin 2)).toOrderHom (diagonalTime (x.1 i) (x.2 i)) =
    min (x.1 i) (x.2 i)
  generalize x.1 i = a
  generalize x.2 i = b
  fin_cases a <;> fin_cases b <;> decide

@[reassoc] private theorem diagonalPrism_first :
    (SSet.ι₁ ▷ I) ≫ diagonalPrismChart.{u} =
      diagonalClock ≫ SSet.ι₁ := by
  apply SSet.hom_ext
  intro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply Prod.ext
  · apply stdSimplex.ext
    intro i
    rfl
  · rfl

private abbrev secondLeg : I.{u} ⟶ I ⊗ I :=
  lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 I)

@[reassoc] private theorem diagonalPrism_second :
    (secondLeg ▷ I) ≫ diagonalPrismChart.{u} =
      (β_ I I).hom ≫ (stdSimplex.δ (1 : Fin 3) ▷ I) := by
  apply SSet.hom_ext
  intro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply Prod.ext
  · apply stdSimplex.ext
    intro i
    change diagonalTime 1 (x.2 i) = (SimplexCategory.δ (1 : Fin 3)).toOrderHom (x.2 i)
    generalize x.2 i = j
    fin_cases j <;> decide
  · rfl

@[reassoc] private theorem uncurry_endpoint_one {L C : SSet.{u}} (q : L ⟶ (ihom I).obj C) :
    SSet.ι₁ ≫ (β_ L I).hom ≫ uncurry q = q ≫ arrowEndpoint C 1 :=
  asCylinder_arrowEndpoint q

private theorem originalCospanChart_first : SSet.horn₂₂.ι₀₂ ≫ originalCospanChart.{u} = 𝟙 I := by
  rw [originalCospanChart, ← Category.assoc, productSquareCospan_first]
  apply SSet.hom_ext
  intro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro i
  change min (x i) 1 = x i
  exact min_eq_left (Fin.le_last _)

private theorem originalCospanChart_second : SSet.horn₂₂.ι₁₂ ≫ originalCospanChart.{u} = 𝟙 I := by
  rw [originalCospanChart, ← Category.assoc, productSquareCospan_second]
  apply SSet.hom_ext
  intro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro i
  change min 1 (x i) = x i
  exact min_eq_right (Fin.le_last _)

set_option backward.isDefEq.respectTransparency false in
private theorem diagonalConeCylinder_base {C : SSet.{u}}
    {f : I.{u} ⟶ C} {t : (Δ[2] : SSet.{u}) ⟶ (ihom I).obj C}
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ t = selfPullbackComparison f)
    (h₂ : t ≫ arrowEndpoint C 1 = stdSimplex.σ 0 ≫ f) :
    (simplicialLeftConeDiagram.app K ▷ I) ≫ diagonalConeCylinder t =
      originalCospanPrism ≫ f := by
  unfold diagonalConeCylinder originalCospanPrism
  rw [← MonoidalCategory.comp_whiskerRight_assoc]
  change (productSquareCospan ▷ I) ≫ diagonalPrismChart ≫ (β_ _ I).hom ≫ uncurry t = _
  apply (SSet.horn₂₂.isPushout.map (tensorRight I)).hom_ext
  · change (SSet.horn₂₂.ι₀₂ ▷ I) ≫ _ = (SSet.horn₂₂.ι₀₂ ▷ I) ≫ _
    simp only [Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, productSquareCospan_first,
      diagonalPrism_first_assoc, uncurry_endpoint_one, h₂]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, originalCospanChart_first,
      MonoidalCategory.id_whiskerRight, Category.id_comp, diagonalClock_collapse_assoc]
  · change (SSet.horn₂₂.ι₁₂ ▷ I) ≫ _ = (SSet.horn₂₂.ι₁₂ ▷ I) ≫ _
    simp only [Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, productSquareCospan_second,
      diagonalPrism_second_assoc, BraidedCategory.braiding_naturality_left_assoc,
      ← uncurry_natural_left, h₁, selfPullbackComparison, uncurry_curry,
      ← MonoidalCategory.comp_whiskerRight_assoc, originalCospanChart_second,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
    simp only [braid_minEdge_assoc]

private abbrev squareApex : (Δ[0] : SSet.{u}) ⟶ I ⊗ I :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (SSet.const (stdSimplex.obj₀Equiv.symm 0))

@[reassoc] private theorem diagonalPrism_apex :
    (squareApex.{u} ▷ I) ≫ diagonalPrismChart.{u} =
      snd Δ[0] I ≫ SSet.ι₀ ≫ (stdSimplex.δ (2 : Fin 3) ▷ I) := by
  apply SSet.hom_ext
  intro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply Prod.ext
  · apply stdSimplex.ext
    intro i
    with_unfolding_all change diagonalTime 0 (x.2 i) = (SimplexCategory.δ (2 : Fin 3)).toOrderHom (x.2 i)
    generalize x.2 i = j
    fin_cases j <;> decide
  · with_unfolding_all rfl

@[reassoc] private theorem uncurry_endpoint_zero {L C : SSet.{u}} (q : L ⟶ (ihom I).obj C) :
    SSet.ι₀ ≫ (β_ L I).hom ≫ uncurry q = q ≫ arrowEndpoint C 0 := by
  change leftCylinderEndpoint 0 L ≫ uncurry q = _
  rw [← curry_arrowEndpoint, curry_uncurry]

set_option backward.isDefEq.respectTransparency false in
private theorem diagonalConeCylinder_apex {C : SSet.{u}}
    {d : I.{u} ⟶ C} {t : (Δ[2] : SSet.{u}) ⟶ (ihom I).obj C}
    (h : stdSimplex.δ (2 : Fin 3) ≫ t ≫ arrowEndpoint C 0 = d) :
    (simplicialLeftConePoint.app K ▷ I) ≫ diagonalConeCylinder t = snd Δ[0] I ≫ d := by
  unfold diagonalConeCylinder
  rw [← MonoidalCategory.comp_whiskerRight_assoc]
  change ((simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
    cospanConeProductIso.hom) ▷ I) ≫ _ = _
  have hA : simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ cospanConeProductIso.hom =
      squareApex := cospanConeProductIso_apex.trans (by rw [stdSimplex.δ_one_eq_const])
  rw [hA, diagonalPrism_apex_assoc,
    BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left,
    uncurry_endpoint_zero, Category.assoc, h]

private theorem originalCospan_weaklyContractible : IsWeaklyContractible K.{u} := by
  let z : CospanPoset.{u} := ⟨⟨(1, 1), by decide⟩⟩
  have hz : IsTerminal z :=
    IsTerminal.ofUniqueHom (fun _ ↦ homOfLE ⟨Fin.le_last _, Fin.le_last _⟩)
      (fun _ _ ↦ Subsingleton.elim _ _)
  exact (isWeaklyContractible_iff_of_iso horn22IsoNerveCospan.{u}).2
    (isWeaklyContractible_nerve_of_isTerminal hz)

private theorem constCospanCone_isLimit {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsLimitDiagram (SSet.const x : CK.{u} ⟶ C) := by
  have h := isLimitCone_const_of_isWeaklyContractible' originalCospan_weaklyContractible x
  unfold IsLimitDiagram
  change IsInfinityLimit ((simplicialJoinInr Δ[0] (Λ[2, 2] : SSet.{u})) ≫ SSet.const x) _
  exact h

/-- The literal diagonal triangle gives a comparison from the constant
limiting cone to the original pullback cone. Its base is the canonical
cospan cylinder of the original arrow and its apex is the supplied diagonal. -/
private theorem exists_diagonalConeCylinder {C : SSet.{u}} [C.Quasicategory] {f d : I.{u} ⟶ C}
    {F : I.{u} ⟶ (ihom I).obj C} (h : IsDiagonal f d F) :
    ∃ J : CK.{u} ⊗ I ⟶ C,
      SSet.ι₀ ≫ J = SSet.const (endpoint f 0) ∧
      SSet.ι₁ ≫ J = arrowCoherentSquare F ∧
      (simplicialLeftConeDiagram.app K ▷ I) ≫ J = originalCospanPrism ≫ f ∧
      (simplicialLeftConePoint.app K ▷ I) ≫ J = snd Δ[0] I ≫ d ∧
      IsLimitDiagram (SSet.const (endpoint f 0) : CK.{u} ⟶ C) := by
  obtain ⟨_, _, _, t, hF, hself, htarget, hd⟩ := h
  exact ⟨diagonalConeCylinder t, diagonalConeCylinder_zero hself, diagonalConeCylinder_one hF,
    diagonalConeCylinder_base hself htarget, diagonalConeCylinder_apex hd,
    constCospanCone_isLimit _⟩

private def cospanCylinderFamily (C : SSet.{u}) :
    (ihom I.{u}).obj C ⟶ (ihom I.{u}).obj ((ihom K.{u}).obj C) :=
  curry (curry ((α_ K I ((ihom I).obj C)).inv ≫ (originalCospanPrism ▷ ((ihom I).obj C)) ≫
    (ihom.ev I).app C))

private theorem uncurry_diagramPoint {A C : SSet.{u}} (g : A ⟶ C) :
    uncurry (functionSpaceDiagramPoint g) = fst A (Δ[0] : SSet.{u}) ≫ g := by
  have h := uncurry_functionSpaceDiagramPoint g (Δ[0] : SSet.{u})
  rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ _) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at h
  exact h

private theorem cospanCylinderFamily_at {C : SSet.{u}} (f : I.{u} ⟶ C) :
    functionSpaceDiagramPoint f ≫ cospanCylinderFamily C =
      functionSpaceDiagramPoint (curry (originalCospanPrism ≫ f)) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_left, cospanCylinderFamily, uncurry_curry, uncurry_natural_left,
    uncurry_curry, associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange_assoc]
  rw [← uncurry_eq, uncurry_diagramPoint, uncurry_diagramPoint, uncurry_natural_left, uncurry_curry]
  simp only [CartesianMonoidalCategory.whiskerRight_fst_assoc]
  rfl

private theorem functionSpaceVertex_arrowVertex {C : SSet.{u}} (f : I.{u} ⟶ C) :
    functionSpaceVertexEquiv I C f = arrowVertex f := by
  have h := congrArg SSet.yonedaEquiv (congrArg curry (uncurry_diagramPoint f))
  simpa only [curry_uncurry, Equiv.apply_symm_apply, arrowVertex] using h

private theorem cospanCylinderFamily_vertex {C : SSet.{u}} (f : I.{u} ⟶ C) :
    (cospanCylinderFamily C).app (op ⦋0⦌) (arrowVertex f) = arrowVertex (curry (originalCospanPrism ≫ f)) := by
  have h := congrArg SSet.yonedaEquiv (cospanCylinderFamily_at f)
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, functionSpaceVertex_arrowVertex] using h

private theorem evaluated_diagramCylinder_arrow {B C : SSet.{u}} {f g : B ⟶ C}
    (J : B ⊗ I.{u} ⟶ C) (h₀ : SSet.ι₀ ≫ J = f) (h₁ : SSet.ι₁ ≫ J = g) :
    (ArrowHomotopyComparison.comparison ((ihom B).obj C)).obj
        (SSet.HomotopyCategory.mk (arrowVertex (curry J))) =
      Arrow.mk (diagramCylinderHom J h₀ h₁) := by
  rw [ArrowHomotopyComparison.comparison_obj_mk, diagramCylinderHom]
  apply ArrowHomotopyComparison.arrow_mk_homMk_eq_of_edge_eq
  rw [ArrowHomotopyComparison.evaluatedEdge_edge_uncurry]
  change SSet.yonedaEquiv (edgeOfArrowVertex (arrowVertex (curry J))) = SSet.yonedaEquiv (curry J)
  rw [edgeOfArrowVertex_arrowVertex]

private instance smallOriginalCospan : FunctorToTypes.Small.{u} K.{u + 1} := by
  intro d
  let : Finite ((Δ[2] : SSet.{u + 1}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  exact small_of_injective (f := (horn 2 (2 : Fin 3)).ι.app d) Subtype.val_injective

private def liftedCospanArrow :
    ((ihom I.{u + 1}).obj spaces.{u}).HomotopyCategory ⥤ Arrow KanHomotopyCategory.{u + 1} :=
  SSet.mapHomotopyCategory (cospanCylinderFamily spaces.{u}) ⋙
    ArrowHomotopyComparison.comparison ((ihom K.{u + 1}).obj spaces.{u}) ⋙
    (liftedLimitFunctor K.{u + 1}).mapArrow

private theorem liftedCospanArrow_obj {f b₀ b₁ : _} (h₀ : SSet.ι₀ ≫ originalCospanPrism.{u + 1} ≫ f = b₀)
    (h₁ : SSet.ι₁ ≫ originalCospanPrism.{u + 1} ≫ f = b₁) :
    liftedCospanArrow.obj (SSet.HomotopyCategory.mk (arrowVertex f)) =
      Arrow.mk ((liftedLimitFunctor K.{u + 1}).map
        (diagramCylinderHom (originalCospanPrism ≫ f) h₀ h₁)) := by
  change (liftedLimitFunctor K.{u + 1}).mapArrow.obj
    ((ArrowHomotopyComparison.comparison _).obj
      (SSet.HomotopyCategory.mk ((cospanCylinderFamily spaces.{u}).app _ (arrowVertex f)))) = _
  rw [cospanCylinderFamily_vertex, evaluated_diagramCylinder_arrow _ h₀ h₁]
  rfl

private theorem diagonalCurry_evaluation {B C : SSet.{u}} (a : Δ[0] ⟶ B)
    {d : I.{u} ⟶ C} {J : B ⊗ I.{u} ⟶ C} (h : (a ▷ I) ≫ J = snd Δ[0] I ≫ d) :
    curry J ≫ diagramEvaluation a C = d := by
  rw [diagramEvaluation, ← Category.assoc, curry_pre_app, h,
    comp_pointCotensorNatIso_hom_app, uncurry_curry, CartesianMonoidalCategory.lift_snd_assoc,
    Category.id_comp]

private theorem evaluated_diagramCylinder_point {B C : SSet.{u}} (a : Δ[0] ⟶ B)
    {d : I.{u} ⟶ C} {J : B ⊗ I.{u} ⟶ C} (h : (a ▷ I) ≫ J = snd Δ[0] I ≫ d)
    {f g : B ⟶ C} (h₀ : SSet.ι₀ ≫ J = f) (h₁ : SSet.ι₁ ≫ J = g) :
    Arrow.mk ((SSet.mapHomotopyCategory (diagramEvaluation a C)).map (diagramCylinderHom J h₀ h₁)) =
      Arrow.mk (SSet.HomotopyCategory.homMk (originalTypedEdge d)) := by
  rw [diagramCylinderHom, SSet.mapHomotopyCategory_map_homMk]
  apply ArrowHomotopyComparison.arrow_mk_homMk_eq_of_edge_eq
  change (diagramEvaluation a C).app (op ⦋1⦌) (SSet.yonedaEquiv (curry J)) = SSet.yonedaEquiv d
  rw [← SSet.yonedaEquiv_comp, diagonalCurry_evaluation a h]

private def limitingConeFromLimit (q : simplicialLeftCone K.{u + 1} ⟶ spaces.{u})
    (h : IsLimitDiagram q) : LimitingConeDiagrams K.{u + 1} :=
  ⟨diagramHomotopyObject q, by
    let e := functionSpaceVertexEquiv (simplicialLeftCone K.{u + 1}) spaces.{u}
    change IsLimitDiagram (e.symm (e q))
    exact (e.symm_apply_apply q).symm ▸ h⟩

/-- Interpret the original edge as an arrow of the Kan homotopy category. -/
def transportedArrow (d : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) : Arrow KanHomotopyCategory.{u + 1} :=
  Arrow.mk (liftedSpacesTransport.{u}.map (SSet.HomotopyCategory.homMk (originalTypedEdge d)))

private def mappedArrowIso {A B : Type*} [Category* A] [Category* B] (L : A ⥤ B)
    {x y x' y' : A} {f : x ⟶ y} {g : x' ⟶ y'} (e : Arrow.mk f ≅ Arrow.mk g) :
    Arrow.mk (L.map f) ≅ Arrow.mk (L.map g) :=
  L.mapArrow.mapIso e

private theorem liftedCospanArrow_iso_diagonal {f d : I.{u + 1} ⟶ spaces.{u}}
    {F : I.{u + 1} ⟶ (ihom I).obj spaces.{u}} (h : IsDiagonal f d F) :
    Nonempty (liftedCospanArrow.{u}.obj (SSet.HomotopyCategory.mk (arrowVertex f)) ≅ transportedArrow d) := by
  obtain ⟨J, h0, h1, hBase, hApex, hConst⟩ := exists_diagonalConeCylinder h
  let i : K.{u + 1} ⟶ CK.{u + 1} := simplicialLeftConeDiagram.app K.{u + 1}
  let a : (Δ[0] : SSet.{u + 1}) ⟶ CK.{u + 1} := simplicialLeftConePoint.app K.{u + 1}
  let q0 := (SSet.const (endpoint f 0) : CK.{u + 1} ⟶ spaces.{u})
  let q1 : CK.{u + 1} ⟶ spaces.{u} := arrowCoherentSquare F
  let c0 := limitingConeFromLimit q0 hConst
  let c1 := limitingConeFromLimit q1 h.1
  let k : c0 ⟶ c1 := ObjectProperty.homMk (diagramCylinderHom J h0 h1)
  let L := liftedLimitFunctor K.{u + 1}
  let B := limitingConeBaseDiagramFunctor K.{u + 1}
  have h₀ : SSet.ι₀ ≫ originalCospanPrism.{u + 1} ≫ f = i ≫ q0 :=
    (congrArg (SSet.ι₀ ≫ ·) hBase.symm).trans
      ((SSet.ι₀_comp_assoc i J).trans (congrArg (i ≫ ·) h0))
  have h₁ : SSet.ι₁ ≫ originalCospanPrism.{u + 1} ≫ f = i ≫ q1 :=
    (congrArg (SSet.ι₁ ≫ ·) hBase.symm).trans
      ((SSet.ι₁_comp_assoc i J).trans (congrArg (i ≫ ·) h1))
  let b := diagramCylinderHom (originalCospanPrism ≫ f) h₀ h₁
  let e0 : B.obj c0 ≅ diagramHomotopyObject (i ≫ q0) := eqToIso (diagramHomotopyObject_restriction i q0)
  let e1 : B.obj c1 ≅ diagramHomotopyObject (i ≫ q1) := eqToIso (diagramHomotopyObject_restriction i q1)
  have hRes : B.map k = e0.hom ≫ b ≫ e1.inv := by
    change (SSet.mapHomotopyCategory ((pre i).app spaces)).map (diagramCylinderHom J h0 h1) = _
    rw [diagramCylinderHom_restriction i J h0 h1 (rfl : i ≫ q0 = _) (rfl : i ≫ q1 = _)]
    exact congrArg (fun m ↦ e0.hom ≫ m ≫ e1.inv) (diagramCylinderHom_congr hBase _ _ _ _)
  let baseIso : Arrow.mk (B.map k) ≅ Arrow.mk b := Arrow.isoMk e0 e1 (by
    change e0.hom ≫ b = B.map k ≫ e1.hom
    rw [hRes]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
  let t := liftedLimitFunctorOnConesIso K.{u + 1}
  let apexIso : Arrow.mk (L.map (B.map k)) ≅ Arrow.mk ((limitingApexSpaceFunctor K.{u + 1}).map k) :=
    Arrow.isoMk (t.app c0) (t.app c1) (t.hom.naturality k).symm
  have apexEq : Arrow.mk ((limitingApexSpaceFunctor K.{u + 1}).map k) = transportedArrow d := by
    exact congrArg (Functor.mapArrow liftedSpacesTransport.{u}).obj
      (evaluated_diagramCylinder_point a hApex h0 h1)
  let modelIso : liftedCospanArrow.{u}.obj (SSet.HomotopyCategory.mk (arrowVertex f)) ≅
      Arrow.mk (L.map b) := eqToIso (liftedCospanArrow_obj h₀ h₁)
  let liftedBaseIso := mappedArrowIso L (f := b) (g := B.map k) baseIso.symm
  refine ⟨modelIso ≪≫ liftedBaseIso ≪≫ apexIso ≪≫ ?_⟩
  exact eqToIso apexEq

private theorem isIso_arrowHomotopy_of_comparison {C : SSet.{u}} [C.Quasicategory]
    {x y : ((ihom I.{u}).obj C) _⦋0⦌} (e : ((ihom I).obj C).Edge x y)
    [IsIso ((ArrowHomotopyComparison.comparison C).map (SSet.HomotopyCategory.homMk e))] :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  let E := ArrowHomotopyComparison.comparison C
  let f := SSet.yonedaEquiv.symm e.edge
  have hπ (i : Fin 2) : IsIso (SSet.HomotopyCategory.homMk (e.map (arrowEndpoint C i))) := by
    fin_cases i
    · have h := Functor.map_isIso Arrow.leftFunc (E.map (SSet.HomotopyCategory.homMk e))
      change IsIso ((E.map (SSet.HomotopyCategory.homMk e)).left) at h
      rwa [ArrowHomotopyComparison.comparison_map_left, mapHomotopyCategory_map_homMk] at h
    · have h := Functor.map_isIso Arrow.rightFunc (E.map (SSet.HomotopyCategory.homMk e))
      change IsIso ((E.map (SSet.HomotopyCategory.homMk e)).right) at h
      rwa [ArrowHomotopyComparison.comparison_map_right, mapHomotopyCategory_map_homMk] at h
  have hEnd (i : Fin 2) : IsEquivalenceEdge (f ≫ arrowEndpoint C i) := by
    refine isIso_homMk_of_edge_eq (e.map (arrowEndpoint C i)) _ ?_ (hπ i)
    rw [SSet.Edge.map_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact isIso_homMk_of_edge_eq (SSet.Edge.mk' (SSet.yonedaEquiv f)) e
    (Equiv.apply_symm_apply _ _) (isEquivalenceEdge_of_arrowEndpoints f (hEnd 0) (hEnd 1))

/-- An isomorphism of the original represented arrows induces an isomorphism
of the supplied diagonal arrows after mapping to the Kan homotopy category. -/
theorem transportedDiagonals_iso {f f' d d' : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    {F F' : (Δ[1] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj spaces.{u}}
    (h : IsDiagonal f d F) (h' : IsDiagonal f' d' F')
    (e : Arrow.mk (SSet.HomotopyCategory.homMk (originalTypedEdge f)) ≅
      Arrow.mk (SSet.HomotopyCategory.homMk (originalTypedEdge f'))) :
    Nonempty (transportedArrow d ≅ transportedArrow d') := by
  let E := ArrowHomotopyComparison.comparison spaces.{u}
  let e0 := eqToIso (arrowComparison_obj_original f)
  let e1 := eqToIso (arrowComparison_obj_original f')
  let eF := e0 ≪≫ e ≪≫ e1.symm
  obtain ⟨a, ha⟩ := ArrowHomotopyComparison.exists_edge_of_comparison_hom eF.hom
  let : IsIso (E.map (SSet.HomotopyCategory.homMk a)) := ha.symm ▸ (inferInstance : IsIso eF.hom)
  let : IsIso (SSet.HomotopyCategory.homMk a) := isIso_arrowHomotopy_of_comparison a
  obtain ⟨j⟩ := liftedCospanArrow_iso_diagonal h
  obtain ⟨j'⟩ := liftedCospanArrow_iso_diagonal h'
  exact ⟨j.symm ≪≫ liftedCospanArrow.mapIso (asIso (SSet.HomotopyCategory.homMk a)) ≪≫ j'⟩

end

end HigherToposTheory.PullbackStableSaturation.DiagonalTransport

namespace HigherToposTheory.PullbackStableSaturation.KanDiagonals

noncomputable section

private theorem mapComponents_homotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (h : SSet.Homotopy f g) :
    mapπ₀ f = mapπ₀ g := by
  funext c
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  simp only [mapπ₀_mk]
  let a : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let e : (Δ[1] : SSet.{u}) ⟶ Y :=
    CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) ≫ h.h
  have end₀ : stdSimplex.δ (1 : Fin 2) ≫ e = a ≫ f := by
    have he : stdSimplex.δ (1 : Fin 2) ≫ CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) =
        a ≫ (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [a, SSet.ι₀, stdSimplex.δ_one_eq_const]
    dsimp only [e]
    rw [← Category.assoc, he, Category.assoc, h.h₀]
  have end₁ : stdSimplex.δ (0 : Fin 2) ≫ e = a ≫ g := by
    have he : stdSimplex.δ (0 : Fin 2) ≫ CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) =
        a ≫ (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [a, SSet.ι₁, stdSimplex.δ_zero_eq_const]
    dsimp only [e]
    rw [← Category.assoc, he, Category.assoc, h.h₁]
  have b := π₀.sound (SSet.Edge.mk' (SSet.yonedaEquiv e))
  change π₀.mk (Y.δ 1 (SSet.yonedaEquiv e)) = π₀.mk (Y.δ 0 (SSet.yonedaEquiv e)) at b
  simpa only [← stdSimplex.yonedaEquiv_δ_comp, end₀, end₁, SSet.yonedaEquiv_comp, a, SSet.yonedaEquiv_const] using b

/-- Components descend to the Kan homotopy category. -/
@[expose] def kanComponents : KanHomotopyCategory.{u} ⥤ Type u where
  obj X := π₀ X.obj
  map f := Quot.liftOn f (fun g ↦ ↾(mapπ₀ g)) (fun _ _ h ↦ by
    obtain ⟨h⟩ := h
    exact congrArg TypeCat.ofHom (mapComponents_homotopy h))
  map_id X := by
    apply ConcreteCategory.hom_ext
    exact mapπ₀_id_apply
  map_comp f g := by
    induction f using Quot.inductionOn with
    | _ f =>
      induction g using Quot.inductionOn with
      | _ g =>
        apply ConcreteCategory.hom_ext
        exact mapπ₀_comp_apply f g

@[simp] theorem kanComponents_classOf {X Y : KanHomotopyCategory.{u}} (f : X.obj ⟶ Y.obj) :
    kanComponents.map (KanHomotopyCategory.classOf f) = ↾(mapπ₀ f) := rfl

theorem surjective_kanComponents_of_arrowIso {X Y : Arrow KanHomotopyCategory.{u}} (e : X ≅ Y) :
    Function.Surjective (kanComponents.map X.hom) ↔ Function.Surjective (kanComponents.map Y.hom) := by
  have imp {X Y : Arrow KanHomotopyCategory.{u}} (e : X ≅ Y)
      (h : Function.Surjective (kanComponents.map X.hom)) :
      Function.Surjective (kanComponents.map Y.hom) := by
    have eL : IsIso (kanComponents.map e.hom.left) := inferInstance
    have eR : IsIso (kanComponents.map e.hom.right) := inferInstance
    have w := congrArg kanComponents.map e.hom.w
    rw [Functor.map_comp, Functor.map_comp] at w
    have hR := (isIso_iff_bijective (kanComponents.map e.hom.right)).1 eR
    intro y
    obtain ⟨x, hx⟩ := hR.2 y
    obtain ⟨v, hv⟩ := h x
    refine ⟨kanComponents.map e.hom.left v, ?_⟩
    have hw := ConcreteCategory.congr_hom w v
    exact hw.trans (congrArg (kanComponents.map e.hom.right) hv) |>.trans hx
  exact ⟨imp e, imp e.symm⟩

end

end HigherToposTheory.PullbackStableSaturation.KanDiagonals
