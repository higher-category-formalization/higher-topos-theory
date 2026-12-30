module

import HigherToposTheory.Chapter6.GroupoidResolutionReflectivity
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import all HigherToposTheory.Chapter5.QuasicategoryAdjunction
import all HigherToposTheory.Chapter6.GroupoidResolutionMappings
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

/-!
# Examples for HTT Remark 6.1.4.4

* In the walking isomorphism (`coherentIso`), every simplicial resolution is its own
  generated groupoid resolution, all groupoid objects are effective, and
  `groupoidObjectProperty` is reflective by both the main equivalence and the
  effectiveness criterion. Every generated groupoid resolution of `U` has target
  homotopic to `U`, and satisfies HTT Lemmas 6.1.4.5 and 6.1.4.6.
* In the interval `Δ[1]`:
  - The edge `step` from the constant simplicial object at `0` to the constant
    simplicial object at `1` joins two groupoid objects (`IsGroupoidObject`) yet
    fails `IsLocalizationMorphism (groupoidObjectProperty Δ[1])`.
  - The corresponding edge `augStep` between the constant augmented resolutions at
    `0` and `1` joins two groupoid resolutions (`IsGroupoidResolution`) yet fails
    `ExhibitsGroupoidResolution`.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.Examples.GroupoidResolutionReflectivity

open HigherToposTheory.GroupoidResolution HigherToposTheory.GroupoidResolutionReflectivity

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### The walking isomorphism (positive witnesses) -/

section WalkingIso

private abbrev C := coherentIso.{0}

private theorem limitOfCone {K : SSet.{0}} (q : simplicialLeftCone K ⟶ C) :
    IsLimitDiagram q := by
  let p := SSet.opFunctor.map (terminal.from C)
  have hp : trivialKanFibrations p := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact (rlp_monomorphisms_op_iff (terminal.from C)).2 coherentIso.rlp_terminal_from
  have hTerm : IsTerminal (SSet.opFunctor.obj (⊤_ SSet.{0})) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ SSet.opEquivalence.counitIso.inv.app X ≫ SSet.opFunctor.map
        (terminal.from (SSet.opEquivalence.inverse.obj X)))
      (fun X m ↦ by
        apply SSet.opEquivalence.inverse.map_injective
        exact (terminalIsTerminal.ofIso (SSet.opEquivalence.unitIso.app (⊤_ SSet.{0}))).hom_ext _ _)
  apply (isLimitDiagram_iff_isColimitDiagram_opposite q).2
  exact (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hTerm p _).1
    (isRelativeColimitDiagram_of_trivialKanFibrations hp _)

private theorem colimitOfCone {K : SSet.{0}} (q : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ C) :
    IsColimitDiagram q :=
  (isRelativeColimitDiagram_terminal_iff q).1
    (isRelativeColimitDiagram_of_trivialKanFibrations
      (show trivialKanFibrations (terminal.from C) by
        rw [trivialKanFibrations_eq_rlp_monomorphisms]
        exact coherentIso.rlp_terminal_from) q)

private theorem extend {X Y : SSet.{0}} (i : X ⟶ Y) [Mono i] (a : X ⟶ C) :
    ∃ c : Y ⟶ C, i ≫ c = a := by
  let h : CommSq a i (terminal.from C) (terminal.from Y) := ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((coherentIso.rlp_terminal_from i inferInstance).sq_hasLift h).exists_lift
  exact ⟨l.l, l.fac_left⟩

private theorem realizations : HasSimplicialRealizations C := by
  intro U
  let i := simplicialObjectAugmentationInclusion.{0}
  let : Mono i := by
    change Mono simplicialObjectAugmentationInclusion.{0}
    rw [← simplicialObjectAugmentationIso_inl]
    have : Mono (simplicialJoinInl (simplexCategoryNerve.{0}).op (Δ[0] : SSet.{0})) :=
      mono_inl _ _
    exact mono_comp _ _
  obtain ⟨V, hV⟩ := extend i U
  exact ⟨V, (AugmentedSimplicialObjectIn.forget_eq V).trans hV,
    colimitOfCone (augmentedSimplicialObjectConeEquiv C V)⟩

private theorem zeroLimits : HasZeroTruncationLimits C := by
  intro x D
  let i := simplicialJoinInr (Δ[0] : SSet.{0})
    (PointwiseKanExtension.rightCommaLink (truncatedAugmentedSimplexProperty 0) x)
  let : Mono i := mono_inr _ _
  obtain ⟨c, hc⟩ := extend i D
  exact ⟨c, hc, limitOfCone c⟩

/-- Every simplicial object of the walking isomorphism is a groupoid object. -/
private theorem isGroupoidObject_all (U : SimplicialObjectIn C) : IsGroupoidObject U := by
  obtain ⟨W, hW⟩ := realizations U
  rw [← hW.1]
  exact ((isCechNerve_iff W).1 (fun _ ↦ limitOfCone _)).1

private theorem effective_all (U : SimplicialObjectIn C) (_ : IsGroupoidObject U) :
    IsEffectiveGroupoid U := by
  obtain ⟨W, hW⟩ := realizations U
  exact ⟨W, hW, fun _ ↦ limitOfCone _⟩

private theorem endpointDiagram_const (U : AugmentedSimplicialObjectIn C) (i : Fin 2) :
    endpointDiagram (SSet.const (functionSpaceVertexEquiv augmentedSimplicialObjectIndex C U) :
      (Δ[1] : SSet.{0}) ⟶ augmentedSimplicialObjectCategory C) i = U := by
  unfold endpointDiagram
  rw [SSet.comp_const, SSet.yonedaEquiv_const, Equiv.symm_apply_apply]

/-- The constant edge at a resolution exhibits it as its own generated groupoid
resolution. -/
private theorem exhibits_const (U : AugmentedSimplicialObjectIn C) (hU : IsResolution U) :
    ExhibitsGroupoidResolution (SSet.const (functionSpaceVertexEquiv augmentedSimplicialObjectIndex C U) :
      (Δ[1] : SSet.{0}) ⟶ augmentedSimplicialObjectCategory C) := by
  refine ⟨?_, ?_, fun W _ ↦ isIso_precomposition_const _ _⟩
  · rw [endpointDiagram_const]
    exact hU
  · rw [endpointDiagram_const]
    exact ⟨hU, isGroupoidObject_all _⟩

/-- Clause (a) of HTT Remark 6.1.4.4 holds in the walking isomorphism, so by the main
equivalence (clause (b)) `Gpd(C)` is reflective; reflectivity also follows directly
from effectiveness (`isReflectiveSubcategory_groupoidObjectProperty_of_effective`). -/
example : GeneratesGroupoidResolutions C ∧ IsReflectiveSubcategory (groupoidObjectProperty C) := by
  have h : GeneratesGroupoidResolutions C := fun U hU ↦
    ⟨_, endpointDiagram_const U 1, exhibits_const U hU⟩
  exact ⟨h, isReflectiveSubcategory_groupoidObjectProperty_of_effective
    realizations zeroLimits effective_all⟩

/-- Uniqueness: every generated groupoid resolution of a resolution `U` of the walking
isomorphism has target homotopic to `U`. -/
example (U : AugmentedSimplicialObjectIn C) (hU : IsResolution U)
    (f : (Δ[1] : SSet.{0}) ⟶ augmentedSimplicialObjectCategory C)
    (hf₁ : endpointDiagram f 1 = U) (hf : ExhibitsGroupoidResolution f) :
    AreHomotopic (endpointDiagram f 0) U := by
  have h := areHomotopic_target_of_exhibitsGroupoidResolution hf (exhibits_const U hU)
    (hf₁.trans (endpointDiagram_const U 1).symm)
  rw [endpointDiagram_const] at h
  exact h

/-- Compatibility with HTT Lemmas 6.1.4.5 and 6.1.4.6 on a concrete resolution. -/
example : ∃ f : (Δ[1] : SSet.{0}) ⟶ augmentedSimplicialObjectCategory C,
    endpointDiagram f 1 = (SSet.const coherentIso.x₀.{0} : AugmentedSimplicialObjectIn C) ∧
      ExhibitsGroupoidResolution f ∧
      IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
        (componentAt f augmentedEmptyVertex)))) ∧
      IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
        (componentAt f (augmentedSimplexVertex 0))))) := by
  have hRefl := isReflectiveSubcategory_groupoidObjectProperty_of_effective
    realizations zeroLimits effective_all
  have hRes : IsResolution (SSet.const coherentIso.x₀.{0} : AugmentedSimplicialObjectIn C) :=
    colimitOfCone _
  obtain ⟨f, hf₁, hf, -, h₁, h₂⟩ := exists_exhibitsGroupoidResolution_with_lemmas
    realizations zeroLimits hRefl hRes
  exact ⟨f, hf₁, hf, h₁, h₂⟩

end WalkingIso

/-! ### Morphisms between groupoid objects/resolutions failing localization (negative witnesses) -/

section Interval

private abbrev I := (Δ[1] : SSet.{0})
private abbrev K := (simplexCategoryNerve.{0}).op
private abbrev B := augmentedSimplicialObjectIndex.{0}

private def zero : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private def one : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private theorem zero_ne_one : zero ≠ one := by
  intro h
  have h' := congrArg stdSimplex.obj₀Equiv h
  simp only [zero, one, Equiv.apply_symm_apply] at h'
  exact absurd h' (by decide)

private theorem δ_eq (i : Fin 2) :
    (stdSimplex.δ i : (Δ[0] : SSet.{0}) ⟶ I) = SSet.const (stdSimplex.obj₀Equiv.symm i.rev) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply stdSimplex.obj₀Equiv.injective
  fin_cases i <;> rfl

/-- An endomorphism of the interval cannot go from `1` back to `0`. -/
private theorem not_backwards (E : I ⟶ I) (h₁ : stdSimplex.δ (1 : Fin 2) ≫ E = SSet.const one)
    (h₀ : stdSimplex.δ (0 : Fin 2) ≫ E = SSet.const zero) : False := by
  rcases IntervalCorrespondence.intervalEdge_eq_id_or_const E with rfl | ⟨i, rfl⟩
  · rw [Category.comp_id, δ_eq] at h₁
    have h' := congrArg SSet.yonedaEquiv h₁
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
    exact zero_ne_one h'
  · rw [SSet.comp_const] at h₁ h₀
    have h' := congrArg SSet.yonedaEquiv (h₀.symm.trans h₁)
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
    exact zero_ne_one h'

private theorem uncurry_vertex {A B : SSet.{0}} (g : A ⟶ B) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B g)) = fst _ _ ≫ g := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using uncurry_functionSpaceDiagramPoint g Δ[0]

/-- The edge of `Fun(N(Δ)ᵒᵖ, Δ[1])` from the constant object at `0` to the constant
object at `1`. -/
private def step : I ⟶ simplicialObjectCategory I := curry (snd K I)

private theorem step_endpoint (i : Fin 2) :
    stdSimplex.δ i ≫ step = SSet.yonedaEquiv.symm
      (functionSpaceVertexEquiv K I (SSet.const (stdSimplex.obj₀Equiv.symm i.rev))) := by
  apply uncurry_injective
  rw [uncurry_vertex, uncurry_natural_left, step, uncurry_curry, whiskerLeft_snd, δ_eq,
    SSet.comp_const, SSet.comp_const]

private def stepEdge : (simplicialObjectCategory I).Edge
    (functionSpaceVertexEquiv K I (SSet.const zero))
    (functionSpaceVertexEquiv K I (SSet.const one)) :=
  SSet.Edge.mk (SSet.yonedaEquiv step)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, step_endpoint, Equiv.apply_symm_apply]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, step_endpoint, Equiv.apply_symm_apply]; rfl)

/-- There is no edge back from the constant object at `1` to the constant object at `0`:
evaluating it at a vertex of `N(Δ)ᵒᵖ` would give an edge from `1` to `0` in `Δ[1]`. -/
private theorem no_edge_back (d : (simplicialObjectCategory I).Edge
    (functionSpaceVertexEquiv K I (SSet.const one))
    (functionSpaceVertexEquiv K I (SSet.const zero))) : False := by
  let v : K _⦋0⦌ := SSet.yonedaEquiv (SimplicialObjectIn.degree (𝟙 K) 0)
  let D := SSet.yonedaEquiv.symm d.edge
  have hev (a : I _⦋0⦌) : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K I (SSet.const a)) ≫
      PointwiseIsomorphisms.evaluation K I v = SSet.const a := by
    rw [PointwiseIsomorphisms.evaluation, ← Category.assoc, comp_lift, SSet.comp_const,
      Category.comp_id]
    have he : lift (SSet.const v) (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K I (SSet.const a))) ≫
        (ihom.ev K).app I = lift (SSet.const v) (𝟙 (Δ[0] : SSet.{0})) ≫
          uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K I (SSet.const a))) := by
      rw [uncurry_eq, ← Category.assoc, lift_whiskerLeft, Category.id_comp]
    rw [he, uncurry_vertex, ← Category.assoc, lift_fst, SSet.comp_const]
  apply not_backwards (D ≫ PointwiseIsomorphisms.evaluation K I v)
  · rw [← Category.assoc, d.δ_one_yonedaEquiv_symm, hev]
  · rw [← Category.assoc, d.δ_zero_yonedaEquiv_symm, hev]

private theorem not_isIso_precomposition_step :
    ¬ IsIso (precomposition step (functionSpaceVertexEquiv K I (SSet.const zero))) := by
  intro hU
  have hs : SSet.yonedaEquiv.symm stepEdge.edge = step := Equiv.symm_apply_apply _ _
  rw [← hs] at hU
  obtain ⟨g, -⟩ := (GroupoidResolutionReflectivity.bijective_homMk_comp_of_isIso_precomposition
    stepEdge _ hU).2 (𝟙 _)
  obtain ⟨d, -⟩ := exists_edge_of_homotopyCategory_hom g
  exact no_edge_back d

/-- Negative witness 1 (simplicial level): the constant simplicial objects of `Δ[1]` at `0`
and `1` are groupoid objects, yet the edge `step` between them is not a
`Gpd(Δ[1])`-localization (HTT 5.2.7.6). -/
example : IsGroupoidObject (SSet.const zero : SimplicialObjectIn I) ∧
    IsGroupoidObject (SSet.const one : SimplicialObjectIn I) ∧
    ¬ IsLocalizationMorphism (groupoidObjectProperty I) step := by
  refine ⟨isGroupoidObject_const _, isGroupoidObject_const _, fun h ↦ ?_⟩
  exact not_isIso_precomposition_step
    (((isLocalizationMorphism_groupoidObjectProperty_iff step).1 h).2 _
      (isGroupoidObject_const zero))

/-- The edge of `Fun(N(Δ₊)ᵒᵖ, Δ[1])` from the constant augmented object at `0` to the
constant augmented object at `1`. -/
private def augStep : I ⟶ augmentedSimplicialObjectCategory I := curry (snd B I)

private theorem augStep_forget : augStep ≫ forgetMap I = step := by
  apply uncurry_injective
  rw [augStep, step, forgetMap, uncurry_pre_app, uncurry_curry, uncurry_curry,
    whiskerRight_snd]

private theorem augStep_endpoint (i : Fin 2) :
    endpointDiagram augStep i = (SSet.const (stdSimplex.obj₀Equiv.symm i.rev) :
      AugmentedSimplicialObjectIn I) := by
  unfold endpointDiagram
  apply (functionSpaceVertexEquiv B I).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_vertex, uncurry_natural_left, augStep, uncurry_curry, whiskerLeft_snd, δ_eq,
    SSet.comp_const, SSet.comp_const]

private theorem isIso_homMk_const_edge {J : SSet.{0}} (x : I _⦋0⦌) (e : J _⦋1⦌) :
    IsIso (SSet.HomotopyCategory.homMk
      (SSet.Edge.mk' ((SSet.const x : J ⟶ I).app (op ⦋1⦌) e))) := by
  have hMap : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
    ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  have hDeg : (SSet.const x : J ⟶ I).app (op ⦋1⦌) e = I.σ 0 x := by
    change I.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = I.map (SimplexCategory.σ 0).op x
    rw [hMap]
  have hAux : ∀ {y z : I _⦋0⦌} (hy : y = x) (hz : z = x) (ed : SSet.Edge y z),
      ed.edge = I.σ 0 x → IsIso (SSet.HomotopyCategory.homMk ed) := by
    intro y z hy hz ed hed
    subst hy; subst hz
    have hEq : ed = SSet.Edge.id z := SSet.Edge.ext hed
    rw [hEq, SSet.HomotopyCategory.homMk_id]
    infer_instance
  refine hAux ?_ ?_ _ hDeg
  · rw [hDeg]; exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ (X := I) (i := 0)) x
  · rw [hDeg]; exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self (X := I) (i := 0)) x

private theorem isGroupoidResolution_const (x : I _⦋0⦌) :
    IsGroupoidResolution (SSet.const x : AugmentedSimplicialObjectIn I) := by
  refine ⟨?_, ?_⟩
  · unfold IsResolution
    have hInit : IsInitial (op (AsSmall.up.obj ⦋0⦌) : (AsSmall.{0} SimplexCategory)ᵒᵖ) :=
      IsInitial.ofUniqueHom
        (fun y ↦ (AsSmall.up.map (SimplexCategory.isTerminalZero.from (AsSmall.down.obj y.unop))).op)
        (fun y _ ↦ by
          apply Quiver.Hom.unop_inj
          exact congrArg AsSmall.up.map (SimplexCategory.isTerminalZero.hom_ext _ _))
    have hWC : IsWeaklyContractible K := by
      have hIso : K ≅ nerve (AsSmall.{0} SimplexCategory)ᵒᵖ :=
        (nerveOpIso (AsSmall.{0} SimplexCategory)).symm
      exact (isWeaklyContractible_iff_of_iso hIso).2 (isWeaklyContractible_nerve_of_isInitial hInit)
    rw [augmentedSimplicialObjectConeEquiv_apply, SSet.comp_const]
    exact (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible hWC
      (SSet.const x) (fun e ↦ isIso_homMk_const_edge x e)
      (SSet.const x) (SSet.comp_const _ _)).2
      (fun e ↦ isIso_homMk_const_edge x e)
  · rw [AugmentedSimplicialObjectIn.forget_eq, SSet.comp_const]
    exact isGroupoidObject_const x

/-- Negative witness 2 (augmented resolution level): both endpoints of `augStep` are
groupoid resolutions in `Δ[1]`, yet `augStep` fails `ExhibitsGroupoidResolution`. -/
example : IsGroupoidResolution (endpointDiagram augStep 1) ∧
    IsGroupoidResolution (endpointDiagram augStep 0) ∧
    ¬ ExhibitsGroupoidResolution augStep := by
  refine ⟨by rw [augStep_endpoint]; exact isGroupoidResolution_const _,
    by rw [augStep_endpoint]; exact isGroupoidResolution_const _, fun h ↦ ?_⟩
  have hRes (i : Fin 2) : IsResolution (endpointDiagram augStep i) := by
    fin_cases i
    · exact h.target.1
    · exact h.source
  have hIso := (isIso_precomposition_iff_forgetMap augStep hRes (SSet.const zero)).1
    (h.universal (SSet.const zero) (isGroupoidResolution_const zero))
  rw [augStep_forget, AugmentedSimplicialObjectIn.forget_eq, SSet.comp_const] at hIso
  exact not_isIso_precomposition_step hIso

end Interval

end

end HigherToposTheory.Examples.GroupoidResolutionReflectivity
