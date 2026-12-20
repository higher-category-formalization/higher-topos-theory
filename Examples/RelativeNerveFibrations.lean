module

import HigherToposTheory.Chapter3.RelativeNerveFibrations
import all HigherToposTheory.Chapter3.RelativeNerve
import LeanFormalizations.Quasicategories.CartesianCoherentSlicePath
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction

open CategoryTheory Limits Opposite SSet HigherToposTheory HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev I := WalkingIso.{0}
private abbrev V := coherentIso.{0}

private def relabel : I → (V ≅ V) := WalkingIso.rec (motive := fun _ ↦ V ≅ V)
  (Iso.refl V) coherentEndpointSwap

-- Transport along the forward base isomorphism exchanges the two fiber vertices.
private def F : I ⥤ SSet.{0} where
  obj _ := V
  map {a b} _ := (relabel a).inv ≫ (relabel b).hom
  map_id _ := Iso.inv_hom_id _
  map_comp _ _ := by simp

private abbrev G : I ⥤ SSet.{0} := (Functor.const I).obj (⊤_ SSet.{0})

private def η : F ⟶ G where
  app _ := terminal.from _
  naturality _ _ _ := terminalIsTerminal.hom_ext _ _

private theorem F_quasicategory (c : I) : (F.obj c).Quasicategory :=
  inferInstanceAs V.Quasicategory

private theorem G_quasicategory (c : I) : (G.obj c).Quasicategory :=
  (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩

private theorem η_fibration (c : I) : categoricalFibrations (η.app c) :=
  (quasicategory_iff_categoricalFibrations_terminal_from _).1 (F_quasicategory c)

private def sectionG : V ⟶ relativeNerve G where
  app _ := ↾fun s ↦ ⟨s, fun _ ↦ terminal.from _, fun _ ↦ terminalIsTerminal.hom_ext _ _⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro s
    exact Simplex.ext_value rfl (fun _ ↦ heq_of_eq (terminalIsTerminal.hom_ext _ _))

private abbrev a : (Δ[0] : SSet.{0}) ⟶ relativeNerve F :=
  coherentIso.sourceInclusion ≫ relativeNerveFiberInclusion F WalkingIso.zero

private abbrev baseEdge : (Δ[1] : SSet.{0}) ⟶ V := SSet.yonedaEquiv.symm coherentIso.hom.edge

private abbrev targetEdge : (Δ[1] : SSet.{0}) ⟶ relativeNerve G := baseEdge ≫ sectionG

set_option backward.isDefEq.respectTransparency false in
private theorem sourceEquation : a ≫ relativeNerveMap η = stdSimplex.δ (1 : Fin 2) ≫ targetEdge := by
  apply SSet.yonedaEquiv.injective
  refine Simplex.ext_value ?_ (fun _ ↦ heq_of_eq (terminalIsTerminal.hom_ext _ _))
  have h := (isPullback_relativeNerveFiber F WalkingIso.zero).w
  have hFiber : relativeNerveFiberInclusion F WalkingIso.zero ≫ relativeNerveProjection F =
      SSet.const (nerveEquiv.symm WalkingIso.zero) := h.trans (SSet.comp_const _ _)
  change (SSet.yonedaEquiv ((a ≫ relativeNerveMap η) ≫ relativeNerveProjection G)) =
    SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2) ≫ targetEdge) ≫ relativeNerveProjection G)
  have hp : sectionG ≫ relativeNerveProjection G = 𝟙 V := rfl
  have ha : a ≫ relativeNerveProjection F = SSet.const (nerveEquiv.symm WalkingIso.zero) := by
    change (coherentIso.sourceInclusion ≫ relativeNerveFiberInclusion F WalkingIso.zero) ≫ _ = _
    rw [Category.assoc, hFiber, SSet.comp_const]
  simp only [Category.assoc, relativeNerveMap_projection, hp, Category.comp_id]
  change SSet.yonedaEquiv (a ≫ relativeNerveProjection F) = _
  rw [ha, SSet.yonedaEquiv_const]
  change _ = SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ baseEdge)
  rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  apply nerveEquiv.injective
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem source_transport {l : (Δ[1] : SSet.{0}) ⟶ relativeNerve F}
    (h₀ : stdSimplex.δ (1 : Fin 2) ≫ l = a)
    (hp : l ≫ relativeNerveProjection F = baseEdge) :
    stdSimplex.δ (1 : Fin 2) ≫ edgeTargetValue l = SSet.const coherentIso.x₁ := by
  let z := SSet.yonedaEquiv l
  have hb : z.base = coherentIso.hom.edge := by
    rw [← projection_comp, hp]
    exact Equiv.apply_symm_apply _ _
  have h := congrArg SSet.yonedaEquiv h₀
  change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (Fin.last (0 + 1))) ≫ l) = _ at h
  rw [← previousFace_eq_δ 0, ← SSet.yonedaEquiv_naturality] at h
  change (z.restrict (previousFace 0)) =
    SSet.yonedaEquiv (coherentIso.sourceInclusion ≫ relativeNerveFiberInclusion F WalkingIso.zero) at h
  rw [SSet.yonedaEquiv_comp] at h
  have hx := congrArg (fun s : Simplex F 0 ↦
    (show (Δ[0] : SSet.{0}) ⟶ V from s.value (Fin.last 0))) h
  change (z.restrict (previousFace 0)).value (Fin.last 0) =
    (constantBaseSimplex F WalkingIso.zero ⦋0⦌ (SSet.yonedaEquiv coherentIso.sourceInclusion)).value
      (Fin.last 0) at hx
  rw [Simplex.previousFace_value, lastValue_constantBaseSimplex, Equiv.symm_apply_apply] at hx
  have hc := z.compatible (Fin.le_last ((Fin.last 0).castSucc))
  change stdSimplex.map (previousFace 0) ≫ edgeTargetValue l =
    z.value (Fin.last 0).castSucc ≫ F.map (z.base.map (homOfLE (Fin.le_last _))) at hc
  rw [hx, hb] at hc
  rw [previousFace_eq_δ] at hc
  exact hc.trans sourceInclusion_comp_coherentEndpointSwap

-- The lift starts at the prescribed vertex, lies over the actual forward
-- isomorphism, and starts in the target value at the transported vertex.
example : (SSet.yonedaEquiv baseEdge).obj 0 ≠ (SSet.yonedaEquiv baseEdge).obj 1 ∧
    ∃ l : (Δ[1] : SSet.{0}) ⟶ relativeNerve F,
      stdSimplex.δ (1 : Fin 2) ≫ l = a ∧ l ≫ relativeNerveMap η = targetEdge ∧
      l ≫ relativeNerveProjection F = baseEdge ∧
      Nonempty (Edge.mk' (SSet.yonedaEquiv l)).InvStruct ∧
      stdSimplex.δ (1 : Fin 2) ≫ edgeTargetValue l = SSet.const coherentIso.x₁ := by
  refine ⟨?_, ?_⟩
  · rw [Equiv.apply_symm_apply]
    exact fun h ↦ Bool.false_ne_true (congrArg WalkingIso.equivBool h)
  let : (relativeNerve G).Quasicategory := quasicategory_relativeNerve G_quasicategory
  have hfib := categoricalFibrations_relativeNerveMap η F_quasicategory G_quasicategory η_fibration
  have hTarget : Nonempty (Edge.mk' (SSet.yonedaEquiv targetEdge)).InvStruct := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ⟨(coherentIso.invStructHom.map sectionG).ofEq rfl⟩
  obtain ⟨l, h₀, hl, hInv⟩ :=
    ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 hfib).2
      a targetEdge sourceEquation hTarget
  have hp : l ≫ relativeNerveProjection F = baseEdge := by
    rw [← relativeNerveMap_projection η, ← Category.assoc, hl, Category.assoc]
    exact Category.comp_id _
  exact ⟨l, h₀, hl, hp, hInv, source_transport h₀ hp⟩
