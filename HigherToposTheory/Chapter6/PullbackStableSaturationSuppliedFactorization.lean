module

public import HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import all HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter2.LocallyCartesianFibrations
import all HigherToposTheory.Chapter6.PullbackStableArrowClasses
import all LeanFormalizations.Quasicategories.ArrowHomotopyComparison

/-!
# Factoring a supplied pullback through the localizing composite

A triangle with a given first edge and its localizing composite induces a
square from the first edge to the composite. Lifting the specified base
triangle compares the two supplied pullbacks over the identity of their
common base. This square yields an actual composition triangle whose
long face is the given pulled-back edge.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.PullbackStableSaturation

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def postcompositionChart : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app _ := ↾fun z ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ if stdSimplex.asOrderHom z.1 i = 0 then 0 else (stdSimplex.asOrderHom z.2 i).succ,
      by
        intro i j hij
        have h₁ := (stdSimplex.asOrderHom z.1).monotone hij
        have h₂ := (stdSimplex.asOrderHom z.2).monotone hij
        by_cases hi : stdSimplex.asOrderHom z.1 i = 0
        · simp [hi]
        · have hj : stdSimplex.asOrderHom z.1 j ≠ 0 := fun h ↦ hi (Fin.le_zero_iff.1 (h ▸ h₁))
          simpa only [hi, hj, ite_false, Fin.succ_le_succ_iff] using h₂⟩)
  naturality _ _ _ := rfl

private def postcompositionSquare {C : SSet.{u}} (t : (Δ[2] : SSet.{u}) ⟶ C) :
    (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C := curry (postcompositionChart ≫ t)

private theorem postcompositionSquare_row₀ {C : SSet.{u}} (t : (Δ[2] : SSet.{u}) ⟶ C) :
    arrowAt (postcompositionSquare t) (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.δ (2 : Fin 3) ≫ t := by
  rw [postcompositionSquare, arrowAt_curry, ite_eq_left rfl, ← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

private theorem postcompositionSquare_row₁ {C : SSet.{u}} (t : (Δ[2] : SSet.{u}) ⟶ C) :
    arrowAt (postcompositionSquare t) (stdSimplex.obj₀Equiv.symm 1) = stdSimplex.δ (1 : Fin 3) ≫ t := by
  rw [postcompositionSquare, arrowAt_curry, ite_eq_right (by decide), ← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

private theorem postcompositionSquare_target {C : SSet.{u}} (t : (Δ[2] : SSet.{u}) ⟶ C) :
    postcompositionSquare t ≫ arrowEndpoint C 1 = stdSimplex.δ (0 : Fin 3) ≫ t := by
  rw [postcompositionSquare, curry_arrowEndpoint, ← Category.assoc]
  congr 1

private theorem arrowFace_eq_of_row_eq {C : SSet.{u}}
    {A B : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C} {i j : Fin 2}
    (h : arrowAt A (stdSimplex.obj₀Equiv.symm i.rev) = arrowAt B (stdSimplex.obj₀Equiv.symm j.rev)) :
    stdSimplex.δ i ≫ A = stdSimplex.δ j ≫ B := by
  apply SSet.yonedaEquiv.injective
  apply (Function.LeftInverse.injective arrowVertex_edgeOfArrowVertex)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, yonedaEquiv_endpointFace, yonedaEquiv_endpointFace]
  exact h

private theorem exists_composite_over {C : SSet.{u}} [C.Quasicategory]
    (A B : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C) (t : (Δ[2] : SSet.{u}) ⟶ C)
    (hAB : stdSimplex.δ (0 : Fin 2) ≫ A = stdSimplex.δ (1 : Fin 2) ≫ B)
    (ht₂ : stdSimplex.δ (2 : Fin 3) ≫ t = A ≫ arrowEndpoint C 1)
    (ht₀ : stdSimplex.δ (0 : Fin 3) ≫ t = B ≫ arrowEndpoint C 1) :
    ∃ T : (Δ[2] : SSet.{u}) ⟶ (ihom Δ[1]).obj C, stdSimplex.δ (2 : Fin 3) ≫ T = A ∧
      stdSimplex.δ (0 : Fin 3) ≫ T = B ∧ T ≫ arrowEndpoint C 1 = t := by
  let a : (Λ[2, 1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := horn₂₁.isPushout.desc A B hAB
  let p := arrowEndpoint C 1
  have h₂ : horn₂₁.ι₀₁.{u} ≫ (horn 2 (1 : Fin 3)).ι = stdSimplex.δ (2 : Fin 3) := by simp
  have h₀ : horn₂₁.ι₁₂.{u} ≫ (horn 2 (1 : Fin 3)).ι = stdSimplex.δ (0 : Fin 3) := by simp
  have ha₂ : horn₂₁.ι₀₁ ≫ a = A := horn₂₁.isPushout.inl_desc ..
  have ha₀ : horn₂₁.ι₁₂ ≫ a = B := horn₂₁.isPushout.inr_desc ..
  have ha : a ≫ p = (horn 2 (1 : Fin 3)).ι ≫ t := by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, ha₂, ← Category.assoc, h₂]
      exact ht₂.symm
    · rw [← Category.assoc, ha₀, ← Category.assoc, h₀]
      exact ht₀.symm
  let sq : CommSq a (horn 2 (1 : Fin 3)).ι p t := ⟨ha⟩
  have hl : sq.HasLift := (innerAnodyneExtensions.horn_ι (by decide) (by decide) p
      ((innerFibration_iff p).1 arrowTarget_innerFibration)).sq_hasLift sq
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [← h₂, Category.assoc, sq.fac_left, ha₂]
  · rw [← h₀, Category.assoc, sq.fac_left, ha₀]

/-- The original pullback and the pullback of the localizing composite
over the same object admit a comparison square over its identity. -/
theorem exists_pullbackFactorComparison {C : SSet.{u}} [C.Quasicategory]
    (f a g : (Δ[1] : SSet.{u}) ⟶ C) (h : IsCompositeTriangle f a g)
    (F G : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C)
    (hf : arrowAt F (stdSimplex.obj₀Equiv.symm 1) = f)
    (hg : arrowAt G (stdSimplex.obj₀Equiv.symm 1) = g)
    (hG : IsLimitDiagram (arrowCoherentSquare G))
    (hBase : IsCompositeTriangle (F ≫ arrowEndpoint C 1) a (G ≫ arrowEndpoint C 1)) :
    ∃ A : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C,
      stdSimplex.δ (1 : Fin 2) ≫ A = stdSimplex.δ (1 : Fin 2) ≫ F ∧
      stdSimplex.δ (0 : Fin 2) ≫ A = stdSimplex.δ (1 : Fin 2) ≫ G ∧
      A ≫ arrowEndpoint C 1 = SSet.const (endpoint (G ≫ arrowEndpoint C 1) 0) := by
  obtain ⟨t, ht₂, ht₀, ht₁⟩ := h
  obtain ⟨b, hb₂, hb₀, hb₁⟩ := hBase
  let U := postcompositionSquare t
  have hU₀ : arrowAt U (stdSimplex.obj₀Equiv.symm 0) = f :=
    (postcompositionSquare_row₀ t).trans ht₂
  have hU₁ : arrowAt U (stdSimplex.obj₀Equiv.symm 1) = g :=
    (postcompositionSquare_row₁ t).trans ht₁
  have hAB : stdSimplex.δ (0 : Fin 2) ≫ F = stdSimplex.δ (1 : Fin 2) ≫ U :=
    arrowFace_eq_of_row_eq (hf.trans hU₀.symm)
  obtain ⟨T, hT₂, hT₀, hT⟩ := exists_composite_over F U b hAB hb₂
    (hb₀.trans ((postcompositionSquare_target t).trans ht₀).symm)
  let E := stdSimplex.δ (1 : Fin 3) ≫ T
  have hTarget : stdSimplex.δ (0 : Fin 2) ≫ E = stdSimplex.δ (0 : Fin 2) ≫ G := by
    have h : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by decide
    change stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ T = _
    rw [← Category.assoc, h, Category.assoc, hT₀]
    exact arrowFace_eq_of_row_eq (hU₁.trans hg.symm)
  have hEdge : E ≫ arrowEndpoint C 1 = G ≫ arrowEndpoint C 1 := by
    change (stdSimplex.δ (1 : Fin 3) ≫ T) ≫ _ = _
    rw [Category.assoc, hT, hb₁]
  obtain ⟨q, hq₀, hq₁, hq⟩ := exists_triangle_of_isCartesianEdge (arrowEndpoint C 1)
    ((isCartesianEdge_arrowTarget_iff_isLimitDiagram G).2 hG) hTarget.symm hEdge.symm
  let A := stdSimplex.δ (2 : Fin 3) ≫ q
  refine ⟨A, ?_, ?_, ?_⟩
  · have h₁ : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by decide
    change stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ q = _
    rw [← Category.assoc, h₁, Category.assoc, hq₁]
    change stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ T = _
    rw [← Category.assoc, ← h₁, Category.assoc, hT₂]
  · have h₁ : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by decide
    change stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ q = _
    rw [← Category.assoc, h₁, Category.assoc, hq₀]
  · change (stdSimplex.δ (2 : Fin 3) ≫ q) ≫ _ = _
    rw [Category.assoc, hq, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero,
      Category.assoc, stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.comp_const]
    change SSet.const (endpoint (E ≫ arrowEndpoint C 1) 0) = _
    rw [hEdge]

private theorem comparison_compositeTriangle {C : SSet.{u}} [C.Quasicategory]
    (A : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C)
    {z : C _⦋0⦌} (hz : A ≫ arrowEndpoint C 1 = SSet.const z) :
    IsCompositeTriangle (A ≫ arrowEndpoint C 0)
      (arrowAt A (stdSimplex.obj₀Equiv.symm 1)) (arrowAt A (stdSimplex.obj₀Equiv.symm 0)) := by
  let e := A ≫ arrowEndpoint C 0
  let f := arrowAt A (stdSimplex.obj₀Equiv.symm 0)
  let g := arrowAt A (stdSimplex.obj₀Equiv.symm 1)
  obtain ⟨d, hu, hl⟩ := exists_square_composite_triangles A
  rw [hz] at hu
  have hd₁ : stdSimplex.δ (0 : Fin 2) ≫ d = SSet.const z :=
    hu.target_eq.symm.trans (SSet.comp_const _ _)
  have hf₁ : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const z :=
    hu.middle_eq.trans (SSet.comp_const _ _)
  have hg₁ : stdSimplex.δ (0 : Fin 2) ≫ g = SSet.const z := hl.target_eq.trans hd₁
  have hg₀ : stdSimplex.δ (1 : Fin 2) ≫ g = SSet.const (endpoint e 1) :=
    hl.middle_eq.symm.trans (delta_zero_comp_eq_const_edgeTarget e)
  have hd₀ : stdSimplex.δ (1 : Fin 2) ≫ d = SSet.const (endpoint e 0) :=
    hl.source_eq.symm.trans (delta_one_comp_eq_const_edgeSource e)
  have hf₀ : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const (endpoint e 0) := hu.source_eq.trans hd₀
  let ek := originalTypedEdge e
  let fk := typedEdgeOfFaces f hf₀ hf₁
  let gk := typedEdgeOfFaces g hg₀ hg₁
  let dk := typedEdgeOfFaces d hd₀ hd₁
  have hu' : IsCompositeTriangle (SSet.yonedaEquiv.symm fk.edge)
      (SSet.yonedaEquiv.symm (SSet.Edge.id z).edge) (SSet.yonedaEquiv.symm dk.edge) := by
    have hid : SSet.yonedaEquiv.symm (SSet.Edge.id z).edge = (SSet.const z : (Δ[1] : SSet.{u}) ⟶ C) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.Edge.id_edge]
      rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    rw [hid]
    change IsCompositeTriangle (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f))
      (SSet.const z)
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv d))
    simpa only [Equiv.symm_apply_apply] using hu
  have hl' : IsCompositeTriangle (SSet.yonedaEquiv.symm ek.edge)
      (SSet.yonedaEquiv.symm gk.edge) (SSet.yonedaEquiv.symm dk.edge) := by
    change IsCompositeTriangle (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e))
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv g)) (SSet.yonedaEquiv.symm (SSet.yonedaEquiv d))
    simpa only [Equiv.symm_apply_apply] using hl
  have he := homMk_comp_of_compositeTriangle hu'
  rw [HomotopyCategory.homMk_id, Category.comp_id] at he
  have hc := (homMk_comp_of_compositeTriangle hl').trans he.symm
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hc
  refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_, ?_⟩ <;>
    apply SSet.yonedaEquiv.injective
  · rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₂]
    rfl
  · rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₀]
    rfl
  · rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₁]
    rfl

private theorem arrowRow_eq_of_face_eq {C : SSet.{u}}
    {A B : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C} {i j : Fin 2}
    (h : stdSimplex.δ i ≫ A = stdSimplex.δ j ≫ B) :
    arrowAt A (stdSimplex.obj₀Equiv.symm i.rev) = arrowAt B (stdSimplex.obj₀Equiv.symm j.rev) := by
  have hh := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, yonedaEquiv_endpointFace, yonedaEquiv_endpointFace] at hh
  exact congrArg edgeOfArrowVertex hh

/-- A supplied comparison of the two pullbacks over the identity gives
an actual triangle whose long face is the original pullback edge. -/
theorem isCompositeTriangle_of_pullbackFactorComparison {C : SSet.{u}} [C.Quasicategory]
    (F G A : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C)
    (hA₂ : stdSimplex.δ (1 : Fin 2) ≫ A = stdSimplex.δ (1 : Fin 2) ≫ F)
    (hA₀ : stdSimplex.δ (0 : Fin 2) ≫ A = stdSimplex.δ (1 : Fin 2) ≫ G)
    (hAz : A ≫ arrowEndpoint C 1 = SSet.const (endpoint (G ≫ arrowEndpoint C 1) 0)) :
    IsCompositeTriangle (A ≫ arrowEndpoint C 0) (arrowAt G (stdSimplex.obj₀Equiv.symm 0))
      (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) := by
  have hA := comparison_compositeTriangle A hAz
  have hr₀ := arrowRow_eq_of_face_eq hA₂
  have hr₁ := arrowRow_eq_of_face_eq hA₀
  change arrowAt A (stdSimplex.obj₀Equiv.symm 0) = arrowAt F (stdSimplex.obj₀Equiv.symm 0) at hr₀
  change arrowAt A (stdSimplex.obj₀Equiv.symm 1) = arrowAt G (stdSimplex.obj₀Equiv.symm 0) at hr₁
  rwa [hr₀, hr₁] at hA

/-- The supplied pullback edge factors through the source of the supplied
pullback of the composite. The comparison and the second factor are short
edges of an actual triangle whose long face is the original pullback edge. -/
theorem exists_compositeTriangle_pullbackFactors {C : SSet.{u}} [C.Quasicategory]
    (f a g : (Δ[1] : SSet.{u}) ⟶ C) (h : IsCompositeTriangle f a g)
    (F G : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C)
    (hf : arrowAt F (stdSimplex.obj₀Equiv.symm 1) = f)
    (hg : arrowAt G (stdSimplex.obj₀Equiv.symm 1) = g)
    (hG : IsLimitDiagram (arrowCoherentSquare G))
    (hBase : IsCompositeTriangle (F ≫ arrowEndpoint C 1) a (G ≫ arrowEndpoint C 1)) :
    ∃ A : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C,
      IsCompositeTriangle (A ≫ arrowEndpoint C 0) (arrowAt G (stdSimplex.obj₀Equiv.symm 0))
        (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) ∧
      stdSimplex.δ (1 : Fin 2) ≫ A = stdSimplex.δ (1 : Fin 2) ≫ F ∧
      stdSimplex.δ (0 : Fin 2) ≫ A = stdSimplex.δ (1 : Fin 2) ≫ G ∧
      A ≫ arrowEndpoint C 1 = SSet.const (endpoint (G ≫ arrowEndpoint C 1) 0) := by
  obtain ⟨A, hA₂, hA₀, hAz⟩ := exists_pullbackFactorComparison f a g h F G hf hg hG hBase
  exact ⟨A, isCompositeTriangle_of_pullbackFactorComparison F G A hA₂ hA₀ hAz, hA₂, hA₀, hAz⟩

/-- Once the two short edges of the supplied comparison triangle belong to
the strong closure, so does its original long edge. -/
theorem pullbackFactorComparison_long_mem_strongClosure {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {e g f : (Δ[1] : SSet.{u}) ⟶ C}
    (h : IsCompositeTriangle e g f) (he : e ∈ strongClosure.{u,w} S)
    (hg : g ∈ strongClosure.{u,w} S) : f ∈ strongClosure.{u,w} S := by
  obtain ⟨t, ht₂, ht₀, ht₁⟩ := h
  exact ht₁ ▸ ((isStronglySaturated_strongClosure S).twoOfThree t).1 (ht₂.symm ▸ he) (ht₀.symm ▸ hg)

/-- The original pulled-back edge belongs to the strong closure when its
supplied comparison to the pullback of the localizing composite and the
latter pullback both belong to the class. -/
theorem suppliedPullback_mem_of_comparisonFactors {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (F G A : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C)
    (hA₂ : stdSimplex.δ (1 : Fin 2) ≫ A = stdSimplex.δ (1 : Fin 2) ≫ F)
    (hA₀ : stdSimplex.δ (0 : Fin 2) ≫ A = stdSimplex.δ (1 : Fin 2) ≫ G)
    (hAz : A ≫ arrowEndpoint C 1 = SSet.const (endpoint (G ≫ arrowEndpoint C 1) 0))
    (hFirst : A ≫ arrowEndpoint C 0 ∈ strongClosure.{u,w} S)
    (hSecond : arrowAt G (stdSimplex.obj₀Equiv.symm 0) ∈ strongClosure.{u,w} S) :
    arrowAt F (stdSimplex.obj₀Equiv.symm 0) ∈ strongClosure.{u,w} S :=
  pullbackFactorComparison_long_mem_strongClosure
    (isCompositeTriangle_of_pullbackFactorComparison F G A hA₂ hA₀ hAz) hFirst hSecond

end
end HigherToposTheory.PullbackStableSaturation
