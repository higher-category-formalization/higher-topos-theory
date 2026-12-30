module

public import HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces

import all HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.ColimitTransformations
import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import all LeanFormalizations.Quasicategories.SectionSpaceRestriction
import all HigherToposTheory.Chapter5.TruncatedMorphisms

/-!
# Loop transport at the last vertex in degree one

The two edges in the lower lift and the remaining upper edge give the
oriented loop. Contracting the upper edge along its lift keeps the last
equatorial evaluation fixed.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed CategoryTheory.CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.KanHomotopyCategory
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

private theorem isIso_lower_edge {Y : SSet.{u}} [Y.KanComplex] {a b : Y _⦋0⦌}
    (e : Edge a b) : IsIso (HomotopyCategory.homMk e) := by
  let : IsGroupoid Y.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  infer_instance

/-- Traverse the two lower edges in opposite directions and the upper
edge in its forward direction, based at the last vertex. -/
def hemisphereLoop {Y : SSet.{u}} [Y.KanComplex] {a b c : Y _⦋0⦌}
    (lowerFirst : Edge a b) (lowerLast : Edge a c) (upper : Edge b c) :
    Aut (HomotopyCategory.mk c) :=
  let : IsIso (HomotopyCategory.homMk lowerFirst) := isIso_lower_edge lowerFirst
  let : IsIso (HomotopyCategory.homMk lowerLast) := isIso_lower_edge lowerLast
  let : IsIso (HomotopyCategory.homMk upper) := isIso_lower_edge upper
  Aut.of ((asIso (HomotopyCategory.homMk lowerLast)).symm ≪≫
    asIso (HomotopyCategory.homMk lowerFirst) ≪≫ asIso (HomotopyCategory.homMk upper))

private theorem fiberEndpoints_agree_of_total {X Y : SSet.{u}} (p : X ⟶ Y)
    {b : Y _⦋0⦌} {a a' : (pullback p (SSet.yonedaEquiv.symm b)) _⦋0⦌}
    (h : (pullback.fst p (SSet.yonedaEquiv.symm b)).app (op ⦋0⦌) a = (pullback.fst p (SSet.yonedaEquiv.symm b)).app (op ⦋0⦌) a') :
    a = a' := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
/-- The two actual lower lifts and the upper lift compute the action of the
oriented hemisphere loop on a component of the fiber at the last vertex. -/
theorem hemisphereLoop_smul_of_sections {X Y : SSet.{u}} [Y.KanComplex]
    (p : X ⟶ Y) (hp : leftFibrations p) {a b c : Y _⦋0⦌}
    (lowerFirst : Edge a b) (lowerLast : Edge a c) (upper : Edge b c)
    (s₁ : (sectionSpace p (SSet.yonedaEquiv.symm lowerFirst.edge)) _⦋0⦌)
    (s₂ : (sectionSpace p (SSet.yonedaEquiv.symm lowerLast.edge)) _⦋0⦌)
    (t : (sectionSpace p (SSet.yonedaEquiv.symm upper.edge)) _⦋0⦌)
    (ha : (edgeSectionEvaluationToTotal p (SSet.yonedaEquiv.symm lowerFirst.edge) 1).app _ s₁ =
      (edgeSectionEvaluationToTotal p (SSet.yonedaEquiv.symm lowerLast.edge) 1).app _ s₂)
    (hb : (edgeSectionEvaluationToTotal p (SSet.yonedaEquiv.symm lowerFirst.edge) 0).app _ s₁ =
      (edgeSectionEvaluationToTotal p (SSet.yonedaEquiv.symm upper.edge) 1).app _ t) :
    (fiberComponentAction p hp c).smul (hemisphereLoop lowerFirst lowerLast upper)
      (π₀.mk ((edgeTargetEvaluation p lowerLast).app (op ⦋0⦌) s₂)) =
      π₀.mk ((edgeTargetEvaluation p upper).app (op ⦋0⦌) t) := by
  let T := leftFibrationTransportFunctor p hp ⋙ kanComponents
  let m₁ := HomotopyCategory.homMk lowerFirst
  let m₂ := HomotopyCategory.homMk lowerLast
  let m₃ := HomotopyCategory.homMk upper
  let : IsIso m₂ := isIso_lower_edge lowerLast
  have h₁ := transport_component_of_lift p hp lowerFirst (π₀.mk s₁)
  have h₂ := transport_component_of_lift p hp lowerLast (π₀.mk s₂)
  have h₃ := transport_component_of_lift p hp upper (π₀.mk t)
  simp only [mapπ₀_mk] at h₁ h₂ h₃
  have ha' : (edgeSourceEvaluation p lowerFirst).app _ s₁ =
      (edgeSourceEvaluation p lowerLast).app _ s₂ := by
    apply fiberEndpoints_agree_of_total p
    have h₁' := congrArg (fun m : _ ⟶ X ↦ m.app (op ⦋0⦌) s₁) (edgeSourceEvaluation_fst p lowerFirst)
    have h₂' := congrArg (fun m : _ ⟶ X ↦ m.app (op ⦋0⦌) s₂) (edgeSourceEvaluation_fst p lowerLast)
    exact h₁'.trans (ha.trans h₂'.symm)
  have hb' : (edgeTargetEvaluation p lowerFirst).app _ s₁ =
      (edgeSourceEvaluation p upper).app _ t := by
    apply fiberEndpoints_agree_of_total p
    have h₁' := congrArg (fun m : _ ⟶ X ↦ m.app (op ⦋0⦌) s₁) (edgeTargetEvaluation_fst p lowerFirst)
    have ht' := congrArg (fun m : _ ⟶ X ↦ m.app (op ⦋0⦌) t) (edgeSourceEvaluation_fst p upper)
    exact h₁'.trans (hb.trans ht'.symm)
  have hS (ℓ : Aut (HomotopyCategory.mk c)) (x : π₀ (pullback p (SSet.yonedaEquiv.symm c))) :
      (fiberComponentAction p hp c).smul ℓ x = T.map ℓ.asIso.hom x := by
    rfl
  rw [hS]
  simp only [hemisphereLoop, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom]
  change T.map (inv m₂ ≫ m₁ ≫ m₃) _ = _
  rw [← h₂]
  change T.map (inv m₂ ≫ m₁ ≫ m₃)
    (T.map m₂ (π₀.mk ((edgeSourceEvaluation p lowerLast).app _ s₂))) = _
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id_assoc,
    CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, ← ha']
  exact (congrArg (fun x ↦ T.map m₃ x) h₁).trans
    ((congrArg (fun x ↦ T.map m₃ (π₀.mk x)) hb').trans h₃)

open HigherToposTheory.ColimitTransformation

abbrev degreeZeroLastVertexMap {X : SSet.{u}} (t : (Δ[1] : SSet.{u}) ⟶ X) : (Δ[0] : SSet.{u}) ⟶ X :=
  stdSimplex.δ (0 : Fin 2) ≫ t

abbrev degreeZeroFirstVertexMap {X : SSet.{u}} (t : (Δ[1] : SSet.{u}) ⟶ X) : (Δ[0] : SSet.{u}) ⟶ X :=
  stdSimplex.δ (1 : Fin 2) ≫ t

/-- First vertex of the actual two-point equator. -/
def degreeZeroEquatorFirst : (Δ[0] : SSet.{u}) ⟶ Equator.{u} 0 := boundaryOneInl

/-- Last vertex of the actual two-point equator. -/
def degreeZeroEquatorLast : (Δ[0] : SSet.{u}) ⟶ Equator.{u} 0 :=
  SSet.const (boundaryLastVertex 0)

private theorem boundaryOne_endpoint_left {d : SimplexCategoryᵒᵖ}
    (v : (Δ[0] : SSet.{u}).obj d) :
    boundaryOneInl.app d v = boundaryEndpointSimplex 0 := by
  apply Subtype.ext
  have h := congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ m.app d v) boundaryOneInl_ι
  change (boundaryOneInl.app d v).1 = _ at h
  rw [h, stdSimplex.δ_one_eq_const]
  rfl

private theorem boundaryOne_endpoint_right {d : SimplexCategoryᵒᵖ}
    (v : (Δ[0] : SSet.{u}).obj d) :
    boundaryOneInr.app d v = boundaryEndpointSimplex 1 := by
  apply Subtype.ext
  have h := congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ m.app d v) boundaryOneInr_ι
  change (boundaryOneInr.app d v).1 = _ at h
  rw [h, stdSimplex.δ_zero_eq_const]
  rfl

private theorem hom_ext_equatorFamily {T X : SSet.{u}} {f g : Equator.{u} 0 ⊗ T ⟶ X}
    (h₀ : boundaryOneInl ▷ T ≫ f = boundaryOneInl ▷ T ≫ g)
    (h₁ : boundaryOneInr ▷ T ≫ f = boundaryOneInr ▷ T ≫ g) : f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨s, x⟩
  have w (i : Fin 2) (h : s = boundaryEndpointSimplex i) :
      f.app d (s, x) = g.app d (s, x) := by
    subst s
    let v := (stdSimplex.isTerminalObj₀.from T).app d x
    fin_cases i
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d)
        ((v, x) : ((Δ[0] : SSet.{u}) ⊗ T).obj d)
      change f.app d (boundaryOneInl.app d v, x) = g.app d (boundaryOneInl.app d v, x) at h
      rwa [boundaryOne_endpoint_left] at h
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d)
        ((v, x) : ((Δ[0] : SSet.{u}) ⊗ T).obj d)
      change f.app d (boundaryOneInr.app d v, x) = g.app d (boundaryOneInr.app d v, x) at h
      rwa [boundaryOne_endpoint_right] at h
  exact w _ (boundaryOne_is_endpoint s)

private def equatorFamily {T X : SSet.{u}} (a b : T ⟶ X) : Equator.{u} 0 ⊗ T ⟶ X :=
  (β_ (Equator.{u} 0) T).hom ≫ boundaryOneFamily a b

private theorem equatorFamily_first {T X : SSet.{u}} (a b : T ⟶ X) :
    boundaryOneInl ▷ T ≫ equatorFamily a b = snd _ _ ≫ a := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨v, x⟩
  change (boundaryOneFamily a b).app d (x, boundaryOneInl.app d v) = a.app d x
  rw [boundaryOne_endpoint_left]
  exact boundaryOneFamily_app_endpoint a b 0 x

private theorem equatorFamily_last {T X : SSet.{u}} (a b : T ⟶ X) :
    boundaryOneInr ▷ T ≫ equatorFamily a b = snd _ _ ≫ b := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨v, x⟩
  change (boundaryOneFamily a b).app d (x, boundaryOneInr.app d v) = b.app d x
  rw [boundaryOne_endpoint_right]
  exact boundaryOneFamily_app_endpoint a b 1 x

private theorem maxInterval_first :
    stdSimplex.δ (1 : Fin 2) ▷ (Δ[1] : SSet.{u}) ≫ intervalMax = snd _ _ := by
  have h : stdSimplex.δ (1 : Fin 2) ▷ (Δ[1] : SSet.{u}) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerRight_fst, lift_fst, stdSimplex.δ_one_eq_const, SSet.comp_const]
    · rw [whiskerRight_snd, lift_snd]
  rw [h, lift_const_zero_intervalMax]

private theorem maxInterval_last :
    stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u}) ≫ intervalMax =
      CartesianMonoidalCategory.fst _ _ ≫ stdSimplex.δ (0 : Fin 2) := by
  have h : stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u}) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerRight_fst, lift_fst, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    · rw [whiskerRight_snd, lift_snd]
  rw [h, lift_const_one_intervalMax, stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem maxInterval_at_start :
    (Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2) ≫ intervalMax =
      CartesianMonoidalCategory.fst _ _ := by
  have h : (Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2) =
      lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, lift_fst]
    · rw [whiskerLeft_snd, lift_snd, stdSimplex.δ_one_eq_const, SSet.comp_const]
  rw [h, lift_intervalMax_const_zero]

private theorem maxInterval_at_end :
    (Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2) ≫ intervalMax =
      CartesianMonoidalCategory.snd _ _ ≫ stdSimplex.δ (0 : Fin 2) := by
  have h : (Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2) =
      lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, lift_fst]
    · rw [whiskerLeft_snd, lift_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  rw [h, lift_intervalMax_const_one, stdSimplex.δ_zero_eq_const, SSet.comp_const]

/-- The projection on the chosen last vertex of the lifted equator. -/
abbrev degreeZeroLastEvaluation {X Y : SSet.{u}} (f : X ⟶ Y) :
    liftedEquator f 0 ⟶ (ihom (Δ[0] : SSet.{u})).obj X :=
  pullback.fst _ _ ≫ pointEvaluation (SSet.const (boundaryLastVertex 0)) X

private theorem boundaryOneInr_eq :
    boundaryOneInr.{u} = SSet.const (boundaryLastVertex 0) := by
  apply (cancel_mono (equatorUpper.{u} 0)).1
  rw [equatorLastVertex_upper]
  exact boundaryOneInr_ι.trans (stdSimplex.δ_zero_eq_const)

/-- The degree-zero vertex of the strict target determined by the equator
lift and its actual upper edge. -/
def degreeZeroTargetPoint {X Y : SSet.{u}} (f : X ⟶ Y) (a : Equator.{u} 0 ⟶ X)
    (u : Upper.{u} 0 ⟶ Y) (w : a ≫ f = equatorUpper 0 ≫ u) :
    (Δ[0] : SSet.{u}) ⟶ liftedEquator f 0 :=
  pullback.lift (functionSpaceDiagramPoint a) (functionSpaceDiagramPoint u) (by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_pre, w])

/-- Sliding along a lift of the actual upper edge contracts that edge to
its last vertex while preserving the last vertex of the lifted equator. -/
theorem exists_degreeZeroUpperContraction {X Y : SSet.{u}} (f : X ⟶ Y)
    (a : Equator.{u} 0 ⟶ X) (u : Upper.{u} 0 ⟶ Y) (w : a ≫ f = equatorUpper 0 ≫ u)
    (t : (Δ[1] : SSet.{u}) ⟶ X) (ht : t ≫ f = u)
    (ht₀ : degreeZeroFirstVertexMap t = degreeZeroEquatorFirst ≫ a) :
    ∃ H : (Δ[1] : SSet.{u}) ⟶ liftedEquator f 0,
      stdSimplex.δ (1 : Fin 2) ≫ H = degreeZeroTargetPoint f a u w ∧
      H ≫ degreeZeroLastEvaluation f =
        stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint (degreeZeroEquatorLast ≫ a) ∧
      (stdSimplex.δ (0 : Fin 2) ≫ H) ≫ pullback.snd _ _ =
        functionSpaceDiagramPoint (stdSimplex.isTerminalObj₀.from _ ≫ degreeZeroLastVertexMap u) ∧
      (stdSimplex.δ (0 : Fin 2) ≫ H) ≫ pullback.fst _ _ ≫
          pointEvaluation degreeZeroEquatorFirst X = functionSpaceDiagramPoint (degreeZeroLastVertexMap t) := by
  let d := degreeZeroEquatorLast ≫ a
  let e := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})
  let A := equatorFamily t (e ≫ d)
  let B := intervalMax ≫ u
  have hd : d ≫ f = degreeZeroLastVertexMap u := by
    dsimp only [d, degreeZeroEquatorLast]
    rw [← boundaryOneInr_eq, Category.assoc, w, ← Category.assoc, boundaryOneInr_ι]
  have hA : A ≫ f = equatorUpper 0 ▷ (Δ[1] : SSet.{u}) ≫ B := by
    dsimp only [A, B]
    apply hom_ext_equatorFamily
    · rw [← Category.assoc, equatorFamily_first, Category.assoc, ht, ← Category.assoc,
        ← comp_whiskerRight, boundaryOneInl_ι, ← Category.assoc, maxInterval_first]
    · rw [← Category.assoc, equatorFamily_last, Category.assoc, Category.assoc, hd,
        ← Category.assoc (boundaryOneInr ▷ _), ← comp_whiskerRight, boundaryOneInr_ι,
        ← Category.assoc (stdSimplex.δ 0 ▷ Δ[1]), maxInterval_last, Category.assoc]
      change snd _ _ ≫ e ≫ degreeZeroLastVertexMap u = fst _ _ ≫ degreeZeroLastVertexMap u
      rw [← Category.assoc (snd _ _) e]
      exact congrArg (· ≫ degreeZeroLastVertexMap u) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let H : (Δ[1] : SSet.{u}) ⟶ liftedEquator f 0 :=
    pullback.lift (curry A) (curry B) (by
      rw [← curry_natural_right, curry_pre_app, hA])
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [H]
  · apply pullback.hom_ext
    · rw [Category.assoc, degreeZeroTargetPoint, pullback.lift_fst, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, ← Category.id_comp (functionSpaceDiagramPoint a)]
      have hi : 𝟙 (Δ[0] : SSet.{u}) = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hi, uncurry_functionSpaceDiagramPoint]
      dsimp only [A]
      apply hom_ext_equatorFamily
      · rw [← whisker_exchange_assoc, equatorFamily_first, whiskerLeft_snd_assoc, whiskerRight_fst_assoc]
        change snd _ _ ≫ degreeZeroFirstVertexMap t = fst _ _ ≫ (degreeZeroEquatorFirst ≫ a)
        rw [ht₀, stdSimplex.isTerminalObj₀.hom_ext (snd _ _) (fst _ _)]
      · rw [← whisker_exchange_assoc, equatorFamily_last, whiskerLeft_snd_assoc, whiskerRight_fst_assoc]
        rw [boundaryOneInr_eq]
        change snd _ _ ≫ (stdSimplex.δ (1 : Fin 2) ≫ e ≫ d) = fst _ _ ≫ d
        simp only [← Category.assoc]
        exact congrArg (· ≫ d) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [Category.assoc, degreeZeroTargetPoint, pullback.lift_snd, pullback.lift_snd]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, ← Category.id_comp (functionSpaceDiagramPoint u)]
      have hi : 𝟙 (Δ[0] : SSet.{u}) = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hi, uncurry_functionSpaceDiagramPoint, ← Category.assoc, maxInterval_at_start]
  · rw [degreeZeroLastEvaluation, ← Category.assoc, pullback.lift_fst, ← boundaryOneInr_eq,
      pointEvaluation, curry_pre_app]
    apply uncurry_injective
    have he : e = SSet.const (stdSimplex.obj₀Equiv.symm 0) := stdSimplex.isTerminalObj₀.hom_ext _ _
    change uncurry (boundaryOneInr ▷ Δ[1] ≫ A |> curry) = uncurry (e ≫ functionSpaceDiagramPoint d)
    dsimp only [A]
    rw [uncurry_curry, equatorFamily_last, he, uncurry_functionSpaceDiagramPoint, ← Category.assoc]
    exact congrArg (fun v : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[0] ↦ v ≫ d)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rw [Category.assoc, pullback.lift_snd]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, maxInterval_at_end,
      ← Category.id_comp (functionSpaceDiagramPoint _)]
    have hi : 𝟙 (Δ[0] : SSet.{u}) = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hi, uncurry_functionSpaceDiagramPoint]
    change snd _ _ ≫ degreeZeroLastVertexMap u = fst _ _ ≫
      stdSimplex.isTerminalObj₀.from _ ≫ degreeZeroLastVertexMap u
    rw [← Category.assoc (fst _ _)]
    exact congrArg (· ≫ degreeZeroLastVertexMap u) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rw [Category.assoc, pullback.lift_fst_assoc, pointEvaluation, degreeZeroEquatorFirst, curry_pre_app]
    apply uncurry_injective
    dsimp only [A]
    rw [uncurry_natural_left, uncurry_curry, equatorFamily_first, whiskerLeft_snd_assoc,
      ← Category.id_comp (functionSpaceDiagramPoint _)]
    have hi : 𝟙 (Δ[0] : SSet.{u}) = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hi, uncurry_functionSpaceDiagramPoint]
    exact congrArg (· ≫ degreeZeroLastVertexMap t) (stdSimplex.isTerminalObj₀.hom_ext _ _)


private theorem functionSpaceDiagramPoint_postcompose {K X Y : SSet.{u}} (a : K ⟶ X) (f : X ⟶ Y) :
    functionSpaceDiagramPoint a ≫ (ihom K).map f = functionSpaceDiagramPoint (a ≫ f) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
    functionSpaceVertexEquiv_post a f

/-- The actual source point represented by a lower-hemisphere lift and a
sphere over a chosen point of the codomain. -/
def degreeOneSourcePoint {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : Lower.{u} 0 ⟶ X) (b : Sphere.{u} 0 ⟶ Y) (z : Z _⦋0⦌)
    (ha : a ≫ f = lowerSphere 0 ≫ b) (hb : b ≫ g = SSet.const z) :
    (Δ[0] : SSet.{u}) ⟶ liftedSphere f g 0 :=
  pullback.lift (functionSpaceDiagramPoint a)
    (pullback.lift (functionSpaceDiagramPoint b) (functionSpaceDiagramPoint (SSet.const z)) (by
      rw [functionSpaceDiagramPoint_postcompose, hb, constantFamily,
        functionSpaceDiagramPoint_pre, SSet.comp_const])) (by
      rw [functionSpaceDiagramPoint_postcompose, pullback.lift_fst_assoc, functionSpaceDiagramPoint_pre, ha])

/-- Restriction of the actual degree-one source point retains the two
equator values and the actual upper edge of the sphere. -/
theorem degreeOneSourcePoint_restriction {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : Lower.{u} 0 ⟶ X) (b : Sphere.{u} 0 ⟶ Y) (z : Z _⦋0⦌)
    (ha : a ≫ f = lowerSphere 0 ≫ b) (hb : b ≫ g = SSet.const z) :
    degreeOneSourcePoint f g a b z ha hb ≫ restriction f g 0 =
      degreeZeroTargetPoint f (equatorLower 0 ≫ a) (upperSphere 0 ≫ b) (by
        rw [Category.assoc, ha, ← Category.assoc, (isPushout_hemispheres 0).w, Category.assoc]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, restriction_fst, degreeOneSourcePoint, pullback.lift_fst_assoc,
      functionSpaceDiagramPoint_pre, degreeZeroTargetPoint, pullback.lift_fst]
  · rw [Category.assoc, restriction_snd, degreeOneSourcePoint, pullback.lift_snd_assoc,
      pullback.lift_fst_assoc, functionSpaceDiagramPoint_pre, degreeZeroTargetPoint, pullback.lift_snd]

/-- Contraction of the actual upper lift gives a path from the restricted
degree-one source point. It stays over the actual last vertex of that
source point throughout. -/
theorem exists_degreeOneRestrictionContraction {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : Lower.{u} 0 ⟶ X) (b : Sphere.{u} 0 ⟶ Y) (z : Z _⦋0⦌)
    (ha : a ≫ f = lowerSphere 0 ≫ b) (hb : b ≫ g = SSet.const z)
    (t : (Δ[1] : SSet.{u}) ⟶ X) (ht : t ≫ f = upperSphere 0 ≫ b)
    (ht₀ : degreeZeroFirstVertexMap t = degreeZeroEquatorFirst ≫ equatorLower 0 ≫ a) :
    ∃ H : (Δ[1] : SSet.{u}) ⟶ liftedEquator f 0,
      stdSimplex.δ (1 : Fin 2) ≫ H = degreeOneSourcePoint f g a b z ha hb ≫ restriction f g 0 ∧
      H ≫ degreeZeroLastEvaluation f =
        stdSimplex.isTerminalObj₀.from _ ≫
          functionSpaceDiagramPoint (degreeZeroEquatorLast ≫ equatorLower 0 ≫ a) ∧
      (stdSimplex.δ (0 : Fin 2) ≫ H) ≫ pullback.snd _ _ =
        functionSpaceDiagramPoint (stdSimplex.isTerminalObj₀.from _ ≫
          degreeZeroLastVertexMap (upperSphere 0 ≫ b)) ∧
      (stdSimplex.δ (0 : Fin 2) ≫ H) ≫ pullback.fst _ _ ≫
          pointEvaluation degreeZeroEquatorFirst X =
        functionSpaceDiagramPoint (degreeZeroLastVertexMap t) := by
  rw [degreeOneSourcePoint_restriction]
  exact exists_degreeZeroUpperContraction f (equatorLower 0 ≫ a) (upperSphere 0 ≫ b) _ t ht ht₀

private def pointOfLift {X Y : SSet.{u}} (p : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ Y)
    (l : (Δ[1] : SSet.{u}) ⟶ X) (hl : l ≫ p = e) : (sectionSpace p e) _⦋0⦌ :=
  SSet.yonedaEquiv ((sectionSpaceHomEquiv p e Δ[0]).symm
    ⟨fst Δ[1] Δ[0] ≫ l, (Category.assoc _ _ _).trans (congrArg (fst Δ[1] Δ[0] ≫ ·) hl)⟩)

private theorem pointOfLift_endpoint {X Y : SSet.{u}} (p : X ⟶ Y)
    (e : (Δ[1] : SSet.{u}) ⟶ Y) (l : (Δ[1] : SSet.{u}) ⟶ X) (hl : l ≫ p = e) (j : Fin 2) :
    (edgeSectionEvaluationToTotal p e j).app (op ⦋0⦌) (pointOfLift p e l hl) =
      SSet.yonedaEquiv (stdSimplex.δ j ≫ l) := by
  rw [pointOfLift, ← SSet.yonedaEquiv_comp]
  congr 1
  rw [edgeSectionEvaluationToTotal_comp, Equiv.apply_symm_apply, ← Category.assoc,
    pointRestriction, Category.assoc, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

/-- The lower edge of the actual degree-one lift from its apex to the
chosen equatorial vertex. -/
abbrev degreeOneLowerLift {X : SSet.{u}} (a : Lower.{u} 0 ⟶ X)
    (k : (Δ[0] : SSet.{u}) ⟶ Equator 0) : (Δ[1] : SSet.{u}) ⟶ X :=
  limitEvaluationEdge k ≫ a

set_option backward.isDefEq.respectTransparency false in
theorem degreeOneLowerLift_last {X : SSet.{u}} (a : Lower.{u} 0 ⟶ X)
    (k : (Δ[0] : SSet.{u}) ⟶ Equator 0) :
    degreeZeroLastVertexMap (degreeOneLowerLift a k) = k ≫ equatorLower 0 ≫ a := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ a) (pointJoinVertexEdge_target k)).trans (Category.assoc _ _ _))

set_option backward.isDefEq.respectTransparency false in
theorem degreeOneLowerLift_first {X : SSet.{u}} (a : Lower.{u} 0 ⟶ X)
    (k : (Δ[0] : SSet.{u}) ⟶ Equator 0) :
    degreeZeroFirstVertexMap (degreeOneLowerLift a k) = simplicialJoinInl Δ[0] (Equator 0) ≫ a := by
  have hj : stdSimplex.δ (1 : Fin 2) ≫ joinPointIso.{u}.inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    apply (Iso.comp_inv_eq joinPointIso).2
    change _ = LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom
    rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    rfl
  have hr : stdSimplex.δ (1 : Fin 2) ≫ limitEvaluationEdge k =
      simplicialJoinInl Δ[0] (Equator 0) := by
    rw [limitEvaluationEdge, ← Category.assoc, hj, simplicialJoinInl_naturality, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) hr)

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two actual lower edges and the actual lifted upper edge compute
the component at the varying endpoint of the contraction. The fixed
endpoint and the transport action both lie over the last vertex. -/
theorem degreeOneRestriction_action {X Y : SSet.{u}} [Y.KanComplex] (p : X ⟶ Y) (hp : leftFibrations p)
    (a : Lower.{u} 0 ⟶ X) (b : Sphere.{u} 0 ⟶ Y)
    (ha : a ≫ p = lowerSphere 0 ≫ b)
    (t : (Δ[1] : SSet.{u}) ⟶ X) (ht : t ≫ p = upperSphere 0 ≫ b)
    (ht₀ : degreeZeroFirstVertexMap t = degreeZeroEquatorFirst ≫ equatorLower 0 ≫ a)
    {v₀ v₁ v₂ : Y _⦋0⦌} (e₀ : Edge v₀ v₁) (e₁ : Edge v₀ v₂) (e₂ : Edge v₁ v₂)
    (h₀ : SSet.yonedaEquiv.symm e₀.edge = degreeOneLowerLift (lowerSphere 0 ≫ b) degreeZeroEquatorFirst)
    (h₁ : SSet.yonedaEquiv.symm e₁.edge = degreeOneLowerLift (lowerSphere 0 ≫ b) degreeZeroEquatorLast)
    (h₂ : SSet.yonedaEquiv.symm e₂.edge = upperSphere 0 ≫ b) :
    ∃ (fixed moved : (pullback p (SSet.yonedaEquiv.symm v₂)) _⦋0⦌),
      (pullback.fst p (SSet.yonedaEquiv.symm v₂)).app (op ⦋0⦌) fixed =
        SSet.yonedaEquiv (degreeZeroEquatorLast ≫ equatorLower 0 ≫ a) ∧
      (pullback.fst p (SSet.yonedaEquiv.symm v₂)).app (op ⦋0⦌) moved =
        SSet.yonedaEquiv (degreeZeroLastVertexMap t) ∧
      (fiberComponentAction p hp v₂).smul (hemisphereLoop e₀ e₁ e₂) (π₀.mk fixed) = π₀.mk moved := by
  let l₀ := degreeOneLowerLift a degreeZeroEquatorFirst
  let l₁ := degreeOneLowerLift a degreeZeroEquatorLast
  have w₀ : l₀ ≫ p = SSet.yonedaEquiv.symm e₀.edge := by
    dsimp only [l₀, degreeOneLowerLift]
    rw [Category.assoc, ha, h₀]
  have w₁ : l₁ ≫ p = SSet.yonedaEquiv.symm e₁.edge := by
    dsimp only [l₁, degreeOneLowerLift]
    rw [Category.assoc, ha, h₁]
  let s₀ := pointOfLift p (SSet.yonedaEquiv.symm e₀.edge) l₀ w₀
  let s₁ := pointOfLift p (SSet.yonedaEquiv.symm e₁.edge) l₁ w₁
  let s₂ := pointOfLift p (SSet.yonedaEquiv.symm e₂.edge) t (ht.trans h₂.symm)
  refine ⟨(edgeTargetEvaluation p e₁).app _ s₁, (edgeTargetEvaluation p e₂).app _ s₂, ?_, ?_, ?_⟩
  · change ((edgeTargetEvaluation p e₁ ≫ pullback.fst p _).app _ s₁) = _
    rw [edgeTargetEvaluation_fst]
    dsimp only [s₁]
    exact (pointOfLift_endpoint _ _ _ _ _).trans
      (congrArg SSet.yonedaEquiv (degreeOneLowerLift_last a degreeZeroEquatorLast))
  · change ((edgeTargetEvaluation p e₂ ≫ pullback.fst p _).app _ s₂) = _
    rw [edgeTargetEvaluation_fst]
    exact pointOfLift_endpoint _ _ _ _ _
  · apply hemisphereLoop_smul_of_sections p hp e₀ e₁ e₂ s₀ s₁ s₂
    · dsimp only [s₀, s₁]
      rw [pointOfLift_endpoint, pointOfLift_endpoint]
      exact congrArg SSet.yonedaEquiv ((degreeOneLowerLift_first a _).trans
        (degreeOneLowerLift_first a _).symm)
    · dsimp only [s₀, s₂]
      rw [pointOfLift_endpoint, pointOfLift_endpoint]
      exact congrArg SSet.yonedaEquiv ((degreeOneLowerLift_last a degreeZeroEquatorFirst).trans ht₀.symm)


private theorem degreeOneUpper_first :
    degreeZeroEquatorFirst.{u} ≫ equatorUpper 0 = stdSimplex.δ (1 : Fin 2) :=
  boundaryOneInl_ι

private theorem degreeOneUpper_last :
    degreeZeroEquatorLast.{u} ≫ equatorUpper 0 = stdSimplex.δ (0 : Fin 2) :=
  (equatorLastVertex_upper 0).trans stdSimplex.δ_zero_eq_const.symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual lifted equator supplies the initial vertex for a lift of
the remaining hemisphere. -/
theorem exists_degreeOneUpperLift {X Y : SSet.{u}} (p : X ⟶ Y) (hp : leftFibrations p)
    (a : Lower.{u} 0 ⟶ X) (b : Sphere.{u} 0 ⟶ Y) (ha : a ≫ p = lowerSphere 0 ≫ b) :
    ∃ t : (Δ[1] : SSet.{u}) ⟶ X, t ≫ p = upperSphere 0 ≫ b ∧
      degreeZeroFirstVertexMap t = degreeZeroEquatorFirst ≫ equatorLower 0 ≫ a := by
  have hs : (degreeZeroEquatorFirst ≫ equatorLower 0 ≫ a) ≫ p =
      stdSimplex.δ (1 : Fin 2) ≫ (upperSphere 0 ≫ b) := by
    rw [Category.assoc, Category.assoc, ha, ← Category.assoc (equatorLower 0),
      (isPushout_hemispheres 0).w, Category.assoc, ← Category.assoc degreeZeroEquatorFirst,
      degreeOneUpper_first]
  let sq : CommSq (degreeZeroEquatorFirst ≫ equatorLower 0 ≫ a) (stdSimplex.δ (1 : Fin 2))
      p (upperSphere 0 ≫ b) := ⟨hs⟩
  let : HasLiftingProperty (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) p :=
    leftAnodyneExtensions_initialEndpoint _ hp
  exact ⟨sq.lift, sq.fac_right, sq.fac_left⟩

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The three actual degree-one sphere edges share the endpoints used in
the oriented loop. -/
theorem exists_degreeOneLoopEdges {Y : SSet.{u}} (b : Sphere.{u} 0 ⟶ Y) :
    ∃ (v₀ v₁ v₂ : Y _⦋0⦌) (e₀ : Edge v₀ v₁) (e₁ : Edge v₀ v₂) (e₂ : Edge v₁ v₂),
      SSet.yonedaEquiv.symm e₀.edge = degreeOneLowerLift (lowerSphere 0 ≫ b) degreeZeroEquatorFirst ∧
      SSet.yonedaEquiv.symm e₁.edge = degreeOneLowerLift (lowerSphere 0 ≫ b) degreeZeroEquatorLast ∧
      SSet.yonedaEquiv.symm e₂.edge = upperSphere 0 ≫ b := by
  let l := lowerSphere 0 ≫ b
  let u := upperSphere 0 ≫ b
  let l₀ := degreeOneLowerLift l degreeZeroEquatorFirst
  let l₁ := degreeOneLowerLift l degreeZeroEquatorLast
  let apex := simplicialJoinInl (Δ[0] : SSet.{u}) (Equator 0) ≫ l
  let v₀ := SSet.yonedaEquiv apex
  let v₁ := SSet.yonedaEquiv (degreeZeroFirstVertexMap u)
  let v₂ := SSet.yonedaEquiv (degreeZeroLastVertexMap u)
  have hl : equatorLower 0 ≫ l = equatorUpper 0 ≫ u := by
    dsimp only [l, u]
    rw [← Category.assoc, (isPushout_hemispheres 0).w, Category.assoc]
  have h₀ : degreeZeroLastVertexMap l₀ = degreeZeroFirstVertexMap u := by
    change degreeZeroLastVertexMap (degreeOneLowerLift l degreeZeroEquatorFirst) = _
    rw [degreeOneLowerLift_last, hl, ← Category.assoc, degreeOneUpper_first]
  have h₁ : degreeZeroLastVertexMap l₁ = degreeZeroLastVertexMap u := by
    change degreeZeroLastVertexMap (degreeOneLowerLift l degreeZeroEquatorLast) = _
    rw [degreeOneLowerLift_last, hl, ← Category.assoc, degreeOneUpper_last]
  let asEdge (e : (Δ[1] : SSet.{u}) ⟶ Y) {p q : (Δ[0] : SSet.{u}) ⟶ Y}
      (hp : degreeZeroFirstVertexMap e = p) (hq : degreeZeroLastVertexMap e = q) :
      Edge (SSet.yonedaEquiv p) (SSet.yonedaEquiv q) :=
    ⟨SSet.yonedaEquiv e, (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hp),
      (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hq)⟩
  refine ⟨v₀, v₁, v₂, asEdge l₀ (degreeOneLowerLift_first l _) h₀,
    asEdge l₁ (degreeOneLowerLift_first l _) h₁, asEdge u rfl rfl, ?_, ?_, ?_⟩
  all_goals exact SSet.yonedaEquiv.symm_apply_apply _


end

end HigherToposTheory.RelativeHomotopyBoundary
