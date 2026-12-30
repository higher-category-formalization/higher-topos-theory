module

import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianPushoutReduction
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CompactSquare
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianConeLift
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.ColimitConeFamilies
import all HigherToposTheory.Chapter5.RelativeColimitProductCones
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

local notation "P" => (Δ[0] : SSet)
local notation "S" => SpanShape
local notation "Cone(" K ")" => simplicialJoin K P
local notation "baseι(" K ")" => simplicialJoinInl K P
local notation "apexι(" K ")" => simplicialJoinInr K P

set_option backward.isDefEq.respectTransparency false

private theorem familyVertex_eq_uncurry
    {K T X : SSet.{u}} (D : T ⟶ (ihom K).obj X) (t : T _⦋0⦌) :
    atParameter t ≫ uncurry D = (functionSpaceVertexEquiv K X).symm (D.app (op ⦋0⦌) t) := by
  let f := (functionSpaceVertexEquiv K X).symm (D.app (op ⦋0⦌) t)
  have h : (SSet.const t : P ⟶ T) ≫ D = functionSpaceDiagramPoint f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    change D.app (op ⦋0⦌) t = SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (functionSpaceVertexEquiv K X f))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h' := congrArg uncurry h
  rw [uncurry_natural_left, uncurryPoint] at h'
  have h₁ : lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ (K ◁ (SSet.const t : P ⟶ T)) =
      atParameter t := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  calc
    atParameter t ≫ uncurry D = lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
        ((K ◁ (SSet.const t : P ⟶ T)) ≫ uncurry D) := by rw [← Category.assoc, h₁]
    _ = f := by rw [h', ← Category.assoc, lift_fst, Category.id_comp]

private theorem eval_pre {A B T X : SSet.{u}} (f : A ⟶ B)
    (D : T ⟶ (ihom B).obj X) (s : A _⦋0⦌) :
    (D ≫ (pre f).app X) ≫ evalAtVertex s X = D ≫ evalAtVertex (f.app (op ⦋0⦌) s) X := by
  rw [comp_evalAtVertex, comp_evalAtVertex, uncurry_pre_app, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [← SSet.const_comp]
  · simp

private theorem colim_at_supplied_family_apex
    {K J X : SSet.{u}} [X.Quasicategory]
    (D : Cone(J) ⟶ (ihom (Cone(K))).obj X)
    (h₁ : ∀ t : (Cone(J)) _⦋0⦌, IsColimitDiagram (atParameter t ≫ uncurry D))
    (h₂ : ∀ s : K _⦋0⦌, IsColimitDiagram
      (D ≫ evalAtVertex ((baseι(K)).app (op ⦋0⦌) s) X)) :
    IsColimitDiagram (D ≫ evalAtVertex (SSet.yonedaEquiv (apexι(K))) X) := by
  let β := (BraidedCategory.braiding (Cone(J)) (Cone(K))).hom
  let p := β ≫ uncurry D
  have first (x : P ⟶ Cone(J)) : firstSlice x (Cone(K)) ≫ β = atParameter (SSet.yonedaEquiv x) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [β, firstSlice, const_eq_toPoint]
  have second (x : P ⟶ Cone(K)) : secondSlice (Cone(J)) x ≫ β = atDiagramPoint (SSet.yonedaEquiv x) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [β, secondSlice, const_eq_toPoint]
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  have hF : SimplicialMap.IsCategoricalFibration (terminal.from X) :=
    SimplicialMap.IsCategoricalFibration.of_categoricalFibrations
    ((quasicategory_iff_categoricalFibrations_terminal_from X).1 inferInstance)
  have a (x : P ⟶ Cone(J)) : IsRelativeColimitDiagram (terminal.from X)
      (firstSlice x (Cone(K)) ≫ p) := by
    rw [isRelativeColimitDiagram_terminal_iff, show firstSlice x (Cone(K)) ≫ p =
      (firstSlice x (Cone(K)) ≫ β) ≫ uncurry D by simp [p, Category.assoc], first]
    exact h₁ _
  have b (y : P ⟶ K) : IsRelativeColimitDiagram (terminal.from X)
      (secondSlice (Cone(J)) (y ≫ baseι(K)) ≫ p) := by
    rw [isRelativeColimitDiagram_terminal_iff, show secondSlice (Cone(J)) (y ≫ baseι(K)) ≫ p =
      (secondSlice (Cone(J)) (y ≫ baseι(K)) ≫ β) ≫ uncurry D by simp [p, Category.assoc], second,
      ← comp_evalAtVertex, SSet.yonedaEquiv_comp]
    exact h₂ _
  have hh := (isRelativeColimitDiagram_terminal_iff _).1
    (isRelativeColimitDiagram_productRightCones (terminal.from X) hF p a b)
  change IsColimitDiagram (secondSlice (Cone(J)) (apexι(K)) ≫ p) at hh
  rw [show secondSlice (Cone(J)) (apexι(K)) ≫ p =
    (secondSlice (Cone(J)) (apexι(K)) ≫ β) ≫ uncurry D by simp [p, Category.assoc], second,
    ← comp_evalAtVertex] at hh
  exact hh

private theorem squarePoint_apex :
    apexι(S) ≫ horn20RightConeIsoSquare.hom = squarePoint.{u} 1 1 := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, horn20RightConeIsoSquare_hom_inr]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rfl

private theorem squareVertex_eq_iff {i j k l : Fin 2} :
    squareVertex.{u} i j = squareVertex k l ↔ (i,j) = (k,l) := by
  constructor
  · intro h
    have h₁ := congrArg (fun z : Square.{u} _⦋0⦌ ↦ z.1) h
    have h₂ := congrArg (fun z : Square.{u} _⦋0⦌ ↦ z.2) h
    have eval (a b : Fin 2) : squareVertex.{u} a b = (iv a, iv b) := by rfl
    rw [eval, eval] at h₁ h₂
    exact Prod.ext (stdSimplex.obj₀Equiv.symm.injective h₁) (stdSimplex.obj₀Equiv.symm.injective h₂)
  · intro h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl

private theorem spanShape_quasicategory : (SpanShape.{u}).Quasicategory := by
  exact (innerFibration_iff_quasicategory_of_iso_nerve horn20IsoNerveSpan.{u} (𝟙 SpanShape.{u})).1
    ⟨innerFibrations.of_isIso _⟩

/-- Lift a compact-valued coherent span colimit through the supplied original
pushout, and compute the colimit at the actual fourth vertex. -/
private theorem exists_compactPushoutApproximation_of_spanCone
    {J X : SSet.{u}} [X.Quasicategory] [hJ : FunctorToTypes.Small.{w} J]
    {τ : Cardinal.{v}} (hFilt : IsKappaFiltered J τ)
    (hColim : ∀ b : S ⟶ X, ∃ c : Cone(S) ⟶ X, baseι(S) ≫ c = b ∧ IsColimitDiagram c)
    (hPushout : CompactPushoutClosed.{u,v,w} X τ)
    (σ : Square.{u} ⟶ X) (hσ : IsPushoutSquare σ)
    (d : Cone(J) ⟶ (ihom S).obj X)
    (hd : apexι(J) ≫ d = functionSpaceDiagramPoint (baseι(S) ≫ horn20RightConeIsoSquare.hom ≫ σ))
    (hc : ∀ s : S _⦋0⦌, IsColimitDiagram (d ≫ evalAtVertex s X))
    (hcompact : ∀ (j : J _⦋0⦌) (s : S _⦋0⦌),
      IsKappaCompactObject.{u,v,w} τ
        ((baseι(J) ≫ d ≫ evalAtVertex s X).app (op ⦋0⦌) j)) :
    HasCompactPushoutApproximation.{u,v,w} τ σ := by
  let : (S).Quasicategory := spanShape_quasicategory
  let : Mono (apexι(J)) := LeanFormalizations.Quasicategories.mono_inr _ _
  let e := horn20RightConeIsoSquare.{u}
  obtain ⟨D, hD, hTip, hStage⟩ := exists_colimitFamily_with_suppliedVertex hColim d
    (apexι(J)) (e.hom ≫ σ) hσ hd
  let q := D ≫ (pre e.inv).app X
  have hqTip : apexι(J) ≫ q = functionSpaceDiagramPoint σ := by
    dsimp only [q]
    rw [← Category.assoc, hTip, functionSpaceDiagramPoint_pre, Iso.inv_hom_id_assoc]
  have hCol : IsColimitDiagram (D ≫ evalAtVertex (SSet.yonedaEquiv (apexι(S))) X) :=
    colim_at_supplied_family_apex D (fun t ↦ familyVertex_eq_uncurry D t ▸ hStage t) (fun s ↦ by
      rw [← eval_pre, hD]
      exact hc s)
  have hvApex : e.inv.app (op ⦋0⦌) (squareVertex.{u} 1 1) = SSet.yonedaEquiv (apexι(S)) := by
    rw [← SSet.yonedaEquiv_comp, ← squarePoint_apex]
    apply congrArg SSet.yonedaEquiv
    change (apexι(S) ≫ e.hom) ≫ e.inv = _
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨J, hJ, q, hFilt, hqTip, ?_, ?_⟩
  · rw [eval_pre, hvApex]
    exact hCol
  · intro j
    let t := (baseι(J)).app (op ⦋0⦌) j
    let b := (functionSpaceVertexEquiv (Cone(S)) X).symm (D.app (op ⦋0⦌) t)
    have hEq : atParameter t ≫ uncurry q = e.inv ≫ b := by
      rw [familyVertex_eq_uncurry]
      apply (functionSpaceVertexEquiv Square X).injective
      rw [Equiv.apply_symm_apply, ← SSet.functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
      rfl
    change IsPushoutSquare (atParameter t ≫ uncurry q) ∧ _
    have hb : IsPushoutSquare (e.inv ≫ b) := by
      change IsColimitDiagram (e.hom ≫ e.inv ≫ b)
      rw [Iso.hom_inv_id_assoc]
      exact hStage t
    have hS (s : S _⦋0⦌) : IsKappaCompactObject.{u,v,w} τ
        ((baseι(S) ≫ b).app (op ⦋0⦌) s) := by
      have hel := congrArg (fun f ↦ f.app (op ⦋0⦌) j) (show baseι(J) ≫ d ≫ evalAtVertex s X =
          baseι(J) ≫ D ≫ evalAtVertex ((baseι(S)).app (op ⦋0⦌) s) X by
        rw [← hD, eval_pre])
      have he : ((baseι(J) ≫ D ≫ evalAtVertex ((baseι(S)).app (op ⦋0⦌) s) X).app
          (op ⦋0⦌)) j = (baseι(S) ≫ b).app (op ⦋0⦌) s := by
        rw [comp_evalAtVertex]
        let r := (baseι(S)).app (op ⦋0⦌) s
        have hg := congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ uncurry D))
          (atParameter_atDiagramPoint r t)
        simp only [Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
          familyVertex_eq_uncurry] at hg
        exact hg.symm
      exact (hel.trans he) ▸ hcompact j s
    have hA (i j : Fin 2) (h : (i,j) ≠ (1,1)) :
        IsKappaCompactObject.{u,v,w} τ (corner (e.inv ≫ b) i j) := by
      let x := e.inv.app (op ⦋0⦌) (squareVertex i j)
      change IsKappaCompactObject.{u,v,w} τ (b.app (op ⦋0⦌) x)
      rcases simplicialJoin_vertex_mem_range S P x with ⟨s, hs⟩ | ⟨p, hp⟩
      · rw [← hs]
        exact hS s
      · have hp0 : p = SSet.yonedaEquiv (𝟙 P) := by
          apply SSet.yonedaEquiv.symm.injective
          exact stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [hp0, ← SSet.yonedaEquiv_comp, Category.id_comp] at hp
        have heq : (SSet.yonedaEquiv (apexι(S))) = x := hp
        have hv : e.hom.app (op ⦋0⦌) x = squareVertex i j := by
          change (e.inv ≫ e.hom).app (op ⦋0⦌) (squareVertex i j) = _
          rw [Iso.inv_hom_id]
          rfl
        have hz := congrArg (fun q ↦ e.hom.app (op ⦋0⦌) q) heq
        rw [← SSet.yonedaEquiv_comp, squarePoint_apex, hv] at hz
        exact False.elim (h ((squareVertex_eq_iff).1 hz.symm))
    refine ⟨hEq.symm ▸ hb, fun s ↦ ?_⟩
    change IsKappaCompactObject.{u,v,w} τ ((atParameter t ≫ uncurry q).app (op ⦋0⦌) s)
    rw [hEq]
    have ht : IsKappaCompactObject.{u,v,w} τ (corner (e.inv ≫ b) 1 1) :=
      hPushout _ hb (hA 0 0 (by decide)) (hA 1 0 (by decide)) (hA 0 1 (by decide))
    obtain ⟨i,j,rfl⟩ : ∃ i j : Fin 2, squareVertex i j = s := by
      refine ⟨stdSimplex.obj₀Equiv s.1, stdSimplex.obj₀Equiv s.2, ?_⟩
      show ((iv (stdSimplex.obj₀Equiv s.1), iv (stdSimplex.obj₀Equiv s.2)) : Square.{u} _⦋0⦌) = s
      exact Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
    rw [← corner_eq_eval]
    by_cases h : (i,j) = (1,1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ht
    · exact hA i j h

end
end HigherToposTheory.RelativeCompactCartesianPushout
