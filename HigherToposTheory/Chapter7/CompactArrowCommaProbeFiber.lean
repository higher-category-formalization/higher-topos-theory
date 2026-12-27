module

public import HigherToposTheory.Chapter7.CompactArrowCommaProbeTransport
import all HigherToposTheory.Chapter7.CompactArrowCommaProbeDiagram
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism

/-!
# Strict mapping fibres of compact probe transport

The vertical arrow of a transport square is the actual fixed-endpoint
mapping cylinder in the strict fibre of the base evaluation.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section


private theorem probePoint_const {K E : SSet.{v}} (e : (Δ[0] : SSet.{v}) ⟶ E) :
    stdSimplex.isTerminalObj₀.from K ≫ e = SSet.const (X := K) (SSet.yonedaEquiv e) := by
  have h : e = SSet.const (SSet.yonedaEquiv e) := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_const _).symm
  conv_lhs => rw [h, SSet.comp_const]

private theorem probeTransportArrowBoundary_iff {K E B : SSet.{v}} (p : E ⟶ B)
    (b : (Δ[1] : SSet.{v}) ⟶ B) (s t : (Δ[1] : SSet.{v}) ⟶ E) (i : Fin 2) (a : K ⊗ (Δ[1] : SSet.{v}) ⟶ E) :
    (a ≫ p = snd K (Δ[1] : SSet.{v}) ≫ probeSquareEnd i ≫ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b ∧
      K ◁ probeSquareVertex 0 ≫ a = snd K (Δ[0] : SSet.{v}) ≫ probeSquareVertex i ≫ s ∧
      K ◁ probeSquareVertex 1 ≫ a = snd K (Δ[0] : SSet.{v}) ≫ probeSquareVertex i ≫ t) ↔
    (a ≫ p = SSet.const (SSet.yonedaEquiv (probeSquareVertex i ≫ b)) ∧
      SSet.ι₀ ≫ a = SSet.const (SSet.yonedaEquiv (probeSquareVertex i ≫ s)) ∧
      SSet.ι₁ ≫ a = SSet.const (SSet.yonedaEquiv (probeSquareVertex i ≫ t))) := by
  have hb : snd K (Δ[1] : SSet.{v}) ≫ probeSquareEnd i ≫ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b =
      SSet.const (SSet.yonedaEquiv (probeSquareVertex i ≫ b)) := by
    have h : snd K (Δ[1] : SSet.{v}) ≫ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{v}) = stdSimplex.isTerminalObj₀.from _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [probeSquareEnd, lift_fst_assoc]
    simp only [Category.assoc]
    rw [← Category.assoc (snd K (Δ[1] : SSet.{v})), h, probePoint_const]
  have hFace (j : Fin 2) (l : (Δ[1] : SSet.{v}) ⟶ E) :
      K ◁ probeSquareVertex j ≫ a = snd K (Δ[0] : SSet.{v}) ≫ probeSquareVertex i ≫ l ↔
      IntervalCorrespondence.intervalFace K j ≫ a = SSet.const (SSet.yonedaEquiv (probeSquareVertex i ≫ l)) := by
    constructor
    · intro h
      exact (probeSquareVertex_cancel j h).trans (probePoint_const _)
    · intro h
      have h' : snd K (Δ[0] : SSet.{v}) = stdSimplex.isTerminalObj₀.from _ := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [probeSquareVertex_parameter, Category.assoc, h, SSet.comp_const, h', probePoint_const]
  rw [hb, hFace 0 s, hFace 1 t]
  rfl

/-- The constrained arrow space represents the literal vertical cylinders
with the prescribed base vertex and endpoints. -/
def probeTransportArrowHomEquiv {K E B : SSet.{v}} (p : E ⟶ B)
    (b : (Δ[1] : SSet.{v}) ⟶ B) (s t : (Δ[1] : SSet.{v}) ⟶ E) (i : Fin 2) :
    (K ⟶ probeTransportArrowSpace p b s t i) ≃
      {a : K ⊗ (Δ[1] : SSet.{v}) ⟶ E // a ≫ p = SSet.const (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ b)) ∧
        SSet.ι₀ ≫ a = SSet.const (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ s)) ∧
        SSet.ι₁ ≫ a = SSet.const (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ t))} :=
  (fixedProbeDiagramHomEquiv p (probeSquareEnd i ≫ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b)
    (probeSquareVertex 0) (probeSquareVertex 1) (probeSquareVertex i ≫ s) (probeSquareVertex i ≫ t)).trans
    ((Equiv.refl _).subtypeEquiv (probeTransportArrowBoundary_iff p b s t i))

theorem probeTransportArrowHomEquiv_precomp {K K' E B : SSet.{v}} (p : E ⟶ B)
    (b : (Δ[1] : SSet.{v}) ⟶ B) (s t : (Δ[1] : SSet.{v}) ⟶ E) (i : Fin 2) (k : K' ⟶ K)
    (f : K ⟶ probeTransportArrowSpace p b s t i) :
    (probeTransportArrowHomEquiv p b s t i (k ≫ f)).val =
      (k ▷ (Δ[1] : SSet.{v})) ≫ (probeTransportArrowHomEquiv p b s t i f).val :=
  probeTransportArrowDiagram_precomp p b s t i k f

private theorem probeCylinderEndpointBraiding (K : SSet.{v}) (i : Fin 2) :
    leftCylinderEndpoint i K ≫ (β_ (Δ[1] : SSet.{v}) K).hom = IntervalCorrespondence.intervalFace K i := by
  fin_cases i
  · change leftCylinderEndpoint 0 K ≫ (β_ (Δ[1] : SSet.{v}) K).hom = IntervalCorrespondence.intervalFace K 0
    rw [← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry, Category.comp_id]
    rfl
  · change leftCylinderEndpoint 1 K ≫ (β_ (Δ[1] : SSet.{v}) K).hom = IntervalCorrespondence.intervalFace K 1
    rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry, Category.comp_id]
    rfl

/-- The strict mapping fibre in the base fibre represents exactly the
ambient vertical cylinders with the same literal endpoints. -/
def strictFiberCylinderHomEquiv {K E B : SSet.{v}} (p : E ⟶ B) (b : B _⦋0⦌) :
    let c := SSet.const (X := (Δ[0] : SSet.{v})) b
    ∀ x y : (pullback p c) _⦋0⦌,
      (K ⟶ cylinderMappingFiber x y) ≃
        {a : K ⊗ (Δ[1] : SSet.{v}) ⟶ E // a ≫ p = SSet.const b ∧
          SSet.ι₀ ≫ a = SSet.const ((pullback.fst p c).app (op ⦋0⦌) x) ∧
          SSet.ι₁ ≫ a = SSet.const ((pullback.fst p c).app (op ⦋0⦌) y)} := by
  intro c x y
  let V := pullback p c
  let j : V ⟶ E := pullback.fst p c
  have hj : j ≫ p = pullback.snd p c ≫ c := pullback.condition
  let e := cylinderMappingFiberHomEquiv (T := K) x y
  refine e.trans ?_
  refine
    { toFun := fun a ↦ ⟨(β_ K (Δ[1] : SSet.{v})).hom ≫ a.val ≫ j, ?_, ?_, ?_⟩
      invFun := fun a ↦ ?_
      left_inv := ?_
      right_inv := ?_ }
  · simp only [Category.assoc, hj]
    simp only [c, SSet.comp_const]
  · rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, ← Category.assoc, a.property.1,
      SSet.const_comp]
  · rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, ← Category.assoc, a.property.2,
      SSet.const_comp]
  · let a' : (Δ[1] : SSet.{v}) ⊗ K ⟶ V := pullback.lift ((β_ (Δ[1] : SSet.{v}) K).hom ≫ a.val)
      (stdSimplex.isTerminalObj₀.from _) (by rw [Category.assoc, a.property.1, SSet.comp_const, SSet.comp_const])
    have h' : a' ≫ j = (β_ (Δ[1] : SSet.{v}) K).hom ≫ a.val := pullback.lift_fst _ _ _
    have hEndpoint (i : Fin 2) (z : V _⦋0⦌)
        (hz : IntervalCorrespondence.intervalFace K i ≫ a.val = SSet.const (j.app (op ⦋0⦌) z)) :
        leftCylinderEndpoint i K ≫ a' = SSet.const z := by
      apply pullback.hom_ext
      · change (leftCylinderEndpoint i K ≫ a') ≫ j = SSet.const z ≫ j
        rw [Category.assoc, h', ← Category.assoc, probeCylinderEndpointBraiding, hz, SSet.const_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact ⟨a', hEndpoint 0 x a.property.2.1, hEndpoint 1 y a.property.2.2⟩
  · intro a
    apply Subtype.ext
    apply pullback.hom_ext
    · rw [pullback.lift_fst, ← Category.assoc (β_ (Δ[1] : SSet.{v}) K).hom, SymmetricCategory.symmetry, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro a
    apply Subtype.ext
    change (β_ K (Δ[1] : SSet.{v})).hom ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = a.val
    rw [pullback.lift_fst, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

theorem strictFiberCylinderHomEquiv_precomp {K K' E B : SSet.{v}} (p : E ⟶ B) (b : B _⦋0⦌)
    (x y : (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) b)) _⦋0⦌)
    (i : K' ⟶ K) (f : K ⟶ cylinderMappingFiber x y) :
    (strictFiberCylinderHomEquiv p b x y (i ≫ f)).val =
      (i ▷ (Δ[1] : SSet.{v})) ≫ (strictFiberCylinderHomEquiv p b x y f).val := by
  change (β_ K' (Δ[1] : SSet.{v})).hom ≫ (cylinderMappingFiberHomEquiv x y (i ≫ f)).val ≫ _ =
    (i ▷ (Δ[1] : SSet.{v})) ≫ (β_ K (Δ[1] : SSet.{v})).hom ≫ (cylinderMappingFiberHomEquiv x y f).val ≫ _
  rw [cylinderMappingFiberHomEquiv_naturality, Category.assoc, ← BraidedCategory.braiding_naturality_left_assoc]

/-- The transport arrow space is the strict mapping fibre of the
original endpoint objects in the fibre over the same base vertex. -/
theorem exists_probeTransportArrowSpaceIsoCylinder
    {E B : SSet.{v}} (p : E ⟶ B) (b : (Δ[1] : SSet.{v}) ⟶ B) (s t : (Δ[1] : SSet.{v}) ⟶ E) (i : Fin 2) :
    let w := SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ b)
    let c := SSet.const (X := (Δ[0] : SSet.{v})) w
    ∀ (x y : (pullback p c) _⦋0⦌),
      (pullback.fst p c).app (op ⦋0⦌) x = SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ s) →
      (pullback.fst p c).app (op ⦋0⦌) y = SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ t) →
      ∃ e : cylinderMappingFiber x y ≅ probeTransportArrowSpace p b s t i,
        ∀ (K : SSet.{v}) (a : K ⟶ cylinderMappingFiber x y),
          probeTransportArrowDiagram p b s t i (a ≫ e.hom) =
            (strictFiberCylinderHomEquiv p w x y a).val := by
  intro w c x y hx hy
  let A := probeTransportArrowSpace p b s t i
  let F := cylinderMappingFiber x y
  let e (K : SSet.{v}) := probeTransportArrowHomEquiv (K := K) p b s t i
  let d (K : SSet.{v}) := (strictFiberCylinderHomEquiv (K := K) p w x y).trans
    ((Equiv.refl _) |>.subtypeEquiv (fun a ↦ by rw [Equiv.refl_apply, hx, hy]))
  have hd (K : SSet.{v}) (a : K ⟶ F) : (d K a).val = (strictFiberCylinderHomEquiv p w x y a).val :=
    rfl
  let h : F ⟶ A := (e F).symm (d F (𝟙 F))
  let k : A ⟶ F := (d A).symm (e A (𝟙 A))
  have hh : (e F h).val = (d F (𝟙 F)).val := congrArg Subtype.val (Equiv.apply_symm_apply (e F) _)
  have hk : (d A k).val = (e A (𝟙 A)).val := congrArg Subtype.val (Equiv.apply_symm_apply (d A) _)
  have hh' (K : SSet.{v}) (a : K ⟶ F) : (e K (a ≫ h)).val = (d K a).val := by
    change (probeTransportArrowHomEquiv p b s t i (a ≫ h)).val = _
    rw [probeTransportArrowHomEquiv_precomp, show (_ : F ⊗ (Δ[1] : SSet.{v}) ⟶ E) = _ from hh, hd, hd]
    rw [← strictFiberCylinderHomEquiv_precomp, Category.comp_id]
  have hk' (K : SSet.{v}) (a : K ⟶ A) : (d K (a ≫ k)).val = (e K a).val := by
    rw [hd, strictFiberCylinderHomEquiv_precomp, ← hd, hk]
    change _ = (probeTransportArrowHomEquiv p b s t i a).val
    conv_rhs => rw [← Category.comp_id a]
    rw [probeTransportArrowHomEquiv_precomp]
  refine ⟨⟨h,k, ?_, ?_⟩, fun K a ↦ (hh' K a).trans (hd K a)⟩
  · apply (d F).injective
    apply Subtype.ext
    rw [hk', hh]
  · apply (e A).injective
    apply Subtype.ext
    rw [hh', hk]

end
end HigherToposTheory
