module

public import HigherToposTheory.Chapter7.CompactArrowCommaProbeTransport
import all HigherToposTheory.Chapter7.CompactArrowCommaProbeDiagram
import HigherToposTheory.Chapter2.CartesianFiberSequences
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import all HigherToposTheory.Chapter7.CompactArrowPointComma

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

set_option backward.isDefEq.respectTransparency false in
/-- The fibre of the strict fixed-target arrow family fixes the two
original endpoint evaluations. The isomorphism retains the actual arrow. -/
theorem exists_strictFixedTargetArrowFamilyFiberIsoCylinder
    {K V : SSet.{v}} (a : K ⟶ V) (c : V _⦋0⦌) (z : K _⦋0⦌) :
    let w := SSet.const (X := (Δ[0] : SSet.{v})) c
    let s := fixedTargetSource w
    let v := SSet.const (X := (Δ[0] : SSet.{v})) z
    let Q := pullback.snd s a
    let x := a.app (op ⦋0⦌) z
    let e := SSet.const (X := (Δ[0] : SSet.{v})) (x, c)
    ∃ i : pullback Q v ≅ cylinderMappingFiber x c,
      i.hom ≫ pullback.fst (arrowEndpoints V) e =
        pullback.fst Q v ≫ pullback.fst s a ≫ pullback.fst (arrowEndpoint V 1) w := by
  intro w s v' Q x e
  let b := SSet.const (X := (Δ[0] : SSet.{v})) x
  let L := pullback s b
  let C := pullback (arrowEndpoints V) e
  let r := pullback.fst (arrowEndpoints V) e
  let π := pullback.fst (arrowEndpoint V 1) w
  let f := pullback.fst s b ≫ π
  have hf₀ : f ≫ arrowEndpoint V 0 = SSet.const x := by
    change pullback.fst s b ≫ π ≫ arrowEndpoint V 0 = _
    rw [show π ≫ arrowEndpoint V 0 = s from rfl, pullback.condition, SSet.comp_const]
  have hf₁ : f ≫ arrowEndpoint V 1 = SSet.const c := by
    rw [Category.assoc, show π ≫ arrowEndpoint V 1 = pullback.snd (arrowEndpoint V 1) w ≫ w
      from pullback.condition, SSet.comp_const, SSet.comp_const]
  have hf : f ≫ arrowEndpoints V = stdSimplex.isTerminalObj₀.from L ≫ e := by
    apply CartesianMonoidalCategory.hom_ext
    · change f ≫ arrowEndpoints V ≫ fst V V = _
      rw [arrowEndpoints, lift_fst, hf₀]
      rfl
    · change f ≫ arrowEndpoints V ≫ snd V V = _
      rw [arrowEndpoints, lift_snd, hf₁]
      rfl
  let F : L ⟶ C := pullback.lift f (stdSimplex.isTerminalObj₀.from _) hf
  have hF : F ≫ r = f := pullback.lift_fst _ _ _
  have hr₀ : r ≫ arrowEndpoint V 0 = SSet.const x := by
    rw [← lift_fst (arrowEndpoint V 0) (arrowEndpoint V 1), ← Category.assoc]
    change r ≫ arrowEndpoints V ≫ fst V V = _
    rw [← Category.assoc, pullback.condition, Category.assoc, SSet.const_comp, SSet.comp_const]
    rfl
  have hr₁ : r ≫ arrowEndpoint V 1 = SSet.const c := by
    rw [← lift_snd (arrowEndpoint V 0) (arrowEndpoint V 1), ← Category.assoc]
    change r ≫ arrowEndpoints V ≫ snd V V = _
    rw [← Category.assoc, pullback.condition, Category.assoc, SSet.const_comp, SSet.comp_const]
    rfl
  let G₁ : C ⟶ fixedTargetArrowFiber w := pullback.lift r (stdSimplex.isTerminalObj₀.from _)
    (by rw [hr₁, SSet.comp_const])
  have hG₁ : G₁ ≫ π = r := pullback.lift_fst _ _ _
  have hGb : G₁ ≫ s = stdSimplex.isTerminalObj₀.from C ≫ b := by
    change G₁ ≫ π ≫ arrowEndpoint V 0 = _
    rw [← Category.assoc, hG₁, hr₀, SSet.comp_const]
  let G : C ⟶ L := pullback.lift G₁ (stdSimplex.isTerminalObj₀.from _) hGb
  have hG : G ≫ pullback.fst s b = G₁ := pullback.lift_fst _ _ _
  let IC : L ≅ C := ⟨F, G, by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · change ((F ≫ G) ≫ pullback.fst s b) ≫ π = ((𝟙 L) ≫ pullback.fst s b) ≫ π
        rw [Category.assoc F, hG, Category.assoc, hG₁, hF, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _,
    by
      apply pullback.hom_ext
      · change (G ≫ F) ≫ r = 𝟙 C ≫ r
        rw [Category.assoc, hF, ← Category.assoc G, hG, hG₁, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let I₁ := pullbackLeftPullbackSndIso s a v'
  have hA : v' ≫ a = b := SSet.const_comp _ _
  let I₂ := pullback.congrHom (f₁ := s) rfl hA
  have h₂ : I₂.hom ≫ pullback.fst s b = pullback.fst s (v' ≫ a) := by
    dsimp only [I₂]
    generalize b = b' at hA ⊢
    subst b'
    simp [pullback.congrHom]
  refine ⟨I₁ ≪≫ I₂ ≪≫ IC, ?_⟩
  change (I₁.hom ≫ I₂.hom ≫ F) ≫ r = _
  simp only [Category.assoc, hF, f]
  rw [← Category.assoc I₂.hom, h₂, pullbackLeftPullbackSndIso_hom_fst_assoc]

private theorem whiskerConstantProbe {A K : SSet.{v}} (x : K _⦋0⦌) :
    (SSet.const (X := A) x ▷ (Δ[1] : SSet.{v})) = snd A (Δ[1] : SSet.{v}) ≫ IntervalCorrespondence.intervalEdge x := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerRight_fst, Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const]
  · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem strictFiberCylinderHomEquiv_arrow {A E B : SSet.{v}}
    (p : E ⟶ B) (b : B _⦋0⦌)
    (x y : (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) b)) _⦋0⦌) (f : A ⟶ cylinderMappingFiber x y) :
    horizontalArrowDiagram (strictFiberCylinderHomEquiv p b x y f).val =
      f ≫ pullback.fst (arrowEndpoints _) (SSet.const (X := (Δ[0] : SSet.{v})) (x,y)) ≫
        (ihom (Δ[1] : SSet.{v})).map (pullback.fst p (SSet.const b)) := by
  let V := pullback p (SSet.const (X := (Δ[0] : SSet.{v})) b)
  let xy : (V ⊗ V) _⦋0⦌ := (x,y)
  let r : cylinderMappingFiber x y ⟶ (ihom (Δ[1] : SSet.{v})).obj V :=
    pullback.fst (arrowEndpoints V) (SSet.const (X := (Δ[0] : SSet.{v})) xy)
  let j : V ⟶ E := pullback.fst p (SSet.const b)
  change horizontalArrowDiagram (strictFiberCylinderHomEquiv p b x y f).val =
    f ≫ r ≫ (ihom (Δ[1] : SSet.{v})).map j
  apply uncurry_injective
  rw [← Category.assoc f, uncurry_natural_right, horizontalArrowDiagram, uncurry_curry]
  rw [show (strictFiberCylinderHomEquiv p b x y f).val = (β_ A (Δ[1] : SSet.{v})).hom ≫
    (cylinderMappingFiberHomEquiv x y f).val ≫ pullback.fst p (SSet.const b) from rfl,
    ← Category.assoc (β_ (Δ[1] : SSet.{v}) A).hom, SymmetricCategory.symmetry, Category.id_comp,
    cylinderMappingFiberHomEquiv_uncurry]

set_option backward.isDefEq.respectTransparency false in
/-- A family map whose actual terminal arrow is the terminal side of
the chosen transport square is a pointwise equivalence when its
original chart is a fibrewise categorical equivalence. -/
theorem rightFibrationPointwiseEquivalence_probeArrowMap_of_transportTriangles
    {D K E B : SSet.{v}} {p : E ⟶ B} (hp : IsCartesianFibration p) (hq : IsCocartesianFibration p)
    {q : D ⟶ K} (hD : rightFibrations q) (P : K ⊗ (Δ[1] : SSet.{v}) ⟶ B) (S T : K ⊗ (Δ[1] : SSet.{v}) ⟶ E)
    (hS : S ≫ p = P) (hT : T ≫ p = P)
    (hSC : ∀ x : K _⦋0⦌, IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ S))
    (hTC : ∀ x : K _⦋0⦌, IsCartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ T))
    (M : ProbeTransportTriangles p ((q ▷ (Δ[1] : SSet.{v})) ≫ P) ((q ▷ (Δ[1] : SSet.{v})) ≫ S) ((q ▷ (Δ[1] : SSet.{v})) ≫ T))
    (b : B _⦋0⦌) :
    let w := SSet.const (X := (Δ[0] : SSet.{v})) b
    let V := pullback p w
    ∀ (a : K ⟶ V) (c : V _⦋0⦌),
      SSet.ι₁ ≫ P = SSet.const b →
      SSet.ι₁ ≫ S = a ≫ pullback.fst p w →
      SSet.ι₁ ≫ T = SSet.const ((pullback.fst p w).app (op ⦋0⦌) c) →
      let v := SSet.const (X := (Δ[0] : SSet.{v})) c
      let s := fixedTargetSource v
      let Q := Over.mk (pullback.snd s a)
      rightFibrations Q.hom →
      ∀ (m : Over.mk q ⟶ Q),
        m.left ≫ pullback.fst s a ≫ pullback.fst (arrowEndpoint V 1) v ≫
          (ihom (Δ[1] : SSet.{v})).map (pullback.fst p w) = horizontalArrowDiagram (D ◁ stdSimplex.δ (0 : Fin 3) ≫ M.second) →
        (∀ x : K _⦋0⦌,
          let A := pullback q (SSet.const (X := (Δ[0] : SSet.{v})) x)
          let k := IntervalCorrespondence.intervalEdge x
          ∃ f : A ⟶ probeTransportArrowSpace p (k ≫ P) (k ≫ S) (k ≫ T) 0,
            categoricalEquivalences f ∧
            probeTransportArrowDiagram p (k ≫ P) (k ≫ S) (k ≫ T) 0 f =
              (pullback.fst q (SSet.const x) ▷ (Δ[1] : SSet.{v})) ≫ D ◁ stdSimplex.δ (2 : Fin 3) ≫ M.first) →
        RightFibrationPointwiseEquivalence m := by
  intro w V a c hP₁ hS₁ hT₁ v s Q hQ m hm h0 v₀
  let x := SSet.yonedaEquiv v₀
  have hu : v₀ = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_const _).symm
  rw [hu]
  let u : (Δ[0] : SSet.{v}) ⟶ K := SSet.const x
  let A := pullback q u
  let Z := pullback Q.hom u
  let π := pullback.fst q u
  let k := IntervalCorrespondence.intervalEdge x
  let b' := k ≫ P
  let s' := k ≫ S
  let t' := k ≫ T
  have hproj : π ≫ q = SSet.const x := pullback.condition.trans (SSet.comp_const _ _)
  have htens (h : K ⊗ (Δ[1] : SSet.{v}) ⟶ B) : (π ▷ (Δ[1] : SSet.{v})) ≫ (q ▷ (Δ[1] : SSet.{v})) ≫ h = snd A (Δ[1] : SSet.{v}) ≫ k ≫ h := by
    rw [← Category.assoc, ← comp_whiskerRight, hproj, whiskerConstantProbe, Category.assoc]
  have htensE (h : K ⊗ (Δ[1] : SSet.{v}) ⟶ E) : (π ▷ (Δ[1] : SSet.{v})) ≫ (q ▷ (Δ[1] : SSet.{v})) ≫ h = snd A (Δ[1] : SSet.{v}) ≫ k ≫ h := by
    rw [← Category.assoc, ← comp_whiskerRight, hproj, whiskerConstantProbe, Category.assoc]
  let N : ProbeTransportTriangles p (snd A (Δ[1] : SSet.{v}) ≫ b') (snd A (Δ[1] : SSet.{v}) ≫ s') (snd A (Δ[1] : SSet.{v}) ≫ t') :=
    ⟨(M.precomp π).first, (M.precomp π).second,
      by simpa only [htens P] using (M.precomp π).first_base,
      by simpa only [htens P] using (M.precomp π).second_base,
      by simpa only [htensE T] using (M.precomp π).target_face,
      by simpa only [htensE S] using (M.precomp π).source_face,
      (M.precomp π).diagonal⟩
  have hδ : stdSimplex.δ (0 : Fin 2) ≫ k = SSet.const x ≫ SSet.ι₁ :=
    (edgeEndpointPoint_one k).symm.trans (intervalEdge_endpoint x 1)
  have hSide (h : K ⊗ (Δ[1] : SSet.{v}) ⟶ E) : stdSimplex.δ (0 : Fin 2) ≫ k ≫ h = SSet.const x ≫ SSet.ι₁ ≫ h := by
    rw [← Category.assoc, hδ, Category.assoc]
  have hb' : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2).rev ≫ b') = b := by
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ k ≫ P) = b
    rw [← Category.assoc, hδ, Category.assoc, hP₁, SSet.comp_const, SSet.yonedaEquiv_const]
  have ha' : (pullback.fst p w).app (op ⦋0⦌) (a.app (op ⦋0⦌) x) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2).rev ≫ s') := by
    rw [show stdSimplex.δ (1 : Fin 2).rev ≫ s' = _ from hSide S, hS₁, ← Category.assoc,
      SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
  have hc' : (pullback.fst p w).app (op ⦋0⦌) c =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2).rev ≫ t') := by
    rw [show stdSimplex.δ (1 : Fin 2).rev ≫ t' = _ from hSide T, hT₁, SSet.comp_const, SSet.yonedaEquiv_const]
  obtain ⟨I₀, hI₀⟩ := exists_strictFixedTargetArrowFamilyFiberIsoCylinder a c x
  have hCast (w₁ : B _⦋0⦌) (hw₁ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2).rev ≫ b') = w₁)
      (x₁ y₁ : (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) w₁)) _⦋0⦌)
      (hx : (pullback.fst p (SSet.const (X := (Δ[0] : SSet.{v})) w₁)).app (op ⦋0⦌) x₁ =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2).rev ≫ s'))
      (hy : (pullback.fst p (SSet.const (X := (Δ[0] : SSet.{v})) w₁)).app (op ⦋0⦌) y₁ =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2).rev ≫ t')) :
      ∃ e : cylinderMappingFiber x₁ y₁ ≅ probeTransportArrowSpace p b' s' t' 1,
        ∀ (K₁ : SSet.{v}) (f : K₁ ⟶ cylinderMappingFiber x₁ y₁),
          probeTransportArrowDiagram p b' s' t' 1 (f ≫ e.hom) =
            (strictFiberCylinderHomEquiv p w₁ x₁ y₁ f).val := by
    subst w₁
    exact exists_probeTransportArrowSpaceIsoCylinder p b' s' t' 1 x₁ y₁ hx hy
  obtain ⟨I₁, hI₁⟩ := hCast b hb' (a.app (op ⦋0⦌) x) c ha' hc'
  let m' : A ⟶ Z := vertexFiberMap (Over.mk q).hom Q.hom m.left m.w u
  let f₁ : A ⟶ probeTransportArrowSpace p b' s' t' 1 := m' ≫ I₀.hom ≫ I₁.hom
  obtain ⟨f₀, hf₀, hf₀A⟩ := h0 x
  have hN₀ : A ◁ stdSimplex.δ (2 : Fin 3) ≫ N.first =
      (π ▷ (Δ[1] : SSet.{v})) ≫ D ◁ stdSimplex.δ (2 : Fin 3) ≫ M.first := by
    change A ◁ stdSimplex.δ (2 : Fin 3) ≫ (π ▷ (Δ[2] : SSet.{v})) ≫ M.first = _
    rw [MonoidalCategory.whisker_exchange_assoc]
  have hN₁ : A ◁ stdSimplex.δ (0 : Fin 3) ≫ N.second =
      (π ▷ (Δ[1] : SSet.{v})) ≫ D ◁ stdSimplex.δ (0 : Fin 3) ≫ M.second := by
    change A ◁ stdSimplex.δ (0 : Fin 3) ≫ (π ▷ (Δ[2] : SSet.{v})) ≫ M.second = _
    rw [MonoidalCategory.whisker_exchange_assoc]
  have hf₁A : probeTransportArrowDiagram p b' s' t' 1 f₁ = A ◁ stdSimplex.δ (0 : Fin 3) ≫ N.second := by
    suffices h : horizontalArrowDiagram (probeTransportArrowDiagram p b' s' t' 1 f₁) =
        horizontalArrowDiagram (A ◁ stdSimplex.δ (0 : Fin 3) ≫ N.second) by
      have hc := congrArg (fun d ↦ (β_ A (Δ[1] : SSet.{v})).hom ≫ uncurry d) h
      simpa only [uncurry_horizontalArrowDiagram] using hc
    rw [show f₁ = (m' ≫ I₀.hom) ≫ I₁.hom by simp only [f₁, Category.assoc], hI₁,
      strictFiberCylinderHomEquiv_arrow, Category.assoc]
    let xy : (V ⊗ V) _⦋0⦌ := (a.app (op ⦋0⦌) x, c)
    change m' ≫ I₀.hom ≫ pullback.fst (arrowEndpoints V) (SSet.const (X := (Δ[0] : SSet.{v})) xy) ≫
      (ihom (Δ[1] : SSet.{v})).map (pullback.fst p w) = _
    rw [← Category.assoc I₀.hom, hI₀, hN₁, horizontalArrowDiagram_comp]
    have hproj' : m' ≫ pullback.fst Q.hom u = π ≫ m.left := pullback.lift_fst _ _ _
    simp only [Category.assoc]
    change m' ≫ pullback.fst Q.hom u ≫ pullback.fst s a ≫
      pullback.fst (arrowEndpoint V 1) v ≫ (ihom (Δ[1] : SSet.{v})).map (pullback.fst p w) = _
    rw [← Category.assoc m', hproj', Category.assoc π, hm]
  have hf₁ := (categoricalEquivalences_probeTransportArrowComparison hp hq b' s' t'
    (by dsimp only [s', b']; rw [Category.assoc, hS])
    (by dsimp only [t', b']; rw [Category.assoc, hT])
    (hSC x) (hTC x) N f₀ f₁ (hf₀A.trans hN₀.symm) hf₁A).1 hf₀
  have hIso : categoricalEquivalences (I₀.hom ≫ I₁.hom) := categoricalEquivalences.of_isIso _
  have hCat : categoricalEquivalences m' := categoricalEquivalences.of_postcomp _ _ hIso hf₁
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let : A.KanComplex := kanComplex_pullback_of_rightFibrations _ hD _
  let : Z.KanComplex := kanComplex_pullback_of_rightFibrations _ hQ _
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan m').1 hCat

end
end HigherToposTheory
