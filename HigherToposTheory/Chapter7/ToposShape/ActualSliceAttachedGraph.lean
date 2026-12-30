module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceIdentitySectionPair
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCoefficientSection
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceMarkedGraph
import all HigherToposTheory.Chapter6.LTopSlicePushouts
import LeanFormalizations.Quasicategories.InternalHomPushout

/-!
# A single diagram for the coefficient and its graph

For HTT 7.1.6.15 we need to compare a pair over the whole slice. Gluing
an interval to the coefficient space at its target lets us transport
the two coordinates together, with their common vertex fixed.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.SliceClassification LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v
namespace HigherToposTheory.ToposShape

noncomputable section

private def attachedPair {X Z : SSet.{v}} {U : X _⦋0⦌} (φ : X ⟶ Z)
    {o : Z _⦋0⦌} (d : Edge o (φ.app (op ⦋0⦌) U)) :
    pushout (SSet.yonedaEquiv.symm U) (stdSimplex.δ 0) ⟶ Z :=
  pushout.desc φ (SSet.yonedaEquiv.symm d.edge) (by
    rw [d.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
private theorem attachedPair_of_iso {X Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    (U : X _⦋0⦌)
    {φ ψ : X ⟶ Z} (hφ : IsInverseImageFunctor φ) (hψ : IsInverseImageFunctor ψ)
    {x y : Z _⦋0⦌} (hx : IsFinal Z x) (hy : IsFinal Z y)
    (d : Edge x (φ.app _ U)) (d' : Edge y (ψ.app _ U))
    (h : Nonempty (HomotopyCategory.mk (sectionPair hZ hφ d hx) ≅
      HomotopyCategory.mk (sectionPair hZ hψ d' hy))) :
    AreHomotopic (attachedPair φ d) (attachedPair ψ d') := by
  let c := SSet.yonedaEquiv.symm U
  let v := stdSimplex.δ.{u + 1} (0 : Fin 2)
  let D := pushout c v
  let : Z.Quasicategory := hZ.quasicategory
  obtain ⟨s, _, hs₁, hs₂⟩ := exists_sectionPairDiagram U Z
  have he {f : X ⟶ Z} (hf : IsInverseImageFunctor f) {a : Z _⦋0⦌} (ha : IsFinal Z a)
      (e : Edge a (f.app _ U)) :
      s.app (op ⦋0⦌) (sectionPair hZ hf e ha) =
        functionSpaceVertexEquiv D Z (attachedPair f e) := by
    let z := sectionPair hZ hf e ha
    let r := (functionSpaceVertexEquiv D Z).symm (s.app (op ⦋0⦌) z)
    have hr : functionSpaceVertexEquiv D Z r = s.app (op ⦋0⦌) z := Equiv.apply_symm_apply _ _
    have eq : r = attachedPair f e := by
      apply pushout.hom_ext
      · rw [attachedPair, pushout.inl_desc]
        apply (functionSpaceVertexEquiv X Z).injective
        rw [← functionSpaceVertexEquiv_pre, hr]
        change ((s ≫ (pre (pushout.inl c v)).app Z).app (op ⦋0⦌)) z = _
        rw [hs₁]
        change ((pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z)).app (op ⦋0⦌) (sectionPair hZ hf e ha)).val = _
        rw [sectionPair_snd, inverseImageVertex_val]
      · rw [attachedPair, pushout.inr_desc]
        apply (functionSpaceVertexEquiv _ Z).injective
        rw [← functionSpaceVertexEquiv_pre, hr]
        change ((s ≫ (pre (pushout.inr c v)).app Z).app (op ⦋0⦌)) z = _
        rw [hs₂]
        exact sectionPair_fst hZ hf e ha
    exact hr.symm.trans (congrArg (functionSpaceVertexEquiv D Z) eq)
  obtain ⟨i⟩ := h
  let e := (mapHomotopyCategory s).mapIso i
  apply (areHomotopic_iff_nonempty_iso _ _).2
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (he hφ hx d).symm) ≪≫ e ≪≫
    eqToIso (congrArg HomotopyCategory.mk (he hψ hy d'))⟩

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_actualSliceAttachedIdentityGraph
    (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let A := (Δ[0] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let a := arrowEndpoint C 0
    let P := fixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let i : P ⟶ E := pullback.fst _ _
    let q := overcategoryToFixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let k := SSet.yonedaEquiv.symm K
    let v : A ⟶ I := stdSimplex.δ 0
    let D := pushout k v
    ∀ (j : C ⟶ E) (l : I ⟶ (ihom (C ⊗ C)).obj E)
      (hj : j ≫ a = 𝟙 C) (_hJ : j ≫ p = SSet.const (spaces.ofKan onePointSpace.{u}))
      (_hEnd : stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd C C ≫ j))
      (hl : l ≫ (ihom (C ⊗ C)).map p = SliceClassification.swapFamily (fst C C ≫ j))
      (_hCL : HigherToposTheory.IsCartesianEdge ((ihom (C ⊗ C)).map p) l)
      (t : (Δ[2] : SSet.{u + 1}) ⟶ (ihom E).obj E),
      stdSimplex.δ 0 ≫ t = l ≫ (pre (lift a p)).app E →
      stdSimplex.δ 2 ≫ t ≫ (ihom E).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a →
      SSet.ι₀ ≫ uncurry (stdSimplex.δ 2 ≫ t) = a ≫ curry (snd I C) →
      (stdSimplex.δ 1 ≫ t) ≫ (ihom E).map a = SliceClassification.swapFamily (𝟙 E) →
      let φ := actualSliceCoefficientFiberFunctor j l hl K 0 ≫
        (pullback.congrHom rfl (actualSliceCoefficientBaseEdge_zero_of_source j hj K)).hom
      ∃ (N : D ⟶ spaceSliceTopos K) (G : D ⟶ P),
        pushout.inl k v ≫ N = (spaceSliceMorphism K).inverseImage ∧
        pushout.inr k v ≫ N = SSet.yonedaEquiv.symm (actualSliceCanonicalUnitEdge K).edge ∧
        pushout.inl k v ≫ G = φ ∧
        pushout.inr k v ≫ G ≫ i =
          lift (SSet.const K ≫ curry (snd I C)) (𝟙 I) ≫ uncurry (stdSimplex.δ 2 ≫ t) ∧
        AreHomotopic (N ≫ q) G := by
  intro C I A E p a P i q k v D j l hj hJ hEnd hl hCL t ht₀ ht hStart hInput φ
  obtain ⟨hφ, hx, hq, d, hd, hPair⟩ :=
    exists_actualSliceIdentitySectionPair K j l hj hJ hEnd hl hCL t ht₀ ht hStart hInput
  let r := (spaceSliceMorphism K).inverseImage
  let α := actualSliceCanonicalUnitEdge K
  let N := attachedPair r α
  let G := attachedPair φ d
  let hP := isInfinityTopos_targetEvalFiber isInfinityTopos_spaces K
  have h₀ : pushout.inl k v ≫ N = r := pushout.inl_desc _ _ _
  have h₁ : pushout.inr k v ≫ N = SSet.yonedaEquiv.symm α.edge := pushout.inr_desc _ _ _
  have hN : N ≫ q = attachedPair (r ≫ q) (α.map q) := by
    apply pushout.hom_ext
    · rw [← Category.assoc, h₀, attachedPair, pushout.inl_desc]
    · rw [← Category.assoc, h₁, attachedPair, pushout.inr_desc, SSet.yonedaEquiv_symm_comp]
      rfl
  refine ⟨N, G, h₀, h₁, pushout.inl_desc _ _ _, ?_, ?_⟩
  · rw [← Category.assoc, show G = attachedPair φ d from rfl, attachedPair, pushout.inr_desc, hd]
  · rw [hN]
    exact attachedPair_of_iso hP K ((IsInverseImageFunctor.of_geometricMorphism
      (spaceSliceMorphism K)).comp hq) hφ (hq.isFinal (isFinal_overcategoryVertex_id K)) hx
      (α.map q) d hPair

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
private theorem exists_attachedFamily {P C E : SSet.{v}} (K : C _⦋0⦌)
    (p : E ⟶ C) (a : P ⟶ C) (X : C ⊗ C ⟶ E)
    (Y : P ⊗ (Δ[1] : SSet.{v}) ⟶ E)
    (hX : X ≫ p = fst C C) (hY : Y ≫ p = fst _ _ ≫ a)
    (h : SSet.ι₁ ≫ Y = lift a (SSet.const K) ≫ X)
    (hc : ∀ (k : C _⦋0⦌) (f : (Δ[1] : SSet.{v}) ⟶ C),
      HigherToposTheory.IsCartesianEdge p (lift f (SSet.const k) ≫ X))
    (hy : ∀ (f : (Δ[1] : SSet.{v}) ⟶ P) (k : (Δ[1] : SSet.{v}) _⦋0⦌),
      HigherToposTheory.IsCartesianEdge p (lift f (SSet.const k) ≫ Y)) :
    let k := SSet.yonedaEquiv.symm K
    let w := stdSimplex.δ.{v} (0 : Fin 2)
    let D := pushout k w
    ∃ G : P ⊗ D ⟶ E, G ≫ p = fst P D ≫ a ∧
      (P ◁ pushout.inl k w) ≫ G = (a ▷ C) ≫ X ∧
      (P ◁ pushout.inr k w) ≫ G = Y ∧
      ∀ (f : (Δ[1] : SSet.{v}) ⟶ P) (z : D _⦋0⦌),
        HigherToposTheory.IsCartesianEdge p (lift f (SSet.const z) ≫ G) := by
  intro k w D
  let I := (Δ[1] : SSet.{v})
  let A := (Δ[0] : SSet.{v})
  let s := (IsPushout.of_hasPushout k w).map (tensorLeft P)
  have he : (P ◁ k) ≫ (a ▷ C) ≫ X = (P ◁ w) ≫ Y := by
    have h₀ : P ◁ w = fst P A ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [A, SSet.ι₁, w, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [h₀, Category.assoc, h, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ X) ?_
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [A, k, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  let G := s.desc _ _ he
  have hl : (P ◁ pushout.inl k w) ≫ G = (a ▷ C) ≫ X := s.inl_desc _ _ he
  have hr : (P ◁ pushout.inr k w) ≫ G = Y := s.inr_desc _ _ he
  refine ⟨G, ?_, hl, hr, ?_⟩
  · apply s.hom_ext
    · change (P ◁ pushout.inl k w) ≫ G ≫ p = (P ◁ pushout.inl k w) ≫ fst P D ≫ a
      rw [← Category.assoc, hl, Category.assoc, hX, whiskerRight_fst, whiskerLeft_fst_assoc]
    · change (P ◁ pushout.inr k w) ≫ G ≫ p = (P ◁ pushout.inr k w) ≫ fst P D ≫ a
      rw [← Category.assoc, hr, hY, whiskerLeft_fst_assoc]
  · intro f z
    have hz : (∃ y, (pushout.inl k w).app (op ⦋0⦌) y = z) ∨
        ∃ y, (pushout.inr k w).app (op ⦋0⦌) y = z :=
      Types.eq_or_eq_of_isPushout ((IsPushout.of_hasPushout k w).map ((evaluation _ _).obj (op ⦋0⦌))) z
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hz
    · rw [← SSet.const_comp, ← lift_whiskerLeft, Category.assoc, hl,
        ← Category.assoc, lift_whiskerRight]
      exact hc _ _
    · rw [← SSet.const_comp, ← lift_whiskerLeft, Category.assoc, hr]
      exact hy _ _

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Attach an interval at the coefficient K. Over the entire strict slice,
the Cartesian family restricts to the given coefficient and graph. At
the identity the resulting single diagram agrees with the canonical pair. -/
theorem exists_actualSliceAttachedGraph
    (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let A := (Δ[0] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let a := arrowEndpoint C 0
    let P := fixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let i : P ⟶ E := pullback.fst _ _
    let q := overcategoryToFixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let k := SSet.yonedaEquiv.symm K
    let v : A ⟶ I := stdSimplex.δ 0
    let D := pushout k v
    ∀ (j : C ⟶ E) (l : I ⟶ (ihom (C ⊗ C)).obj E)
      (hj : j ≫ a = 𝟙 C) (_hJ : j ≫ p = SSet.const (spaces.ofKan onePointSpace.{u}))
      (_hEnd : stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd C C ≫ j))
      (hl : l ≫ (ihom (C ⊗ C)).map p = SliceClassification.swapFamily (fst C C ≫ j))
      (_hCL : HigherToposTheory.IsCartesianEdge ((ihom (C ⊗ C)).map p) l)
      (t : (Δ[2] : SSet.{u + 1}) ⟶ (ihom E).obj E),
      stdSimplex.δ 0 ≫ t = l ≫ (pre (lift a p)).app E →
      stdSimplex.δ 2 ≫ t ≫ (ihom E).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a →
      SSet.ι₀ ≫ uncurry (stdSimplex.δ 2 ≫ t) = a ≫ curry (snd I C) →
      (stdSimplex.δ 1 ≫ t) ≫ (ihom E).map a = SliceClassification.swapFamily (𝟙 E) →
      (∀ (z : C _⦋0⦌) (f : I ⟶ C),
        HigherToposTheory.IsCartesianEdge p (lift f (SSet.const z) ≫ SSet.ι₀ ≫ uncurry l)) →
      (∀ f : I ⟶ E, HigherToposTheory.IsCartesianEdge p
        (f ≫ SSet.ι₀ ≫ uncurry (stdSimplex.δ 2 ≫ t))) →
      (∀ f : I ⟶ E, f ≫ p = SSet.const K → HigherToposTheory.IsCartesianEdge p
        (f ≫ SSet.ι₁ ≫ uncurry (stdSimplex.δ 2 ≫ t))) →
      let φ := actualSliceCoefficientFiberFunctor j l hl K 0 ≫
        (pullback.congrHom rfl (actualSliceCoefficientBaseEdge_zero_of_source j hj K)).hom
      ∃ (N : D ⟶ spaceSliceTopos K) (G : D ⟶ P),
        pushout.inl k v ≫ N = (spaceSliceMorphism K).inverseImage ∧
        pushout.inr k v ≫ N = SSet.yonedaEquiv.symm (actualSliceCanonicalUnitEdge K).edge ∧
        pushout.inl k v ≫ G = φ ∧
        pushout.inr k v ≫ G ≫ i =
          lift (SSet.const K ≫ curry (snd I C)) (𝟙 I) ≫ uncurry (stdSimplex.δ 2 ≫ t) ∧
        AreHomotopic (N ≫ q) G ∧
        ∃ H : P ⊗ D ⟶ E, H ≫ p = fst P D ≫ i ≫ a ∧
          (P ◁ pushout.inl k v) ≫ H = ((i ≫ a) ▷ C) ≫ SSet.ι₀ ≫ uncurry l ∧
          (P ◁ pushout.inr k v) ≫ H = (i ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ t) ∧
          (∀ (f : I ⟶ P) (z : D _⦋0⦌),
            HigherToposTheory.IsCartesianEdge p (lift f (SSet.const z) ≫ H)) ∧
          lift (SSet.const (q.app _ (overcategoryVertex (Edge.id K)))) (𝟙 D) ≫ H = G ≫ i := by
  intro C I A E p a P i q k v D j l hj hJ hEnd hl hCL t ht₀ ht hStart hInput hc h₀ h₁ φ
  obtain ⟨N, G, hN₀, hN₁, hG₀, hG₁, hNG⟩ :=
    exists_actualSliceAttachedIdentityGraph K j l hj hJ hEnd hl hCL t ht₀ ht hStart hInput
  let X := SSet.ι₀ ≫ uncurry l
  let Y := (i ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ t)
  have hX : X ≫ p = fst C C := by
    unfold X
    rw [Category.assoc, ← uncurry_natural_right, hl, uncurry_first_endpoint, Category.assoc,
      hj, Category.comp_id]
  have hY : Y ≫ p = fst P I ≫ i ≫ a := by
    unfold Y
    rw [Category.assoc, uncurry_vertical _ _ ht, whiskerRight_fst_assoc]
  have h : SSet.ι₁ ≫ Y = lift (i ≫ a) (SSet.const K) ≫ X := by
    have hi : i ≫ p = SSet.const K := by
      unfold i
      rw [pullback.condition, SSet.comp_const]
    unfold Y X
    rw [SSet.ι₁_comp_assoc, actualSliceGraphTriangle_target l (lift a p) t ht₀,
      ← Category.assoc i, CartesianMonoidalCategory.comp_lift, hi]
  obtain ⟨H, hH, hL, hR, hC⟩ := exists_attachedFamily K p (i ≫ a) X Y hX hY h hc
    (isCartesianEdge_graph_marked (K := K) (stdSimplex.δ 2 ≫ t) h₀ h₁)
  refine ⟨N, G, hN₀, hN₁, hG₀, hG₁, hNG, H, hH, hL, hR, hC, ?_⟩
  let x := q.app (op ⦋0⦌) (overcategoryVertex (Edge.id K))
  obtain ⟨x₀, _, hx₀, _, _⟩ :=
    exists_actualSliceFixedPair_mappingFiber K K j l hj hl t ht₀ ht hStart hInput
  have hx : x = x₀ := overcategoryToFixedTargetArrowFiber_identity K x₀ hx₀
  have hxi (W : SSet.{u + 1}) : (SSet.const x : W ⟶ P) ≫ i = SSet.const K ≫ curry (snd I C) := by
    rw [hx, ← SSet.comp_const (f := stdSimplex.isTerminalObj₀.from W), Category.assoc, hx₀,
      ← Category.assoc, SSet.comp_const]
  have hxa : (SSet.const x : C ⟶ P) ≫ i ≫ a = SSet.const K := by
    rw [← Category.assoc, hxi, Category.assoc]
    unfold a
    rw [curry_arrowEndpoint, leftCylinderEndpoint, lift_snd, Category.comp_id]
  have hs {W : SSet.{u + 1}} (f : W ⟶ D) :
      f ≫ lift (SSet.const x) (𝟙 D) = lift (SSet.const x) (𝟙 W) ≫ (P ◁ f) := by
    rw [CartesianMonoidalCategory.comp_lift, SSet.comp_const, lift_whiskerLeft, Category.id_comp,
      Category.comp_id]
  apply pushout.hom_ext
  · rw [← Category.assoc, hs, Category.assoc, hL, ← Category.assoc, lift_whiskerRight, hxa,
      ← Category.assoc (pushout.inl _ _), hG₀]
    unfold i
    rw [Category.assoc, pullback.congrHom_hom, pullback.lift_fst, Category.comp_id,
      actualSliceCoefficientFiberFunctor_zero_fst]
  · rw [← Category.assoc, hs, Category.assoc, hR, hG₁]
    unfold Y
    rw [← Category.assoc, lift_whiskerRight, hxi]

end
end HigherToposTheory.ToposShape
