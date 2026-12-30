module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep2b
import all HigherToposTheory.Chapter2.ArrowBifibrations
import all HigherToposTheory.Chapter3.MarkedTriangleRestrictions

open CategoryTheory BraidedCategory CartesianMonoidalCategory EnrichedCategory Limits
  HomotopicalAlgebra MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.EtaleBaseChangeComparison
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Classical Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.EtaleSliceFullFaithfulness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 6c: Two-sided arrow fiber fibrations and Cartesian-edge composition -/

section PartBStep2bCartesianCompose

/-- Naturality of `MarkedSSet.flatMapOverEquiv` in the parameter `K`. -/
private theorem flatMapOverEquiv_comp {S : SSet.{v}} {X Y : MarkedSSetOver S}
    {K K' : SSet.{v}} (g : K' ⟶ K) (h : K ⟶ (MarkedSSet.flatMapOver X Y : SSet.{v})) :
    (MarkedSSet.flatMapOverEquiv K' X Y (g ≫ h)).1 =
      (MarkedSSet.flat.map g ▷ X.left) ≫ (MarkedSSet.flatMapOverEquiv K X Y h).1 := by
  have hFlat : (MarkedSSet.flatHomEquiv K' (MarkedSSet.markedMapOver X Y)).symm (g ≫ h) =
      MarkedSSet.flat.map g ≫ (MarkedSSet.flatHomEquiv K (MarkedSSet.markedMapOver X Y)).symm h :=
    MarkedSSet.hom_ext rfl
  change (β_ X.left (MarkedSSet.flat.obj K')).inv ≫
      (MarkedSSet.markedMapOverEquiv X Y _ ((MarkedSSet.flatHomEquiv K' _).symm (g ≫ h))).1 ≫ 𝟙 _ =
    (MarkedSSet.flat.map g ▷ X.left) ≫ (β_ X.left (MarkedSSet.flat.obj K)).inv ≫
      (MarkedSSet.markedMapOverEquiv X Y _ ((MarkedSSet.flatHomEquiv K _).symm h)).1 ≫ 𝟙 _
  rw [hFlat, MarkedSSet.markedMapOverEquiv_comp,
    BraidedCategory.braiding_inv_naturality_left_assoc, Category.assoc]

private theorem flatMapOverEquiv_comp_hom {S : SSet.{v}} {X Y : MarkedSSetOver S}
    {K K' : SSet.{v}} (g : K' ⟶ K) (h : K ⟶ (MarkedSSet.flatMapOver X Y : SSet.{v})) :
    (MarkedSSet.flatMapOverEquiv K' X Y (g ≫ h)).1.hom =
      (g ▷ X.left.obj) ≫ (MarkedSSet.flatMapOverEquiv K X Y h).1.hom :=
  congrArg MarkedSSet.Hom.hom (flatMapOverEquiv_comp g h)

private theorem flatMapOverEquiv_comp_precomp_hom {S : SSet.{v}} {X X' Y : MarkedSSetOver S}
    (f : X ⟶ X') {K : SSet.{v}} (g : K ⟶ (MarkedSSet.flatMapOver X' Y : SSet.{v})) :
    (MarkedSSet.flatMapOverEquiv K X Y (g ≫ MarkedSSet.flatMapOverPrecomp f Y)).1.hom =
      (K ◁ f.left.hom) ≫ (MarkedSSet.flatMapOverEquiv K X' Y g).1.hom :=
  congrArg MarkedSSet.Hom.hom (MarkedSSet.flatMapOverEquiv_comp_precomp f Y g)

private theorem flatMapOver_eq_of_horn21 {S : SSet.{v}} {b₂ : (Δ[2] : SSet.{v}) ⟶ S}
    {Z : MarkedSSetOver S} {K A : SSet.{v}}
    (σ : K ⟶ (MarkedSSet.flatMapOver
      (MarkedSSetOver.mk (MarkedSSet.stdSimplexFinalEdgeMarked 1) b₂) Z : SSet.{v}))
    (f : K ⟶ A)
    (α : A ⟶ (MarkedSSet.flatMapOver
      (MarkedSSetOver.mk ((MarkedSSet.stdSimplexFinalEdgeMarked 1).comap Λ[2, 1].ι)
        (Λ[2, 1].ι ≫ b₂)) Z : SSet.{v}))
    (h01 : (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ (MarkedSSet.flatMapOverEquiv K _ Z σ).1.hom =
      (f ▷ (Δ[1] : SSet.{v})) ≫ (A ◁ horn₂₁.ι₀₁) ≫ (MarkedSSet.flatMapOverEquiv A _ Z α).1.hom)
    (h12 : (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ (MarkedSSet.flatMapOverEquiv K _ Z σ).1.hom =
      (f ▷ (Δ[1] : SSet.{v})) ≫ (A ◁ horn₂₁.ι₁₂) ≫ (MarkedSSet.flatMapOverEquiv A _ Z α).1.hom) :
    σ ≫ MarkedSSet.flatMapOverPrecomp (MarkedSSet.markedTriangleInnerHornOver b₂) Z = f ≫ α := by
  apply (MarkedSSet.flatMapOverEquiv K _ Z).injective; apply Subtype.ext; apply MarkedSSet.hom_ext
  rw [flatMapOverEquiv_comp_precomp_hom, flatMapOverEquiv_comp_hom]
  apply (horn₂₁.isPushout.{v}.map (tensorLeft K)).hom_ext
  · change (K ◁ horn₂₁.ι₀₁) ≫ (K ◁ Λ[2, 1].ι) ≫ _ = (K ◁ horn₂₁.ι₀₁) ≫ (f ▷ Λ[2, 1]) ≫ _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι,
      ← Category.assoc (K ◁ horn₂₁.ι₀₁), MonoidalCategory.whisker_exchange f horn₂₁.ι₀₁,
      Category.assoc]
    exact h01
  · change (K ◁ horn₂₁.ι₁₂) ≫ (K ◁ Λ[2, 1].ι) ≫ _ = (K ◁ horn₂₁.ι₁₂) ≫ (f ▷ Λ[2, 1]) ≫ _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι,
      ← Category.assoc (K ◁ horn₂₁.ι₁₂), MonoidalCategory.whisker_exchange f horn₂₁.ι₁₂,
      Category.assoc]
    exact h12

private theorem flatMapOver_eq_of_horn22 {S : SSet.{v}} {b₂ : (Δ[2] : SSet.{v}) ⟶ S}
    {Z : MarkedSSetOver S} {K B : SSet.{v}}
    (σ : K ⟶ (MarkedSSet.flatMapOver
      (MarkedSSetOver.mk (MarkedSSet.stdSimplexFinalEdgeMarked 1) b₂) Z : SSet.{v}))
    (f : K ⟶ B)
    (α : B ⟶ (MarkedSSet.flatMapOver
      (MarkedSSetOver.mk ((MarkedSSet.stdSimplexFinalEdgeMarked 1).comap Λ[2, 2].ι)
        (Λ[2, 2].ι ≫ b₂)) Z : SSet.{v}))
    (h02 : (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ (MarkedSSet.flatMapOverEquiv K _ Z σ).1.hom =
      (f ▷ (Δ[1] : SSet.{v})) ≫ (B ◁ horn₂₂.ι₀₂) ≫ (MarkedSSet.flatMapOverEquiv B _ Z α).1.hom)
    (h12 : (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ (MarkedSSet.flatMapOverEquiv K _ Z σ).1.hom =
      (f ▷ (Δ[1] : SSet.{v})) ≫ (B ◁ horn₂₂.ι₁₂) ≫ (MarkedSSet.flatMapOverEquiv B _ Z α).1.hom) :
    σ ≫ MarkedSSet.flatMapOverPrecomp
      (Over.homMk (MarkedSSet.lastHornInclusion 1) rfl :
        MarkedSSetOver.mk ((MarkedSSet.stdSimplexFinalEdgeMarked 1).comap Λ[2, 2].ι)
          (Λ[2, 2].ι ≫ b₂) ⟶
        MarkedSSetOver.mk (MarkedSSet.stdSimplexFinalEdgeMarked 1) b₂) Z = f ≫ α := by
  apply (MarkedSSet.flatMapOverEquiv K _ Z).injective; apply Subtype.ext; apply MarkedSSet.hom_ext
  rw [flatMapOverEquiv_comp_precomp_hom, flatMapOverEquiv_comp_hom]
  apply (horn₂₂.isPushout.{v}.map (tensorLeft K)).hom_ext
  · change (K ◁ horn₂₂.ι₀₂) ≫ (K ◁ Λ[2, 2].ι) ≫ _ = (K ◁ horn₂₂.ι₀₂) ≫ (f ▷ Λ[2, 2]) ≫ _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι,
      ← Category.assoc (K ◁ horn₂₂.ι₀₂), MonoidalCategory.whisker_exchange f horn₂₂.ι₀₂,
      Category.assoc]
    exact h02
  · change (K ◁ horn₂₂.ι₁₂) ≫ (K ◁ Λ[2, 2].ι) ≫ _ = (K ◁ horn₂₂.ι₁₂) ≫ (f ▷ Λ[2, 2]) ≫ _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι,
      ← Category.assoc (K ◁ horn₂₂.ι₁₂), MonoidalCategory.whisker_exchange f horn₂₂.ι₁₂,
      Category.assoc]
    exact h12

set_option maxHeartbeats 600000 in
/-- An inner fibration over a quasicategory induces a right fibration on strict two-sided arrow
fibers `twoSidedArrowFiberMap p x y`. -/
private theorem rightFibrations_twoSidedArrowFiberMap {E S : SSet.{v}} [S.Quasicategory]
    (p : E ⟶ S) [InnerFibration p] (x y : E _⦋0⦌) :
    rightFibrations (twoSidedArrowFiberMap p x y) := by
  rintro A B j @⟨n, k, hk₀⟩
  refine ⟨fun {t b} sq ↦ ?_⟩
  let x' := p.app (op ⦋0⦌) x
  let y' := p.app (op ⦋0⦌) y
  let tArr := t ≫ pullback.fst (arrowTargetPullbackSource (SSet.const y : (Δ[0] : SSet.{v}) ⟶ E))
    (SSet.const x) ≫ pullback.fst (arrowEndpoint E 1) (SSet.const y)
  let bArr := b ≫ pullback.fst (arrowTargetPullbackSource (SSet.const y' : (Δ[0] : SSet.{v}) ⟶ S))
    (SSet.const x') ≫ pullback.fst (arrowEndpoint S 1) (SSet.const y')
  let c : (Λ[n + 1, k] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) ⟶ E :=
    (β_ (Λ[n + 1, k] : SSet.{v}) (Δ[1] : SSet.{v})).hom ≫ MonoidalClosed.uncurry tArr
  let b' : (Δ[n + 1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) ⟶ S :=
    (β_ (Δ[n + 1] : SSet.{v}) (Δ[1] : SSet.{v})).hom ≫ MonoidalClosed.uncurry bArr
  have ht0 : tArr ≫ arrowEndpoint E 0 = SSet.const x := by
    dsimp only [tArr]
    rw [Category.assoc, Category.assoc]
    change t ≫ pullback.fst (arrowTargetPullbackSource (SSet.const y)) (SSet.const x) ≫
      arrowTargetPullbackSource (SSet.const y) = _
    rw [pullback.condition, SSet.comp_const, SSet.comp_const]
  have ht1 : tArr ≫ arrowEndpoint E 1 = SSet.const y := by
    dsimp only [tArr]
    rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
      SSet.comp_const]
  have hb0 : bArr ≫ arrowEndpoint S 0 = SSet.const x' := by
    dsimp only [bArr]
    rw [Category.assoc, Category.assoc]
    change b ≫ pullback.fst (arrowTargetPullbackSource (SSet.const y')) (SSet.const x') ≫
      arrowTargetPullbackSource (SSet.const y') = _
    rw [pullback.condition, SSet.comp_const, SSet.comp_const]
  have hb1 : bArr ≫ arrowEndpoint S 1 = SSet.const y' := by
    dsimp only [bArr]
    rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
      SSet.comp_const]
  have h₀ : SSet.ι₀ ≫ c = (horn (n + 1) k).ι ≫ SSet.const x := by
    dsimp only [c]; rw [← Category.assoc]
    have h : (SSet.ι₀ ≫ (β_ _ (Δ[1] : SSet.{v})).hom) ≫ MonoidalClosed.uncurry tArr =
        tArr ≫ arrowEndpoint E 0 := by
      change _ = tArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) E
      rw [comp_evalAtVertex]; congr 1
    rw [h, ht0, SSet.comp_const]
  have h₁ : SSet.ι₁ ≫ c = (horn (n + 1) k).ι ≫ SSet.const y := by
    dsimp only [c]; rw [← Category.assoc]
    have h : (SSet.ι₁ ≫ (β_ _ (Δ[1] : SSet.{v})).hom) ≫ MonoidalClosed.uncurry tArr =
        tArr ≫ arrowEndpoint E 1 := by
      change _ = tArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) E
      rw [comp_evalAtVertex]; congr 1
    rw [h, ht1, SSet.comp_const]
  have hsrc : (SSet.const x : (Δ[n + 1] : SSet.{v}) ⟶ E) ≫ p = SSet.ι₀ ≫ b' := by
    dsimp only [b']; rw [← Category.assoc]
    have h : (SSet.ι₀ ≫ (β_ _ (Δ[1] : SSet.{v})).hom) ≫ MonoidalClosed.uncurry bArr =
        bArr ≫ arrowEndpoint S 0 := by
      change _ = bArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) S
      rw [comp_evalAtVertex]; congr 1
    rw [h, hb0, SSet.const_comp]
  have htgt : (SSet.const y : (Δ[n + 1] : SSet.{v}) ⟶ E) ≫ p = SSet.ι₁ ≫ b' := by
    dsimp only [b']; rw [← Category.assoc]
    have h : (SSet.ι₁ ≫ (β_ _ (Δ[1] : SSet.{v})).hom) ≫ MonoidalClosed.uncurry bArr =
        bArr ≫ arrowEndpoint S 1 := by
      change _ = bArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) S
      rw [comp_evalAtVertex]; congr 1
    rw [h, hb1, SSet.const_comp]
  have hc : c ≫ p = (horn (n + 1) k).ι ▷ (Δ[1] : SSet.{v}) ≫ b' := by
    have hArr : tArr ≫ (ihom (Δ[1] : SSet.{v})).map p = (horn (n + 1) k).ι ≫ bArr := by
      have hSq := congrArg (fun m ↦ m ≫ pullback.fst _ _ ≫ pullback.fst _ _) sq.w
      simp only [twoSidedArrowFiberMap, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc] at hSq
      exact hSq
    dsimp only [c, b']
    rw [Category.assoc, ← uncurry_natural_right, hArr, uncurry_natural_left,
      BraidedCategory.braiding_naturality_left_assoc]
  have hLift : ∃ d : (Δ[n + 1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) ⟶ E,
      (horn (n + 1) k).ι ▷ (Δ[1] : SSet.{v}) ≫ d = c ∧
      SSet.ι₀ ≫ d = SSet.const x ∧ SSet.ι₁ ≫ d = SSet.const y ∧ d ≫ p = b' := by
    by_cases hkn : k < Fin.last (n + 1)
    · exact exists_cylinder_innerHornExtension p n k hk₀ hkn (SSet.const x) (SSet.const y)
        c h₀ h₁ b' hc hsrc htgt
    · have hk : k = Fin.last (n + 1) := le_antisymm (Fin.le_last k) (not_lt.mp hkn)
      subst hk
      have he : Nonempty (Edge.mk' (SSet.yonedaEquiv
          (stdSimplexFinalEdge n ≫ (SSet.const y : (Δ[n + 1] : SSet.{v}) ⟶ E)))).InvStruct := by
        refine ⟨(Edge.InvStruct.invStructId y).ofEq ?_⟩
        rw [SSet.comp_const]
        have hConst : (SSet.const y : (Δ[1] : SSet.{v}) ⟶ E) =
            stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm y := by
          rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
        rw [hConst, SSet.stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply]; rfl
      exact exists_cylinder_lastHornExtension p n (SSet.const x) (SSet.const y)
        c h₀ h₁ b' hc hsrc htgt he
  obtain ⟨d, hd_horn, hd_0, hd_1, hd_p⟩ := hLift
  let dArr : (Δ[n + 1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj E :=
    MonoidalClosed.curry ((β_ (Δ[1] : SSet.{v}) (Δ[n + 1] : SSet.{v})).hom ≫ d)
  have hdArr_0 : dArr ≫ arrowEndpoint E 0 = SSet.const x := by
    change dArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) E = _
    rw [comp_evalAtVertex, uncurry_curry]
    have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[n + 1] : SSet.{v})) ≫
        (β_ (Δ[1] : SSet.{v}) (Δ[n + 1] : SSet.{v})).hom = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    rw [← Category.assoc, h, hd_0]
  have hdArr_1 : dArr ≫ arrowEndpoint E 1 = SSet.const y := by
    change dArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) E = _
    rw [comp_evalAtVertex, uncurry_curry]
    have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[n + 1] : SSet.{v})) ≫
        (β_ (Δ[1] : SSet.{v}) (Δ[n + 1] : SSet.{v})).hom = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    rw [← Category.assoc, h, hd_1]
  let l : (Δ[n + 1] : SSet.{v}) ⟶ twoSidedArrowFiber x y :=
    pullback.lift
      (pullback.lift dArr (stdSimplex.isTerminalObj₀.from _) (by rw [hdArr_1, SSet.comp_const]))
      (stdSimplex.isTerminalObj₀.from _)
      (by dsimp only [arrowTargetPullbackSource]; rw [pullback.lift_fst_assoc, hdArr_0, SSet.comp_const])
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · apply MonoidalClosed.uncurry_injective
        dsimp only [l]; rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc,
          pullback.lift_fst, uncurry_natural_left, uncurry_curry]
        rw [BraidedCategory.braiding_naturality_right_assoc, hd_horn]
        dsimp only [c]; rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
        simp only [tArr, Category.assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · apply MonoidalClosed.uncurry_injective
        dsimp only [l, twoSidedArrowFiberMap]
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
        rw [← Category.assoc, uncurry_natural_right, uncurry_curry, Category.assoc, hd_p]
        dsimp only [b']; rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
        simp only [bArr, x', y', Category.assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Helper: right fibration property for `arrowTargetPullbackSource (SSet.const w)`. -/
private theorem rightFibrations_arrowTargetPullbackSource_const {C : SSet.{v}} [C.Quasicategory]
    (w : C _⦋0⦌) :
    rightFibrations (arrowTargetPullbackSource (SSet.const w : (Δ[0] : SSet.{v}) ⟶ C)) := by
  have hBif := isBifibration_arrowTargetPullbackProj (SSet.const w : (Δ[0] : SSet.{v}) ⟶ C)
  have h := (isBifibration_iff_isRightFibration (p := arrowTargetPullbackProj (SSet.const w))
    stdSimplex.isTerminalObj₀).1 hBif
  have hEq : arrowTargetPullbackSource (SSet.const w : (Δ[0] : SSet.{v}) ⟶ C) =
      arrowTargetPullbackProj (SSet.const w) ≫ snd (Δ[0] : SSet.{v}) C := by
    rw [arrowTargetPullbackProj, lift_snd]
  have hIso : IsIso (snd (Δ[0] : SSet.{v}) C) :=
    ⟨lift (stdSimplex.isTerminalObj₀.from C) (𝟙 C),
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
      by simp⟩
  rw [hEq]
  exact rightFibrations.comp_mem _ _ ((isRightFibration_iff_rightFibrations _).1 h)
    (rightFibrations.of_isIso _)

/-- If `w` is final in a quasicategory `S`, then `twoSidedArrowFiber v w` is contractible. -/
private theorem hasSimplicialHomotopyInverse_terminal_from_twoSidedArrowFiber_of_isFinal
    {S : SSet.{v}} [S.Quasicategory] {v w : S _⦋0⦌} (hw : IsFinal S w) :
    HasSimplicialHomotopyInverse (terminal.from (twoSidedArrowFiber v w)) := by
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : (⊤_ SSet.{v}).KanComplex :=
    kanComplex_of_iso (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).inv
  have : (rightMappingSpace v w).KanComplex := rightMappingSpace_kanComplex v w
  have : (twoSidedArrowFiber v w).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_arrowTargetPullbackSource_const w) _
  have hMap : categoricalEquivalences (overToTwoSidedArrowFiber v w) :=
    (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      (hasSimplicialHomotopyInverse_overToTwoSidedArrowFiber v w)
  have hTrivProj : trivialKanFibrations
      (simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{v}) ⟶ S)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection w).1 hw
  have hTrivSnd : trivialKanFibrations
      (pullback.snd (simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{v}) ⟶ S))
        (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)) :=
    trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hTrivProj
  have hTermR_eq : terminal.from (rightMappingSpace v w) =
      pullback.snd (simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{v}) ⟶ S))
        (SSet.const v) ≫ (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).hom :=
    terminal.hom_ext _ _
  have hTermR : categoricalEquivalences (terminal.from (rightMappingSpace v w)) := by
    rw [hTermR_eq]
    exact categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalence_of_rlp_monomorphisms
        (by rw [SSet.rlp_monomorphisms]; exact hTrivSnd))
      (categoricalEquivalences.of_isIso _)
  have hEq : overToTwoSidedArrowFiber v w ≫ terminal.from (twoSidedArrowFiber v w) =
      terminal.from (rightMappingSpace v w) := terminal.hom_ext _ _
  have hCat : categoricalEquivalences (terminal.from (twoSidedArrowFiber v w)) :=
    categoricalEquivalences.of_precomp _ _ hMap (hEq ▸ hTermR)
  exact (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 hCat

/-! #### Modular helpers for Cartesian-edge composition on `twoSidedArrowFiber` -/

private theorem stdSimplex_δ0_σ0 :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{v}) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl

private theorem stdSimplex_δ1_σ0 :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{v}) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl

private theorem stdSimplex_δ2_σ0 :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{v}) _⦋0⦌) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl

/-- Helper: evaluate `(A ◁ stdSimplex.δ i) ≫ (β_ A Δ[1]).hom ≫ uncurry f` via `arrowEndpoint`. -/
private theorem whiskerLeft_δ_braiding_uncurry {A E : SSet.{v}}
    (f : A ⟶ (ihom (Δ[1] : SSet.{v})).obj E) (i : Fin 2) :
    (A ◁ stdSimplex.δ i) ≫ (β_ A (Δ[1] : SSet.{v})).hom ≫ MonoidalClosed.uncurry f =
      fst A (Δ[0] : SSet.{v}) ≫ f ≫ arrowEndpoint E (if i = 0 then 1 else 0) := by
  have hδ : stdSimplex.δ i = SSet.const (stdSimplex.obj₀Equiv.symm (if i = 0 then 1 else 0) :
      (Δ[1] : SSet.{v}) _⦋0⦌) := by
    fin_cases i
    · exact stdSimplex.δ_zero_eq_const
    · exact stdSimplex.δ_one_eq_const
  rw [← Category.assoc (A ◁ _)]
  have hpt : (A ◁ stdSimplex.δ i) ≫ (β_ A (Δ[1] : SSet.{v})).hom =
      fst A (Δ[0] : SSet.{v}) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (if i = 0 then 1 else 0))) (𝟙 A) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_hom_fst, whiskerLeft_snd, Category.assoc, lift_fst, hδ,
        SSet.comp_const, SSet.comp_const]
    · simp
  rw [hpt, Category.assoc]
  congr 1

/-- Helper: evaluate `lift (const j) (𝟙 K) ≫ (β_ Δ[1] K).hom ≫ (K ◁ δ k)` cleanly. -/
private theorem lift_const_braiding_whiskerLeft_δ {K : SSet.{v}} (j : Fin 2) (k : Fin 3) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 K) ≫
        (β_ (Δ[1] : SSet.{v}) K).hom ≫ (K ◁ stdSimplex.δ k) =
      lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
        (K ◁ (stdSimplex.δ (if j = 0 then 1 else 0) ≫ stdSimplex.δ k)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, Category.assoc, whiskerLeft_snd, braiding_hom_snd_assoc, lift_fst_assoc,
      Category.assoc, whiskerLeft_snd, lift_snd_assoc, ← Category.assoc]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, stdSimplex.δ_one_eq_const,
        SSet.comp_const, SSet.const_comp]
    · simp only [Fin.mk_one, Fin.isValue, show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte,
        stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.const_comp]

/-- Helper: `e_S : Δ[1] ⟶ S` packaged as a point of `twoSidedArrowFiber (p x) (p z)`. -/
private def edgeAsTwoSidedPoint {S : SSet.{v}} {v₀ v₁ : S _⦋0⦌}
    (e_S : (Δ[1] : SSet.{v}) ⟶ S)
    (heS₀ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀)
    (heS₁ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v₁) :
    (Δ[0] : SSet.{v}) ⟶ twoSidedArrowFiber v₀ v₁ :=
  have h0 : MonoidalClosed.curry (fst (Δ[1] : SSet.{v}) (Δ[0] : SSet.{v}) ≫ e_S) ≫
      arrowEndpoint S 0 = SSet.const v₀ := by
    change _ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) S = _
    rw [comp_evalAtVertex, uncurry_curry, lift_fst_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, heS₀]
  have h1 : MonoidalClosed.curry (fst (Δ[1] : SSet.{v}) (Δ[0] : SSet.{v}) ≫ e_S) ≫
      arrowEndpoint S 1 = SSet.const v₁ := by
    change _ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) S = _
    rw [comp_evalAtVertex, uncurry_curry, lift_fst_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, heS₁]
  pullback.lift
    (pullback.lift (MonoidalClosed.curry (fst (Δ[1] : SSet.{v}) (Δ[0] : SSet.{v}) ≫ e_S))
      (𝟙 _) (by rw [h1, Category.id_comp]))
    (𝟙 _)
    (by dsimp only [arrowTargetPullbackSource]; rw [pullback.lift_fst_assoc, h0, Category.id_comp])

private theorem edgeAsTwoSidedPoint_arr {S : SSet.{v}} {v₀ v₁ : S _⦋0⦌}
    (e_S : (Δ[1] : SSet.{v}) ⟶ S)
    (heS₀ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀)
    (heS₁ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v₁) :
    edgeAsTwoSidedPoint e_S heS₀ heS₁ ≫
      pullback.fst (arrowTargetPullbackSource (SSet.const v₁)) (SSet.const v₀) ≫
      pullback.fst (arrowEndpoint S 1) (SSet.const v₁) =
      MonoidalClosed.curry (fst (Δ[1] : SSet.{v}) (Δ[0] : SSet.{v}) ≫ e_S) := by
  dsimp only [edgeAsTwoSidedPoint]
  rw [pullback.lift_fst_assoc, pullback.lift_fst]

private theorem categoricalEquivalences_edgeAsTwoSidedPoint {S : SSet.{v}} [S.Quasicategory]
    {v₀ v₁ : S _⦋0⦌} (hv₁ : IsFinal S v₁) (e_S : (Δ[1] : SSet.{v}) ⟶ S)
    (heS₀ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀)
    (heS₁ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v₁) :
    categoricalEquivalences (edgeAsTwoSidedPoint e_S heS₀ heS₁) := by
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : (⊤_ SSet.{v}).KanComplex :=
    kanComplex_of_iso (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).inv
  have : (twoSidedArrowFiber v₀ v₁).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_arrowTargetPullbackSource_const v₁) _
  have hContr : HasSimplicialHomotopyInverse (terminal.from (twoSidedArrowFiber v₀ v₁)) :=
    hasSimplicialHomotopyInverse_terminal_from_twoSidedArrowFiber_of_isFinal hv₁
  have hCatT : categoricalEquivalences (terminal.from (twoSidedArrowFiber v₀ v₁)) :=
    (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hContr
  have hCat0 : categoricalEquivalences (terminal.from (Δ[0] : SSet.{v})) :=
    categoricalEquivalences.of_isIso (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).hom
  have hEq : edgeAsTwoSidedPoint e_S heS₀ heS₁ ≫ terminal.from (twoSidedArrowFiber v₀ v₁) =
      terminal.from (Δ[0] : SSet.{v}) := terminal.hom_ext _ _
  exact categoricalEquivalences.of_postcomp _ _ hCatT (by rw [hEq]; exact hCat0)

private theorem twoSidedArrowFiberMap_arr {E S : SSet.{v}} (p : E ⟶ S) (x y : E _⦋0⦌) :
    twoSidedArrowFiberMap p x y ≫
      pullback.fst (arrowTargetPullbackSource (SSet.const (p.app (op ⦋0⦌) y)))
        (SSet.const (p.app (op ⦋0⦌) x)) ≫
      pullback.fst (arrowEndpoint S 1) (SSet.const (p.app (op ⦋0⦌) y)) =
      pullback.fst (arrowTargetPullbackSource (SSet.const y)) (SSet.const x) ≫
        pullback.fst (arrowEndpoint E 1) (SSet.const y) ≫ (ihom (Δ[1] : SSet.{v})).map p := by
  dsimp only [twoSidedArrowFiberMap]
  rw [pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst]

set_option maxHeartbeats 600000 in
/-- Helper: construct `α₁ : A ⟶ flatMapOver M₂₁ Z` and its `ι₀₁` / `ι₁₂` face formulas. -/
private theorem exists_horn21_gluing {E S : SSet.{v}} {p : E ⟶ S} (hp : IsCartesianFibration p)
    {v₀ : S _⦋0⦌} {e_S : (Δ[1] : SSet.{v}) ⟶ S}
    (heS₀ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀)
    {y : E _⦋0⦌} {e : (Δ[1] : SSet.{v}) ⟶ E} (he_proj : e ≫ p = e_S)
    (he₀ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = y) (he_cart : IsCartesianEdge p e)
    {x_fib y_fib : (pullback p (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ S)) _⦋0⦌}
    (hyf : (pullback.fst p (SSet.const v₀)).app (op ⦋0⦌) y_fib = y) :
    let b₂ : (Δ[2] : SSet.{v}) ⟶ S := stdSimplex.σ (0 : Fin 2) ≫ e_S
    let Z : MarkedSSetOver S := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
    let M₂₁ : MarkedSSetOver S := MarkedSSetOver.mk
      ((MarkedSSet.stdSimplexFinalEdgeMarked 1).comap Λ[2, 1].ι) (Λ[2, 1].ι ≫ b₂)
    let A := twoSidedArrowFiber x_fib y_fib
    ∃ α₁ : A ⟶ (MarkedSSet.flatMapOver M₂₁ Z : SSet.{v}),
      (A ◁ horn₂₁.ι₀₁) ≫ (MarkedSSet.flatMapOverEquiv A M₂₁ Z α₁).1.hom =
        (β_ A (Δ[1] : SSet.{v})).hom ≫
          MonoidalClosed.uncurry (pullback.fst _ _ ≫ pullback.fst _ _ ≫
            (ihom (Δ[1] : SSet.{v})).map (pullback.fst p (SSet.const v₀))) ∧
      (A ◁ horn₂₁.ι₁₂) ≫ (MarkedSSet.flatMapOverEquiv A M₂₁ Z α₁).1.hom =
        snd A (Δ[1] : SSet.{v}) ≫ e := by
  intro b₂ Z M₂₁ A
  have hb₂_δ0 : stdSimplex.δ (0 : Fin 3) ≫ b₂ = e_S := by
    dsimp only [b₂]; rw [← Category.assoc, stdSimplex_δ0_σ0, Category.id_comp]
  have hb₂_δ2 : stdSimplex.δ (2 : Fin 3) ≫ b₂ = SSet.const v₀ := by
    dsimp only [b₂]; rw [← Category.assoc, stdSimplex_δ2_σ0, SSet.const_comp, heS₀]
  let left₁ : A ⊗ (Δ[1] : SSet.{v}) ⟶ E :=
    (β_ A (Δ[1] : SSet.{v})).hom ≫
      MonoidalClosed.uncurry (pullback.fst _ _ ≫ pullback.fst _ _ ≫
        (ihom (Δ[1] : SSet.{v})).map (pullback.fst p (SSet.const v₀)))
  let right₁ : A ⊗ (Δ[1] : SSet.{v}) ⟶ E := snd A (Δ[1] : SSet.{v}) ≫ e
  have hleft₁_1 : (A ◁ stdSimplex.δ (0 : Fin 2)) ≫ left₁ = SSet.const y := by
    dsimp only [left₁]; rw [whiskerLeft_δ_braiding_uncurry]; simp only [↓reduceIte]
    have hArr1 : (ihom (Δ[1] : SSet.{v})).map (pullback.fst p (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ S)) ≫
          arrowEndpoint E 1 =
        arrowEndpoint (pullback p (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ S)) 1 ≫
          pullback.fst p (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ S) := by
      change _ ≫ evalAtVertex _ E = evalAtVertex _ _ ≫ _
      rw [comp_evalAtVertex, ← Category.id_comp ((ihom _).map _), uncurry_natural_right,
        uncurry_id_eq_ev, ← Category.assoc, ← Category.id_comp (evalAtVertex _ _),
        comp_evalAtVertex, uncurry_id_eq_ev]
    simp only [Category.assoc]
    rw [hArr1, ← Category.assoc (pullback.fst (arrowEndpoint _ 1) _), pullback.condition,
      Category.assoc, SSet.const_comp, hyf, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  have hright₁_0 : (A ◁ stdSimplex.δ (1 : Fin 2)) ≫ right₁ = SSet.const y := by
    dsimp only [right₁]; rw [whiskerLeft_snd_assoc, stdSimplex.δ_one_eq_const, SSet.const_comp,
      he₀, SSet.comp_const]
  let po₁ := horn₂₁.isPushout.{v}.map (tensorLeft A)
  let φ₁_hom : A ⊗ (Λ[2, 1] : SSet.{v}) ⟶ E := po₁.desc left₁ right₁ (hleft₁_1.trans hright₁_0.symm)
  have hφ₁_proj : φ₁_hom ≫ p = snd A (Λ[2, 1] : SSet.{v}) ≫ Λ[2, 1].ι ≫ b₂ := by
    apply po₁.hom_ext
    · rw [po₁.inl_desc_assoc]
      change left₁ ≫ p = (A ◁ horn₂₁.ι₀₁) ≫ snd A (Λ[2, 1] : SSet.{v}) ≫ Λ[2, 1].ι ≫ b₂
      rw [whiskerLeft_snd_assoc, ← Category.assoc horn₂₁.ι₀₁, horn.ι_ι, hb₂_δ2, SSet.comp_const]
      dsimp only [left₁]
      rw [Category.assoc, ← uncurry_natural_right, Category.assoc, Category.assoc,
        ← Functor.map_comp, pullback.condition, ← Category.assoc (pullback.fst _ _),
        uncurry_natural_right, SSet.comp_const, SSet.comp_const, SSet.comp_const]
    · rw [po₁.inr_desc_assoc]
      change right₁ ≫ p = (A ◁ horn₂₁.ι₁₂) ≫ snd A (Λ[2, 1] : SSet.{v}) ≫ Λ[2, 1].ι ≫ b₂
      rw [whiskerLeft_snd_assoc, ← Category.assoc horn₂₁.ι₁₂, horn.ι_ι, hb₂_δ0]
      dsimp only [right₁]; rw [Category.assoc, he_proj]
  have hφ₁_marked : ∀ {k : (Δ[1] : SSet.{v}) ⟶ A ⊗ (Λ[2, 1] : SSet.{v})},
      k ∈ (MarkedSSet.flat.obj A ⊗ M₂₁.left).marked → k ≫ φ₁_hom ∈ Z.left.marked := by
    intro k ⟨⟨a₀, ha₀⟩, hk₂⟩
    change k ≫ snd A _ ≫ Λ[2, 1].ι ∈ (MarkedSSet.stdSimplexFinalEdgeMarked 1).marked at hk₂
    rcases hk₂ with hFinal | ⟨v, hv⟩
    · have hk_r : k ≫ snd A (Λ[2, 1] : SSet.{v}) = horn₂₁.ι₁₂ := by
        apply (cancel_mono Λ[2, 1].ι).1
        rw [Category.assoc, hFinal, horn.ι_ι]
        change MarkedSSet.finalEdge 1 = stdSimplex.δ (0 : Fin 3)
        change stdSimplex.map _ = stdSimplex.map _; congr 1; decide
      have hk_eq : k = lift (SSet.const a₀) (𝟙 (Δ[1] : SSet.{v})) ≫ (A ◁ horn₂₁.ι₁₂) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerLeft_fst, lift_fst]; exact ha₀.symm
        · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.id_comp, hk_r]
      rw [hk_eq, Category.assoc]
      have hInr : (A ◁ horn₂₁.ι₁₂) ≫ φ₁_hom = right₁ := po₁.inr_desc _ _ _
      rw [hInr]; dsimp only [right₁]; rw [lift_snd_assoc, Category.id_comp]; exact he_cart
    · let h₀ : (Λ[2, 1] : SSet.{v}) _⦋0⦌ :=
        (k ≫ snd A (Λ[2, 1] : SSet.{v})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
      let p₀ : (A ⊗ (Λ[2, 1] : SSet.{v})) _⦋0⦌ := (a₀, h₀)
      have hk_const : k = SSet.const p₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · change k ≫ fst (MarkedSSet.flat.obj A).obj M₂₁.left.obj = _
          rw [← ha₀]; apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
        · apply (cancel_mono Λ[2, 1].ι).1
          rw [Category.assoc, ← hv]
          have hv' : Λ[2, 1].ι.app (op ⦋0⦌) h₀ = v :=
            (ConcreteCategory.congr_hom (NatTrans.congr_app hv (op ⦋0⦌))
              (stdSimplex.obj₀Equiv.symm 0)).symm.trans (SSet.yonedaEquiv_const v)
          rw [SSet.const_comp, SSet.const_comp]
          exact congrArg SSet.const hv'.symm
      rw [hk_const, SSet.const_comp]; exact Z.left.const_mem _
  let α₁ : A ⟶ (MarkedSSet.flatMapOver M₂₁ Z : SSet.{v}) :=
    (MarkedSSet.flatMapOverEquiv A M₂₁ Z).symm ⟨⟨φ₁_hom, hφ₁_marked⟩, MarkedSSet.hom_ext hφ₁_proj⟩
  have hα₁ : (MarkedSSet.flatMapOverEquiv A M₂₁ Z α₁).1.hom = φ₁_hom :=
    congrArg (fun m ↦ m.1.hom) (Equiv.apply_symm_apply (MarkedSSet.flatMapOverEquiv A M₂₁ Z) _)
  exact ⟨α₁, by rw [hα₁]; exact po₁.inl_desc _ _ _, by rw [hα₁]; exact po₁.inr_desc _ _ _⟩

set_option maxHeartbeats 600000 in
/-- Helper: construct `α₂ : B ⟶ flatMapOver M₂₂ Z` and its `ι₀₂` / `ι₁₂` face formulas. -/
private theorem exists_horn22_gluing {E S : SSet.{v}} {p : E ⟶ S} (hp : IsCartesianFibration p)
    {v₀ v₁ : S _⦋0⦌} {e_S : (Δ[1] : SSet.{v}) ⟶ S}
    (heS₀ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀)
    (heS₁ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v₁)
    {x z : E _⦋0⦌} (hx : p.app (op ⦋0⦌) x = v₀)
    {e : (Δ[1] : SSet.{v}) ⟶ E} (he_proj : e ≫ p = e_S)
    (he₁ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = z) (he_cart : IsCartesianEdge p e) :
    let hz : p.app (op ⦋0⦌) z = v₁ := by rw [← he₁, ← heS₁, ← he_proj]; rfl
    let eS_pt := edgeAsTwoSidedPoint e_S (heS₀.trans hx.symm) (heS₁.trans hz.symm)
    let b₂ : (Δ[2] : SSet.{v}) ⟶ S := stdSimplex.σ (0 : Fin 2) ≫ e_S
    let Z : MarkedSSetOver S := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
    let M₂₂ : MarkedSSetOver S := MarkedSSetOver.mk
      ((MarkedSSet.stdSimplexFinalEdgeMarked 1).comap Λ[2, 2].ι) (Λ[2, 2].ι ≫ b₂)
    let B := pullback (twoSidedArrowFiberMap p x z) eS_pt
    ∃ α₂ : B ⟶ (MarkedSSet.flatMapOver M₂₂ Z : SSet.{v}),
      (B ◁ horn₂₂.ι₀₂) ≫ (MarkedSSet.flatMapOverEquiv B M₂₂ Z α₂).1.hom =
        (β_ B (Δ[1] : SSet.{v})).hom ≫
          MonoidalClosed.uncurry (pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _) ∧
      (B ◁ horn₂₂.ι₁₂) ≫ (MarkedSSet.flatMapOverEquiv B M₂₂ Z α₂).1.hom =
        snd B (Δ[1] : SSet.{v}) ≫ e := by
  intro hz eS_pt b₂ Z M₂₂ B
  have hb₂_δ0 : stdSimplex.δ (0 : Fin 3) ≫ b₂ = e_S := by
    dsimp only [b₂]; rw [← Category.assoc, stdSimplex_δ0_σ0, Category.id_comp]
  have hb₂_δ1 : stdSimplex.δ (1 : Fin 3) ≫ b₂ = e_S := by
    dsimp only [b₂]; rw [← Category.assoc, stdSimplex_δ1_σ0, Category.id_comp]
  let left₂ : B ⊗ (Δ[1] : SSet.{v}) ⟶ E :=
    (β_ B (Δ[1] : SSet.{v})).hom ≫
      MonoidalClosed.uncurry (pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _)
  let right₂ : B ⊗ (Δ[1] : SSet.{v}) ⟶ E := snd B (Δ[1] : SSet.{v}) ≫ e
  have hleft₂_1 : (B ◁ stdSimplex.δ (0 : Fin 2)) ≫ left₂ = SSet.const z := by
    dsimp only [left₂]; rw [whiskerLeft_δ_braiding_uncurry]; simp only [↓reduceIte, Category.assoc]
    rw [pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  have hright₂_1 : (B ◁ stdSimplex.δ (0 : Fin 2)) ≫ right₂ = SSet.const z := by
    dsimp only [right₂]; rw [whiskerLeft_snd_assoc, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      he₁, SSet.comp_const]
  let po₂ := horn₂₂.isPushout.{v}.map (tensorLeft B)
  let φ₂_hom : B ⊗ (Λ[2, 2] : SSet.{v}) ⟶ E := po₂.desc left₂ right₂ (hleft₂_1.trans hright₂_1.symm)
  have hφ₂_proj : φ₂_hom ≫ p = snd B (Λ[2, 2] : SSet.{v}) ≫ Λ[2, 2].ι ≫ b₂ := by
    apply po₂.hom_ext
    · rw [po₂.inl_desc_assoc]
      change left₂ ≫ p = (B ◁ horn₂₂.ι₀₂) ≫ snd B (Λ[2, 2] : SSet.{v}) ≫ Λ[2, 2].ι ≫ b₂
      rw [whiskerLeft_snd_assoc, ← Category.assoc horn₂₂.ι₀₂, horn.ι_ι, hb₂_δ1]
      dsimp only [left₂]; rw [Category.assoc, ← uncurry_natural_right]
      have hCond : (pullback.fst (twoSidedArrowFiberMap p x z) eS_pt ≫
          pullback.fst _ _ ≫ pullback.fst _ _) ≫ (ihom (Δ[1] : SSet.{v})).map p =
          pullback.snd (twoSidedArrowFiberMap p x z) eS_pt ≫
            MonoidalClosed.curry (fst (Δ[1] : SSet.{v}) (Δ[0] : SSet.{v}) ≫ e_S) := by
        have h := congrArg (fun m ↦ m ≫ pullback.fst _ _ ≫ pullback.fst _ _)
          (pullback.condition (f := twoSidedArrowFiberMap p x z) (g := eS_pt))
        rw [Category.assoc, Category.assoc, twoSidedArrowFiberMap_arr, edgeAsTwoSidedPoint_arr] at h
        simpa only [Category.assoc] using h
      rw [hCond, uncurry_natural_left, uncurry_curry]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
    · rw [po₂.inr_desc_assoc]
      change right₂ ≫ p = (B ◁ horn₂₂.ι₁₂) ≫ snd B (Λ[2, 2] : SSet.{v}) ≫ Λ[2, 2].ι ≫ b₂
      rw [whiskerLeft_snd_assoc, ← Category.assoc horn₂₂.ι₁₂, horn.ι_ι, hb₂_δ0]
      dsimp only [right₂]; rw [Category.assoc, he_proj]
  have hφ₂_marked : ∀ {k : (Δ[1] : SSet.{v}) ⟶ B ⊗ (Λ[2, 2] : SSet.{v})},
      k ∈ (MarkedSSet.flat.obj B ⊗ M₂₂.left).marked → k ≫ φ₂_hom ∈ Z.left.marked := by
    intro k ⟨⟨b₀, hb₀⟩, hk₂⟩
    change k ≫ snd B _ ≫ Λ[2, 2].ι ∈ (MarkedSSet.stdSimplexFinalEdgeMarked 1).marked at hk₂
    rcases hk₂ with hFinal | ⟨v, hv⟩
    · have hk_r : k ≫ snd B (Λ[2, 2] : SSet.{v}) = horn₂₂.ι₁₂ := by
        apply (cancel_mono Λ[2, 2].ι).1
        rw [Category.assoc, hFinal, horn.ι_ι]
        change MarkedSSet.finalEdge 1 = stdSimplex.δ (0 : Fin 3)
        change stdSimplex.map _ = stdSimplex.map _; congr 1; decide
      have hk_eq : k = lift (SSet.const b₀) (𝟙 (Δ[1] : SSet.{v})) ≫ (B ◁ horn₂₂.ι₁₂) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerLeft_fst, lift_fst]; exact hb₀.symm
        · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.id_comp, hk_r]
      rw [hk_eq, Category.assoc]
      have hInr : (B ◁ horn₂₂.ι₁₂) ≫ φ₂_hom = right₂ := po₂.inr_desc _ _ _
      rw [hInr]; dsimp only [right₂]; rw [lift_snd_assoc, Category.id_comp]; exact he_cart
    · let h₀ : (Λ[2, 2] : SSet.{v}) _⦋0⦌ :=
        (k ≫ snd B (Λ[2, 2] : SSet.{v})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
      let p₀ : (B ⊗ (Λ[2, 2] : SSet.{v})) _⦋0⦌ := (b₀, h₀)
      have hk_const : k = SSet.const p₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · change k ≫ fst (MarkedSSet.flat.obj B).obj M₂₂.left.obj = _
          rw [← hb₀]; apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
        · apply (cancel_mono Λ[2, 2].ι).1
          rw [Category.assoc, ← hv]
          have hv' : Λ[2, 2].ι.app (op ⦋0⦌) h₀ = v :=
            (ConcreteCategory.congr_hom (NatTrans.congr_app hv (op ⦋0⦌))
              (stdSimplex.obj₀Equiv.symm 0)).symm.trans (SSet.yonedaEquiv_const v)
          rw [SSet.const_comp, SSet.const_comp]
          exact congrArg SSet.const hv'.symm
      rw [hk_const, SSet.const_comp]; exact Z.left.const_mem _
  let α₂ : B ⟶ (MarkedSSet.flatMapOver M₂₂ Z : SSet.{v}) :=
    (MarkedSSet.flatMapOverEquiv B M₂₂ Z).symm ⟨⟨φ₂_hom, hφ₂_marked⟩, MarkedSSet.hom_ext hφ₂_proj⟩
  have hα₂ : (MarkedSSet.flatMapOverEquiv B M₂₂ Z α₂).1.hom = φ₂_hom :=
    congrArg (fun m ↦ m.1.hom) (Equiv.apply_symm_apply (MarkedSSet.flatMapOverEquiv B M₂₂ Z) _)
  exact ⟨α₂, by rw [hα₂]; exact po₂.inl_desc _ _ _, by rw [hα₂]; exact po₂.inr_desc _ _ _⟩

/-- Helper: given any `σ : K ⟶ flatMapOver M₂ Z` with `δ 0 = e` and vertex `0 = x`, extract
its `δ 2`-face into `A` and its `δ 1`-face into `B`. -/
private def extractFace2ToA {E S : SSet.{v}} {p : E ⟶ S} (hp : IsCartesianFibration p)
    {v₀ : S _⦋0⦌} {e_S : (Δ[1] : SSet.{v}) ⟶ S}
    (heS₀ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀)
    {x y : E _⦋0⦌} {e : (Δ[1] : SSet.{v}) ⟶ E}
    (he₀ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = y)
    {x_fib y_fib : (pullback p (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ S)) _⦋0⦌}
    (hxf : (pullback.fst p (SSet.const v₀)).app (op ⦋0⦌) x_fib = x)
    (hyf : (pullback.fst p (SSet.const v₀)).app (op ⦋0⦌) y_fib = y)
    {K : SSet.{v}}
    (σ : K ⟶ (MarkedSSet.flatMapOver
      (MarkedSSetOver.mk (MarkedSSet.stdSimplexFinalEdgeMarked 1) (stdSimplex.σ (0 : Fin 2) ≫ e_S))
      (MarkedSSetOver.mk (MarkedSSet.natural p hp) p) : SSet.{v}))
    (h0 : (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ (MarkedSSet.flatMapOverEquiv K _ _ σ).1.hom =
      snd K (Δ[1] : SSet.{v}) ≫ e)
    (hpt0 : (K ◁ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3))) ≫
      (MarkedSSet.flatMapOverEquiv K _ _ σ).1.hom = SSet.const x) :
    K ⟶ twoSidedArrowFiber x_fib y_fib :=
  let σM := (MarkedSSet.flatMapOverEquiv K _ _ σ).1.hom
  have hσP : σM ≫ p = snd K (Δ[2] : SSet.{v}) ≫ stdSimplex.σ (0 : Fin 2) ≫ e_S :=
    congrArg MarkedSSet.Hom.hom (MarkedSSet.flatMapOverEquiv K _ _ σ).2
  have hb₂_δ2 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ e_S = SSet.const v₀ := by
    rw [← Category.assoc, stdSimplex_δ2_σ0, SSet.const_comp, heS₀]
  let d2_fib : (Δ[1] : SSet.{v}) ⊗ K ⟶ pullback p (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ S) :=
    pullback.lift ((β_ (Δ[1] : SSet.{v}) K).hom ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ σM)
      (stdSimplex.isTerminalObj₀.from _)
      (by rw [Category.assoc, Category.assoc, hσP, whiskerLeft_snd_assoc, hb₂_δ2,
            SSet.comp_const, SSet.comp_const, SSet.comp_const])
  have hd2_1 : MonoidalClosed.curry d2_fib ≫ arrowEndpoint _ 1 = SSet.const y_fib := by
    apply pullback.hom_ext
    · change (curry d2_fib ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) _) ≫ _ = _
      rw [comp_evalAtVertex, uncurry_curry, Category.assoc, pullback.lift_fst, SSet.const_comp, hyf]
      have hStep := congrArg (· ≫ σM) (lift_const_braiding_whiskerLeft_δ (K := K) 1 2)
      simp only [Category.assoc] at hStep ⊢
      rw [hStep]
      have hSimp : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
      simp only [show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte]
      have he0' : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const y := by
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp, he₀]
      rw [hSimp, MonoidalCategory.whiskerLeft_comp, Category.assoc, h0,
        whiskerLeft_snd_assoc, he0', SSet.comp_const, SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hd2_0 : MonoidalClosed.curry d2_fib ≫ arrowEndpoint _ 0 = SSet.const x_fib := by
    apply pullback.hom_ext
    · change (curry d2_fib ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) _) ≫ _ = _
      rw [comp_evalAtVertex, uncurry_curry, Category.assoc, pullback.lift_fst, SSet.const_comp, hxf]
      have hStep := congrArg (· ≫ σM) (lift_const_braiding_whiskerLeft_δ (K := K) 0 2)
      simp only [Category.assoc] at hStep ⊢
      rw [hStep]
      simp only [↓reduceIte]
      rw [hpt0, SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  pullback.lift
    (pullback.lift (MonoidalClosed.curry d2_fib) (stdSimplex.isTerminalObj₀.from _)
      (by rw [hd2_1, SSet.comp_const]))
    (stdSimplex.isTerminalObj₀.from _)
    (by dsimp only [arrowTargetPullbackSource]; rw [pullback.lift_fst_assoc, hd2_0, SSet.comp_const])

private theorem extractFace2ToA_uncurry {E S : SSet.{v}} {p : E ⟶ S} (hp : IsCartesianFibration p)
    {v₀ : S _⦋0⦌} {e_S : (Δ[1] : SSet.{v}) ⟶ S}
    (heS₀ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀)
    {x y : E _⦋0⦌} {e : (Δ[1] : SSet.{v}) ⟶ E}
    (he₀ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = y)
    {x_fib y_fib : (pullback p (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ S)) _⦋0⦌}
    (hxf : (pullback.fst p (SSet.const v₀)).app (op ⦋0⦌) x_fib = x)
    (hyf : (pullback.fst p (SSet.const v₀)).app (op ⦋0⦌) y_fib = y)
    {K : SSet.{v}}
    (σ : K ⟶ (MarkedSSet.flatMapOver
      (MarkedSSetOver.mk (MarkedSSet.stdSimplexFinalEdgeMarked 1) (stdSimplex.σ (0 : Fin 2) ≫ e_S))
      (MarkedSSetOver.mk (MarkedSSet.natural p hp) p) : SSet.{v}))
    (h0 : (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ (MarkedSSet.flatMapOverEquiv K _ _ σ).1.hom =
      snd K (Δ[1] : SSet.{v}) ≫ e)
    (hpt0 : (K ◁ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3))) ≫
      (MarkedSSet.flatMapOverEquiv K _ _ σ).1.hom = SSet.const x) :
    MonoidalClosed.uncurry (extractFace2ToA hp heS₀ he₀ hxf hyf σ h0 hpt0 ≫
        pullback.fst (arrowTargetPullbackSource (SSet.const y_fib)) (SSet.const x_fib) ≫
        pullback.fst (arrowEndpoint _ 1) (SSet.const y_fib)) ≫
      pullback.fst p (SSet.const v₀) =
      (β_ (Δ[1] : SSet.{v}) K).hom ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) ≫
        (MarkedSSet.flatMapOverEquiv K _ _ σ).1.hom := by
  dsimp only [extractFace2ToA]
  rw [pullback.lift_fst_assoc, pullback.lift_fst, uncurry_curry, pullback.lift_fst]

set_option maxHeartbeats 600000 in
private def extractFace1ToB {E S : SSet.{v}} {p : E ⟶ S} (hp : IsCartesianFibration p)
    {v₀ v₁ : S _⦋0⦌} {e_S : (Δ[1] : SSet.{v}) ⟶ S}
    (heS₀ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀)
    (heS₁ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v₁)
    {x z : E _⦋0⦌} (hx : p.app (op ⦋0⦌) x = v₀)
    {e : (Δ[1] : SSet.{v}) ⟶ E} (he_proj : e ≫ p = e_S)
    (he₁ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = z)
    {K : SSet.{v}}
    (σ : K ⟶ (MarkedSSet.flatMapOver
      (MarkedSSetOver.mk (MarkedSSet.stdSimplexFinalEdgeMarked 1) (stdSimplex.σ (0 : Fin 2) ≫ e_S))
      (MarkedSSetOver.mk (MarkedSSet.natural p hp) p) : SSet.{v}))
    (h0 : (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ (MarkedSSet.flatMapOverEquiv K _ _ σ).1.hom =
      snd K (Δ[1] : SSet.{v}) ≫ e)
    (hpt0 : (K ◁ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3))) ≫
      (MarkedSSet.flatMapOverEquiv K _ _ σ).1.hom = SSet.const x) :
    let hz : p.app (op ⦋0⦌) z = v₁ := by rw [← he₁, ← heS₁, ← he_proj]; rfl
    K ⟶ pullback (twoSidedArrowFiberMap p x z)
      (edgeAsTwoSidedPoint e_S (heS₀.trans hx.symm) (heS₁.trans hz.symm)) :=
  let hz : p.app (op ⦋0⦌) z = v₁ := by rw [← he₁, ← heS₁, ← he_proj]; rfl
  let σM := (MarkedSSet.flatMapOverEquiv K _ _ σ).1.hom
  have hσP : σM ≫ p = snd K (Δ[2] : SSet.{v}) ≫ stdSimplex.σ (0 : Fin 2) ≫ e_S :=
    congrArg MarkedSSet.Hom.hom (MarkedSSet.flatMapOverEquiv K _ _ σ).2
  let d1_arr : (Δ[1] : SSet.{v}) ⊗ K ⟶ E :=
    (β_ (Δ[1] : SSet.{v}) K).hom ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ σM
  have hd1_1 : MonoidalClosed.curry d1_arr ≫ arrowEndpoint E 1 = SSet.const z := by
    change curry d1_arr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) E = _
    rw [comp_evalAtVertex, uncurry_curry]
    dsimp only [d1_arr]
    have hStep := congrArg (· ≫ σM) (lift_const_braiding_whiskerLeft_δ (K := K) 1 1)
    simp only [Category.assoc] at hStep ⊢
    rw [hStep]
    have hSimp : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
    simp only [show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte]
    have he1' : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const z := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, he₁]
    rw [hSimp, MonoidalCategory.whiskerLeft_comp, Category.assoc, h0,
      whiskerLeft_snd_assoc, he1', SSet.comp_const, SSet.comp_const]
  have hd1_0 : MonoidalClosed.curry d1_arr ≫ arrowEndpoint E 0 = SSet.const x := by
    change curry d1_arr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) E = _
    rw [comp_evalAtVertex, uncurry_curry]
    dsimp only [d1_arr]
    have hStep := congrArg (· ≫ σM) (lift_const_braiding_whiskerLeft_δ (K := K) 0 1)
    simp only [Category.assoc] at hStep ⊢
    rw [hStep]
    have hSimp : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
    simp only [↓reduceIte]
    rw [hSimp, hpt0, SSet.comp_const]
  let toF2 : K ⟶ twoSidedArrowFiber x z :=
    pullback.lift
      (pullback.lift (MonoidalClosed.curry d1_arr) (stdSimplex.isTerminalObj₀.from _)
        (by rw [hd1_1, SSet.comp_const]))
      (stdSimplex.isTerminalObj₀.from _)
      (by dsimp only [arrowTargetPullbackSource]; rw [pullback.lift_fst_assoc, hd1_0, SSet.comp_const])
  pullback.lift toF2 (stdSimplex.isTerminalObj₀.from _) (by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · apply MonoidalClosed.uncurry_injective
        have hFst : toF2 ≫ pullback.fst (arrowTargetPullbackSource (SSet.const z)) (SSet.const x) ≫
            pullback.fst (arrowEndpoint E 1) (SSet.const z) = MonoidalClosed.curry d1_arr := by
          dsimp only [toF2]; rw [pullback.lift_fst_assoc, pullback.lift_fst]
        simp only [Category.assoc]
        rw [twoSidedArrowFiberMap_arr, edgeAsTwoSidedPoint_arr,
          ← Category.assoc (pullback.fst (arrowTargetPullbackSource _) _),
          ← Category.assoc toF2, hFst, uncurry_natural_right, uncurry_curry,
          uncurry_natural_left, uncurry_curry]
        dsimp only [d1_arr]
        rw [Category.assoc, Category.assoc, hσP, whiskerLeft_snd_assoc,
          ← Category.assoc (stdSimplex.δ (1 : Fin 3)), stdSimplex_δ1_σ0, Category.id_comp]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem extractFace1ToB_uncurry {E S : SSet.{v}} {p : E ⟶ S} (hp : IsCartesianFibration p)
    {v₀ v₁ : S _⦋0⦌} {e_S : (Δ[1] : SSet.{v}) ⟶ S}
    (heS₀ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀)
    (heS₁ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v₁)
    {x z : E _⦋0⦌} (hx : p.app (op ⦋0⦌) x = v₀)
    {e : (Δ[1] : SSet.{v}) ⟶ E} (he_proj : e ≫ p = e_S)
    (he₁ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = z)
    {K : SSet.{v}}
    (σ : K ⟶ (MarkedSSet.flatMapOver
      (MarkedSSetOver.mk (MarkedSSet.stdSimplexFinalEdgeMarked 1) (stdSimplex.σ (0 : Fin 2) ≫ e_S))
      (MarkedSSetOver.mk (MarkedSSet.natural p hp) p) : SSet.{v}))
    (h0 : (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ (MarkedSSet.flatMapOverEquiv K _ _ σ).1.hom =
      snd K (Δ[1] : SSet.{v}) ≫ e)
    (hpt0 : (K ◁ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3))) ≫
      (MarkedSSet.flatMapOverEquiv K _ _ σ).1.hom = SSet.const x) :
    MonoidalClosed.uncurry (extractFace1ToB hp heS₀ heS₁ hx he_proj he₁ σ h0 hpt0 ≫
        pullback.fst (twoSidedArrowFiberMap p x z)
          (edgeAsTwoSidedPoint e_S (heS₀.trans hx.symm)
            (heS₁.trans (show p.app (op ⦋0⦌) z = v₁ by rw [← he₁, ← heS₁, ← he_proj]; rfl).symm)) ≫
        pullback.fst (arrowTargetPullbackSource (SSet.const z)) (SSet.const x) ≫
        pullback.fst (arrowEndpoint E 1) (SSet.const z)) =
      (β_ (Δ[1] : SSet.{v}) K).hom ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) ≫
        (MarkedSSet.flatMapOverEquiv K _ _ σ).1.hom := by
  dsimp only [extractFace1ToB]
  rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, pullback.lift_fst, uncurry_curry]

set_option maxHeartbeats 2000000 in
/-- **Key Step 2b composition lemma:** Given a Cartesian fibration `p : E ⟶ S` over a
quasicategory `S`, a `p`-Cartesian edge `e : y ⟶ z` over `e_S : v₀ ⟶ v₁` with `v₁` final in `S`,
and a 2-simplex family `H : F ⊗ Δ[2] ⟶ E` over `σ 0 ≫ e_S` with `δ 0 = e`, if its `δ 2`-face
`f₁ : F ⟶ twoSidedArrowFiber_{E_{v₀}}(x_fib, y_fib)` is a homotopy equivalence then its
`δ 1`-face `f₂ : F ⟶ twoSidedArrowFiber_E(x, z)` is also a homotopy equivalence. -/
private theorem hasSimplicialHomotopyInverse_cartesianEdgeCompose_twoSidedArrowFiber
    {E S : SSet.{v}} [S.Quasicategory] {p : E ⟶ S} (hp : IsCartesianFibration p)
    {v₀ v₁ : S _⦋0⦌} (hv₁ : IsFinal S v₁)
    {e_S : (Δ[1] : SSet.{v}) ⟶ S}
    (heS₀ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀)
    (heS₁ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v₁)
    {x y z : E _⦋0⦌}
    (hx : p.app (op ⦋0⦌) x = v₀)
    {e : (Δ[1] : SSet.{v}) ⟶ E} (he_proj : e ≫ p = e_S)
    (he₀ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = y)
    (he₁ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = z)
    (he_cart : IsCartesianEdge p e)
    {F : SSet.{v}} [F.KanComplex]
    (H : F ⊗ (Δ[2] : SSet.{v}) ⟶ E)
    {x_fib y_fib : (pullback p (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ S)) _⦋0⦌}
    (hxf : (pullback.fst p (SSet.const v₀)).app (op ⦋0⦌) x_fib = x)
    (hyf : (pullback.fst p (SSet.const v₀)).app (op ⦋0⦌) y_fib = y)
    (f₁ : F ⟶ twoSidedArrowFiber x_fib y_fib)
    (f₂ : F ⟶ twoSidedArrowFiber x z)
    (hf₁ : HasSimplicialHomotopyInverse f₁)
    (hH_proj : H ≫ p = (F ◁ stdSimplex.σ (0 : Fin 2)) ≫ snd F (Δ[1] : SSet.{v}) ≫ e_S)
    (hH_0 : (F ◁ stdSimplex.δ (0 : Fin 3)) ≫ H = snd F (Δ[1] : SSet.{v}) ≫ e)
    (hH_2 : (F ◁ stdSimplex.δ (2 : Fin 3)) ≫ H =
      (β_ F (Δ[1] : SSet.{v})).hom ≫
        MonoidalClosed.uncurry (f₁ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫
          (ihom (Δ[1] : SSet.{v})).map (pullback.fst p (SSet.const v₀))))
    (hH_1 : (F ◁ stdSimplex.δ (1 : Fin 3)) ≫ H =
      (β_ F (Δ[1] : SSet.{v})).hom ≫
        MonoidalClosed.uncurry (f₂ ≫ pullback.fst _ _ ≫ pullback.fst _ _)) :
    HasSimplicialHomotopyInverse f₂ := by
  have : InnerFibration p := hp.innerFibration
  have : E.Quasicategory := quasicategory_of_innerFibration p
  have : (pullback p (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ S)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p _)
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : (⊤_ SSet.{v}).KanComplex :=
    kanComplex_of_iso (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).inv
  have : (twoSidedArrowFiber x_fib y_fib).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_arrowTargetPullbackSource_const y_fib) _
  have : (twoSidedArrowFiber x z).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_arrowTargetPullbackSource_const z) _
  have hz : p.app (op ⦋0⦌) z = v₁ := by rw [← he₁, ← heS₁, ← he_proj]; rfl
  let eS_pt := edgeAsTwoSidedPoint e_S (heS₀.trans hx.symm) (heS₁.trans hz.symm)
  let b₂ : (Δ[2] : SSet.{v}) ⟶ S := stdSimplex.σ (0 : Fin 2) ≫ e_S
  let Z : MarkedSSetOver S := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
  let M₂ : MarkedSSetOver S := MarkedSSetOver.mk (MarkedSSet.stdSimplexFinalEdgeMarked 1) b₂
  let M₂₁ : MarkedSSetOver S := MarkedSSetOver.mk
    ((MarkedSSet.stdSimplexFinalEdgeMarked 1).comap Λ[2, 1].ι) (Λ[2, 1].ι ≫ b₂)
  let M₂₂ : MarkedSSetOver S := MarkedSSetOver.mk
    ((MarkedSSet.stdSimplexFinalEdgeMarked 1).comap Λ[2, 2].ι) (Λ[2, 2].ι ≫ b₂)
  let j₁ : M₂₁ ⟶ M₂ := MarkedSSet.markedTriangleInnerHornOver b₂
  let j₂ : M₂₂ ⟶ M₂ := Over.homMk (MarkedSSet.lastHornInclusion 1) rfl
  let q₁ := MarkedSSet.flatMapOverPrecomp j₁ Z
  let q₂ := MarkedSSet.flatMapOverPrecomp j₂ Z
  have hq₁ : trivialKanFibrations q₁ :=
    MarkedSSet.trivialKanFibrations_markedTriangleInnerHornRestriction hp b₂
  have hq₂ : trivialKanFibrations q₂ :=
    MarkedSSet.trivialKanFibrations_flatMapOverPrecomp_natural j₂
      (MarkedSSet.markedAnodyne_lastHornInclusion 1) hp
  let A := twoSidedArrowFiber x_fib y_fib
  let B := pullback (twoSidedArrowFiberMap p x z) eS_pt
  obtain ⟨α₁, hα₁_l, hα₁_r⟩ := exists_horn21_gluing hp heS₀ he_proj he₀ he_cart hyf
  obtain ⟨α₂, hα₂_l, hα₂_r⟩ := exists_horn22_gluing hp heS₀ heS₁ hx he_proj he₁ he_cart
  let T₁ := pullback q₁ α₁
  let T₂ := pullback q₂ α₂
  -- Helper: face identities on `T₁` and `T₂`.
  have hT1_eq : (T₁ ◁ Λ[2, 1].ι) ≫ (MarkedSSet.flatMapOverEquiv T₁ M₂ Z (pullback.fst q₁ α₁)).1.hom =
      (pullback.snd q₁ α₁ ▷ Λ[2, 1]) ≫ (MarkedSSet.flatMapOverEquiv A M₂₁ Z α₁).1.hom := by
    have h := congrArg (fun m ↦ (MarkedSSet.flatMapOverEquiv T₁ M₂₁ Z m).1.hom)
      (pullback.condition (f := q₁) (g := α₁))
    rw [flatMapOverEquiv_comp_precomp_hom, flatMapOverEquiv_comp_hom] at h
    exact h
  have hT2_eq : (T₂ ◁ Λ[2, 2].ι) ≫ (MarkedSSet.flatMapOverEquiv T₂ M₂ Z (pullback.fst q₂ α₂)).1.hom =
      (pullback.snd q₂ α₂ ▷ Λ[2, 2]) ≫ (MarkedSSet.flatMapOverEquiv B M₂₂ Z α₂).1.hom := by
    have h := congrArg (fun m ↦ (MarkedSSet.flatMapOverEquiv T₂ M₂₂ Z m).1.hom)
      (pullback.condition (f := q₂) (g := α₂))
    rw [flatMapOverEquiv_comp_precomp_hom, flatMapOverEquiv_comp_hom] at h
    exact h
  have hT1_0 : (T₁ ◁ stdSimplex.δ (0 : Fin 3)) ≫
      (MarkedSSet.flatMapOverEquiv T₁ M₂ Z (pullback.fst q₁ α₁)).1.hom =
      snd T₁ (Δ[1] : SSet.{v}) ≫ e := by
    rw [show stdSimplex.δ (0 : Fin 3) = horn₂₁.ι₁₂.{v} ≫ Λ[2, 1].ι from (horn.ι_ι _ _ _).symm,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, hT1_eq]
    have hSwap : (T₁ ◁ horn₂₁.ι₁₂) ≫ (pullback.snd q₁ α₁ ▷ Λ[2, 1]) =
        (pullback.snd q₁ α₁ ▷ (Δ[1] : SSet.{v})) ≫ (A ◁ horn₂₁.ι₁₂) :=
      (MonoidalCategory.whisker_exchange (pullback.snd q₁ α₁) horn₂₁.ι₁₂).symm
    rw [← Category.assoc, hSwap, Category.assoc, hα₁_r, whiskerRight_snd_assoc]
  have hT1_pt0 : (T₁ ◁ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3))) ≫
      (MarkedSSet.flatMapOverEquiv T₁ M₂ Z (pullback.fst q₁ α₁)).1.hom = SSet.const x := by
    rw [show stdSimplex.δ (2 : Fin 3) = horn₂₁.ι₀₁.{v} ≫ Λ[2, 1].ι from (horn.ι_ι _ _ _).symm,
      ← Category.assoc (stdSimplex.δ (1 : Fin 2)), MonoidalCategory.whiskerLeft_comp,
      Category.assoc, hT1_eq]
    have hSwap : (T₁ ◁ (stdSimplex.δ (1 : Fin 2) ≫ horn₂₁.ι₀₁)) ≫ (pullback.snd q₁ α₁ ▷ Λ[2, 1]) =
        (pullback.snd q₁ α₁ ▷ (Δ[0] : SSet.{v})) ≫ (A ◁ stdSimplex.δ (1 : Fin 2)) ≫ (A ◁ horn₂₁.ι₀₁) := by
      rw [← MonoidalCategory.whiskerLeft_comp]
      exact (MonoidalCategory.whisker_exchange (pullback.snd q₁ α₁)
        (stdSimplex.δ (1 : Fin 2) ≫ horn₂₁.ι₀₁)).symm
    rw [← Category.assoc, hSwap, Category.assoc, Category.assoc, hα₁_l,
      whiskerLeft_δ_braiding_uncurry]; simp only [show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte]
    have hArr0 : (ihom (Δ[1] : SSet.{v})).map (pullback.fst p (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ S)) ≫
          arrowEndpoint E 0 =
        arrowEndpoint (pullback p (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ S)) 0 ≫
          pullback.fst p (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ S) := by
      change _ ≫ evalAtVertex _ E = evalAtVertex _ _ ≫ _
      rw [comp_evalAtVertex, ← Category.id_comp ((ihom _).map _), uncurry_natural_right,
        uncurry_id_eq_ev, ← Category.assoc, ← Category.id_comp (evalAtVertex _ _),
        comp_evalAtVertex, uncurry_id_eq_ev]
    change _ ≫ fst A Δ[0] ≫ pullback.fst (arrowTargetPullbackSource (SSet.const y_fib)) (SSet.const x_fib) ≫
      pullback.fst (arrowEndpoint _ 1) (SSet.const y_fib) ≫
      (ihom (Δ[1] : SSet.{v})).map (pullback.fst p (SSet.const v₀)) ≫ arrowEndpoint E 0 = _
    rw [hArr0, ← Category.assoc (pullback.fst (arrowEndpoint _ 1) _)]
    change _ ≫ fst A Δ[0] ≫ pullback.fst (arrowTargetPullbackSource (SSet.const y_fib)) (SSet.const x_fib) ≫
      (arrowTargetPullbackSource (SSet.const y_fib) ≫ pullback.fst p (SSet.const v₀)) = _
    rw [← Category.assoc (pullback.fst (arrowTargetPullbackSource _) _), pullback.condition,
      Category.assoc, SSet.const_comp, hxf, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  have hT2_0 : (T₂ ◁ stdSimplex.δ (0 : Fin 3)) ≫
      (MarkedSSet.flatMapOverEquiv T₂ M₂ Z (pullback.fst q₂ α₂)).1.hom =
      snd T₂ (Δ[1] : SSet.{v}) ≫ e := by
    rw [show stdSimplex.δ (0 : Fin 3) = horn₂₂.ι₁₂.{v} ≫ Λ[2, 2].ι from (horn.ι_ι _ _ _).symm,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, hT2_eq]
    have hSwap : (T₂ ◁ horn₂₂.ι₁₂) ≫ (pullback.snd q₂ α₂ ▷ Λ[2, 2]) =
        (pullback.snd q₂ α₂ ▷ (Δ[1] : SSet.{v})) ≫ (B ◁ horn₂₂.ι₁₂) :=
      (MonoidalCategory.whisker_exchange (pullback.snd q₂ α₂) horn₂₂.ι₁₂).symm
    rw [← Category.assoc, hSwap, Category.assoc, hα₂_r, whiskerRight_snd_assoc]
  have hT2_pt0 : (T₂ ◁ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3))) ≫
      (MarkedSSet.flatMapOverEquiv T₂ M₂ Z (pullback.fst q₂ α₂)).1.hom = SSet.const x := by
    have hFace : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        (stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂.{v}) ≫ Λ[2, 2].ι := by
      rw [Category.assoc, horn.ι_ι]; apply SSet.yonedaEquiv.injective
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
    rw [hFace, MonoidalCategory.whiskerLeft_comp, Category.assoc, hT2_eq]
    have hSwap : (T₂ ◁ (stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂)) ≫ (pullback.snd q₂ α₂ ▷ Λ[2, 2]) =
        (pullback.snd q₂ α₂ ▷ (Δ[0] : SSet.{v})) ≫ (B ◁ stdSimplex.δ (1 : Fin 2)) ≫ (B ◁ horn₂₂.ι₀₂) := by
      rw [← MonoidalCategory.whiskerLeft_comp]
      exact (MonoidalCategory.whisker_exchange (pullback.snd q₂ α₂)
        (stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂)).symm
    rw [← Category.assoc, hSwap, Category.assoc, Category.assoc, hα₂_l,
      whiskerLeft_δ_braiding_uncurry]; simp only [show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte]
    change _ ≫ fst B Δ[0] ≫ pullback.fst (twoSidedArrowFiberMap p x z) eS_pt ≫
      pullback.fst (arrowTargetPullbackSource (SSet.const z)) (SSet.const x) ≫
      arrowTargetPullbackSource (SSet.const z) = _
    rw [pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  -- Construct `eT_hom : T₁ ⟶ T₂` and `eT_inv : T₂ ⟶ T₁`.
  let t1ToB : T₁ ⟶ B := extractFace1ToB hp heS₀ heS₁ hx he_proj he₁ (pullback.fst q₁ α₁) hT1_0 hT1_pt0
  let t2ToA : T₂ ⟶ A := extractFace2ToA hp heS₀ he₀ hxf hyf (pullback.fst q₂ α₂) hT2_0 hT2_pt0
  have ht1U : MonoidalClosed.uncurry (t1ToB ≫ pullback.fst (twoSidedArrowFiberMap p x z) eS_pt ≫
      pullback.fst (arrowTargetPullbackSource (SSet.const z)) (SSet.const x) ≫
      pullback.fst (arrowEndpoint E 1) (SSet.const z)) =
      (β_ (Δ[1] : SSet.{v}) T₁).hom ≫ (T₁ ◁ stdSimplex.δ (1 : Fin 3)) ≫
        (MarkedSSet.flatMapOverEquiv T₁ M₂ Z (pullback.fst q₁ α₁)).1.hom :=
    extractFace1ToB_uncurry hp heS₀ heS₁ hx he_proj he₁ (pullback.fst q₁ α₁) hT1_0 hT1_pt0
  have ht2U : MonoidalClosed.uncurry (t2ToA ≫
      pullback.fst (arrowTargetPullbackSource (SSet.const y_fib)) (SSet.const x_fib) ≫
      pullback.fst (arrowEndpoint _ 1) (SSet.const y_fib)) ≫ pullback.fst p (SSet.const v₀) =
      (β_ (Δ[1] : SSet.{v}) T₂).hom ≫ (T₂ ◁ stdSimplex.δ (2 : Fin 3)) ≫
        (MarkedSSet.flatMapOverEquiv T₂ M₂ Z (pullback.fst q₂ α₂)).1.hom :=
    extractFace2ToA_uncurry hp heS₀ he₀ hxf hyf (pullback.fst q₂ α₂) hT2_0 hT2_pt0
  let eT_hom : T₁ ⟶ T₂ :=
    pullback.lift (pullback.fst q₁ α₁) t1ToB (flatMapOver_eq_of_horn22 _ _ _
      (by
        rw [hα₂_l, BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, ht1U,
          ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp])
      (by rw [hT1_0, hα₂_r, whiskerRight_snd_assoc]))
  let eT_inv : T₂ ⟶ T₁ :=
    pullback.lift (pullback.fst q₂ α₂) t2ToA (flatMapOver_eq_of_horn21 _ _ _
      (by
        rw [hα₁_l, BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left]
        have hU : MonoidalClosed.uncurry (t2ToA ≫
            pullback.fst (arrowTargetPullbackSource (SSet.const y_fib)) (SSet.const x_fib) ≫
            pullback.fst (arrowEndpoint _ 1) (SSet.const y_fib) ≫
            (ihom (Δ[1] : SSet.{v})).map (pullback.fst p (SSet.const v₀))) =
            MonoidalClosed.uncurry (t2ToA ≫
              pullback.fst (arrowTargetPullbackSource (SSet.const y_fib)) (SSet.const x_fib) ≫
              pullback.fst (arrowEndpoint _ 1) (SSet.const y_fib)) ≫
              pullback.fst p (SSet.const v₀) := by
          rw [← uncurry_natural_right]; simp only [Category.assoc]
        rw [hU, ht2U, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp])
      (by rw [hT2_0, hα₁_r, whiskerRight_snd_assoc]))
  have hFst1 : eT_hom ≫ pullback.fst q₂ α₂ = pullback.fst q₁ α₁ := pullback.lift_fst _ _ _
  have hFst2 : eT_inv ≫ pullback.fst q₁ α₁ = pullback.fst q₂ α₂ := pullback.lift_fst _ _ _
  have heT_iso : IsIso eT_hom := by
    refine ⟨eT_inv, ?_, ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, hFst2, hFst1, Category.id_comp]
      · apply pullback.hom_ext
        · apply pullback.hom_ext
          · apply MonoidalClosed.uncurry_injective
            apply pullback.hom_ext
            · have h1 : MonoidalClosed.uncurry ((eT_hom ≫ eT_inv) ≫ pullback.snd q₁ α₁ ≫
                  pullback.fst _ _ ≫ pullback.fst _ _) ≫ pullback.fst p (SSet.const v₀) =
                  (β_ (Δ[1] : SSet.{v}) T₁).hom ≫ (T₁ ◁ stdSimplex.δ (2 : Fin 3)) ≫
                    (MarkedSSet.flatMapOverEquiv T₁ M₂ Z (pullback.fst q₁ α₁)).1.hom := by
                have hInvSnd : eT_inv ≫ pullback.snd q₁ α₁ = t2ToA := pullback.lift_snd _ _ _
                rw [Category.assoc, ← Category.assoc eT_inv, hInvSnd, uncurry_natural_left,
                  Category.assoc, ht2U]
                have hEqFst : eT_hom ≫ pullback.fst q₂ α₂ = pullback.fst q₁ α₁ := pullback.lift_fst _ _ _
                have hNat := flatMapOverEquiv_comp_hom eT_hom (pullback.fst q₂ α₂)
                rw [hEqFst] at hNat
                change _ = (eT_hom ▷ (Δ[2] : SSet.{v})) ≫ _ at hNat
                rw [BraidedCategory.braiding_naturality_right_assoc]
                have hSwap : (eT_hom ▷ (Δ[1] : SSet.{v})) ≫ (T₂ ◁ stdSimplex.δ (2 : Fin 3)) =
                    (T₁ ◁ stdSimplex.δ (2 : Fin 3)) ≫ (eT_hom ▷ (Δ[2] : SSet.{v})) :=
                  MonoidalCategory.whisker_exchange eT_hom (stdSimplex.δ (2 : Fin 3))
                rw [← Category.assoc (eT_hom ▷ _), hSwap, Category.assoc, ← hNat]
              have h2 : MonoidalClosed.uncurry (𝟙 T₁ ≫ pullback.snd q₁ α₁ ≫
                  pullback.fst _ _ ≫ pullback.fst _ _) ≫ pullback.fst p (SSet.const v₀) =
                  (β_ (Δ[1] : SSet.{v}) T₁).hom ≫ (T₁ ◁ stdSimplex.δ (2 : Fin 3)) ≫
                    (MarkedSSet.flatMapOverEquiv T₁ M₂ Z (pullback.fst q₁ α₁)).1.hom := by
                rw [Category.id_comp]
                have hFace : stdSimplex.δ (2 : Fin 3) = horn₂₁.ι₀₁.{v} ≫ Λ[2, 1].ι := (horn.ι_ι _ _ _).symm
                rw [hFace, MonoidalCategory.whiskerLeft_comp, Category.assoc, hT1_eq]
                have hSwap : (T₁ ◁ horn₂₁.ι₀₁) ≫ (pullback.snd q₁ α₁ ▷ Λ[2, 1]) =
                    (pullback.snd q₁ α₁ ▷ (Δ[1] : SSet.{v})) ≫ (A ◁ horn₂₁.ι₀₁) :=
                  (MonoidalCategory.whisker_exchange (pullback.snd q₁ α₁) horn₂₁.ι₀₁).symm
                rw [← Category.assoc (T₁ ◁ _), hSwap, Category.assoc, hα₁_l,
                  BraidedCategory.braiding_naturality_left_assoc]
                rw [show (β_ (Δ[1] : SSet.{v}) T₁).hom ≫ (β_ T₁ (Δ[1] : SSet.{v})).hom ≫
                    ((Δ[1] : SSet.{v}) ◁ pullback.snd q₁ α₁) ≫
                    MonoidalClosed.uncurry (pullback.fst _ _ ≫ pullback.fst _ _ ≫
                      (ihom (Δ[1] : SSet.{v})).map (pullback.fst p (SSet.const v₀))) =
                    ((Δ[1] : SSet.{v}) ◁ pullback.snd q₁ α₁) ≫
                    MonoidalClosed.uncurry (pullback.fst _ _ ≫ pullback.fst _ _ ≫
                      (ihom (Δ[1] : SSet.{v})).map (pullback.fst p (SSet.const v₀)))
                  from SymmetricCategory.symmetry_assoc _ _ _]
                rw [← uncurry_natural_left, ← uncurry_natural_right]
                congr 1
              simpa only [Category.assoc] using h1.trans h2.symm
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply pullback.hom_ext
      · rw [Category.assoc, hFst1, hFst2, Category.id_comp]
      · apply pullback.hom_ext
        · apply pullback.hom_ext
          · apply pullback.hom_ext
            · apply MonoidalClosed.uncurry_injective
              have h1 : MonoidalClosed.uncurry ((eT_inv ≫ eT_hom) ≫ pullback.snd q₂ α₂ ≫
                  pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _) =
                  (β_ (Δ[1] : SSet.{v}) T₂).hom ≫ (T₂ ◁ stdSimplex.δ (1 : Fin 3)) ≫
                    (MarkedSSet.flatMapOverEquiv T₂ M₂ Z (pullback.fst q₂ α₂)).1.hom := by
                have hHomSnd : eT_hom ≫ pullback.snd q₂ α₂ = t1ToB := pullback.lift_snd _ _ _
                rw [Category.assoc, ← Category.assoc eT_hom, hHomSnd, uncurry_natural_left, ht1U]
                have hEqFst : eT_inv ≫ pullback.fst q₁ α₁ = pullback.fst q₂ α₂ := pullback.lift_fst _ _ _
                have hNat := flatMapOverEquiv_comp_hom eT_inv (pullback.fst q₁ α₁)
                rw [hEqFst] at hNat
                change _ = (eT_inv ▷ (Δ[2] : SSet.{v})) ≫ _ at hNat
                rw [BraidedCategory.braiding_naturality_right_assoc]
                have hSwap : (eT_inv ▷ (Δ[1] : SSet.{v})) ≫ (T₁ ◁ stdSimplex.δ (1 : Fin 3)) =
                    (T₂ ◁ stdSimplex.δ (1 : Fin 3)) ≫ (eT_inv ▷ (Δ[2] : SSet.{v})) :=
                  MonoidalCategory.whisker_exchange eT_inv (stdSimplex.δ (1 : Fin 3))
                rw [← Category.assoc (eT_inv ▷ _), hSwap, Category.assoc, ← hNat]
              have h2 : MonoidalClosed.uncurry (𝟙 T₂ ≫ pullback.snd q₂ α₂ ≫
                  pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _) =
                  (β_ (Δ[1] : SSet.{v}) T₂).hom ≫ (T₂ ◁ stdSimplex.δ (1 : Fin 3)) ≫
                    (MarkedSSet.flatMapOverEquiv T₂ M₂ Z (pullback.fst q₂ α₂)).1.hom := by
                rw [Category.id_comp]
                have hFace : stdSimplex.δ (1 : Fin 3) = horn₂₂.ι₀₂.{v} ≫ Λ[2, 2].ι := (horn.ι_ι _ _ _).symm
                rw [hFace, MonoidalCategory.whiskerLeft_comp, Category.assoc, hT2_eq]
                have hSwap : (T₂ ◁ horn₂₂.ι₀₂) ≫ (pullback.snd q₂ α₂ ▷ Λ[2, 2]) =
                    (pullback.snd q₂ α₂ ▷ (Δ[1] : SSet.{v})) ≫ (B ◁ horn₂₂.ι₀₂) :=
                  (MonoidalCategory.whisker_exchange (pullback.snd q₂ α₂) horn₂₂.ι₀₂).symm
                rw [← Category.assoc (T₂ ◁ _), hSwap, Category.assoc, hα₂_l,
                  BraidedCategory.braiding_naturality_left_assoc]
                rw [show (β_ (Δ[1] : SSet.{v}) T₂).hom ≫ (β_ T₂ (Δ[1] : SSet.{v})).hom ≫
                    ((Δ[1] : SSet.{v}) ◁ pullback.snd q₂ α₂) ≫
                    MonoidalClosed.uncurry (pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _) =
                    ((Δ[1] : SSet.{v}) ◁ pullback.snd q₂ α₂) ≫
                    MonoidalClosed.uncurry (pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _)
                  from SymmetricCategory.symmetry_assoc _ _ _]
                rw [← uncurry_natural_left]
              simpa only [Category.assoc] using h1.trans h2.symm
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  -- Lift `H : F ⊗ Δ[2] ⟶ E` to `hT : F ⟶ T₁`.
  have hH_marked : ∀ {k : (Δ[1] : SSet.{v}) ⟶ F ⊗ (Δ[2] : SSet.{v})},
      k ∈ (MarkedSSet.flat.obj F ⊗ M₂.left).marked → k ≫ H ∈ Z.left.marked := by
    intro k ⟨⟨f₀, hf₀⟩, hk₂⟩
    rcases hk₂ with hFinal | ⟨v, hv⟩
    · have hk_r : k ≫ snd F (Δ[2] : SSet.{v}) = stdSimplex.δ (0 : Fin 3) := by
        change k ≫ snd (MarkedSSet.flat.obj F).obj M₂.left.obj = _
        rw [hFinal]; change MarkedSSet.finalEdge 1 = stdSimplex.δ (0 : Fin 3)
        change stdSimplex.map _ = stdSimplex.map _; congr 1; decide
      have hk_eq : k = lift (SSet.const f₀) (𝟙 (Δ[1] : SSet.{v})) ≫ (F ◁ stdSimplex.δ (0 : Fin 3)) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerLeft_fst, lift_fst]; exact hf₀.symm
        · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.id_comp, hk_r]
      rw [hk_eq, Category.assoc, hH_0, lift_snd_assoc, Category.id_comp]; exact he_cart
    · let p₀ : (F ⊗ (Δ[2] : SSet.{v})) _⦋0⦌ := (f₀, v)
      have hk_const : k = SSet.const p₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · change k ≫ fst (MarkedSSet.flat.obj F).obj M₂.left.obj = _
          rw [← hf₀]; apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
        · change k ≫ snd (MarkedSSet.flat.obj F).obj M₂.left.obj = _
          rw [← hv]; apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
      rw [hk_const, SSet.const_comp]; exact Z.left.const_mem _
  have hH_over : H ≫ p = snd F (Δ[2] : SSet.{v}) ≫ b₂ := by
    rw [hH_proj]; dsimp only [b₂]; rw [whiskerLeft_snd_assoc]
  let σ_H : F ⟶ (MarkedSSet.flatMapOver M₂ Z : SSet.{v}) :=
    (MarkedSSet.flatMapOverEquiv F M₂ Z).symm ⟨⟨H, hH_marked⟩, MarkedSSet.hom_ext hH_over⟩
  have hσ_H : (MarkedSSet.flatMapOverEquiv F M₂ Z σ_H).1.hom = H :=
    congrArg (fun m ↦ m.1.hom) (Equiv.apply_symm_apply (MarkedSSet.flatMapOverEquiv F M₂ Z) _)
  let hT : F ⟶ T₁ :=
    pullback.lift σ_H f₁ (flatMapOver_eq_of_horn21 _ _ _
      (by
        rw [hσ_H, hH_2, hα₁_l, BraidedCategory.braiding_naturality_left_assoc,
          ← uncurry_natural_left])
      (by rw [hσ_H, hH_0, hα₁_r, whiskerRight_snd_assoc]))
  have hhT_1 : hT ≫ pullback.snd q₁ α₁ = f₁ := pullback.lift_snd _ _ _
  have hhT_2 : hT ≫ eT_hom ≫ pullback.snd q₂ α₂ ≫ pullback.fst (twoSidedArrowFiberMap p x z) eS_pt = f₂ := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · apply MonoidalClosed.uncurry_injective
        have hHomSnd : eT_hom ≫ pullback.snd q₂ α₂ = t1ToB := pullback.lift_snd _ _ _
        simp only [Category.assoc]
        rw [← Category.assoc eT_hom, hHomSnd, uncurry_natural_left, ht1U]
        have hNat := flatMapOverEquiv_comp_hom hT (pullback.fst q₁ α₁)
        rw [show hT ≫ pullback.fst q₁ α₁ = σ_H from pullback.lift_fst _ _ _, hσ_H] at hNat
        change _ = (hT ▷ (Δ[2] : SSet.{v})) ≫ _ at hNat
        rw [BraidedCategory.braiding_naturality_right_assoc]
        have hSwap : (hT ▷ (Δ[1] : SSet.{v})) ≫ (T₁ ◁ stdSimplex.δ (1 : Fin 3)) =
            (F ◁ stdSimplex.δ (1 : Fin 3)) ≫ (hT ▷ (Δ[2] : SSet.{v})) :=
          MonoidalCategory.whisker_exchange hT (stdSimplex.δ (1 : Fin 3))
        rw [← Category.assoc (hT ▷ _), hSwap, Category.assoc, ← hNat, hH_1, ← Category.assoc,
          SymmetricCategory.symmetry, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  -- 2-out-of-3 chain on `categoricalEquivalences`.
  have hCat_q1 : categoricalEquivalences (pullback.snd q₁ α₁) := by
    have hTriv : trivialKanFibrations (pullback.snd q₁ α₁) :=
      trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback q₁ α₁) hq₁
    exact SSet.categoricalEquivalence_of_rlp_monomorphisms (by rw [SSet.rlp_monomorphisms]; exact hTriv)
  have hCat_q2 : categoricalEquivalences (pullback.snd q₂ α₂) := by
    have hTriv : trivialKanFibrations (pullback.snd q₂ α₂) :=
      trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback q₂ α₂) hq₂
    exact SSet.categoricalEquivalence_of_rlp_monomorphisms (by rw [SSet.rlp_monomorphisms]; exact hTriv)
  have hCat_f1 : categoricalEquivalences f₁ :=
    (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f₁).2 hf₁
  have hCat_hT : categoricalEquivalences hT :=
    categoricalEquivalences.of_postcomp hT (pullback.snd q₁ α₁) hCat_q1 (by rw [hhT_1]; exact hCat_f1)
  have hCat_eS : categoricalEquivalences eS_pt :=
    categoricalEquivalences_edgeAsTwoSidedPoint (hz.symm ▸ hv₁) e_S _ _
  have hCat_fst : categoricalEquivalences (pullback.fst (twoSidedArrowFiberMap p x z) eS_pt) :=
    isCategoricalEquivalence_pullback_fst_of_rightFibration
      (rightFibrations_twoSidedArrowFiberMap p x z) hCat_eS
  have hCat_f2 : categoricalEquivalences f₂ := by
    rw [← hhT_2]
    exact categoricalEquivalences.comp_mem _ _ hCat_hT
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eT_hom)
        (categoricalEquivalences.comp_mem _ _ hCat_q2 hCat_fst))
  exact (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f₂).1 hCat_f2

end PartBStep2bCartesianCompose

end

end HigherToposTheory.EtaleSliceFullFaithfulness
