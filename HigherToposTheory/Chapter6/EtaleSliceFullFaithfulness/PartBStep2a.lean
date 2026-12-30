module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep1f
import all HigherToposTheory.Chapter6.EtaleBaseChangeComparison
import all HigherToposTheory.Chapter5.PrintedYonedaNaturality
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.GeneralizedHypercoverings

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

/-! ### Section 6: Part B Step 2a — Extracting `(s₀, ev_G, K_t, Θ, Ψ)` from a section of `Q_0` -/

section PartBStep2aConstruction

/-- Naturality of `(MarkedSSet.coefficientOverHomEquiv C _ Z).symm` under precomposition over `S`. -/
private theorem coefficientOverHomEquiv_symm_precomp {S : SSet.{v}} (C : SSet.{v})
    {P Q : Over S} (i : P ⟶ Q) (Z : MarkedSSetOver S)
    (g : Q ⟶ Over.mk (MarkedSSet.coefficientProjection C Z)) :
    (MarkedSSet.coefficientOverHomEquiv C P Z).symm (i ≫ g) =
      MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map i) (𝟙 _) ≫
        (MarkedSSet.coefficientOverHomEquiv C Q Z).symm g := by
  apply (MarkedSSet.coefficientOverHomEquiv C P Z).injective
  rw [Equiv.apply_symm_apply, MarkedSSet.coefficientOverHomEquiv_precomp, Equiv.apply_symm_apply]

/-- Product compatibility isomorphism `L.obj (A ⊗ B) ≅ L.obj A ⊗ L.obj B` for `SSet.uliftFunctor`. -/
private def uliftProdIsoLocal (A B : SSet.{u + 1}) :
    SSet.uliftFunctor.{u + 2, u + 1}.obj (A ⊗ B) ≅
      SSet.uliftFunctor.{u + 2, u + 1}.obj A ⊗ SSet.uliftFunctor.{u + 2, u + 1}.obj B :=
  NatIso.ofComponents (fun _ ↦
    { hom := TypeCat.ofHom fun p ↦ ⟨ULift.up p.down.1, ULift.up p.down.2⟩
      inv := TypeCat.ofHom fun p ↦ ULift.up ⟨p.1.down, p.2.down⟩
      hom_inv_id := by ext ⟨⟨a, b⟩⟩; rfl
      inv_hom_id := by ext ⟨⟨a⟩, ⟨b⟩⟩; rfl })
    (fun _ ↦ by ext ⟨⟨a, b⟩⟩; rfl)

/-- Uncurrying a map `f : A ⟶ L.obj ((ihom Δ[1]).obj X)` to a cylinder `A ⊗ Δ[1] ⟶ L.obj X` in
universe `u + 2`. -/
private def uliftArrowToS (X : SSet.{u + 1}) :
    SSet.uliftFunctor.{u + 2, u + 1}.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) ⟶
      (ihom (Δ[1] : SSet.{u + 2})).obj (SSet.uliftFunctor.{u + 2, u + 1}.obj X) :=
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  curry (((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X)) ≫
    (uliftProdIsoLocal (Δ[1] : SSet.{u + 1}) ((ihom (Δ[1] : SSet.{u + 1})).obj X)).inv ≫
    L.map (uncurry (𝟙 ((ihom (Δ[1] : SSet.{u + 1})).obj X))))

private theorem uliftArrowToS_comp_arrowEndpoint (X : SSet.{u + 1}) (i : Fin 2) :
    uliftArrowToS X ≫ arrowEndpoint (SSet.uliftFunctor.{u + 2, u + 1}.obj X) i =
      SSet.uliftFunctor.{u + 2, u + 1}.map (arrowEndpoint X i) := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj X
  change uliftArrowToS X ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) (L.obj X) =
    L.map (evalAtVertex (stdSimplex.obj₀Equiv.symm i) X)
  rw [comp_evalAtVertex]
  dsimp only [uliftArrowToS]
  rw [uncurry_curry, ← Category.assoc, ← Category.assoc]
  have hL : lift (SSet.const (stdSimplex.obj₀Equiv.symm i) : L.obj Arr ⟶ Δ[1]) (𝟙 (L.obj Arr)) ≫
      ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ L.obj Arr) ≫
      (uliftProdIsoLocal (Δ[1] : SSet.{u + 1}) Arr).inv =
      L.map (lift (SSet.const (stdSimplex.obj₀Equiv.symm i) : Arr ⟶ Δ[1]) (𝟙 Arr)) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply ULift.ext; apply Prod.ext
    · apply stdSimplex.ext; intro j; fin_cases i <;> rfl
    · rfl
  rw [Category.assoc (lift _ _), hL, ← L.map_comp]
  rfl

/-- Strict isomorphism `L.obj ((ihom Δ[1]).obj X) ≅ (ihom Δ[1]).obj (L.obj X)` compatible with
endpoint evaluation. -/
private def uliftArrowIso (X : SSet.{u + 1}) :
    SSet.uliftFunctor.{u + 2, u + 1}.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) ≅
      (ihom (Δ[1] : SSet.{u + 2})).obj (SSet.uliftFunctor.{u + 2, u + 1}.obj X) := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj X
  let toMap := uliftArrowToS X
  have hIsoApp (d : SimplexCategoryᵒᵖ) : IsIso (toMap.app d) := by
    rw [isIso_iff_bijective]
    let eL : (L.obj Arr).obj d ≃ ((Δ[1] : SSet.{u + 1}) ⊗ stdSimplex.obj d.unop ⟶ X) :=
      Equiv.ulift.trans ((SSet.yonedaEquiv (X := Arr)).symm.trans
        ((ihom.adjunction (Δ[1] : SSet.{u + 1})).homEquiv _ _).symm)
    let eR : ((ihom (Δ[1] : SSet.{u + 2})).obj (L.obj X)).obj d ≃
        ((Δ[1] : SSet.{u + 2}) ⊗ stdSimplex.obj d.unop ⟶ L.obj X) :=
      (SSet.yonedaEquiv (X := (ihom (Δ[1] : SSet.{u + 2})).obj (L.obj X))).symm.trans
        ((ihom.adjunction (Δ[1] : SSet.{u + 2})).homEquiv _ _).symm
    let eDom : (Δ[1] : SSet.{u + 2}) ⊗ stdSimplex.obj d.unop ≅
        L.obj ((Δ[1] : SSet.{u + 1}) ⊗ stdSimplex.obj d.unop) :=
      ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).symm ⊗ᵢ (uliftStdIso.{u + 1, u + 2} d.unop).symm) ≪≫
        (uliftProdIsoLocal (Δ[1] : SSet.{u + 1}) (stdSimplex.obj d.unop)).symm
    let eUL : ((Δ[1] : SSet.{u + 1}) ⊗ stdSimplex.obj d.unop ⟶ X) ≃
        ((Δ[1] : SSet.{u + 2}) ⊗ stdSimplex.obj d.unop ⟶ L.obj X) :=
      (fullyFaithfulSSetULift.{u + 1, u + 2}.homEquiv).trans (eDom.symm.homCongr (Iso.refl (L.obj X)))
    have hEq : (toMap.app d : (L.obj Arr).obj d → _) = eR.symm ∘ eUL ∘ eL := by
      funext ⟨x⟩
      apply eR.injective
      rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply]
      change uncurry (SSet.yonedaEquiv.symm (toMap.app d (ULift.up x))) =
        eDom.hom ≫ L.map (uncurry (SSet.yonedaEquiv.symm x))
      rw [← SSet.yonedaEquiv_symm_comp]
      dsimp only [toMap, uliftArrowToS]
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
      have hY : SSet.yonedaEquiv.symm (ULift.up.{u + 2, u + 1} x : (L.obj Arr).obj d) =
          (uliftStdIso.{u + 1, u + 2} d.unop).inv ≫ L.map (SSet.yonedaEquiv.symm x) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        change ULift.up x = ULift.up ((SSet.yonedaEquiv.symm x).app d (SSet.yonedaEquiv (𝟙 _)))
        exact congrArg ULift.up (Equiv.apply_symm_apply SSet.yonedaEquiv x).symm
      rw [hY]
      have hNat : ((Δ[1] : SSet.{u + 2}) ◁ ((uliftStdIso.{u + 1, u + 2} d.unop).inv ≫
            L.map (SSet.yonedaEquiv.symm x))) ≫
          ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ L.obj Arr) ≫
          (uliftProdIsoLocal (Δ[1] : SSet.{u + 1}) Arr).inv =
          eDom.hom ≫ L.map ((Δ[1] : SSet.{u + 1}) ◁ SSet.yonedaEquiv.symm x) := by
        apply SSet.hom_ext; intro k; apply ConcreteCategory.hom_ext; intro p
        apply ULift.ext; apply Prod.ext <;> rfl
      rw [Category.assoc ((Δ[1] : SSet.{u + 2}) ◁ _), hNat, Category.assoc, ← L.map_comp,
        ← uncurry_natural_left, Category.comp_id]
    rw [hEq]
    exact eR.symm.bijective.comp (eUL.bijective.comp eL.bijective)
  have : IsIso toMap := NatIso.isIso_of_isIso_app toMap
  exact asIso toMap

/-- Underlying 1-simplex in `C` of a vertex `a` of `fixedTargetArrowFiber (SSet.const x)`. -/
private def fixedTargetArrowSimplex {C : SSet.{v}} {x : C _⦋0⦌}
    (a : (fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌) : C _⦋1⦌ :=
  SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm a ≫ pullback.fst (arrowEndpoint C 1) (SSet.const x)))

/-- In any quasicategory `C`, the identity arrow `id_x` is a final vertex of
`fixedTargetArrowFiber (SSet.const x)`. -/
private def fixedTargetIdVertex {C : SSet.{v}} (x : C _⦋0⦌) :
    (fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.const x ≫ constArrowFunctor C) (𝟙 (Δ[0] : SSet.{v}))
    (by rw [Category.assoc, constArrowFunctor_comp_arrowEndpoint, Category.comp_id, Category.id_comp]))

set_option maxHeartbeats 600000 in
/-- A vertex `a` of `fixedTargetArrowFiber (SSet.const x)` is final if and only if its underlying
1-simplex in `C` is an equivalence (`IsIso (homMk (Edge.mk' (fixedTargetArrowSimplex a)))`). -/
private theorem isFinal_fixedTargetArrowFiber_iff_isIso {C : SSet.{v}} [C.Quasicategory]
    {x : C _⦋0⦌} (a : (fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌) :
    IsFinal (fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) a ↔
      IsIso (homMk (Edge.mk' (fixedTargetArrowSimplex a))) := by
  let Fib := fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)
  have hBif : IsBifibration (arrowTargetPullbackProj (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) :=
    isBifibration_arrowTargetPullbackProj (SSet.const x)
  have hRF : IsRightFibration (arrowTargetPullbackSource (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) := by
    have h := (isBifibration_iff_isRightFibration (p := arrowTargetPullbackProj (SSet.const x))
      stdSimplex.isTerminalObj₀).1 hBif
    intro n i hi
    have hEq : arrowTargetPullbackSource (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) =
        arrowTargetPullbackProj (SSet.const x) ≫ snd (Δ[0] : SSet.{v}) C := by
      rw [arrowTargetPullbackProj, lift_snd]
    rw [hEq]
    have hIso : IsIso (snd (Δ[0] : SSet.{v}) C) :=
      ⟨lift (stdSimplex.isTerminalObj₀.from C) (𝟙 C),
        CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
        by simp⟩
    exact (isRightFibration_iff_rightFibrations _).2
      (rightFibrations.comp_mem _ _ ((isRightFibration_iff_rightFibrations _).1 h)
        (rightFibrations.of_isIso _)) n i hi
  have : InnerFibration (arrowTargetPullbackSource (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) :=
    (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _
      ((isRightFibration_iff_rightFibrations _).1 hRF))
  have : Fib.Quasicategory := quasicategory_of_innerFibration (arrowTargetPullbackSource (SSet.const x))
  -- Build the deformation edge `d_a : a ⟶ fixedTargetIdVertex x` inside `Fib` via `arrowTargetDeformation C`.
  let aArr : ((ihom (Δ[1] : SSet.{v})).obj C) _⦋0⦌ :=
    (pullback.fst (arrowEndpoint C 1) (SSet.const x)).app (op ⦋0⦌) a
  have haArr_tgt : (arrowEndpoint C 1).app (op ⦋0⦌) aArr = x := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := arrowEndpoint C 1) (g := SSet.const x)) (op ⦋0⦌)) a
    exact h.trans (SSet.yonedaEquiv_const x)
  let dMap : (Δ[1] : SSet.{v}) ⟶ Fib :=
    pullback.lift (lift (SSet.const aArr) (𝟙 (Δ[1] : SSet.{v})) ≫ arrowTargetDeformation C)
      (stdSimplex.isTerminalObj₀.from Δ[1])
      (by
        rw [Category.assoc, arrowTargetDeformation_comp_target, ← Category.assoc, lift_fst,
          SSet.const_comp, haArr_tgt, SSet.comp_const])
  have hd0 : stdSimplex.δ (1 : Fin 2) ≫ dMap = SSet.yonedaEquiv.symm a := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const aArr) (𝟙 (Δ[1] : SSet.{v})) =
          SSet.const aArr ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₀, SSet.comp_const]
        · simp [SSet.ι₀]; apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective; rfl
      rw [h0, Category.assoc, ι₀_comp_arrowTargetDeformation, Category.comp_id,
        SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hd1 : stdSimplex.δ (0 : Fin 2) ≫ dMap = SSet.yonedaEquiv.symm (fixedTargetIdVertex x) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const aArr) (𝟙 (Δ[1] : SSet.{v})) =
          SSet.const aArr ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁, SSet.comp_const]
        · simp [SSet.ι₁]; apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective; rfl
      rw [h1, Category.assoc, ι₁_comp_arrowTargetDeformation, ← Category.assoc,
        SSet.const_comp, haArr_tgt]
      dsimp only [fixedTargetIdVertex]; rw [Equiv.symm_apply_apply, pullback.lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let dEdge : Edge a (fixedTargetIdVertex x) :=
    Edge.mk (SSet.yonedaEquiv dMap)
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hd0, Equiv.apply_symm_apply])
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hd1, Equiv.apply_symm_apply])
  -- The source projection of `dEdge` is literally `fixedTargetArrowSimplex a`!
  have hdSrc : (dEdge.map (arrowTargetPullbackSource (SSet.const x))).edge = fixedTargetArrowSimplex a := by
    change (arrowTargetPullbackSource (SSet.const x)).app (op ⦋1⦌) (SSet.yonedaEquiv dMap) = _
    rw [← SSet.yonedaEquiv_comp]
    dsimp only [fixedTargetArrowSimplex]
    congr 1
    dsimp only [dMap, arrowTargetPullbackSource]
    rw [← Category.assoc, pullback.lift_fst, Category.assoc]
    change lift (SSet.const aArr) (𝟙 (Δ[1] : SSet.{v})) ≫ arrowTargetDeformation C ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) C = _
    rw [comp_evalAtVertex, ← Category.assoc]
    have hLift : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫
        uncurry (lift (SSet.const aArr) (𝟙 (Δ[1] : SSet.{v})) ≫ arrowTargetDeformation C) =
        lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          uncurry (SSet.yonedaEquiv.symm a ≫ pullback.fst (arrowEndpoint C 1) (SSet.const x)) := by
      rw [uncurry_arrowTargetDeformation_comp, ← Category.assoc]
      have hMax : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫
          lift (lift (fst Δ[1] Δ[1]) (snd Δ[1] Δ[1] ≫ 𝟙 Δ[1]) ≫ maxInterval)
            (snd Δ[1] Δ[1] ≫ SSet.const aArr) =
          lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const aArr) := by
        apply CartesianMonoidalCategory.hom_ext
        · have h0 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫
              lift (fst Δ[1] Δ[1]) (snd Δ[1] Δ[1] ≫ 𝟙 Δ[1]) =
              lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, lift_fst, lift_fst]
            · rw [Category.assoc, lift_snd, Category.comp_id, lift_snd]
          rw [Category.assoc, lift_fst, ← Category.assoc, h0, leftZero_comp_maxInterval, lift_fst]
        · rw [Category.assoc, lift_snd, ← Category.assoc, lift_snd, Category.id_comp, lift_snd]
      rw [hMax]
      have hU : uncurry (SSet.yonedaEquiv.symm a ≫ pullback.fst (arrowEndpoint C 1) (SSet.const x)) =
          ((Δ[1] : SSet.{v}) ◁ (SSet.yonedaEquiv.symm a ≫ pullback.fst (arrowEndpoint C 1) (SSet.const x))) ≫
            (ihom.ev Δ[1]).app C := by
        rw [← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id]
      rw [hU, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc,
          SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    exact hLift
  -- Show `fixedTargetIdVertex x` is final in `Fib`, via `overcategoryToFixedTargetArrowFiber`.
  have hidFin : IsFinal Fib (fixedTargetIdVertex x) := by
    have : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have hCat := categoricalEquivalences_overcategoryToFixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)
    let v0 := (overcategoryToFixedTargetArrowFiber (SSet.const x)).app (op ⦋0⦌)
      (overcategoryVertex (Edge.id x))
    have hv0_fin : IsFinal Fib v0 :=
      (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hCat _).1
        (isFinal_overcategoryVertex_id x)
    -- `v0` has source `x`, and `arrowTargetDeformation` gives a morphism `v0 ⟶ fixedTargetIdVertex x`;
    -- better yet, `v0 = fixedTargetIdVertex x`? Even simpler: any final object `v0` has a unique iso
    -- to `fixedTargetIdVertex x` once we check `fixedTargetIdVertex x` is isomorphic to `v0`!
    -- Wait: `v0` IS literally `fixedTargetIdVertex x` or isomorphic? Let's check `v0` directly!
    -- Under `overcategoryToFixedTargetArrowFiber`, `overcategoryVertex (Edge.id x)` maps to a vertex
    -- whose edge is `Edge.id x` (constant at `x`)! Let's prove `v0 = fixedTargetIdVertex x` directly:
    have hv0_eq : v0 = fixedTargetIdVertex x := by
      apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
      · rw [← SSet.yonedaEquiv_symm_comp]
        dsimp only [fixedTargetIdVertex]; rw [Equiv.symm_apply_apply, pullback.lift_fst]
        apply MonoidalClosed.uncurry_injective
        rw [Category.assoc, overcategoryToFixedTargetArrowFiber, Category.assoc,
          ← Category.assoc (SSet.yonedaEquiv.symm _),
          fatOvercategoryFixedTargetIso_hom_fst, constArrowFunctor, uncurry_natural_left,
          uncurry_curry, whiskerLeft_snd]
        -- `fatOvercategoryHomEquiv` of `overcategoryVertex (Edge.id x)` is constant at `x`!
        have hConst : (fatOvercategoryHomEquiv (SSet.const x) (Δ[0] : SSet.{v})
            (SSet.yonedaEquiv.symm (overcategoryVertex (Edge.id x)) ≫
              fatOvercategoryComparison (SSet.const x))).val = SSet.const x := by
          rw [fatOvercategoryHomEquiv_comparison]
          have hJoin : (simplicialOvercategoryHomEquiv (SSet.const x) (Δ[0] : SSet.{v})
              (SSet.yonedaEquiv.symm (overcategoryVertex (Edge.id x)))).val = SSet.const x := by
            have h1 := simplicialOvercategoryIsoShared_homEquiv (SSet.const x)
              (SSet.yonedaEquiv.symm (overcategoryVertex (Edge.id x)))
            have h2 : SSet.yonedaEquiv.symm (overcategoryVertex (Edge.id x)) ≫
                (simplicialOvercategoryIsoShared (SSet.const x)).hom =
                SSet.yonedaEquiv.symm (sharedOvercategoryVertex (Edge.id x)) := by
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              change ((simplicialOvercategoryIsoShared (SSet.const x)).inv ≫
                (simplicialOvercategoryIsoShared (SSet.const x)).hom).app (op ⦋0⦌)
                (sharedOvercategoryVertex (Edge.id x)) = _
              rw [(simplicialOvercategoryIsoShared (SSet.const x)).inv_hom_id]; rfl
            have h1' : (simplicialOvercategoryHomEquiv (SSet.const x) (Δ[0] : SSet.{v})
                (SSet.yonedaEquiv.symm (overcategoryVertex (Edge.id x)))).val =
                (((simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{v})).homEquiv
                  Δ[0] (Under.mk (SSet.const x))).symm
                  (SSet.yonedaEquiv.symm (sharedOvercategoryVertex (Edge.id x)))).right :=
              h1.symm.trans (congrArg (fun z ↦ (((simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{v})).homEquiv
                Δ[0] (Under.mk (SSet.const x))).symm z).right) h2)
            have hov := h1'.trans ((simplicialJoinUnderRight_homEquiv_symm_yonedaEquiv_right (SSet.const x) ⦋0⦌ _).trans
              (sharedOvercategoryVertex_simplexEquiv_val (Edge.id x)))
            have hidEdge : SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x := by
              apply SSet.yonedaEquiv.injective
              rw [Equiv.apply_symm_apply]
              have hConst : (SSet.const x : (Δ[1] : SSet.{v}) ⟶ C) =
                  stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm x := by
                rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
              rw [hConst, SSet.stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply]; rfl
            rw [hov, hidEdge, SSet.comp_const]
          rw [hJoin, SSet.comp_const]
        rw [hConst, SSet.comp_const, SSet.comp_const, SSet.comp_const]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact hv0_eq ▸ hv0_fin
  -- Now `IsFinal Fib a ↔ IsIso (homMk dEdge) ↔ IsIso (homMk (Edge.mk' (fixedTargetArrowSimplex a)))`!
  constructor
  · intro ha
    have hIsoD : IsIso (homMk dEdge) :=
      (isTruncatedMorphism_neg_two_iff_isIso dEdge).1 ((isTruncatedObject_source_iff_isTruncatedMorphism
        ((isTruncatedObject_neg_two_iff_isFinal _).2 hidFin) dEdge).1
          ((isTruncatedObject_neg_two_iff_isFinal _).2 ha))
    have hIsoSrc : IsIso (homMk (dEdge.map (arrowTargetPullbackSource (SSet.const x)))) :=
      (mapHomotopyCategory (arrowTargetPullbackSource (SSet.const x))).map_isIso (homMk dEdge)
    exact isIso_homMk_of_edge_eq (dEdge.map (arrowTargetPullbackSource (SSet.const x)))
      (Edge.mk' (fixedTargetArrowSimplex a)) hdSrc hIsoSrc
  · intro hIsoSrc
    have hIsoMap : IsIso (homMk (dEdge.map (arrowTargetPullbackSource (SSet.const x)))) :=
      isIso_homMk_of_edge_eq (Edge.mk' (fixedTargetArrowSimplex a))
        (dEdge.map (arrowTargetPullbackSource (SSet.const x))) hdSrc.symm hIsoSrc
    have hCartD : IsCartesianEdge (arrowTargetPullbackSource (SSet.const x)) dMap := by
      rw [isCartesianEdge_arrowTargetPullbackSource_iff]
      have hDeg : dMap ≫ pullback.snd (arrowEndpoint C 1) (SSet.const x) =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have hDeg' : SSet.yonedaEquiv (dMap ≫ pullback.snd (arrowEndpoint C 1) (SSet.const x)) =
          (Edge.id (stdSimplex.obj₀Equiv.symm (0 : Fin 1))).edge := by
        rw [hDeg]; rfl
      exact isIso_homMk_of_edge_eq (Edge.id (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) _ hDeg'.symm
        (by rw [HomotopyCategory.homMk_id]; infer_instance)
    have hCartTerm : IsCartesianEdge (terminal.from Fib) dMap := by
      have hEq : terminal.from Fib = arrowTargetPullbackSource (SSet.const x) ≫ terminal.from C :=
        terminal.hom_ext _ _
      rw [hEq]
      refine isCartesianEdge_comp (arrowTargetPullbackSource (SSet.const x)) (terminal.from C) dMap hCartD ?_
      have hM : dMap ≫ arrowTargetPullbackSource (SSet.const x) =
          SSet.yonedaEquiv.symm (dEdge.map (arrowTargetPullbackSource (SSet.const x))).edge := by
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]; exact congrArg (· ≫ _) (Equiv.symm_apply_apply SSet.yonedaEquiv dMap).symm
      rw [hM, isCartesianEdge_iff_isIso_homMk_of_isTerminal (terminal.from C) terminalIsTerminal]
      exact hIsoMap
    have hIsoD : IsIso (homMk dEdge) := by
      have hM : SSet.yonedaEquiv.symm dEdge.edge = dMap := Equiv.symm_apply_apply SSet.yonedaEquiv dMap
      exact (isCartesianEdge_iff_isIso_homMk_of_isTerminal (terminal.from Fib) terminalIsTerminal dEdge).1
        (hM.symm ▸ hCartTerm)
    exact isFinal_of_nonempty_iso hidFin ⟨(asIso (homMk dEdge)).symm⟩

/-- From a final object `t₀` of an ∞-topos `X`, constructs a cone homotopy
`K_t : S ⊗ Δ[1] ⟶ S` from `𝟙 S` to `SSet.const (ULift.up t₀)`. -/
private theorem exists_finalConeHomotopy {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {t₀ : X _⦋0⦌} (ht₀ : IsFinal X t₀) :
    let S := sliceBase X
    ∃ K_t : S ⊗ (Δ[1] : SSet.{u + 2}) ⟶ S,
      SSet.ι₀ ≫ K_t = 𝟙 S ∧
      SSet.ι₁ ≫ K_t = SSet.const (ULift.up.{u + 2, u + 1} t₀) := by
  intro S
  have := hX.quasicategory_ambient
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  have hTriv : trivialKanFibrations
      (simplicialOvercategoryProjection (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t₀).1 ht₀
  obtain ⟨r, hr⟩ := exists_section_of_trivialKanFibrations hTriv
  let kArr : X ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    r ≫ overcategoryToFixedTargetArrowFiber (SSet.const t₀) ≫
      pullback.fst (arrowEndpoint X 1) (SSet.const t₀)
  have hk0 : kArr ≫ arrowEndpoint X 0 = 𝟙 X := by
    dsimp only [kArr]
    rw [Category.assoc, Category.assoc, overcategoryToFixedTargetArrowFiber_source, hr]
  have hk1 : kArr ≫ arrowEndpoint X 1 = SSet.const t₀ := by
    dsimp only [kArr]
    rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
      SSet.comp_const]
  let K_t : S ⊗ (Δ[1] : SSet.{u + 2}) ⟶ S :=
    (β_ S (Δ[1] : SSet.{u + 2})).hom ≫ MonoidalClosed.uncurry (L.map kArr ≫ uliftArrowToS X)
  refine ⟨K_t, ?_, ?_⟩
  · have hEq : SSet.ι₀ ≫ K_t = L.map kArr ≫ uliftArrowToS X ≫ arrowEndpoint S 0 := by
      dsimp only [K_t]
      rw [← Category.assoc, ← Category.assoc]
      change (SSet.ι₀ ≫ (β_ S (Δ[1] : SSet.{u + 2})).hom) ≫
          uncurry (L.map kArr ≫ uliftArrowToS X) =
        (L.map kArr ≫ uliftArrowToS X) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) S
      rw [comp_evalAtVertex]
      congr 1
    rw [hEq, uliftArrowToS_comp_arrowEndpoint, ← L.map_comp, hk0, L.map_id]
  · have hEq : SSet.ι₁ ≫ K_t = L.map kArr ≫ uliftArrowToS X ≫ arrowEndpoint S 1 := by
      dsimp only [K_t]
      rw [← Category.assoc, ← Category.assoc]
      change (SSet.ι₁ ≫ (β_ S (Δ[1] : SSet.{u + 2})).hom) ≫
          uncurry (L.map kArr ≫ uliftArrowToS X) =
        (L.map kArr ≫ uliftArrowToS X) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) S
      rw [comp_evalAtVertex]
      congr 1
    rw [hEq, uliftArrowToS_comp_arrowEndpoint, ← L.map_comp, hk1]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

set_option maxHeartbeats 1500000 in
/-- Given a section `s : S ⟶ Q_0.left` of `Q_0.hom`, extracts the underlying Cartesian section
`s₀ : S ⟶ L.obj (Fun(Δ¹, X))`, the universal family `ev_G : G ⊗ Δ[1] ⟶ L.obj (Fun(Δ¹, X))`,
the 2-simplex `Θ : G ⊗ Δ[2] ⟶ L.obj (Fun(Δ¹, X))`, the object `W'`, and the comparison map
`Ψ : G ⟶ fixedTargetArrowFiber (SSet.const (ULift.up W'))` strictly over `S`. -/
private theorem exists_partB_Theta_Psi {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (t₀ : X _⦋0⦌) (ht₀ : IsFinal X t₀) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let S := sliceBase X
    let hpL : IsCartesianFibration (L.map (targetEval X)) :=
      isCartesianFibration_ulift (isCartesianFibration_targetEval hX)
    let Z : MarkedSSetOver S := MarkedSSetOver.mk (MarkedSSet.natural _ hpL) (L.map (targetEval X))
    let hZ : MarkedSSet.markedAnodyne.rlp Z.hom := MarkedSSet.rlp_markedAnodyne_naturalHom hpL
    let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
    let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
    let d₀ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap (L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
    let d₁ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
    ∀ (s : S ⟶ Q_0.left) (hs : s ≫ Q_0.hom = 𝟙 S),
      let G_raw := pullback s d₀.left
      let P_G : G_raw _⦋0⦌ → Prop := fun y ↦
        let v : S _⦋0⦌ := (pullback.fst s d₀.left).app (op ⦋0⦌) y
        let q₀ : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
            (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
          SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y ≫ pullback.snd s d₀.left ≫ d₁.left) (𝟙 _)
            (by
              rw [Category.assoc, Category.assoc]
              have hW1 : d₁.left ≫ MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z = Q_1.hom := Over.w d₁
              have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
              rw [hW1, ← hW0, ← Category.assoc (pullback.snd s d₀.left), ← pullback.condition,
                Category.assoc, hs, Category.comp_id, Category.id_comp, SSet.yonedaEquiv_symm_comp,
                SSet.yonedaEquiv_symm_zero]))
        IsFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
          (vertexOfQ0Fiber Z hZ v q₀)
      let G : SSet.{u + 2} := componentSubcomplex G_raw P_G
      let p_G : G ⟶ S := (componentSubcomplex G_raw P_G).ι ≫ pullback.fst s d₀.left
      ∃ (s₀ : S ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X))
        (ev_G : G ⊗ (Δ[1] : SSet.{u + 2}) ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X))
        (K_t : S ⊗ (Δ[1] : SSet.{u + 2}) ⟶ S)
        (Θ : G ⊗ (Δ[2] : SSet.{u + 2}) ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X)),
        let W'_L : S _⦋0⦌ := (L.map (arrowEndpoint X 0)).app (op ⦋0⦌) (s₀.app (op ⦋0⦌) (ULift.up t₀))
        ∃ (Ψ : G ⟶ fixedTargetArrowFiber (SSet.const W'_L : (Δ[0] : SSet.{u + 2}) ⟶ S))
          (H_Ψ : G ⊗ (Δ[2] : SSet.{u + 2}) ⟶ S),
          -- `s₀` properties
          (s₀ ≫ L.map (targetEval X) = 𝟙 S) ∧
          (∀ e : (Δ[1] : SSet.{u + 2}) ⟶ S, IsCartesianEdge (L.map (targetEval X)) (e ≫ s₀)) ∧
          (∀ v : S _⦋0⦌,
            let q_s : (pullback Q_0.hom (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
              SSet.yonedaEquiv (pullback.lift (SSet.const v ≫ s) (𝟙 _)
                (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]))
            s₀.app (op ⦋0⦌) v =
              (pullback.fst Z.hom (MarkedSSet.sharp.map (SSet.const v))).hom.app (op ⦋0⦌)
                (vertexOfQ0Fiber Z hZ v q_s)) ∧
          -- `ev_G` properties
          (ev_G ≫ L.map (targetEval X) = fst G (Δ[1] : SSet.{u + 2}) ≫ p_G) ∧
          (SSet.ι₁ ≫ ev_G = p_G ≫ s₀) ∧
          (∀ v : S _⦋0⦌,
            let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
            let iFib : pullback p_G b ⟶ G := pullback.fst p_G b
            let qFib : pullback p_G b ⟶ pullback Q_1.hom b :=
              pullback.lift (iFib ≫ (componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left)
                (pullback.snd p_G b)
                (by
                  have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
                  rw [Category.assoc, Category.assoc, ← hW0, ← Category.assoc (pullback.snd s d₀.left),
                    ← pullback.condition, Category.assoc, hs, Category.comp_id, ← Category.assoc]
                  exact pullback.condition (f := p_G) (g := b))
            ((iFib ▷ (Δ[1] : SSet.{u + 2})) ≫ ev_G) =
              (β_ (pullback p_G b) (Δ[1] : SSet.{u + 2})).hom ≫
                ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ pullback p_G b) ≫
                MonoidalClosed.uncurry (qFib ≫
                  (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
                  (equivalenceCore _).ι) ≫
                (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom) ∧
          -- `K_t` properties
          (SSet.ι₀ ≫ K_t = 𝟙 S) ∧
          (SSet.ι₁ ≫ K_t = SSet.const (ULift.up t₀)) ∧
          -- `Θ` properties
          (Θ ≫ L.map (targetEval X) = (G ◁ stdSimplex.σ (0 : Fin 2)) ≫ (p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t) ∧
          ((G ◁ stdSimplex.δ (2 : Fin 3)) ≫ Θ = ev_G) ∧
          ((G ◁ stdSimplex.δ (0 : Fin 3)) ≫ Θ = (p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t ≫ s₀) ∧
          -- `Ψ` and `H_Ψ` properties
          (Ψ ≫ arrowTargetPullbackSource (SSet.const W'_L) = p_G) ∧
          ((G ◁ stdSimplex.δ (2 : Fin 3)) ≫ H_Ψ =
            (β_ G (Δ[1] : SSet.{u + 2})).hom ≫
              MonoidalClosed.uncurry (SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X)) ∧
          ((G ◁ stdSimplex.δ (0 : Fin 3)) ≫ H_Ψ =
            (β_ G (Δ[1] : SSet.{u + 2})).hom ≫
              MonoidalClosed.uncurry (Ψ ≫ pullback.fst (arrowEndpoint S 1) (SSet.const W'_L))) ∧
          ((G ◁ stdSimplex.δ (1 : Fin 3)) ≫ H_Ψ =
            (G ◁ stdSimplex.δ (1 : Fin 3)) ≫ Θ ≫ L.map (arrowEndpoint X 0)) := by
  intro L S hpL Z hZ Q_0 Q_1 d₀ d₁ s hs G_raw P_G G p_G
  have := hX.quasicategory_ambient
  have : S.Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : InnerFibration (L.map (targetEval X)) := hpL.innerFibration
  have : (L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X)).Quasicategory :=
    quasicategory_of_innerFibration (L.map (targetEval X))
  -- Step 1: Unpack `s` to a marked map `sM : sharp.obj S ⊗ flat.obj (L Δ[0]) ⟶ Z.left` and restrict to `s₀`.
  let sOver : Over.mk (𝟙 S) ⟶ Q_0 := Over.homMk s hs
  let sFam : MarkedSSet.diagramParameter ((MarkedSSet.sharpOver S).obj (Over.mk (𝟙 S)))
      (MarkedSSet.flat.obj (catInfinity.lift qcPoint.{u})) ⟶ Z :=
    (MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcPoint.{u}) (Over.mk (𝟙 S)) Z).symm sOver
  let pt0 : (catInfinity.lift qcPoint.{u}) _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 0)
  let inclPt : MarkedSSet.sharp.obj S ⟶
      MarkedSSet.sharp.obj S ⊗ MarkedSSet.flat.obj (catInfinity.lift qcPoint.{u}) :=
    ⟨lift (𝟙 S) (SSet.const pt0), fun {e} _ ↦ ⟨trivial, ⟨pt0, by rw [Category.assoc, lift_snd, SSet.comp_const]⟩⟩⟩
  let s₀M : MarkedSSet.sharp.obj S ⟶ Z.left := inclPt ≫ sFam.left
  let s₀ : S ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) := s₀M.hom
  have hs₀_proj : s₀ ≫ L.map (targetEval X) = 𝟙 S := by
    have hw : sFam.left.hom ≫ Z.hom.hom = fst S _ ≫ 𝟙 S := congrArg MarkedSSet.Hom.hom (Over.w sFam)
    dsimp only [s₀, s₀M, inclPt]
    change lift (𝟙 S) (SSet.const pt0) ≫ sFam.left.hom ≫ Z.hom.hom = 𝟙 S
    rw [hw, Category.comp_id, lift_fst]
  have hs₀_cart : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ S, IsCartesianEdge (L.map (targetEval X)) (e ≫ s₀) := by
    intro e
    exact s₀M.map_mem (e := e) trivial
  have hs₀_vert : ∀ v : S _⦋0⦌,
      let q_s : (pullback Q_0.hom (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (SSet.const v ≫ s) (𝟙 _)
          (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]))
      s₀.app (op ⦋0⦌) v =
        (pullback.fst Z.hom (MarkedSSet.sharp.map (SSet.const v))).hom.app (op ⦋0⦌)
          (vertexOfQ0Fiber Z hZ v q_s) := by
    intro v q_s
    let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
    have hFam := MarkedSSet.coefficientVertexCoreIso_family (catInfinity.lift qcPoint.{u}) Z hZ b
      (SSet.yonedaEquiv.symm q_s)
    have hAdjEq : (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe (Δ[0] : SSet.{u + 2}))
          Q_0).symm
          (MarkedSSet.coefficientPointProbeHomEquiv (Δ[0] : SSet.{u + 2}) _ (SSet.yonedaEquiv.symm q_s))) =
        (Over.homMk b (Category.comp_id b) : Over.mk (𝟙 (Δ[0] : SSet.{u + 2}) ≫ b) ⟶ Over.mk (𝟙 S)) ≫ sOver := by
      rw [(Over.mapPullbackAdj b).homEquiv_counit]
      apply Over.OverMorphism.ext
      change SSet.yonedaEquiv.symm q_s ≫ pullback.fst Q_0.hom b = b ≫ s
      dsimp only [q_s]; rw [Equiv.symm_apply_apply, pullback.lift_fst]
    change _ = (β_ (catInfinity.lift qcPoint.{u}) (Δ[0] : SSet.{u + 2})).hom ≫
      ((MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcPoint.{u}) _ Z).symm
        (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe (Δ[0] : SSet.{u + 2})) Q_0).symm
          (MarkedSSet.coefficientPointProbeHomEquiv (Δ[0] : SSet.{u + 2}) _ (SSet.yonedaEquiv.symm q_s)))).left.hom at hFam
    rw [hAdjEq, coefficientOverHomEquiv_symm_precomp] at hFam
    have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hFam (op ⦋0⦌))
      (⟨pt0, stdSimplex.obj₀Equiv.symm 0⟩ :
        ((catInfinity.lift qcPoint.{u}) ⊗ (Δ[0] : SSet.{u + 2})) _⦋0⦌)
    have hRhs : ((β_ (catInfinity.lift qcPoint.{u}) (Δ[0] : SSet.{u + 2})).hom ≫
        (MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map
          (Over.homMk b (Category.comp_id b) : Over.mk (𝟙 (Δ[0] : SSet.{u + 2}) ≫ b) ⟶ Over.mk (𝟙 S)))
          (𝟙 _) ≫ sFam).left.hom).app (op ⦋0⦌)
        (⟨pt0, stdSimplex.obj₀Equiv.symm 0⟩ :
          ((catInfinity.lift qcPoint.{u}) ⊗ (Δ[0] : SSet.{u + 2})) _⦋0⦌) =
        s₀.app (op ⦋0⦌) v := by
      change sFam.left.hom.app (op ⦋0⦌) (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0), pt0) =
        sFam.left.hom.app (op ⦋0⦌) (v, pt0)
      rw [show b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v from SSet.yonedaEquiv_const v]
    exact hRhs.symm.trans hApp.symm
  -- Step 2: Unpack `G ⟶ Q_1.left` to `ev_G : G ⊗ Δ[1] ⟶ L.obj (Fun(Δ¹, X))`.
  have hgQ1_w : ((componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left) ≫ Q_1.hom = p_G := by
    have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
    rw [Category.assoc, ← hW0, ← Category.assoc (pullback.snd s d₀.left), ← pullback.condition,
      Category.assoc, hs, Category.comp_id]
  let gQ1 : Over.mk p_G ⟶ Q_1 := Over.homMk ((componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left) hgQ1_w
  let gFam := (MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcArrow.{u}) (Over.mk p_G) Z).symm gQ1
  let ev_G : G ⊗ (Δ[1] : SSet.{u + 2}) ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) :=
    (G ◁ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫ gFam.left.hom
  have hevG_proj : ev_G ≫ L.map (targetEval X) = fst G (Δ[1] : SSet.{u + 2}) ≫ p_G := by
    have hw : gFam.left.hom ≫ Z.hom.hom = fst G _ ≫ p_G := congrArg MarkedSSet.Hom.hom (Over.w gFam)
    change ((G ◁ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫ gFam.left.hom) ≫ Z.hom.hom = _
    rw [Category.assoc, hw, whiskerLeft_fst_assoc]
  have hevG_ι₁ : SSet.ι₁ ≫ ev_G = p_G ≫ s₀ := by
    have hD0 : gQ1 ≫ d₀ = (Over.homMk p_G (Category.comp_id p_G) : Over.mk p_G ⟶ Over.mk (𝟙 S)) ≫ sOver := by
      apply Over.OverMorphism.ext
      change ((componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left) ≫ d₀.left = p_G ≫ s
      rw [Category.assoc, ← pullback.condition, Category.assoc]
    have hFamEq := congrArg (fun m ↦ m.left.hom)
      ((coefficientRestrictionMap_family (L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z gQ1).symm.trans
        ((congrArg (MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcPoint.{u}) (Over.mk p_G) Z).symm hD0).trans
          (coefficientOverHomEquiv_symm_precomp (catInfinity.lift qcPoint.{u})
            (Over.homMk p_G (Category.comp_id p_G) : Over.mk p_G ⟶ Over.mk (𝟙 S)) Z sOver)))
    change (G ◁ L.map (stdSimplex.δ (0 : Fin 2))) ≫ gFam.left.hom = (p_G ▷ _) ≫ sFam.left.hom at hFamEq
    have hι1 : SSet.ι₁ ≫ (G ◁ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) =
        lift (𝟙 G) (SSet.const pt0) ≫ (G ◁ L.map (stdSimplex.δ (0 : Fin 2))) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerLeft_fst, Category.assoc, whiskerLeft_fst, SSet.ι₁_fst, lift_fst]
      · simp only [SSet.ι₁, Category.assoc, lift_snd_assoc, whiskerLeft_snd]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply ULift.ext; apply stdSimplex.ext; intro j; rfl
    dsimp only [ev_G, s₀, s₀M, inclPt]
    rw [← Category.assoc, hι1, Category.assoc, hFamEq, ← Category.assoc]
    change (lift (𝟙 G) (SSet.const pt0) ≫ (p_G ▷ _)) ≫ sFam.left.hom =
      (p_G ≫ lift (𝟙 S) (SSet.const pt0)) ≫ sFam.left.hom
    congr 1
  have hevG_fib : ∀ v : S _⦋0⦌,
      let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
      let iFib : pullback p_G b ⟶ G := pullback.fst p_G b
      let qFib : pullback p_G b ⟶ pullback Q_1.hom b :=
        pullback.lift (iFib ≫ (componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left)
          (pullback.snd p_G b)
          (by
            have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
            rw [Category.assoc, Category.assoc, ← hW0, ← Category.assoc (pullback.snd s d₀.left),
              ← pullback.condition, Category.assoc, hs, Category.comp_id, ← Category.assoc]
            exact pullback.condition (f := p_G) (g := b))
      ((iFib ▷ (Δ[1] : SSet.{u + 2})) ≫ ev_G) =
        (β_ (pullback p_G b) (Δ[1] : SSet.{u + 2})).hom ≫
          ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ pullback p_G b) ≫
          MonoidalClosed.uncurry (qFib ≫
            (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
            (equivalenceCore _).ι) ≫
          (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom := by
    intro v b iFib qFib
    have hFam := MarkedSSet.coefficientVertexCoreIso_family (catInfinity.lift qcArrow.{u}) Z hZ b qFib
    have hAdjEq : (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe (pullback p_G b))
          Q_1).symm
          (MarkedSSet.coefficientPointProbeHomEquiv (pullback p_G b) _ qFib)) =
        (Over.homMk iFib (pullback.condition (f := p_G) (g := b)) :
          Over.mk (pullback.snd p_G b ≫ b) ⟶ Over.mk p_G) ≫ gQ1 := by
      rw [(Over.mapPullbackAdj b).homEquiv_counit]
      apply Over.OverMorphism.ext
      change qFib ≫ pullback.fst Q_1.hom b = iFib ≫ (componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left
      exact pullback.lift_fst _ _ _
    change _ = (β_ (catInfinity.lift qcArrow.{u}) (pullback p_G b)).hom ≫
      ((MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcArrow.{u}) _ Z).symm
        (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe (pullback p_G b)) Q_1).symm
          (MarkedSSet.coefficientPointProbeHomEquiv (pullback p_G b) _ qFib))).left.hom at hFam
    rw [hAdjEq, coefficientOverHomEquiv_symm_precomp] at hFam
    rw [hFam]
    change (iFib ▷ (Δ[1] : SSet.{u + 2})) ≫ (G ◁ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫ gFam.left.hom =
      (β_ (pullback p_G b) (Δ[1] : SSet.{u + 2})).hom ≫
        ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ pullback p_G b) ≫
        (β_ (catInfinity.lift qcArrow.{u}) (pullback p_G b)).hom ≫
        (iFib ▷ catInfinity.lift qcArrow.{u}) ≫ gFam.left.hom
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
  -- Step 3: Cone homotopy `K_t` and inner-anodyne 2-simplex lift `Θ : G ⊗ Δ[2] ⟶ L.obj (Fun(Δ¹, X))`.
  obtain ⟨K_t, hKt0, hKt1⟩ := exists_finalConeHomotopy hX ht₀
  let P := horn₂₁.isPushout.map (tensorLeft G)
  have hCommon : (G ◁ stdSimplex.δ (0 : Fin 2)) ≫ ev_G =
      (G ◁ stdSimplex.δ (1 : Fin 2)) ≫ ((p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t ≫ s₀) := by
    have h0 : G ◁ stdSimplex.δ (0 : Fin 2) = fst G (Δ[0] : SSet.{u + 2}) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp only [SSet.ι₁, Category.assoc, whiskerLeft_snd, lift_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    have h1 : G ◁ stdSimplex.δ (1 : Fin 2) = fst G (Δ[0] : SSet.{u + 2}) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · simp only [SSet.ι₀, Category.assoc, whiskerLeft_snd, lift_snd, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [h0, h1, Category.assoc, Category.assoc, hevG_ι₁, ← Category.assoc SSet.ι₀ (p_G ▷ _)]
    have hι0P : SSet.ι₀ ≫ (p_G ▷ (Δ[1] : SSet.{u + 2})) = p_G ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
    rw [hι0P, Category.assoc p_G, ← Category.assoc SSet.ι₀ K_t, hKt0, Category.id_comp]
  let H_Θ := P.desc ev_G ((p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t ≫ s₀) hCommon
  have hH2 : (G ◁ horn₂₁.ι₀₁) ≫ H_Θ = ev_G := P.inl_desc _ _ _
  have hH0 : (G ◁ horn₂₁.ι₁₂) ≫ H_Θ = (p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t ≫ s₀ := P.inr_desc _ _ _
  let b_Θ : G ⊗ (Δ[2] : SSet.{u + 2}) ⟶ S :=
    (G ◁ stdSimplex.σ (0 : Fin 2)) ≫ (p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t
  have hSq_Θ : CommSq H_Θ (G ◁ (horn.{u + 2} 2 1).ι) (L.map (targetEval X)) b_Θ := by
    constructor
    have hδ2 : horn₂₁.ι₀₁.{u + 2} ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := by simp
    have hδ0 : horn₂₁.ι₁₂.{u + 2} ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := by simp
    apply P.hom_ext
    · change (G ◁ horn₂₁.ι₀₁) ≫ H_Θ ≫ L.map (targetEval X) =
        (G ◁ horn₂₁.ι₀₁) ≫ (G ◁ (horn 2 1).ι) ≫ b_Θ
      rw [← Category.assoc, hH2, hevG_proj, ← Category.assoc (G ◁ horn₂₁.ι₀₁),
        ← MonoidalCategory.whiskerLeft_comp]
      dsimp only [b_Θ]
      rw [hδ2, ← Category.assoc (G ◁ stdSimplex.δ (2 : Fin 3)), ← MonoidalCategory.whiskerLeft_comp]
      have hComp0 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
          SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply stdSimplex.ext; intro j
        change (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)).toOrderHom (x.down.toOrderHom j) = 0
        generalize x.down.toOrderHom j = k; fin_cases k <;> rfl
      rw [hComp0]
      have hL : (G ◁ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ (p_G ▷ (Δ[1] : SSet.{u + 2})) =
          fst G (Δ[1] : SSet.{u + 2}) ≫ p_G ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
      rw [← Category.assoc (G ◁ _), hL, Category.assoc, Category.assoc, hKt0, Category.comp_id]
    · change (G ◁ horn₂₁.ι₁₂) ≫ H_Θ ≫ L.map (targetEval X) =
        (G ◁ horn₂₁.ι₁₂) ≫ (G ◁ (horn 2 1).ι) ≫ b_Θ
      rw [← Category.assoc, hH0, Category.assoc, Category.assoc, hs₀_proj, Category.comp_id,
        ← Category.assoc (G ◁ horn₂₁.ι₁₂), ← MonoidalCategory.whiskerLeft_comp]
      dsimp only [b_Θ]
      rw [hδ0, ← Category.assoc (G ◁ stdSimplex.δ (0 : Fin 3)), ← MonoidalCategory.whiskerLeft_comp]
      have hCompId : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 2}) := by
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = _
        have hEq : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by decide
        rw [← stdSimplex.map_comp, hEq, CategoryTheory.Functor.map_id]
      rw [hCompId, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hi_Θ : innerAnodyneExtensions (G ◁ (horn.{u + 2} 2 1).ι) :=
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).whiskerLeft G
  have hInnerL : InnerFibration (L.map (targetEval X)) := hpL.innerFibration
  obtain ⟨lΘ⟩ := ((hi_Θ (L.map (targetEval X)) (mem_innerFibrations _)).sq_hasLift hSq_Θ).exists_lift
  let Θ : G ⊗ (Δ[2] : SSet.{u + 2}) ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) := lΘ.l
  have hΘ_proj : Θ ≫ L.map (targetEval X) = b_Θ := lΘ.fac_right
  have hΘ_2 : (G ◁ stdSimplex.δ (2 : Fin 3)) ≫ Θ = ev_G := by
    have hδ2 : horn₂₁.ι₀₁.{u + 2} ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := by simp
    rw [← hδ2, MonoidalCategory.whiskerLeft_comp, Category.assoc, lΘ.fac_left, hH2]
  have hΘ_0 : (G ◁ stdSimplex.δ (0 : Fin 3)) ≫ Θ = (p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t ≫ s₀ := by
    have hδ0 : horn₂₁.ι₁₂.{u + 2} ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := by simp
    rw [← hδ0, MonoidalCategory.whiskerLeft_comp, Category.assoc, lΘ.fac_left, hH0]
  -- Step 4: Construct `E_G0`, `Φ_02`, prove `IsIso (homMk e_EG0)` pointwise, and build `Ψ` and `H_Ψ`.
  let W'_L : S _⦋0⦌ := (L.map (arrowEndpoint X 0)).app (op ⦋0⦌) (s₀.app (op ⦋0⦌) (ULift.up t₀))
  let E_G0 : G ⊗ (Δ[1] : SSet.{u + 2}) ⟶ S :=
    (β_ G (Δ[1] : SSet.{u + 2})).hom ≫ MonoidalClosed.uncurry (SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X)
  let Φ_02 : G ⊗ (Δ[1] : SSet.{u + 2}) ⟶ S :=
    (G ◁ stdSimplex.δ (1 : Fin 3)) ≫ Θ ≫ L.map (arrowEndpoint X 0)
  let p'_G : G ⟶ S := SSet.ι₀ ≫ ev_G ≫ L.map (arrowEndpoint X 0)
  have hEG0_0 : SSet.ι₀ ≫ E_G0 = p'_G := by
    dsimp only [E_G0, p'_G]
    rw [← Category.assoc]
    have h : (SSet.ι₀ ≫ (β_ G (Δ[1] : SSet.{u + 2})).hom) ≫
        uncurry (SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X) =
        (SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X) ≫ arrowEndpoint S 0 := by
      change _ = _ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) S
      rw [comp_evalAtVertex]; congr 1
    rw [h, Category.assoc, Category.assoc, uliftArrowToS_comp_arrowEndpoint]
  have hEG0_1 : SSet.ι₁ ≫ E_G0 = p_G := by
    dsimp only [E_G0]
    rw [← Category.assoc]
    have h : (SSet.ι₁ ≫ (β_ G (Δ[1] : SSet.{u + 2})).hom) ≫
        uncurry (SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X) =
        (SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X) ≫ arrowEndpoint S 1 := by
      change _ = _ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) S
      rw [comp_evalAtVertex]; congr 1
    rw [h, Category.assoc, Category.assoc, uliftArrowToS_comp_arrowEndpoint]
    change SSet.ι₀ ≫ ev_G ≫ L.map (targetEval X) = p_G
    rw [hevG_proj, SSet.ι₀_fst_assoc]
  have hΦ02_0 : SSet.ι₀ ≫ Φ_02 = p'_G := by
    dsimp only [Φ_02, p'_G]
    have h0 : SSet.ι₀ ≫ (G ◁ stdSimplex.δ (1 : Fin 3)) = SSet.ι₀ ≫ (G ◁ stdSimplex.δ (2 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · simp only [SSet.ι₀, Category.assoc, lift_snd_assoc, whiskerLeft_snd]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply stdSimplex.ext; intro j; rfl
    rw [← Category.assoc, h0, Category.assoc SSet.ι₀, ← Category.assoc (G ◁ stdSimplex.δ (2 : Fin 3)), hΘ_2]
  have hΦ02_1 : SSet.ι₁ ≫ Φ_02 = SSet.const W'_L := by
    dsimp only [Φ_02, W'_L]
    have h1 : SSet.ι₁ ≫ (G ◁ stdSimplex.δ (1 : Fin 3)) = SSet.ι₁ ≫ (G ◁ stdSimplex.δ (0 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp only [SSet.ι₁, Category.assoc, lift_snd_assoc, whiskerLeft_snd]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply stdSimplex.ext; intro j; rfl
    rw [← Category.assoc, h1, Category.assoc SSet.ι₁, ← Category.assoc (G ◁ stdSimplex.δ (0 : Fin 3)), hΘ_0]
    have hι1P : SSet.ι₁ ≫ (p_G ▷ (Δ[1] : SSet.{u + 2})) = p_G ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
    calc (SSet.ι₁ ≫ p_G ▷ (Δ[1] : SSet.{u + 2}) ≫ K_t ≫ s₀) ≫ L.map (arrowEndpoint X 0)
      _ = ((SSet.ι₁ ≫ p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t ≫ s₀) ≫ L.map (arrowEndpoint X 0) := by
          simp only [Category.assoc]
      _ = ((p_G ≫ SSet.ι₁) ≫ K_t ≫ s₀) ≫ L.map (arrowEndpoint X 0) :=
          congrArg (fun k ↦ (k ≫ K_t ≫ s₀) ≫ L.map (arrowEndpoint X 0)) hι1P
      _ = p_G ≫ ((SSet.ι₁ ≫ K_t) ≫ s₀) ≫ L.map (arrowEndpoint X 0) := by simp only [Category.assoc]
      _ = p_G ≫ (SSet.const (ULift.up t₀) ≫ s₀) ≫ L.map (arrowEndpoint X 0) :=
          congrArg (fun k ↦ p_G ≫ (k ≫ s₀) ≫ L.map (arrowEndpoint X 0)) hKt1
      _ = SSet.const W'_L := by
          rw [SSet.const_comp, SSet.const_comp, SSet.comp_const]
  -- Every vertex `g : G _⦋0⦌` sends `E_G0` to an equivalence in `S`, by `P_G` + `isFinal_fixedTargetArrowFiber_iff_isIso`.
  have hEG0_ptIso (g : G _⦋0⦌) :
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const g) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ E_G0)))) := by
    let v : S _⦋0⦌ := p_G.app (op ⦋0⦌) g
    let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
    have hg_mem : P_G ((componentSubcomplex G_raw P_G).ι.app (op ⦋0⦌) g) := by
      have hv0 := (mem_componentSubcomplex_iff.1 g.2) 0
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by decide
      rw [hid, op_id, G_raw.map_id] at hv0; exact hv0
    -- Identify `(coefficientPointPullback b Z).left.obj` with `fixedTargetArrowFiber b` via `uliftArrowIso X`.
    have hArrComm : (uliftArrowIso X).hom ≫ arrowEndpoint S 1 = Z.hom.hom ≫ 𝟙 S := by
      change uliftArrowToS X ≫ arrowEndpoint S 1 = L.map (targetEval X) ≫ 𝟙 S
      rw [uliftArrowToS_comp_arrowEndpoint, Category.comp_id]
    have hArrCommInv : (uliftArrowIso X).inv ≫ Z.hom.hom = arrowEndpoint S 1 ≫ 𝟙 S := by
      rw [Iso.inv_comp_eq, Category.comp_id, hArrComm, Category.comp_id]
    let ePull : pullback Z.hom.hom b ≅ fixedTargetArrowFiber b :=
      { hom := pullback.map Z.hom.hom b (arrowEndpoint S 1) b (uliftArrowIso X).hom (𝟙 _) (𝟙 _) hArrComm (by simp)
        inv := pullback.map (arrowEndpoint S 1) b Z.hom.hom b (uliftArrowIso X).inv (𝟙 _) (𝟙 _) hArrCommInv.symm (by simp)
        hom_inv_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
              Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
              Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
    let eZFib : (MarkedSSet.coefficientPointPullback b Z).left.obj ≅ fixedTargetArrowFiber b :=
      ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map MarkedSSet.forget).isoPullback ≪≫ ePull
    have : (MarkedSSet.coefficientPointPullback b Z).left.obj.Quasicategory :=
      MarkedSSet.quasicategory_marked_overPoint _ (MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ hZ)
    have : (fixedTargetArrowFiber b).Quasicategory := quasicategory_of_iso eZFib.symm
    let q₀ : (pullback Q_0.hom b) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift
        (SSet.yonedaEquiv.symm ((componentSubcomplex G_raw P_G).ι.app (op ⦋0⦌) g) ≫
          pullback.snd s d₀.left ≫ d₁.left) (𝟙 _)
        (by
          rw [Category.assoc, Category.assoc]
          have hW1 : d₁.left ≫ Q_0.hom = Q_1.hom := Over.w d₁
          have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
          rw [hW1, ← hW0, ← Category.assoc (pullback.snd s d₀.left), ← pullback.condition,
            Category.assoc, hs, Category.comp_id, Category.id_comp, SSet.yonedaEquiv_symm_comp,
            SSet.yonedaEquiv_symm_zero]; rfl))
    have hFinV : IsFinal (MarkedSSet.coefficientPointPullback b Z).left.obj (vertexOfQ0Fiber Z hZ v q₀) := hg_mem
    let aFib : (fixedTargetArrowFiber b) _⦋0⦌ := eZFib.hom.app (op ⦋0⦌) (vertexOfQ0Fiber Z hZ v q₀)
    have hFinFib : IsFinal (fixedTargetArrowFiber b) aFib :=
      (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso eZFib.hom) _).1 hFinV
    have hIsoFib : IsIso (homMk (Edge.mk' (fixedTargetArrowSimplex aFib))) :=
      (isFinal_fixedTargetArrowFiber_iff_isIso aFib).1 hFinFib
    -- Show `fixedTargetArrowSimplex aFib = SSet.yonedaEquiv (lift (SSet.const g) (𝟙 Δ[1]) ≫ E_G0)`!
    have hSimpEq : fixedTargetArrowSimplex aFib =
        SSet.yonedaEquiv (lift (SSet.const g) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ E_G0) := by
      -- First compare `aFib` projected to `(ihom Δ[1]).obj S` with `(SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X)(g)`.
      have hArrEq : (pullback.fst (arrowEndpoint S 1) b).app (op ⦋0⦌) aFib =
          (SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X).app (op ⦋0⦌) g := by
        have hFst : eZFib.hom ≫ pullback.fst (arrowEndpoint S 1) b =
            (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom ≫ uliftArrowToS X := by
          dsimp only [eZFib, ePull]
          rw [Iso.trans_hom, Category.assoc, pullback.lift_fst]
          have h1 : (((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map
              MarkedSSet.forget).isoPullback.hom ≫ pullback.fst Z.hom.hom b) =
              (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom :=
            ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map
              MarkedSSet.forget).isoPullback_hom_fst
          rw [← Category.assoc, h1]; rfl
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hFst (op ⦋0⦌)) (vertexOfQ0Fiber Z hZ v q₀)
        refine h1.trans (congrArg ((uliftArrowToS X).app (op ⦋0⦌)) ?_)
        -- Compare `(pullback.fst Z.hom (sharp.map b)).hom (vertexOfQ0Fiber Z hZ v q₀)` with `(SSet.ι₀ ≫ ev_G) g`
        -- using `MarkedSSet.coefficientVertexCoreIso_family` and `coefficientRestrictionMap_family` at `δ 1`!
        have hFam0 := MarkedSSet.coefficientVertexCoreIso_family (catInfinity.lift qcPoint.{u}) Z hZ b
          (SSet.yonedaEquiv.symm q₀)
        have hAdj0 : (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe (Δ[0] : SSet.{u + 2}))
              Q_0).symm
              (MarkedSSet.coefficientPointProbeHomEquiv (Δ[0] : SSet.{u + 2}) _ (SSet.yonedaEquiv.symm q₀))) =
            (Over.homMk (SSet.const g) (by rw [SSet.const_comp]; rfl) :
              Over.mk (𝟙 (Δ[0] : SSet.{u + 2}) ≫ b) ⟶ Over.mk p_G) ≫ gQ1 ≫ d₁ := by
          rw [(Over.mapPullbackAdj b).homEquiv_counit]
          apply Over.OverMorphism.ext
          change SSet.yonedaEquiv.symm q₀ ≫ pullback.fst Q_0.hom b =
            SSet.const g ≫ ((componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left) ≫ d₁.left
          dsimp only [q₀]; rw [Equiv.symm_apply_apply, pullback.lift_fst,
            SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, SSet.const_comp]; rfl
        change _ = (β_ (catInfinity.lift qcPoint.{u}) (Δ[0] : SSet.{u + 2})).hom ≫
          ((MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcPoint.{u}) _ Z).symm
            (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe (Δ[0] : SSet.{u + 2})) Q_0).symm
              (MarkedSSet.coefficientPointProbeHomEquiv (Δ[0] : SSet.{u + 2}) _ (SSet.yonedaEquiv.symm q₀)))).left.hom at hFam0
        rw [hAdj0, ← Category.assoc, coefficientOverHomEquiv_symm_precomp, Category.assoc,
          coefficientRestrictionMap_family] at hFam0
        have hApp0 := ConcreteCategory.congr_hom (NatTrans.congr_app hFam0 (op ⦋0⦌))
          (⟨pt0, stdSimplex.obj₀Equiv.symm 0⟩ :
            ((catInfinity.lift qcPoint.{u}) ⊗ (Δ[0] : SSet.{u + 2})) _⦋0⦌)
        refine hApp0.trans ?_
        have hLhs0 : ((β_ (catInfinity.lift qcPoint.{u}) (Δ[0] : SSet.{u + 2})).hom ≫
            (MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map
              (Over.homMk (SSet.const g) (by rw [SSet.const_comp]; rfl) :
                Over.mk (𝟙 (Δ[0] : SSet.{u + 2}) ≫ b) ⟶ Over.mk p_G)) (𝟙 _) ≫
              MarkedSSet.diagramParameterMap (𝟙 _)
                (MarkedSSet.flat.map (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1))) ≫
              gFam).left.hom).app (op ⦋0⦌)
            (⟨pt0, stdSimplex.obj₀Equiv.symm 0⟩ :
              ((catInfinity.lift qcPoint.{u}) ⊗ (Δ[0] : SSet.{u + 2})) _⦋0⦌) =
            gFam.left.hom.app (op ⦋0⦌) (g, (L.map (stdSimplex.δ (1 : Fin 2))).app (op ⦋0⦌) pt0) := by
          change gFam.left.hom.app (op ⦋0⦌)
            ((SSet.const g : (Δ[0] : SSet.{u + 2}) ⟶ G).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0),
              (L.map (stdSimplex.δ (1 : Fin 2))).app (op ⦋0⦌) pt0) = _
          rw [show (SSet.const g : (Δ[0] : SSet.{u + 2}) ⟶ G).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = g from
            SSet.yonedaEquiv_const g]
        refine hLhs0.trans ?_
        change gFam.left.hom.app (op ⦋0⦌) (g, (L.map (stdSimplex.δ (1 : Fin 2))).app (op ⦋0⦌) pt0) =
          gFam.left.hom.app (op ⦋0⦌) (g, (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        congr 2
      dsimp only [fixedTargetArrowSimplex, E_G0]
      congr 1
      have hY : SSet.yonedaEquiv.symm aFib ≫ pullback.fst (arrowEndpoint S 1) b =
          SSet.const g ≫ SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X := by
        rw [SSet.yonedaEquiv_symm_comp, hArrEq, SSet.const_comp, SSet.yonedaEquiv_symm_zero]
      rw [hY, uncurry_natural_left, ← Category.assoc, ← Category.assoc (lift (SSet.const g) _)]
      congr 1
    exact isIso_homMk_of_edge_eq (Edge.mk' (fixedTargetArrowSimplex aFib)) _ hSimpEq hIsoFib
  -- Build the edges in `(ihom G).obj S` and apply `PointwiseIsomorphisms.isIso_homMk_iff`.
  let Q := (ihom G).obj S
  have : Q.Quasicategory := inferInstance
  let v_p' : Q _⦋0⦌ := (functorSimplicialSetVertexEquiv G S).symm p'_G
  let v_p : Q _⦋0⦌ := (functorSimplicialSetVertexEquiv G S).symm p_G
  let v_W' : Q _⦋0⦌ := (functorSimplicialSetVertexEquiv G S).symm (SSet.const W'_L)
  have hEndpoint (H : G ⊗ (Δ[1] : SSet.{u + 2}) ⟶ S) (i : Fin 2) :
      Q.δ i (SSet.yonedaEquiv (curry H)) =
        (functorSimplicialSetVertexEquiv G S).symm
          (lift (𝟙 G) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ H) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functionSpaceVertexEquiv_eq_yoneda_curry_fst]
    have hδ : stdSimplex.δ.{u + 2} i = SSet.const (stdSimplex.obj₀Equiv.symm i.rev) := by
      fin_cases i
      · exact stdSimplex.δ_zero_eq_const
      · exact stdSimplex.δ_one_eq_const
    apply congrArg SSet.yonedaEquiv
    rw [hδ, ← curry_natural_left, ← Category.assoc]
    apply congrArg curry
    apply congrArg (· ≫ H)
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  let e_EG0 : Edge v_p' v_p :=
    Edge.mk (SSet.yonedaEquiv (curry E_G0))
      ((hEndpoint E_G0 1).trans (congrArg (functorSimplicialSetVertexEquiv G S).symm hEG0_0))
      ((hEndpoint E_G0 0).trans (congrArg (functorSimplicialSetVertexEquiv G S).symm hEG0_1))
  let e_Φ02 : Edge v_p' v_W' :=
    Edge.mk (SSet.yonedaEquiv (curry Φ_02))
      ((hEndpoint Φ_02 1).trans (congrArg (functorSimplicialSetVertexEquiv G S).symm hΦ02_0))
      ((hEndpoint Φ_02 0).trans (congrArg (functorSimplicialSetVertexEquiv G S).symm hΦ02_1))
  have hIso_EG0 : IsIso (homMk e_EG0) := by
    have hIsoMk' : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (curry E_G0)))) := by
      rw [PointwiseIsomorphisms.isIso_homMk_iff]
      intro g
      have hEv : curry E_G0 ≫ PointwiseIsomorphisms.evaluation G S g =
          lift (SSet.const g) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ E_G0 := by
        dsimp only [PointwiseIsomorphisms.evaluation]
        rw [comp_lift_assoc, Category.comp_id, SSet.comp_const,
          show lift (SSet.const g) (curry E_G0) = lift (SSet.const g) (𝟙 _) ≫ (G ◁ curry E_G0) by
            rw [CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp],
          Category.assoc, whiskerLeft_curry_ihom_ev_app]
      have hedge : ((Edge.mk' (SSet.yonedaEquiv (curry E_G0))).map
          (PointwiseIsomorphisms.evaluation G S g)).edge =
          SSet.yonedaEquiv (lift (SSet.const g) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ E_G0) := by
        rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hEv]
      exact isIso_homMk_of_edge_eq
        (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const g) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ E_G0)))
        ((Edge.mk' (SSet.yonedaEquiv (curry E_G0))).map (PointwiseIsomorphisms.evaluation G S g))
        hedge.symm (hEG0_ptIso g)
    exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (curry E_G0))) e_EG0 rfl hIsoMk'
  obtain ⟨e_Ψ, he_Ψ⟩ := exists_edge_of_homotopyCategory_hom (inv (homMk e_EG0) ≫ homMk e_Φ02)
  have hCompEq : homMk e_EG0 ≫ homMk e_Ψ = homMk e_Φ02 := by
    rw [he_Ψ, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  obtain ⟨cΨ⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hCompEq
  let H_Ψ : G ⊗ (Δ[2] : SSet.{u + 2}) ⟶ S := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm cΨ.simplex)
  let Ψ_cyl : G ⊗ (Δ[1] : SSet.{u + 2}) ⟶ S := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e_Ψ.edge)
  have hΨ_cyl0 : SSet.ι₀ ≫ Ψ_cyl = p_G := by
    have h := (functorSimplicialSetVertexEquiv G S).symm.injective
      ((hEndpoint Ψ_cyl 1).symm.trans (by
        have hY : curry Ψ_cyl = SSet.yonedaEquiv.symm e_Ψ.edge := curry_uncurry _
        rw [hY, Equiv.apply_symm_apply]; exact e_Ψ.src_eq))
    exact h
  have hΨ_cyl1 : SSet.ι₁ ≫ Ψ_cyl = SSet.const W'_L := by
    have h := (functorSimplicialSetVertexEquiv G S).symm.injective
      ((hEndpoint Ψ_cyl 0).symm.trans (by
        have hY : curry Ψ_cyl = SSet.yonedaEquiv.symm e_Ψ.edge := curry_uncurry _
        rw [hY, Equiv.apply_symm_apply]; exact e_Ψ.tgt_eq))
    exact h
  let Ψ_arr : G ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj S := curry ((β_ (Δ[1] : SSet.{u + 2}) G).hom ≫ Ψ_cyl)
  have hΨ_arr0 : Ψ_arr ≫ arrowEndpoint S 0 = p_G := by
    change Ψ_arr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) S = p_G
    rw [comp_evalAtVertex]; dsimp only [Ψ_arr]; rw [uncurry_curry, ← Category.assoc]
    have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 G) ≫
        (β_ (Δ[1] : SSet.{u + 2}) G).hom = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    rw [h, hΨ_cyl0]
  have hΨ_arr1 : Ψ_arr ≫ arrowEndpoint S 1 = SSet.const W'_L := by
    change Ψ_arr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) S = SSet.const W'_L
    rw [comp_evalAtVertex]; dsimp only [Ψ_arr]; rw [uncurry_curry, ← Category.assoc]
    have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 G) ≫
        (β_ (Δ[1] : SSet.{u + 2}) G).hom = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    rw [h, hΨ_cyl1]
  let Ψ : G ⟶ fixedTargetArrowFiber (SSet.const W'_L : (Δ[0] : SSet.{u + 2}) ⟶ S) :=
    pullback.lift Ψ_arr (stdSimplex.isTerminalObj₀.from G) (by rw [hΨ_arr1, SSet.comp_const])
  have hH_face (k : Fin 3) :
      (G ◁ stdSimplex.δ k) ≫ H_Ψ =
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (Q.δ k cΨ.simplex)) := by
    dsimp only [H_Ψ]
    rw [← uncurry_natural_left]
    congr 1
  refine ⟨s₀, ev_G, K_t, Θ, Ψ, H_Ψ, hs₀_proj, hs₀_cart, hs₀_vert, hevG_proj, hevG_ι₁, hevG_fib,
    hKt0, hKt1, hΘ_proj, hΘ_2, hΘ_0, ?_, ?_, ?_, ?_⟩
  · dsimp only [Ψ, arrowTargetPullbackSource]; rw [pullback.lift_fst_assoc, hΨ_arr0]
  · rw [hH_face 2, cΨ.d₂]; exact uncurry_curry E_G0
  · rw [hH_face 0, cΨ.d₀]
    dsimp only [Ψ, Ψ_arr, Ψ_cyl]
    rw [pullback.lift_fst, uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  · rw [hH_face 1, cΨ.d₁]; exact uncurry_curry Φ_02

end PartBStep2aConstruction

end

end HigherToposTheory.EtaleSliceFullFaithfulness