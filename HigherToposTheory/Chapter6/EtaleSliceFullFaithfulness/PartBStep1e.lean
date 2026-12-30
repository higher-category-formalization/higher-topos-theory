module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep1d

open CategoryTheory BraidedCategory CartesianMonoidalCategory EnrichedCategory Limits
  HomotopicalAlgebra MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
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

/-! ### Section 5e: Generic right-fibration component transport and L-poset decomposition -/

section GenericRightFibrationHelpers

set_option maxHeartbeats 600000 in
/-- If `f : A ⟶ B` over `S` is a `RightFibrationPointwiseEquivalence` between right fibrations
over a quasicategory `S`, `PA` is backward-closed on `A`, `PB` is invariant under fiber edges of
`B`, and `PA a ↔ PB (f a)` for all `a`, then `PB` is backward-closed on `B` and
`componentSubcomplexMap f` is a `RightFibrationPointwiseEquivalence` over `S`. -/
private theorem componentSubcomplexMap_of_rightFibrationPointwiseEquivalence
    {A B S : SSet.{v}} [S.Quasicategory] {pA : A ⟶ S} {pB : B ⟶ S}
    (hpA : rightFibrations pA) (hpB : rightFibrations pB)
    (f : A ⟶ B) (hf : f ≫ pB = pA)
    (hfPW : RightFibrationPointwiseEquivalence (Over.homMk f hf : Over.mk pA ⟶ Over.mk pB))
    {PA : A _⦋0⦌ → Prop} {PB : B _⦋0⦌ → Prop}
    (hBackA : ∀ {x y : A _⦋0⦌}, Edge x y → PA y → PA x)
    (hFibB : ∀ {v : S _⦋0⦌} {x y : (pullback pB (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)) _⦋0⦌},
      Edge x y → (PB ((pullback.fst pB (SSet.const v)).app (op ⦋0⦌) x) ↔
        PB ((pullback.fst pB (SSet.const v)).app (op ⦋0⦌) y)))
    (hEquiv : ∀ a : A _⦋0⦌, PA a ↔ PB (f.app (op ⦋0⦌) a)) :
    (∀ {x y : B _⦋0⦌}, Edge x y → PB y → PB x) ∧
    rightFibrations ((componentSubcomplex A PA).ι ≫ pA) ∧
    rightFibrations ((componentSubcomplex B PB).ι ≫ pB) ∧
    RightFibrationPointwiseEquivalence
      (Over.homMk (componentSubcomplexMap f (fun a ha ↦ (hEquiv a).1 ha))
        (by
          change componentSubcomplexMap f _ ≫ (componentSubcomplex B PB).ι ≫ pB =
            (componentSubcomplex A PA).ι ≫ pA
          rw [← Category.assoc, componentSubcomplexMap_ι, Category.assoc, hf]) :
        Over.mk ((componentSubcomplex A PA).ι ≫ pA) ⟶
          Over.mk ((componentSubcomplex B PB).ι ≫ pB)) := by
  have hIA : InnerFibration pA := (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hpA)
  have hIB : InnerFibration pB := (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hpB)
  have : A.Quasicategory := quasicategory_of_innerFibration pA
  have : B.Quasicategory := quasicategory_of_innerFibration pB
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have hCatf : categoricalEquivalences f :=
    ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence
      (Over.homMk f hf : Over.mk pA ⟶ Over.mk pB) hpA hpB).1 hfPW).categoricalEquivalences
  have hHoEq : (mapHomotopyCategory f).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hCatf
  have hBackB : ∀ {b₁ b₂ : B _⦋0⦌}, Edge b₁ b₂ → PB b₂ → PB b₁ := by
    intro b₁ b₂ e hb₂
    have liftFib (b : B _⦋0⦌) : ∃ a : A _⦋0⦌, pA.app (op ⦋0⦌) a = pB.app (op ⦋0⦌) b ∧
        (PB (f.app (op ⦋0⦌) a) ↔ PB b) ∧
        Nonempty (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) a) ≅ SSet.HomotopyCategory.mk b) := by
      let v := pB.app (op ⦋0⦌) b
      have : (pullback pA (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)).KanComplex :=
        kanComplex_pullback_of_rightFibrations pA hpA _
      have : (pullback pB (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)).KanComplex :=
        kanComplex_pullback_of_rightFibrations pB hpB _
      let fV := vertexFiberMap pA pB f hf (SSet.const v)
      have hHI : HasSimplicialHomotopyInverse fV := hfPW (SSet.const v)
      obtain ⟨g, _, ⟨H₂⟩⟩ := hHI
      let bF : (pullback pB (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (SSet.const b) (𝟙 _) (by rw [SSet.const_comp, Category.id_comp]))
      let aF : (pullback pA (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)) _⦋0⦌ := g.app (op ⦋0⦌) bF
      let a : A _⦋0⦌ := (pullback.fst pA (SSet.const v)).app (op ⦋0⦌) aF
      have haProj : pA.app (op ⦋0⦌) a = v := by
        have hC := ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := pA) (g := SSet.const v)) (op ⦋0⦌)) aF
        exact hC.trans (SSet.yonedaEquiv_const v)
      let eB : (Δ[1] : SSet.{v}) ⟶ pullback pB (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S) :=
        lift (SSet.const bF) (𝟙 _) ≫ H₂.h
      have he0 : stdSimplex.δ (1 : Fin 2) ≫ eB = SSet.yonedaEquiv.symm (fV.app (op ⦋0⦌) aF) := by
        dsimp only [eB]
        have h0 : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const bF) (𝟙 _) = SSet.const bF ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.ι₀, SSet.comp_const]
          · simp [SSet.ι₀]; apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            apply ULift.ext; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
        rw [← Category.assoc, h0, Category.assoc, H₂.h₀, ← Category.assoc, SSet.const_comp,
          SSet.const_comp, SSet.yonedaEquiv_symm_zero]
      have he1 : stdSimplex.δ (0 : Fin 2) ≫ eB = SSet.yonedaEquiv.symm bF := by
        dsimp only [eB]
        have h1 : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const bF) (𝟙 _) = SSet.const bF ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.ι₁, SSet.comp_const]
          · simp [SSet.ι₁]; apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            apply ULift.ext; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
        rw [← Category.assoc, h1, Category.assoc, H₂.h₁, Category.comp_id, SSet.yonedaEquiv_symm_zero]
      let k : Edge (fV.app (op ⦋0⦌) aF) bF :=
        ⟨SSet.yonedaEquiv eB,
          (delta_yonedaEquiv_local 1 eB).trans ((congrArg SSet.yonedaEquiv he0).trans (Equiv.apply_symm_apply _ _)),
          (delta_yonedaEquiv_local 0 eB).trans ((congrArg SSet.yonedaEquiv he1).trans (Equiv.apply_symm_apply _ _))⟩
      have hFst1 : (pullback.fst pB (SSet.const v)).app (op ⦋0⦌) (fV.app (op ⦋0⦌) aF) =
          f.app (op ⦋0⦌) a :=
        ConcreteCategory.congr_hom (NatTrans.congr_app
          (show fV ≫ pullback.fst pB (SSet.const v) = pullback.fst pA (SSet.const v) ≫ f from
            pullback.lift_fst _ _ _) (op ⦋0⦌)) aF
      have hFst2 : (pullback.fst pB (SSet.const v)).app (op ⦋0⦌) bF = b := by
        dsimp only [bF]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
      have hPB_iff : PB (f.app (op ⦋0⦌) a) ↔ PB b := by
        rw [← hFst1, ← hFst2]; exact hFibB k
      have hIsoB : Nonempty (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) a) ≅
          SSet.HomotopyCategory.mk b) := by
        have h := nonempty_iso_of_map_edge (pullback.fst pB (SSet.const v)) k
        have hCong : ∀ {x₁ x₂ y₁ y₂ : B _⦋0⦌}, x₁ = y₁ → x₂ = y₂ →
            Nonempty (SSet.HomotopyCategory.mk y₁ ≅ SSet.HomotopyCategory.mk y₂) →
            Nonempty (SSet.HomotopyCategory.mk x₁ ≅ SSet.HomotopyCategory.mk x₂) := by
          rintro _ _ _ _ rfl rfl h; exact h
        exact hCong hFst1.symm hFst2.symm h
      exact ⟨a, haProj, hPB_iff, hIsoB⟩
    obtain ⟨a₁, -, hPB1, ⟨iso₁⟩⟩ := liftFib b₁
    obtain ⟨a₂, -, hPB2, ⟨iso₂⟩⟩ := liftFib b₂
    have ha₂ : PA a₂ := (hEquiv a₂).2 (hPB2.2 hb₂)
    let uB : (mapHomotopyCategory f).obj (SSet.HomotopyCategory.mk a₁) ⟶
        (mapHomotopyCategory f).obj (SSet.HomotopyCategory.mk a₂) :=
      iso₁.hom ≫ homMk e ≫ iso₂.inv
    obtain ⟨uA, -⟩ := (mapHomotopyCategory f).map_surjective uB
    obtain ⟨eA, -⟩ := exists_homMk_eq uA
    have ha₁ : PA a₁ := hBackA eA ha₂
    exact hPB1.1 ((hEquiv a₁).1 ha₁)
  have hRF_A : rightFibrations ((componentSubcomplex A PA).ι ≫ pA) :=
    (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_componentSubcomplex ((isRightFibration_iff_rightFibrations _).2 hpA) hBackA)
  have hRF_B : rightFibrations ((componentSubcomplex B PB).ι ≫ pB) :=
    (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_componentSubcomplex ((isRightFibration_iff_rightFibrations _).2 hpB) hBackB)
  refine ⟨hBackB, hRF_A, hRF_B, ?_⟩
  intro b
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  rw [SSet.yonedaEquiv_symm_zero]
  let eA := componentSubcomplexFiberIso pA PA v
  let eB := componentSubcomplexFiberIso pB PB v
  let fV := vertexFiberMap pA pB f hf (SSet.const v)
  let PA_v (x : (pullback pA (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)) _⦋0⦌) : Prop :=
    PA ((pullback.fst pA (SSet.const v)).app (op ⦋0⦌) x)
  let PB_v (y : (pullback pB (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)) _⦋0⦌) : Prop :=
    PB ((pullback.fst pB (SSet.const v)).app (op ⦋0⦌) y)
  have hEqV (x : (pullback pA (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)) _⦋0⦌) :
      PA_v x ↔ PB_v (fV.app (op ⦋0⦌) x) := by
    dsimp only [PA_v, PB_v]
    have h1 : (pullback.fst pB (SSet.const v)).app (op ⦋0⦌) (fV.app (op ⦋0⦌) x) =
        f.app (op ⦋0⦌) ((pullback.fst pA (SSet.const v)).app (op ⦋0⦌) x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (show fV ≫ pullback.fst pB (SSet.const v) = pullback.fst pA (SSet.const v) ≫ f from
          pullback.lift_fst _ _ _) (op ⦋0⦌)) x
    rw [h1]; exact hEquiv _
  have : (pullback pA (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)).KanComplex :=
    kanComplex_pullback_of_rightFibrations pA hpA _
  have : (pullback pB (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)).KanComplex :=
    kanComplex_pullback_of_rightFibrations pB hpB _
  have hHI_comp := hasSimplicialHomotopyInverse_componentSubcomplexMap
    (show HasSimplicialHomotopyInverse fV from hfPW (SSet.const v))
    (fun {x y} e ↦ hFibB e) hEqV
  let f' := componentSubcomplexMap f (fun a ha ↦ (hEquiv a).1 ha)
  have hf'_w : f' ≫ (componentSubcomplex B PB).ι ≫ pB = (componentSubcomplex A PA).ι ≫ pA := by
    rw [← Category.assoc, componentSubcomplexMap_ι, Category.assoc, hf]
  have hSq : vertexFiberMap ((componentSubcomplex A PA).ι ≫ pA) ((componentSubcomplex B PB).ι ≫ pB)
      f' hf'_w (SSet.const v) ≫ eB.hom = eA.hom ≫ componentSubcomplexMap fV (fun x hx ↦ (hEqV x).1 hx) := by
    apply (cancel_mono (componentSubcomplex _ PB_v).ι).1
    apply pullback.hom_ext
    · have hB1 : eB.hom ≫ (componentSubcomplex _ PB_v).ι ≫ pullback.fst pB (SSet.const v) =
          pullback.fst ((componentSubcomplex B PB).ι ≫ pB) (SSet.const v) ≫ (componentSubcomplex B PB).ι := by
        dsimp only [eB, componentSubcomplexFiberIso, PB_v]
        rw [← componentSubcomplexMap_ι (pullback.fst pB (SSet.const v)) (fun _ hx ↦ hx),
          ← Category.assoc, Iso.symm_hom, IsPullback.isoPullback_inv_fst]
      have hA1 : eA.hom ≫ (componentSubcomplex _ PA_v).ι ≫ pullback.fst pA (SSet.const v) =
          pullback.fst ((componentSubcomplex A PA).ι ≫ pA) (SSet.const v) ≫ (componentSubcomplex A PA).ι := by
        dsimp only [eA, componentSubcomplexFiberIso, PA_v]
        rw [← componentSubcomplexMap_ι (pullback.fst pA (SSet.const v)) (fun _ hx ↦ hx),
          ← Category.assoc, Iso.symm_hom, IsPullback.isoPullback_inv_fst]
      simp only [Category.assoc]
      rw [hB1, componentSubcomplexMap_ι_assoc]
      have hFstV : fV ≫ pullback.fst pB (SSet.const v) = pullback.fst pA (SSet.const v) ≫ f :=
        pullback.lift_fst _ _ _
      rw [hFstV, ← Category.assoc (componentSubcomplex _ PA_v).ι, ← Category.assoc eA.hom,
        hA1, Category.assoc, ← componentSubcomplexMap_ι f _]
      have hFstL : vertexFiberMap ((componentSubcomplex A PA).ι ≫ pA) ((componentSubcomplex B PB).ι ≫ pB)
          f' hf'_w (SSet.const v) ≫ pullback.fst ((componentSubcomplex B PB).ι ≫ pB) (SSet.const v) =
          pullback.fst ((componentSubcomplex A PA).ι ≫ pA) (SSet.const v) ≫ f' :=
        pullback.lift_fst _ _ _
      rw [← Category.assoc, hFstL, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have : (pullback ((componentSubcomplex A PA).ι ≫ pA) (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hRF_A _
  have : (pullback ((componentSubcomplex B PB).ι ≫ pB) (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hRF_B _
  have : (componentSubcomplex (pullback pA (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)) PA_v : SSet.{v}).KanComplex :=
    kanComplex_of_iso eA.symm
  have : (componentSubcomplex (pullback pB (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)) PB_v : SSet.{v}).KanComplex :=
    kanComplex_of_iso eB.symm
  change HasSimplicialHomotopyInverse
    (vertexFiberMap ((componentSubcomplex A PA).ι ≫ pA) ((componentSubcomplex B PB).ι ≫ pB)
      f' hf'_w (SSet.const v))
  exact hasSimplicialHomotopyInverse_of_iso_square _ _ eA.inv eB.inv (by
    rw [Iso.comp_inv_eq, Category.assoc, hSq, Iso.inv_hom_id_assoc]) hHI_comp

/-- Strict fiber of a pullback `pullback f g` over `v : S _⦋0⦌` when `f : A ⟶ C` and `g : B ⟶ C`
lie over `S`. -/
private def fiberPullbackIso {S A B C : SSet.{v}} {pA : A ⟶ S} {pB : B ⟶ S} {pC : C ⟶ S}
    (f : A ⟶ C) (g : B ⟶ C) (hf : f ≫ pC = pA) (hg : g ≫ pC = pB) (v : S _⦋0⦌) :
    pullback (pullback.fst f g ≫ pA) (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S) ≅
      pullback (vertexFiberMap pA pC f hf (SSet.const v))
        (vertexFiberMap pB pC g hg (SSet.const v)) := by
  let b := (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)
  let fV := vertexFiberMap pA pC f hf b
  let gV := vertexFiberMap pB pC g hg b
  let homA : pullback (pullback.fst f g ≫ pA) b ⟶ pullback pA b :=
    pullback.lift (pullback.fst _ b ≫ pullback.fst f g) (pullback.snd _ b)
      (by rw [Category.assoc]; exact pullback.condition)
  let homB : pullback (pullback.fst f g ≫ pA) b ⟶ pullback pB b :=
    pullback.lift (pullback.fst _ b ≫ pullback.snd f g) (pullback.snd _ b)
      (by
        rw [Category.assoc, ← hg, ← Category.assoc (pullback.snd f g), ← pullback.condition (f := f) (g := g),
          Category.assoc, hf]
        exact pullback.condition)
  have hHomCond : homA ≫ fV = homB ≫ gV := by
    apply pullback.hom_ext
    · have h1 : fV ≫ pullback.fst pC b = pullback.fst pA b ≫ f := pullback.lift_fst _ _ _
      have h2 : gV ≫ pullback.fst pC b = pullback.fst pB b ≫ g := pullback.lift_fst _ _ _
      have hA1 : homA ≫ pullback.fst pA b = pullback.fst _ b ≫ pullback.fst f g := pullback.lift_fst _ _ _
      have hB1 : homB ≫ pullback.fst pB b = pullback.fst _ b ≫ pullback.snd f g := pullback.lift_fst _ _ _
      calc (homA ≫ fV) ≫ pullback.fst pC b
        _ = (homA ≫ pullback.fst pA b) ≫ f := by rw [Category.assoc, h1, ← Category.assoc]
        _ = pullback.fst _ b ≫ pullback.fst f g ≫ f := by rw [hA1, Category.assoc]
        _ = pullback.fst _ b ≫ pullback.snd f g ≫ g := congrArg (pullback.fst _ b ≫ ·) pullback.condition
        _ = (homB ≫ pullback.fst pB b) ≫ g := by rw [← Category.assoc, hB1]
        _ = (homB ≫ gV) ≫ pullback.fst pC b := by rw [Category.assoc, ← h2, ← Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let homMap : pullback (pullback.fst f g ≫ pA) b ⟶ pullback fV gV :=
    pullback.lift homA homB hHomCond
  let invAB : pullback fV gV ⟶ pullback f g :=
    pullback.lift (pullback.fst fV gV ≫ pullback.fst pA b)
      (pullback.snd fV gV ≫ pullback.fst pB b)
      (by
        have hc := congrArg (· ≫ pullback.fst pC b) (pullback.condition (f := fV) (g := gV))
        have h1 : fV ≫ pullback.fst pC b = pullback.fst pA b ≫ f := pullback.lift_fst _ _ _
        have h2 : gV ≫ pullback.fst pC b = pullback.fst pB b ≫ g := pullback.lift_fst _ _ _
        rw [Category.assoc, h1, Category.assoc, h2] at hc
        simpa only [Category.assoc] using hc)
  have hInvCond : invAB ≫ pullback.fst f g ≫ pA = (pullback.fst fV gV ≫ pullback.snd pA b) ≫ b := by
    have hAB1 : invAB ≫ pullback.fst f g = pullback.fst fV gV ≫ pullback.fst pA b := pullback.lift_fst _ _ _
    rw [← Category.assoc, hAB1, Category.assoc, pullback.condition, ← Category.assoc]
  let invMap : pullback fV gV ⟶ pullback (pullback.fst f g ≫ pA) b :=
    pullback.lift invAB (pullback.fst fV gV ≫ pullback.snd pA b) hInvCond
  have hHomFst : homMap ≫ pullback.fst fV gV = homA := pullback.lift_fst _ _ _
  have hHomSnd : homMap ≫ pullback.snd fV gV = homB := pullback.lift_snd _ _ _
  have hInvFst : invMap ≫ pullback.fst (pullback.fst f g ≫ pA) b = invAB := pullback.lift_fst _ _ _
  have hAFst : homA ≫ pullback.fst pA b = pullback.fst _ b ≫ pullback.fst f g := pullback.lift_fst _ _ _
  have hBFst : homB ≫ pullback.fst pB b = pullback.fst _ b ≫ pullback.snd f g := pullback.lift_fst _ _ _
  have hABFst : invAB ≫ pullback.fst f g = pullback.fst fV gV ≫ pullback.fst pA b := pullback.lift_fst _ _ _
  have hABSnd : invAB ≫ pullback.snd f g = pullback.snd fV gV ≫ pullback.fst pB b := pullback.lift_snd _ _ _
  refine {
    hom := homMap, inv := invMap,
    hom_inv_id := by
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · calc ((homMap ≫ invMap) ≫ pullback.fst (pullback.fst f g ≫ pA) b) ≫ pullback.fst f g
            _ = homMap ≫ (invMap ≫ pullback.fst (pullback.fst f g ≫ pA) b) ≫ pullback.fst f g := by
                simp only [Category.assoc]
            _ = (homMap ≫ pullback.fst fV gV) ≫ pullback.fst pA b := by
                rw [hInvFst, hABFst, ← Category.assoc]
            _ = pullback.fst (pullback.fst f g ≫ pA) b ≫ pullback.fst f g := by rw [hHomFst, hAFst]
            _ = (𝟙 _ ≫ pullback.fst (pullback.fst f g ≫ pA) b) ≫ pullback.fst f g := by rw [Category.id_comp]
        · calc ((homMap ≫ invMap) ≫ pullback.fst (pullback.fst f g ≫ pA) b) ≫ pullback.snd f g
            _ = homMap ≫ (invMap ≫ pullback.fst (pullback.fst f g ≫ pA) b) ≫ pullback.snd f g := by
                simp only [Category.assoc]
            _ = (homMap ≫ pullback.snd fV gV) ≫ pullback.fst pB b := by
                rw [hInvFst, hABSnd, ← Category.assoc]
            _ = pullback.fst (pullback.fst f g ≫ pA) b ≫ pullback.snd f g := by rw [hHomSnd, hBFst]
            _ = (𝟙 _ ≫ pullback.fst (pullback.fst f g ≫ pA) b) ≫ pullback.snd f g := by rw [Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    inv_hom_id := by
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · calc ((invMap ≫ homMap) ≫ pullback.fst fV gV) ≫ pullback.fst pA b
            _ = invMap ≫ (homMap ≫ pullback.fst fV gV) ≫ pullback.fst pA b := by
                simp only [Category.assoc]
            _ = (invMap ≫ pullback.fst (pullback.fst f g ≫ pA) b) ≫ pullback.fst f g := by
                rw [hHomFst, hAFst, ← Category.assoc]
            _ = pullback.fst fV gV ≫ pullback.fst pA b := by rw [hInvFst, hABFst]
            _ = (𝟙 _ ≫ pullback.fst fV gV) ≫ pullback.fst pA b := by rw [Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · apply pullback.hom_ext
        · calc ((invMap ≫ homMap) ≫ pullback.snd fV gV) ≫ pullback.fst pB b
            _ = invMap ≫ (homMap ≫ pullback.snd fV gV) ≫ pullback.fst pB b := by
                simp only [Category.assoc]
            _ = (invMap ≫ pullback.fst (pullback.fst f g ≫ pA) b) ≫ pullback.snd f g := by
                rw [hHomSnd, hBFst, ← Category.assoc]
            _ = pullback.snd fV gV ≫ pullback.fst pB b := by rw [hInvFst, hABSnd]
            _ = (𝟙 _ ≫ pullback.snd fV gV) ≫ pullback.fst pB b := by rw [Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }

/-- On any vertex fiber over `S`, a right fibration `g : B ⟶ C` over `S` restricts to a Kan
fibration `B_v ⟶ C_v`. -/
private theorem fibration_vertexFiberMap_of_rightFibrations {S B C : SSet.{v}}
    {pB : B ⟶ S} {pC : C ⟶ S} (hpC : rightFibrations pC)
    (g : B ⟶ C) (hg : g ≫ pC = pB) (hRFg : rightFibrations g)
    (v : S _⦋0⦌) :
    Fibration (vertexFiberMap pB pC g hg (SSet.const v)) := by
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : (pullback pC (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)).KanComplex :=
    kanComplex_pullback_of_rightFibrations pC hpC _
  let bv := (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)
  have hPb : IsPullback (pullback.fst pB bv) (vertexFiberMap pB pC g hg bv) g (pullback.fst pC bv) := by
    refine ⟨⟨(pullback.lift_fst _ _ _).symm⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦
      pullback.lift c.fst (c.snd ≫ pullback.snd pC bv) (by
        rw [← hg, ← Category.assoc, c.condition, Category.assoc, pullback.condition, Category.assoc]))
      (fun c ↦ pullback.lift_fst _ _ _)
      (fun c ↦ by apply pullback.hom_ext
                  · have hVF : vertexFiberMap pB pC g hg bv ≫ pullback.fst pC bv =
                        pullback.fst pB bv ≫ g := pullback.lift_fst _ _ _
                    rw [Category.assoc, hVF, ← Category.assoc, pullback.lift_fst, c.condition]
                  · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
      (fun c m hm1 hm2 ↦ by apply pullback.hom_ext
                            · rw [pullback.lift_fst]; exact hm1
                            · exact stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
  have hRF_fib : rightFibrations (vertexFiberMap pB pC g hg bv) :=
    rightFibrations.of_isPullback hPb hRFg
  exact fibration_of_rightFibrations_of_kanComplex _ hRF_fib

/-- A map of cospans of right fibrations over `S` whose legs are pointwise equivalences and whose
right legs are right fibrations induces a `RightFibrationPointwiseEquivalence` on pullbacks. -/
private theorem rightFibrationPointwiseEquivalence_pullbackCospan
    {S A B C A' B' C' : SSet.{v}}
    {pA : A ⟶ S} {pB : B ⟶ S} {pC : C ⟶ S}
    {pA' : A' ⟶ S} {pB' : B' ⟶ S} {pC' : C' ⟶ S}
    (hpA : rightFibrations pA) (hpB : rightFibrations pB) (hpC : rightFibrations pC)
    (hpA' : rightFibrations pA') (hpB' : rightFibrations pB') (hpC' : rightFibrations pC')
    (f : A ⟶ C) (g : B ⟶ C) (hf : f ≫ pC = pA) (hg : g ≫ pC = pB) (hRFg : rightFibrations g)
    (f' : A' ⟶ C') (g' : B' ⟶ C') (hf' : f' ≫ pC' = pA') (hg' : g' ≫ pC' = pB') (hRFg' : rightFibrations g')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (haP : a ≫ pA' = pA) (hbP : b ≫ pB' = pB) (hcP : c ≫ pC' = pC)
    (hfa : a ≫ f' = f ≫ c) (hgb : b ≫ g' = g ≫ c)
    (hA : RightFibrationPointwiseEquivalence (Over.homMk a haP : Over.mk pA ⟶ Over.mk pA'))
    (hB : RightFibrationPointwiseEquivalence (Over.homMk b hbP : Over.mk pB ⟶ Over.mk pB'))
    (hC : RightFibrationPointwiseEquivalence (Over.homMk c hcP : Over.mk pC ⟶ Over.mk pC')) :
    RightFibrationPointwiseEquivalence
      (Over.homMk (pullback.map f g f' g' a b c hfa.symm hgb.symm)
        (by
          change pullback.map f g f' g' a b c hfa.symm hgb.symm ≫ pullback.fst f' g' ≫ pA' =
            pullback.fst f g ≫ pA
          rw [← Category.assoc, pullback.lift_fst, Category.assoc, haP]) :
        Over.mk (pullback.fst f g ≫ pA) ⟶ Over.mk (pullback.fst f' g' ≫ pA')) := by
  intro pt
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective pt
  rw [SSet.yonedaEquiv_symm_zero]
  let bv : (Δ[0] : SSet.{v}) ⟶ S := SSet.const v
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : (pullback pA bv).KanComplex := kanComplex_pullback_of_rightFibrations pA hpA bv
  have : (pullback pB bv).KanComplex := kanComplex_pullback_of_rightFibrations pB hpB bv
  have : (pullback pC bv).KanComplex := kanComplex_pullback_of_rightFibrations pC hpC bv
  have : (pullback pA' bv).KanComplex := kanComplex_pullback_of_rightFibrations pA' hpA' bv
  have : (pullback pB' bv).KanComplex := kanComplex_pullback_of_rightFibrations pB' hpB' bv
  have : (pullback pC' bv).KanComplex := kanComplex_pullback_of_rightFibrations pC' hpC' bv
  have : Fibration (vertexFiberMap pB pC g hg bv) :=
    fibration_vertexFiberMap_of_rightFibrations hpC g hg hRFg v
  have : Fibration (vertexFiberMap pB' pC' g' hg' bv) :=
    fibration_vertexFiberMap_of_rightFibrations hpC' g' hg' hRFg' v
  have haV : vertexFiberMap pA pA' a haP bv ≫ vertexFiberMap pA' pC' f' hf' bv =
      vertexFiberMap pA pC f hf bv ≫ vertexFiberMap pC pC' c hcP bv := by
    apply pullback.hom_ext
    · simp only [Category.assoc, vertexFiberMap, pullback.lift_fst, pullback.lift_fst_assoc, hfa]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hbV : vertexFiberMap pB pB' b hbP bv ≫ vertexFiberMap pB' pC' g' hg' bv =
      vertexFiberMap pB pC g hg bv ≫ vertexFiberMap pC pC' c hcP bv := by
    apply pullback.hom_ext
    · simp only [Category.assoc, vertexFiberMap, pullback.lift_fst, pullback.lift_fst_assoc, hgb]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hCosp := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (p := vertexFiberMap pB pC g hg bv) (p' := vertexFiberMap pB' pC' g' hg' bv)
    (t := vertexFiberMap pA pC f hf bv) (t' := vertexFiberMap pA' pC' f' hf' bv)
    (vertexFiberMap pA pA' a haP bv) (vertexFiberMap pB pB' b hbP bv) (vertexFiberMap pC pC' c hcP bv)
    haV hbV (hA bv) (hB bv) (hC bv)
  let i1 := fiberPullbackIso f g hf hg v ≪≫ pullbackSymmetry _ _
  let i2 := fiberPullbackIso f' g' hf' hg' v ≪≫ pullbackSymmetry _ _
  have hMapW : pullback.map f g f' g' a b c hfa.symm hgb.symm ≫ pullback.fst f' g' ≫ pA' =
      pullback.fst f g ≫ pA := by
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, haP]
  have hSq : vertexFiberMap (pullback.fst f g ≫ pA) (pullback.fst f' g' ≫ pA')
      (pullback.map f g f' g' a b c hfa.symm hgb.symm) hMapW bv ≫ i2.hom =
      i1.hom ≫ pullback.map _ _ _ _
        (vertexFiberMap pB pB' b hbP bv) (vertexFiberMap pA pA' a haP bv)
        (vertexFiberMap pC pC' c hcP bv) hbV.symm haV.symm := by
    have hi1_fst : i1.hom ≫ pullback.fst _ _ ≫ pullback.fst pB bv =
        pullback.fst (pullback.fst f g ≫ pA) bv ≫ pullback.snd f g := by
      dsimp only [i1, fiberPullbackIso]
      rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst_assoc,
        pullback.lift_snd_assoc, pullback.lift_fst]
    have hi1_snd : i1.hom ≫ pullback.snd _ _ ≫ pullback.fst pA bv =
        pullback.fst (pullback.fst f g ≫ pA) bv ≫ pullback.fst f g := by
      dsimp only [i1, fiberPullbackIso]
      rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd_assoc,
        pullback.lift_fst_assoc, pullback.lift_fst]
    have hi2_fst : i2.hom ≫ pullback.fst _ _ ≫ pullback.fst pB' bv =
        pullback.fst (pullback.fst f' g' ≫ pA') bv ≫ pullback.snd f' g' := by
      dsimp only [i2, fiberPullbackIso]
      rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst_assoc,
        pullback.lift_snd_assoc, pullback.lift_fst]
    have hi2_snd : i2.hom ≫ pullback.snd _ _ ≫ pullback.fst pA' bv =
        pullback.fst (pullback.fst f' g' ≫ pA') bv ≫ pullback.fst f' g' := by
      dsimp only [i2, fiberPullbackIso]
      rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd_assoc,
        pullback.lift_fst_assoc, pullback.lift_fst]
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · have h1 : vertexFiberMap (pullback.fst f g ≫ pA) (pullback.fst f' g' ≫ pA')
            (pullback.map f g f' g' a b c hfa.symm hgb.symm) hMapW bv ≫
            pullback.fst (pullback.fst f' g' ≫ pA') bv =
            pullback.fst (pullback.fst f g ≫ pA) bv ≫ pullback.map f g f' g' a b c hfa.symm hgb.symm :=
          pullback.lift_fst _ _ _
        have h2 : pullback.map f g f' g' a b c hfa.symm hgb.symm ≫ pullback.snd f' g' =
            pullback.snd f g ≫ b := pullback.lift_snd _ _ _
        have h3 : pullback.map _ _ _ _ (vertexFiberMap pB pB' b hbP bv) (vertexFiberMap pA pA' a haP bv)
            (vertexFiberMap pC pC' c hcP bv) hbV.symm haV.symm ≫ pullback.fst _ _ =
            pullback.fst _ _ ≫ vertexFiberMap pB pB' b hbP bv := pullback.lift_fst _ _ _
        have h4 : vertexFiberMap pB pB' b hbP bv ≫ pullback.fst pB' bv =
            pullback.fst pB bv ≫ b := pullback.lift_fst _ _ _
        calc (vertexFiberMap (pullback.fst f g ≫ pA) (pullback.fst f' g' ≫ pA')
              (pullback.map f g f' g' a b c hfa.symm hgb.symm) hMapW bv ≫ i2.hom) ≫
              pullback.fst _ _ ≫ pullback.fst pB' bv
          _ = vertexFiberMap (pullback.fst f g ≫ pA) (pullback.fst f' g' ≫ pA')
              (pullback.map f g f' g' a b c hfa.symm hgb.symm) hMapW bv ≫
              (i2.hom ≫ pullback.fst _ _ ≫ pullback.fst pB' bv) := by simp only [Category.assoc]
          _ = (vertexFiberMap (pullback.fst f g ≫ pA) (pullback.fst f' g' ≫ pA')
              (pullback.map f g f' g' a b c hfa.symm hgb.symm) hMapW bv ≫
              pullback.fst (pullback.fst f' g' ≫ pA') bv) ≫ pullback.snd f' g' := by
              rw [hi2_fst, Category.assoc]
          _ = pullback.fst (pullback.fst f g ≫ pA) bv ≫ pullback.snd f g ≫ b := by
              rw [h1, Category.assoc, h2]
          _ = (i1.hom ≫ pullback.fst _ _ ≫ pullback.fst pB bv) ≫ b := by
              rw [← Category.assoc, ← hi1_fst]
          _ = (i1.hom ≫ pullback.map _ _ _ _ (vertexFiberMap pB pB' b hbP bv) (vertexFiberMap pA pA' a haP bv)
              (vertexFiberMap pC pC' c hcP bv) hbV.symm haV.symm) ≫
              pullback.fst _ _ ≫ pullback.fst pB' bv := by
              rw [Category.assoc, Category.assoc]
              have hStep : pullback.map (vertexFiberMap pB pC g hg bv) (vertexFiberMap pA pC f hf bv)
                  (vertexFiberMap pB' pC' g' hg' bv) (vertexFiberMap pA' pC' f' hf' bv)
                  (vertexFiberMap pB pB' b hbP bv) (vertexFiberMap pA pA' a haP bv)
                  (vertexFiberMap pC pC' c hcP bv) hbV.symm haV.symm ≫
                  pullback.fst _ _ ≫ pullback.fst pB' bv =
                  pullback.fst _ _ ≫ pullback.fst pB bv ≫ b := by
                rw [← Category.assoc, h3, Category.assoc, h4]
              exact congrArg (i1.hom ≫ ·) hStep.symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply pullback.hom_ext
      · have h1 : vertexFiberMap (pullback.fst f g ≫ pA) (pullback.fst f' g' ≫ pA')
            (pullback.map f g f' g' a b c hfa.symm hgb.symm) hMapW bv ≫
            pullback.fst (pullback.fst f' g' ≫ pA') bv =
            pullback.fst (pullback.fst f g ≫ pA) bv ≫ pullback.map f g f' g' a b c hfa.symm hgb.symm :=
          pullback.lift_fst _ _ _
        have h2 : pullback.map f g f' g' a b c hfa.symm hgb.symm ≫ pullback.fst f' g' =
            pullback.fst f g ≫ a := pullback.lift_fst _ _ _
        have h3 : pullback.map _ _ _ _ (vertexFiberMap pB pB' b hbP bv) (vertexFiberMap pA pA' a haP bv)
            (vertexFiberMap pC pC' c hcP bv) hbV.symm haV.symm ≫ pullback.snd _ _ =
            pullback.snd _ _ ≫ vertexFiberMap pA pA' a haP bv := pullback.lift_snd _ _ _
        have h4 : vertexFiberMap pA pA' a haP bv ≫ pullback.fst pA' bv =
            pullback.fst pA bv ≫ a := pullback.lift_fst _ _ _
        calc (vertexFiberMap (pullback.fst f g ≫ pA) (pullback.fst f' g' ≫ pA')
              (pullback.map f g f' g' a b c hfa.symm hgb.symm) hMapW bv ≫ i2.hom) ≫
              pullback.snd _ _ ≫ pullback.fst pA' bv
          _ = vertexFiberMap (pullback.fst f g ≫ pA) (pullback.fst f' g' ≫ pA')
              (pullback.map f g f' g' a b c hfa.symm hgb.symm) hMapW bv ≫
              (i2.hom ≫ pullback.snd _ _ ≫ pullback.fst pA' bv) := by simp only [Category.assoc]
          _ = (vertexFiberMap (pullback.fst f g ≫ pA) (pullback.fst f' g' ≫ pA')
              (pullback.map f g f' g' a b c hfa.symm hgb.symm) hMapW bv ≫
              pullback.fst (pullback.fst f' g' ≫ pA') bv) ≫ pullback.fst f' g' := by
              rw [hi2_snd, Category.assoc]
          _ = pullback.fst (pullback.fst f g ≫ pA) bv ≫ pullback.fst f g ≫ a := by
              rw [h1, Category.assoc, h2]
          _ = (i1.hom ≫ pullback.snd _ _ ≫ pullback.fst pA bv) ≫ a := by
              rw [← Category.assoc, ← hi1_snd]
          _ = (i1.hom ≫ pullback.map _ _ _ _ (vertexFiberMap pB pB' b hbP bv) (vertexFiberMap pA pA' a haP bv)
              (vertexFiberMap pC pC' c hcP bv) hbV.symm haV.symm) ≫
              pullback.snd _ _ ≫ pullback.fst pA' bv := by
              rw [Category.assoc, Category.assoc]
              have hStep : pullback.map (vertexFiberMap pB pC g hg bv) (vertexFiberMap pA pC f hf bv)
                  (vertexFiberMap pB' pC' g' hg' bv) (vertexFiberMap pA' pC' f' hf' bv)
                  (vertexFiberMap pB pB' b hbP bv) (vertexFiberMap pA pA' a haP bv)
                  (vertexFiberMap pC pC' c hcP bv) hbV.symm haV.symm ≫
                  pullback.snd _ _ ≫ pullback.fst pA' bv =
                  pullback.snd _ _ ≫ pullback.fst pA bv ≫ a := by
                rw [← Category.assoc, h3, Category.assoc, h4]
              exact congrArg (i1.hom ≫ ·) hStep.symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hRF1 : rightFibrations (pullback.fst f g ≫ pA) :=
    rightFibrations.comp_mem _ _
      (rightFibrations.of_isPullback (IsPullback.of_hasPullback f g).flip hRFg) hpA
  have hRF2 : rightFibrations (pullback.fst f' g' ≫ pA') :=
    rightFibrations.comp_mem _ _
      (rightFibrations.of_isPullback (IsPullback.of_hasPullback f' g').flip hRFg') hpA'
  have : (pullback (pullback.fst f g ≫ pA) bv).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hRF1 bv
  have : (pullback (pullback.fst f' g' ≫ pA') bv).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hRF2 bv
  have : (pullback (vertexFiberMap pB pC g hg bv) (vertexFiberMap pA pC f hf bv)).KanComplex :=
    kanComplex_of_iso i1.symm
  have : (pullback (vertexFiberMap pB' pC' g' hg' bv) (vertexFiberMap pA' pC' f' hf' bv)).KanComplex :=
    kanComplex_of_iso i2.symm
  change HasSimplicialHomotopyInverse
    (vertexFiberMap (pullback.fst f g ≫ pA) (pullback.fst f' g' ≫ pA')
      (pullback.map f g f' g' a b c hfa.symm hgb.symm) _ bv)
  exact hasSimplicialHomotopyInverse_of_iso_square _ _ i1.inv i2.inv
    (by rw [Iso.comp_inv_eq, Category.assoc, hSq, Iso.inv_hom_id_assoc]) hCosp

set_option maxHeartbeats 1000000 in
/-- Decomposition of `partAE_L_raw hX U U' δ_U` as `pullback u_SU r_D0_S` over `sliceBase X`. -/
private theorem exists_partB_lPosetIso {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    let S := sliceBase X
    let χCat := sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι
    let p : S ⟶ (largeCatInfinity.{u}).op :=
      (SSet.opFunctorCompOpFunctorIso.app S).inv ≫ SSet.opFunctor.map χCat
    let pAmb : S ⟶ ambientOppositeCatInfinity.{u + 1} := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let δ₀ : qcPoint.{u}.1 ⟶ qcArrow.{u}.1 := stdSimplex.δ (0 : Fin 2)
    let q_U : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      edgePosetDiagram (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1)
    let q_D : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} := edgePosetDiagram δ₀
    let r_UX : simplicialOvercategory q_U ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject (partAX_qc hX))) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2))
        (edgePosetDiagram_δ_one (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1))
    let r_U0 : simplicialOvercategory q_U ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2))
        (edgePosetDiagram_δ_zero (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1))
    let r_D0 : simplicialOvercategory q_D ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero δ₀)
    let r_D1 : simplicialOvercategory q_D ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u})) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) (edgePosetDiagram_δ_one δ₀)
    let S_U := pullback r_UX (sliceOverXOp hX)
    let P_0_amb := pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb
    let P_D := pullback (simplicialOvercategoryProjection q_D) pAmb
    let u_SU : S_U ⟶ P_0_amb :=
      pullback.lift (pullback.fst r_UX (sliceOverXOp hX) ≫ r_U0)
        (pullback.snd r_UX (sliceOverXOp hX))
        (by
          rw [Category.assoc, simplicialOvercategoryRestrict_projection,
            ← simplicialOvercategoryRestrict_projection (stdSimplex.δ (1 : Fin 2))
              (edgePosetDiagram_δ_one (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1)),
            ← Category.assoc, pullback.condition, Category.assoc]
          exact congrArg (pullback.snd r_UX (sliceOverXOp hX) ≫ ·) (sliceOverXOp_projection hX))
    let r_D0_S : P_D ⟶ P_0_amb :=
      pullback.lift (pullback.fst _ _ ≫ r_D0) (pullback.snd _ _)
        (by rw [Category.assoc, simplicialOvercategoryRestrict_projection, pullback.condition])
    ∃ eL : partAE_L_raw hX U U' δ_U ≅ pullback u_SU r_D0_S,
      eL.hom ≫ pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX) =
        pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ∧
      eL.hom ≫ pullback.snd u_SU r_D0_S ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb =
        pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ∧
      eL.hom ≫ pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫ r_D1 =
        pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫ partAres1_L hX U U' δ_U := by
  intro S χCat p pAmb δ₀ q_U q_D r_UX r_U0 r_D0 r_D1 S_U P_0_amb P_D u_SU r_D0_S
  have hpAmb_eq : sliceOverXOp hX ≫ simplicialOvercategoryProjection _ = pAmb :=
    sliceOverXOp_projection hX
  let eU_congr : simplicialOvercategory (lPosetInclU.{u + 2} ≫ partAQL hX U U' δ_U) ≅
      simplicialOvercategory q_U :=
    eqToIso (congrArg simplicialOvercategory (partAQL_comp_lPosetInclU hX U U' δ_U))
  let eD_congr : simplicialOvercategory (lPosetInclD.{u + 2} ≫ partAQL hX U U' δ_U) ≅
      simplicialOvercategory q_D :=
    eqToIso (congrArg simplicialOvercategory (partAQL_comp_lPosetInclD hX U U' δ_U))
  have hProjCong : ∀ {K : SSet.{u + 2}} {a b : K ⟶ ambientOppositeCatInfinity.{u + 1}} (h : a = b),
      (eqToIso (congrArg simplicialOvercategory h)).hom ≫ simplicialOvercategoryProjection b =
        simplicialOvercategoryProjection a := by
    rintro _ _ _ rfl; exact Category.id_comp _
  have hResCong : ∀ {K K' : SSet.{u + 2}} (i : K' ⟶ K) {a b : K ⟶ ambientOppositeCatInfinity.{u + 1}}
      {r : K' ⟶ ambientOppositeCatInfinity.{u + 1}} (h : a = b) (ha : i ≫ a = r) (hb : i ≫ b = r),
      (eqToIso (congrArg simplicialOvercategory h)).hom ≫ simplicialOvercategoryRestrict i hb =
        simplicialOvercategoryRestrict i ha := by
    rintro _ _ _ _ _ _ rfl _ _; exact Category.id_comp _
  have hResEqTo : ∀ {K K' : SSet.{u + 2}} (i : K' ⟶ K) {a : K ⟶ ambientOppositeCatInfinity.{u + 1}}
      {r₁ r₂ : K' ⟶ ambientOppositeCatInfinity.{u + 1}} (h : r₁ = r₂) (h1 : i ≫ a = r₁) (h2 : i ≫ a = r₂),
      simplicialOvercategoryRestrict i h1 ≫ eqToHom (congrArg simplicialOvercategory h) =
        simplicialOvercategoryRestrict i h2 := by
    rintro _ _ _ _ _ _ rfl _ _; exact Category.comp_id _
  have hL_to_U_res : simplicialOvercategoryRestrict lPosetInclU rfl ≫ eU_congr.hom ≫ r_UX =
      partAresX_L hX U U' δ_U := by
    have h1 := hResCong (stdSimplex.δ (1 : Fin 2)) (partAQL_comp_lPosetInclU hX U U' δ_U)
      (by rw [partAQL_comp_lPosetInclU]; exact edgePosetDiagram_δ_one _)
      (edgePosetDiagram_δ_one _)
    exact (congrArg (simplicialOvercategoryRestrict lPosetInclU rfl ≫ ·) h1).trans
      (simplicialOvercategoryRestrict_comp_local _ _ _ _ _ _ (by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply nerve.ext_of_isThin; funext i; fin_cases i; rfl))
  have hL_to_D_res1 : simplicialOvercategoryRestrict lPosetInclD rfl ≫ eD_congr.hom ≫ r_D1 =
      partAres1_L hX U U' δ_U := by
    have h1 := hResCong (stdSimplex.δ (1 : Fin 2)) (partAQL_comp_lPosetInclD hX U U' δ_U)
      (by rw [partAQL_comp_lPosetInclD]; exact edgePosetDiagram_δ_one _)
      (edgePosetDiagram_δ_one _)
    exact (congrArg (simplicialOvercategoryRestrict lPosetInclD rfl ≫ ·) h1).trans
      (simplicialOvercategoryRestrict_comp_local _ _ _ _ _ _ (by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply nerve.ext_of_isThin; funext i; fin_cases i; rfl))
  have hU_pt : stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU ≫ partAQL hX U U' δ_U =
      coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}) := by
    rw [partAQL_comp_lPosetInclU]; exact edgePosetDiagram_δ_zero _
  have hD_pt : stdSimplex.δ (0 : Fin 2) ≫ lPosetInclD ≫ partAQL hX U U' δ_U =
      coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}) := by
    rw [partAQL_comp_lPosetInclD]; exact edgePosetDiagram_δ_zero _
  have hL_U0_eq_D0 : simplicialOvercategoryRestrict lPosetInclU rfl ≫ eU_congr.hom ≫ r_U0 =
      simplicialOvercategoryRestrict lPosetInclD rfl ≫ eD_congr.hom ≫ r_D0 := by
    have hU := hResCong (stdSimplex.δ (0 : Fin 2)) (partAQL_comp_lPosetInclU hX U U' δ_U)
      hU_pt (edgePosetDiagram_δ_zero _)
    have hD := hResCong (stdSimplex.δ (0 : Fin 2)) (partAQL_comp_lPosetInclD hX U U' δ_U)
      hD_pt (edgePosetDiagram_δ_zero _)
    have h1 : simplicialOvercategoryRestrict lPosetInclU rfl ≫
        simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) hU_pt =
        simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU)
          (by rw [Category.assoc]; exact hU_pt) :=
      simplicialOvercategoryRestrict_comp_local _ _ _ _ _ _ rfl
    have h2 : simplicialOvercategoryRestrict lPosetInclD rfl ≫
        simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) hD_pt =
        simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU)
          (by rw [Category.assoc]; exact hU_pt) :=
      simplicialOvercategoryRestrict_comp_local _ _ _ _ _ _ isPushout_nerveLPoset.w.symm
    exact (congrArg (simplicialOvercategoryRestrict lPosetInclU rfl ≫ ·) hU).trans
      (h1.trans (h2.symm.trans (congrArg (simplicialOvercategoryRestrict lPosetInclD rfl ≫ ·) hD.symm)))
  let toSU : partAE_L_raw hX U U' δ_U ⟶ S_U :=
    pullback.lift (pullback.fst _ _ ≫ simplicialOvercategoryRestrict lPosetInclU rfl ≫ eU_congr.hom)
      (pullback.snd _ _)
      (by rw [Category.assoc, Category.assoc, hL_to_U_res, pullback.condition])
  let toPD : partAE_L_raw hX U U' δ_U ⟶ P_D :=
    pullback.lift (pullback.fst _ _ ≫ simplicialOvercategoryRestrict lPosetInclD rfl ≫ eD_congr.hom)
      (pullback.snd _ _)
      (by
        rw [Category.assoc, Category.assoc, hProjCong (partAQL_comp_lPosetInclD hX U U' δ_U),
          simplicialOvercategoryRestrict_projection,
          ← simplicialOvercategoryRestrict_projection _ (partA_hLX hX U U' δ_U),
          ← Category.assoc, pullback.condition, Category.assoc]
        exact congrArg (pullback.snd _ _ ≫ ·) hpAmb_eq)
  have hCondL : toSU ≫ u_SU = toPD ≫ r_D0_S := by
    apply pullback.hom_ext
    · have hL : (toSU ≫ u_SU) ≫ pullback.fst _ pAmb =
          pullback.fst _ _ ≫ simplicialOvercategoryRestrict lPosetInclU rfl ≫ eU_congr.hom ≫ r_U0 := by
        rw [Category.assoc]
        have h1 : u_SU ≫ pullback.fst _ pAmb = pullback.fst r_UX (sliceOverXOp hX) ≫ r_U0 :=
          pullback.lift_fst _ _ _
        have h2 : toSU ≫ pullback.fst r_UX (sliceOverXOp hX) =
            pullback.fst _ _ ≫ simplicialOvercategoryRestrict lPosetInclU rfl ≫ eU_congr.hom :=
          pullback.lift_fst _ _ _
        rw [h1, ← Category.assoc, h2]; simp only [Category.assoc]
      have hR : (toPD ≫ r_D0_S) ≫ pullback.fst _ pAmb =
          pullback.fst _ _ ≫ simplicialOvercategoryRestrict lPosetInclD rfl ≫ eD_congr.hom ≫ r_D0 := by
        rw [Category.assoc]
        have h1 : r_D0_S ≫ pullback.fst _ pAmb = pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫ r_D0 :=
          pullback.lift_fst _ _ _
        have h2 : toPD ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb =
            pullback.fst _ _ ≫ simplicialOvercategoryRestrict lPosetInclD rfl ≫ eD_congr.hom :=
          pullback.lift_fst _ _ _
        rw [h1, ← Category.assoc, h2]; simp only [Category.assoc]
      rw [hL, hR, hL_U0_eq_D0]
    · have hL : (toSU ≫ u_SU) ≫ pullback.snd _ pAmb = pullback.snd _ _ := by
        rw [Category.assoc]
        have h1 : u_SU ≫ pullback.snd _ pAmb = pullback.snd r_UX (sliceOverXOp hX) := pullback.lift_snd _ _ _
        have h2 : toSU ≫ pullback.snd r_UX (sliceOverXOp hX) = pullback.snd _ _ := pullback.lift_snd _ _ _
        rw [h1, h2]
      have hR : (toPD ≫ r_D0_S) ≫ pullback.snd _ pAmb = pullback.snd _ _ := by
        rw [Category.assoc]
        have h1 : r_D0_S ≫ pullback.snd _ pAmb = pullback.snd (simplicialOvercategoryProjection q_D) pAmb :=
          pullback.lift_snd _ _ _
        have h2 : toPD ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb = pullback.snd _ _ :=
          pullback.lift_snd _ _ _
        rw [h1, h2]
      rw [hL, hR]
  have hEqPt : coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}) =
      (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ partAQL hX U U' δ_U := by
    rw [Category.assoc]; exact hU_pt.symm
  let rU_mid := simplicialOvercategoryRestrict (p := lPosetInclU ≫ partAQL hX U U' δ_U)
    (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ partAQL hX U U' δ_U)
    (stdSimplex.δ (0 : Fin 2)) (Category.assoc _ _ _).symm
  let rD_mid := simplicialOvercategoryRestrict (p := lPosetInclD ≫ partAQL hX U U' δ_U)
    (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ partAQL hX U U' δ_U)
    (stdSimplex.δ (0 : Fin 2)) (by rw [← Category.assoc, isPushout_nerveLPoset.w])
  let eLPos : simplicialOvercategory (partAQL hX U U' δ_U) ≅ pullback rU_mid rD_mid :=
    overcategoryLPosetIso (partAQL hX U U' δ_U)
  have hU0_inv : eU_congr.inv ≫ rU_mid = r_U0 ≫ eqToHom (congrArg simplicialOvercategory hEqPt) := by
    rw [Iso.inv_comp_eq]
    have h1 := hResCong (stdSimplex.δ (0 : Fin 2)) (partAQL_comp_lPosetInclU hX U U' δ_U)
      hU_pt (edgePosetDiagram_δ_zero _)
    have h2 := hResEqTo (stdSimplex.δ (0 : Fin 2)) hEqPt hU_pt (Category.assoc _ _ _).symm
    exact h2.symm.trans ((congrArg (· ≫ _) h1.symm).trans (Category.assoc _ _ _))
  have hD0_inv : eD_congr.inv ≫ rD_mid = r_D0 ≫ eqToHom (congrArg simplicialOvercategory hEqPt) := by
    rw [Iso.inv_comp_eq]
    have h1 := hResCong (stdSimplex.δ (0 : Fin 2)) (partAQL_comp_lPosetInclD hX U U' δ_U)
      hD_pt (edgePosetDiagram_δ_zero _)
    have h2 := hResEqTo (stdSimplex.δ (0 : Fin 2)) hEqPt hD_pt
      (by rw [← Category.assoc, isPushout_nerveLPoset.w])
    exact h2.symm.trans ((congrArg (· ≫ _) h1.symm).trans (Category.assoc _ _ _))
  have hFstLPos : eLPos.hom ≫ pullback.fst rU_mid rD_mid =
      simplicialOvercategoryRestrict lPosetInclU rfl :=
    IsPullback.isoPullback_hom_fst _
  have hSndLPos : eLPos.hom ≫ pullback.snd rU_mid rD_mid =
      simplicialOvercategoryRestrict lPosetInclD rfl :=
    IsPullback.isoPullback_hom_snd _
  have hInvU : eLPos.inv ≫ simplicialOvercategoryRestrict lPosetInclU rfl = pullback.fst rU_mid rD_mid := by
    rw [Iso.inv_comp_eq]; exact hFstLPos.symm
  have hInvD : eLPos.inv ≫ simplicialOvercategoryRestrict lPosetInclD rfl = pullback.snd rU_mid rD_mid := by
    rw [Iso.inv_comp_eq]; exact hSndLPos.symm
  let toLPull : pullback u_SU r_D0_S ⟶ pullback rU_mid rD_mid :=
    pullback.lift
      (pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫ eU_congr.inv)
      (pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫ eD_congr.inv)
      (by
        have h0 : pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫ r_U0 =
            pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫ r_D0 := by
          have hc := congrArg (· ≫ pullback.fst _ pAmb) (pullback.condition (f := u_SU) (g := r_D0_S))
          dsimp only [u_SU, r_D0_S] at hc
          simpa only [Category.assoc, pullback.lift_fst] using hc
        calc (pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫ eU_congr.inv) ≫ rU_mid
          _ = pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫
                (eU_congr.inv ≫ rU_mid) := by simp only [Category.assoc]
          _ = pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫
                (r_U0 ≫ eqToHom (congrArg simplicialOvercategory hEqPt)) :=
              congrArg (pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫ ·) hU0_inv
          _ = (pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫ r_U0) ≫
                eqToHom (congrArg simplicialOvercategory hEqPt) := by simp only [Category.assoc]
          _ = (pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫ r_D0) ≫
                eqToHom (congrArg simplicialOvercategory hEqPt) := congrArg (· ≫ _) h0
          _ = pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫
                (r_D0 ≫ eqToHom (congrArg simplicialOvercategory hEqPt)) := by simp only [Category.assoc]
          _ = pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫
                (eD_congr.inv ≫ rD_mid) :=
              congrArg (pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫ ·) hD0_inv.symm
          _ = (pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫
                eD_congr.inv) ≫ rD_mid := by simp only [Category.assoc])
  let toL : pullback u_SU r_D0_S ⟶ simplicialOvercategory (partAQL hX U U' δ_U) :=
    toLPull ≫ eLPos.inv
  have hToL_cond : toL ≫ partAresX_L hX U U' δ_U =
      (pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX)) ≫ sliceOverXOp hX := by
    have hLiftFst : toLPull ≫ pullback.fst rU_mid rD_mid =
        pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫ eU_congr.inv :=
      pullback.lift_fst _ _ _
    calc (toLPull ≫ eLPos.inv) ≫ partAresX_L hX U U' δ_U
      _ = toLPull ≫ eLPos.inv ≫ partAresX_L hX U U' δ_U := Category.assoc _ _ _
      _ = toLPull ≫ eLPos.inv ≫ simplicialOvercategoryRestrict lPosetInclU rfl ≫ eU_congr.hom ≫ r_UX :=
          congrArg (fun k ↦ toLPull ≫ eLPos.inv ≫ k) hL_to_U_res.symm
      _ = toLPull ≫ (eLPos.inv ≫ simplicialOvercategoryRestrict lPosetInclU rfl) ≫
            eU_congr.hom ≫ r_UX := by simp only [Category.assoc]
      _ = (toLPull ≫ pullback.fst rU_mid rD_mid) ≫ eU_congr.hom ≫ r_UX := by
          rw [hInvU]; simp only [Category.assoc]
      _ = pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫
            (eU_congr.inv ≫ eU_congr.hom) ≫ r_UX := by
          rw [hLiftFst]; simp only [Category.assoc]
      _ = pullback.fst u_SU r_D0_S ≫ (pullback.fst r_UX (sliceOverXOp hX) ≫ r_UX) := by
          rw [Iso.inv_hom_id, Category.id_comp]
      _ = (pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX)) ≫ sliceOverXOp hX :=
          (congrArg (pullback.fst u_SU r_D0_S ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm
  let fromPull : pullback u_SU r_D0_S ⟶ partAE_L_raw hX U U' δ_U :=
    pullback.lift toL (pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX)) hToL_cond
  have hFromFst : fromPull ≫ pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) = toL :=
    pullback.lift_fst _ _ _
  have hFromSnd : fromPull ≫ pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX) =
      pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX) :=
    pullback.lift_snd _ _ _
  have hToSUFst : toSU ≫ pullback.fst r_UX (sliceOverXOp hX) =
      pullback.fst _ _ ≫ simplicialOvercategoryRestrict lPosetInclU rfl ≫ eU_congr.hom :=
    pullback.lift_fst _ _ _
  have hToSUSnd : toSU ≫ pullback.snd r_UX (sliceOverXOp hX) = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  have hToPDFst : toPD ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb =
      pullback.fst _ _ ≫ simplicialOvercategoryRestrict lPosetInclD rfl ≫ eD_congr.hom :=
    pullback.lift_fst _ _ _
  have hToPDSnd : toPD ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  have hLPullFst : toLPull ≫ pullback.fst rU_mid rD_mid =
      pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫ eU_congr.inv :=
    pullback.lift_fst _ _ _
  have hLPullSnd : toLPull ≫ pullback.snd rU_mid rD_mid =
      pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫ eD_congr.inv :=
    pullback.lift_snd _ _ _
  let toPull : partAE_L_raw hX U U' δ_U ⟶ pullback u_SU r_D0_S :=
    pullback.lift toSU toPD hCondL
  have hToPullFst : toPull ≫ pullback.fst u_SU r_D0_S = toSU := pullback.lift_fst _ _ _
  have hToPullSnd : toPull ≫ pullback.snd u_SU r_D0_S = toPD := pullback.lift_snd _ _ _
  have heL_hom_inv : toPull ≫ fromPull = 𝟙 _ := by
    apply pullback.hom_ext
    · have h1 : (toPull ≫ fromPull) ≫ pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) =
          toPull ≫ toLPull ≫ eLPos.inv :=
        (Category.assoc _ _ _).trans (congrArg (toPull ≫ ·) hFromFst)
      have h2 : toPull ≫ toLPull ≫ eLPos.inv = pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) := by
        apply (cancel_mono eLPos.hom).1
        have hL : (toPull ≫ toLPull ≫ eLPos.inv) ≫ eLPos.hom = toPull ≫ toLPull := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [hL]
        apply pullback.hom_ext
        · calc (toPull ≫ toLPull) ≫ pullback.fst rU_mid rD_mid
            _ = toPull ≫ toLPull ≫ pullback.fst rU_mid rD_mid := Category.assoc _ _ _
            _ = (toPull ≫ pullback.fst u_SU r_D0_S) ≫ pullback.fst r_UX (sliceOverXOp hX) ≫ eU_congr.inv :=
                (congrArg (toPull ≫ ·) hLPullFst).trans (Category.assoc _ _ _).symm
            _ = (toSU ≫ pullback.fst r_UX (sliceOverXOp hX)) ≫ eU_congr.inv :=
                (congrArg (· ≫ _) hToPullFst).trans (Category.assoc _ _ _).symm
            _ = pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫
                  simplicialOvercategoryRestrict lPosetInclU rfl ≫ (eU_congr.hom ≫ eU_congr.inv) := by
                rw [hToSUFst]; simp only [Category.assoc]
            _ = pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫
                  (eLPos.hom ≫ pullback.fst rU_mid rD_mid) := by
                rw [Iso.hom_inv_id, Category.comp_id, hFstLPos]
            _ = (pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫ eLPos.hom) ≫
                  pullback.fst rU_mid rD_mid := (Category.assoc _ _ _).symm
        · calc (toPull ≫ toLPull) ≫ pullback.snd rU_mid rD_mid
            _ = toPull ≫ toLPull ≫ pullback.snd rU_mid rD_mid := Category.assoc _ _ _
            _ = (toPull ≫ pullback.snd u_SU r_D0_S) ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫
                  eD_congr.inv :=
                (congrArg (toPull ≫ ·) hLPullSnd).trans (Category.assoc _ _ _).symm
            _ = (toPD ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb) ≫ eD_congr.inv :=
                (congrArg (· ≫ _) hToPullSnd).trans (Category.assoc _ _ _).symm
            _ = pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫
                  simplicialOvercategoryRestrict lPosetInclD rfl ≫ (eD_congr.hom ≫ eD_congr.inv) := by
                rw [hToPDFst]; simp only [Category.assoc]
            _ = pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫
                  (eLPos.hom ≫ pullback.snd rU_mid rD_mid) := by
                rw [Iso.hom_inv_id, Category.comp_id, hSndLPos]
            _ = (pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫ eLPos.hom) ≫
                  pullback.snd rU_mid rD_mid := (Category.assoc _ _ _).symm
      exact h1.trans (h2.trans (Category.id_comp _).symm)
    · calc (toPull ≫ fromPull) ≫ pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)
        _ = (toPull ≫ pullback.fst u_SU r_D0_S) ≫ pullback.snd r_UX (sliceOverXOp hX) :=
            (Category.assoc _ _ _).trans ((congrArg (toPull ≫ ·) hFromSnd).trans (Category.assoc _ _ _).symm)
        _ = pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX) :=
            (congrArg (· ≫ _) hToPullFst).trans hToSUSnd
        _ = 𝟙 _ ≫ pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX) := (Category.id_comp _).symm
  have heL_inv_hom : fromPull ≫ toPull = 𝟙 _ := by
    apply pullback.hom_ext
    · have h1 : (fromPull ≫ toPull) ≫ pullback.fst u_SU r_D0_S = fromPull ≫ toSU :=
        (Category.assoc _ _ _).trans (congrArg (fromPull ≫ ·) hToPullFst)
      have h2 : fromPull ≫ toSU = pullback.fst u_SU r_D0_S := by
        apply pullback.hom_ext
        · calc (fromPull ≫ toSU) ≫ pullback.fst r_UX (sliceOverXOp hX)
            _ = (fromPull ≫ pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)) ≫
                  simplicialOvercategoryRestrict lPosetInclU rfl ≫ eU_congr.hom :=
                (Category.assoc _ _ _).trans ((congrArg (fromPull ≫ ·) hToSUFst).trans (Category.assoc _ _ _).symm)
            _ = toLPull ≫ (eLPos.inv ≫ simplicialOvercategoryRestrict lPosetInclU rfl) ≫ eU_congr.hom := by
                rw [hFromFst]; simp only [toL, Category.assoc]
            _ = (toLPull ≫ pullback.fst rU_mid rD_mid) ≫ eU_congr.hom :=
                (congrArg (fun k ↦ toLPull ≫ k ≫ eU_congr.hom) hInvU).trans (Category.assoc _ _ _).symm
            _ = pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫
                  (eU_congr.inv ≫ eU_congr.hom) := by
                rw [hLPullFst]; simp only [Category.assoc]
            _ = pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) := by
                rw [Iso.inv_hom_id, Category.comp_id]
        · exact (Category.assoc _ _ _).trans ((congrArg (fromPull ≫ ·) hToSUSnd).trans hFromSnd)
      exact h1.trans (h2.trans (Category.id_comp _).symm)
    · have h1 : (fromPull ≫ toPull) ≫ pullback.snd u_SU r_D0_S = fromPull ≫ toPD :=
        (Category.assoc _ _ _).trans (congrArg (fromPull ≫ ·) hToPullSnd)
      have h2 : fromPull ≫ toPD = pullback.snd u_SU r_D0_S := by
        apply pullback.hom_ext
        · calc (fromPull ≫ toPD) ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb
            _ = (fromPull ≫ pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)) ≫
                  simplicialOvercategoryRestrict lPosetInclD rfl ≫ eD_congr.hom :=
                (Category.assoc _ _ _).trans ((congrArg (fromPull ≫ ·) hToPDFst).trans (Category.assoc _ _ _).symm)
            _ = toLPull ≫ (eLPos.inv ≫ simplicialOvercategoryRestrict lPosetInclD rfl) ≫ eD_congr.hom := by
                rw [hFromFst]; simp only [toL, Category.assoc]
            _ = (toLPull ≫ pullback.snd rU_mid rD_mid) ≫ eD_congr.hom :=
                (congrArg (fun k ↦ toLPull ≫ k ≫ eD_congr.hom) hInvD).trans (Category.assoc _ _ _).symm
            _ = pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫
                  (eD_congr.inv ≫ eD_congr.hom) := by
                rw [hLPullSnd]; simp only [Category.assoc]
            _ = pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb := by
                rw [Iso.inv_hom_id, Category.comp_id]
        · have hSnd : (fromPull ≫ toPD) ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb =
              pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX) :=
            (Category.assoc _ _ _).trans ((congrArg (fromPull ≫ ·) hToPDSnd).trans hFromSnd)
          let p0 := simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))
          have hc : (pullback.fst u_SU r_D0_S ≫ u_SU) ≫ pullback.snd p0 pAmb =
              (pullback.snd u_SU r_D0_S ≫ r_D0_S) ≫ pullback.snd p0 pAmb :=
            congrArg (· ≫ pullback.snd p0 pAmb) (pullback.condition (f := u_SU) (g := r_D0_S))
          have hu1 : u_SU ≫ pullback.snd p0 pAmb = pullback.snd r_UX (sliceOverXOp hX) := pullback.lift_snd _ _ _
          have hd1 : r_D0_S ≫ pullback.snd p0 pAmb = pullback.snd (simplicialOvercategoryProjection q_D) pAmb :=
            pullback.lift_snd _ _ _
          have hU_eq : (pullback.fst u_SU r_D0_S ≫ u_SU) ≫ pullback.snd p0 pAmb =
              pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX) :=
            (Category.assoc _ _ _).trans (congrArg (pullback.fst u_SU r_D0_S ≫ ·) hu1)
          have hD_eq : (pullback.snd u_SU r_D0_S ≫ r_D0_S) ≫ pullback.snd p0 pAmb =
              pullback.snd u_SU r_D0_S ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb :=
            (Category.assoc _ _ _).trans (congrArg (pullback.snd u_SU r_D0_S ≫ ·) hd1)
          exact hSnd.trans (hU_eq.symm.trans (hc.trans hD_eq))
      exact h1.trans (h2.trans (Category.id_comp _).symm)
  let eL : partAE_L_raw hX U U' δ_U ≅ pullback u_SU r_D0_S :=
    { hom := toPull, inv := fromPull,
      hom_inv_id := heL_hom_inv, inv_hom_id := heL_inv_hom }
  refine ⟨eL, ?_, ?_, ?_⟩
  · dsimp only [eL]; rw [← Category.assoc, hToPullFst, hToSUSnd]
  · dsimp only [eL]; rw [← Category.assoc, hToPullSnd, hToPDSnd]
  · dsimp only [eL]
    rw [← Category.assoc, hToPullSnd, ← Category.assoc, hToPDFst, Category.assoc,
      Category.assoc, hL_to_D_res1]

end GenericRightFibrationHelpers

end

end HigherToposTheory.EtaleSliceFullFaithfulness
