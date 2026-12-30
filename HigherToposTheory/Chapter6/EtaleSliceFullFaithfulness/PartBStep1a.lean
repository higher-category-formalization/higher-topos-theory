module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartA4
import all HigherToposTheory.Chapter6.LTopRTopDuality
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import all HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import HigherToposTheory.Chapter3.MarkedStraighteningQuillen
import LeanFormalizations.Quasicategories.KanPullbackCospans
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter4.RepresentableRightFibrations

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

/-! ### Section 5a: Part B Step 1 — Transporting `F_U_op` via `classifierCoefficientMap` -/

section PartBStep1

/-! #### 5a-1: Right-fibration coherent cylinder lift & coefficient restriction fibrations -/

/-- Dual of `exists_coherentCylinder_leftFibration_lifts_of_isInitial` for a right fibration `p`
and a final vertex `t` of `K`. -/
private theorem exists_coherentCylinder_rightFibration_lifts_of_isFinal {K E B : SSet.{v}}
    {t : K _⦋0⦌} (ht : IsFinal K t) {p : E ⟶ B} (hp : IsRightFibration p)
    {c : K ⟶ B} {f₀ f₁ : K ⟶ E} (hf₀ : f₀ ≫ p = c) (hf₁ : f₁ ≫ p = c)
    (h : coherentIso.{v} ⟶ E) (hp_h : h ≫ p = SSet.const (c.app (op ⦋0⦌) t))
    (h₀ : (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{v}) ⟶ coherentIso.{v}) ≫ h =
      SSet.const (f₀.app (op ⦋0⦌) t))
    (h₁ : (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{v}) ⟶ coherentIso.{v}) ≫ h =
      SSet.const (f₁.app (op ⦋0⦌) t)) :
    ∃ H : K ⊗ coherentIso.{v} ⟶ E,
      H ≫ p = fst K coherentIso.{v} ≫ c ∧
      lift (𝟙 K) (SSet.const coherentIso.x₀) ≫ H = f₀ ∧
      lift (𝟙 K) (SSet.const coherentIso.x₁) ≫ H = f₁ := by
  have htOp : IsInitial K.op (opObjEquiv.symm t) := isInitial_op_of_isFinal ht
  have hpOp : IsLeftFibration (opFunctor.map p) :=
    (isLeftFibration_iff_leftFibrations _).2
      ((rightFibrations_iff_op_leftFibrations p).1 ((isRightFibration_iff_rightFibrations _).1 hp))
  let hOp : coherentIso.{v} ⟶ E.op := coherentIsoOpIso.{v}.inv ≫ opFunctor.map h
  have hOp_const_x (x : coherentIso.{v} _⦋0⦌) :
      (SSet.const x : (Δ[0] : SSet.{v}) ⟶ coherentIso.{v}) ≫ coherentIsoOpIso.{v}.inv =
        (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (SSet.const x : (Δ[0] : SSet.{v}) ⟶ coherentIso.{v}) := by
    rw [← coherentIsoOpIso_inv_const_map, ← Category.assoc, SSet.comp_const]
  have hOp_p : hOp ≫ opFunctor.map p = SSet.const ((opFunctor.map c).app (op ⦋0⦌) (opObjEquiv.symm t)) := by
    dsimp only [hOp]
    rw [Category.assoc, ← opFunctor.map_comp, hp_h]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have hOp_0 : (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{v}) ⟶ coherentIso.{v}) ≫ hOp =
      SSet.const ((opFunctor.map f₀).app (op ⦋0⦌) (opObjEquiv.symm t)) := by
    dsimp only [hOp]
    rw [← Category.assoc, hOp_const_x, Category.assoc, ← opFunctor.map_comp, h₀]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have hOp_1 : (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{v}) ⟶ coherentIso.{v}) ≫ hOp =
      SSet.const ((opFunctor.map f₁).app (op ⦋0⦌) (opObjEquiv.symm t)) := by
    dsimp only [hOp]
    rw [← Category.assoc, hOp_const_x, Category.assoc, ← opFunctor.map_comp, h₁]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  obtain ⟨HOp, hHOp_p, hHOp_0, hHOp_1⟩ := exists_coherentCylinder_leftFibration_lifts_of_isInitial
    htOp hpOp (by rw [← opFunctor.map_comp, hf₀]) (by rw [← opFunctor.map_comp, hf₁])
    hOp hOp_p hOp_0 hOp_1
  let eK := opFunctorCompOpFunctorIso.{v}.app K
  let eE := opFunctorCompOpFunctorIso.{v}.app E
  let eB := opFunctorCompOpFunctorIso.{v}.app B
  let eI := opFunctorCompOpFunctorIso.{v}.app coherentIso.{v}
  let ιProd : K ⊗ coherentIso.{v} ⟶ (K.op ⊗ coherentIso.{v}).op :=
    (eK.inv ⊗ₘ (eI.inv ≫ opFunctor.map coherentIsoOpIso.{v}.hom)) ≫
      Functor.LaxMonoidal.μ opFunctor K.op coherentIso.{v}
  let H : K ⊗ coherentIso.{v} ⟶ E := ιProd ≫ opFunctor.map HOp ≫ eE.hom
  have hι_fst : ιProd ≫ opFunctor.map (fst K.op coherentIso.{v}) = fst K coherentIso.{v} ≫ eK.inv := by
    dsimp only [ιProd]
    rw [Category.assoc, Functor.Monoidal.μ_fst, tensorHom_fst]
  have hι_lift (x : coherentIso.{v} _⦋0⦌) :
      lift (𝟙 K) (SSet.const x) ≫ ιProd =
        eK.inv ≫ opFunctor.map (lift (𝟙 K.op) (SSet.const x)) := by
    have hOpProd := isLimitOfPreserves opFunctor (tensorProductIsBinaryProduct K.op coherentIso.{v})
    refine hOpProd.hom_ext fun j ↦ ?_
    rcases j with ⟨_ | _⟩
    · change (lift (𝟙 K) (SSet.const x) ≫ ιProd) ≫ opFunctor.map (fst K.op coherentIso.{v}) =
        (eK.inv ≫ opFunctor.map (lift (𝟙 K.op) (SSet.const x))) ≫ opFunctor.map (fst K.op coherentIso.{v})
      rw [Category.assoc, hι_fst, lift_fst_assoc, Category.id_comp, Category.assoc,
        ← opFunctor.map_comp, lift_fst, opFunctor.map_id]
      exact (Category.comp_id _).symm
    · change (lift (𝟙 K) (SSet.const x) ≫ ιProd) ≫ opFunctor.map (snd K.op coherentIso.{v}) =
        (eK.inv ≫ opFunctor.map (lift (𝟙 K.op) (SSet.const x))) ≫ opFunctor.map (snd K.op coherentIso.{v})
      dsimp only [ιProd]
      rw [Category.assoc, Category.assoc, Functor.Monoidal.μ_snd]
      erw [tensorHom_snd]
      rw [lift_snd_assoc, Category.assoc, ← opFunctor.map_comp, lift_snd]
      have hx : (SSet.const x : K ⟶ coherentIso.{v}) ≫ eI.inv ≫ opFunctor.map coherentIsoOpIso.{v}.hom =
          eK.inv ≫ opFunctor.map (SSet.const x : K.op ⟶ coherentIso.{v}) := by
        have hInv : eI.inv ≫ opFunctor.map coherentIsoOpIso.{v}.hom = coherentIsoOpIso.{v}.inv := rfl
        rw [hInv, ← coherentIsoOpIso_inv_const_map, ← Category.assoc, SSet.comp_const]
      exact hx
  refine ⟨H, ?_, ?_, ?_⟩
  · dsimp only [H, eK, eE]
    have hNatP : opFunctorCompOpFunctorIso.{v}.hom.app E ≫ p =
        opFunctor.map (opFunctor.map p) ≫ opFunctorCompOpFunctorIso.{v}.hom.app B :=
      (opFunctorCompOpFunctorIso.{v}.hom.naturality p).symm
    have hNatC : opFunctor.map (opFunctor.map c) ≫ opFunctorCompOpFunctorIso.{v}.hom.app B =
        opFunctorCompOpFunctorIso.{v}.hom.app K ≫ c :=
      opFunctorCompOpFunctorIso.{v}.hom.naturality c
    calc (ιProd ≫ opFunctor.map HOp ≫ opFunctorCompOpFunctorIso.{v}.hom.app E) ≫ p
        = ιProd ≫ opFunctor.map HOp ≫ (opFunctorCompOpFunctorIso.{v}.hom.app E ≫ p) := by
          simp only [Category.assoc]
      _ = ιProd ≫ (opFunctor.map HOp ≫ opFunctor.map (opFunctor.map p)) ≫
            opFunctorCompOpFunctorIso.{v}.hom.app B := by
          rw [hNatP]; simp only [Category.assoc]
      _ = (ιProd ≫ opFunctor.map (fst K.op coherentIso.{v})) ≫
            opFunctor.map (opFunctor.map c) ≫ opFunctorCompOpFunctorIso.{v}.hom.app B := by
          rw [← opFunctor.map_comp, hHOp_p, opFunctor.map_comp]; simp only [Category.assoc]
      _ = fst K coherentIso.{v} ≫ eK.inv ≫
            opFunctorCompOpFunctorIso.{v}.hom.app K ≫ c := by
          rw [hι_fst, hNatC]; simp only [Category.assoc]
      _ = fst K coherentIso.{v} ≫ c := by
          change fst K coherentIso.{v} ≫ (opFunctorCompOpFunctorIso.{v}.app K).inv ≫
            (opFunctorCompOpFunctorIso.{v}.app K).hom ≫ c = _
          rw [Iso.inv_hom_id_assoc]
  · dsimp only [H, eK, eE]
    rw [← Category.assoc, hι_lift, Category.assoc, ← Category.assoc (opFunctor.map _),
      ← opFunctor.map_comp, hHOp_0]
    exact (congrArg (opFunctorCompOpFunctorIso.{v}.inv.app K ≫ ·)
      (opFunctorCompOpFunctorIso.{v}.hom.naturality f₀)).trans (Iso.inv_hom_id_assoc _ _)
  · dsimp only [H, eK, eE]
    rw [← Category.assoc, hι_lift, Category.assoc, ← Category.assoc (opFunctor.map _),
      ← opFunctor.map_comp, hHOp_1]
    exact (congrArg (opFunctorCompOpFunctorIso.{v}.inv.app K ≫ ·)
      (opFunctorCompOpFunctorIso.{v}.hom.naturality f₁)).trans (Iso.inv_hom_id_assoc _ _)

/-- Restriction of the coefficient right fibration along any simplicial map `j : C ⟶ D`. -/
private def coefficientRestrictionMap {S C D : SSet.{v}} (j : C ⟶ D) (Z : MarkedSSetOver S) :
    Over.mk (MarkedSSet.coefficientProjection D Z) ⟶
      Over.mk (MarkedSSet.coefficientProjection C Z) :=
  MarkedSSet.coefficientOverHomEquiv C (Over.mk (MarkedSSet.coefficientProjection D Z)) Z
    (MarkedSSet.diagramParameterMap (𝟙 _) (MarkedSSet.flat.map j) ≫
      (MarkedSSet.coefficientOverHomEquiv D _ Z).symm (𝟙 _))

private theorem coefficientRestrictionMap_family {S C D : SSet.{v}} (j : C ⟶ D)
    (Z : MarkedSSetOver S) {P : Over S}
    (a : P ⟶ Over.mk (MarkedSSet.coefficientProjection D Z)) :
    (MarkedSSet.coefficientOverHomEquiv C P Z).symm (a ≫ coefficientRestrictionMap j Z) =
      MarkedSSet.diagramParameterMap (𝟙 _) (MarkedSSet.flat.map j) ≫
        (MarkedSSet.coefficientOverHomEquiv D P Z).symm a := by
  dsimp only [coefficientRestrictionMap]
  rw [← MarkedSSet.coefficientOverHomEquiv_precomp, Equiv.symm_apply_apply, ← Category.assoc]
  have hSwap : MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map a) (𝟙 _) ≫
      MarkedSSet.diagramParameterMap (𝟙 _) (MarkedSSet.flat.map j) =
      MarkedSSet.diagramParameterMap (𝟙 _) (MarkedSSet.flat.map j) ≫
        MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map a) (𝟙 _) := by
    apply Over.OverMorphism.ext
    change (((MarkedSSet.sharpOver S).map a).left ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ MarkedSSet.flat.map j) =
      (𝟙 _ ⊗ₘ MarkedSSet.flat.map j) ≫ (((MarkedSSet.sharpOver S).map a).left ⊗ₘ 𝟙 _)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
      Category.id_comp, Category.comp_id]
  rw [hSwap, Category.assoc]
  rfl

/-- For any monomorphism `j : C ⟶ D` and any marked-anodyne fibrant `Z : MarkedSSetOver S`,
`coefficientRestrictionMap j Z` is a right fibration. -/
private theorem rightFibrations_coefficientRestrictionMap_of_mono {S C D : SSet.{v}}
    (j : C ⟶ D) [Mono j] (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) :
    rightFibrations (coefficientRestrictionMap j Z).left := by
  intro A B i hi
  have hiRA : rightAnodyneExtensions i := fun _ _ _ hp ↦ hp _ hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let base : B ⟶ S := b ≫ MarkedSSet.coefficientProjection C Z
  let aOver : Over.mk (i ≫ base) ⟶ Over.mk (MarkedSSet.coefficientProjection D Z) :=
    Over.homMk a (by
      have h1 := congrArg (· ≫ MarkedSSet.coefficientProjection C Z) sq.w
      rw [Category.assoc, Category.assoc] at h1
      have hw : (coefficientRestrictionMap j Z).left ≫ MarkedSSet.coefficientProjection C Z =
          MarkedSSet.coefficientProjection D Z := Over.w (coefficientRestrictionMap j Z)
      rw [hw] at h1
      exact h1)
  let bOver : Over.mk base ⟶ Over.mk (MarkedSSet.coefficientProjection C Z) := Over.homMk b rfl
  let iOver : Over.mk (i ≫ base) ⟶ Over.mk base := Over.homMk i rfl
  let fa := (MarkedSSet.coefficientOverHomEquiv D _ Z).symm aOver
  let fb := (MarkedSSet.coefficientOverHomEquiv C _ Z).symm bOver
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{v})
    (MarkedSSet.sharp.map i) (MarkedSSet.flat.map j)
  have hPush : MarkedSSet.markedAnodyne P.ι := by
    have hiMA : MarkedSSet.markedAnodyne (MarkedSSet.sharp.map i) :=
      MarkedSSet.markedAnodyne_sharp_map_of_rightAnodyne hiRA
    have hjCof : MarkedSSet.cofibrations (MarkedSSet.flat.map j) :=
      (MarkedSSet.cofibrations_iff _).2 (show Mono j from inferInstance)
    exact (MarkedSSet.markedAnodyne_pushoutProduct_iff P).1
      (MarkedSSet.markedAnodyne_pushoutProduct hiMA hjCof)
  have hComm : MarkedSSet.sharp.map i ▷ MarkedSSet.flat.obj C ≫ fb.left =
      MarkedSSet.sharp.obj A ◁ MarkedSSet.flat.map j ≫ fa.left := by
    have hSqOver : aOver ≫ coefficientRestrictionMap j Z = iOver ≫ bOver :=
      Over.OverMorphism.ext sq.w
    have hL := congrArg Over.Hom.left (coefficientRestrictionMap_family j Z aOver)
    have hR := congrArg (fun g ↦ ((MarkedSSet.coefficientOverHomEquiv C _ Z).symm g).left) hSqOver
    have hPre := MarkedSSet.coefficientOverHomEquiv_precomp C iOver Z fb
    rw [Equiv.apply_symm_apply] at hPre
    have hPre' := congrArg (fun g ↦ ((MarkedSSet.coefficientOverHomEquiv C _ Z).symm g).left) hPre
    rw [Equiv.symm_apply_apply] at hPre'
    have hEq := hPre'.trans (hR.symm.trans hL)
    change (MarkedSSet.sharp.map i ⊗ₘ 𝟙 _) ≫ fb.left =
      (𝟙 _ ⊗ₘ MarkedSSet.flat.map j) ≫ fa.left at hEq
    rwa [tensorHom_id, id_tensorHom] at hEq
  have hBaseA : fa.left ≫ Z.hom = fst (MarkedSSet.sharp.obj A) (MarkedSSet.flat.obj D) ≫
      MarkedSSet.sharp.map (i ≫ base) := Over.w fa
  have hBaseB : fb.left ≫ Z.hom = fst (MarkedSSet.sharp.obj B) (MarkedSSet.flat.obj C) ≫
      MarkedSSet.sharp.map base := Over.w fb
  let topMap : P.pt ⟶ Z.left := P.isPushout.desc fb.left fa.left hComm
  let botMap : MarkedSSet.sharp.obj B ⊗ MarkedSSet.flat.obj D ⟶ MarkedSSet.sharp.obj S :=
    fst (MarkedSSet.sharp.obj B) (MarkedSSet.flat.obj D) ≫ MarkedSSet.sharp.map base
  have hSqMA : CommSq topMap P.ι Z.hom botMap := by
    refine ⟨P.isPushout.hom_ext ?_ ?_⟩
    · rw [P.isPushout.inl_desc_assoc, hBaseB, P.inl_ι_assoc]
      dsimp only [botMap]
      change _ = MarkedSSet.sharp.obj B ◁ MarkedSSet.flat.map j ≫ _
      rw [whiskerLeft_fst_assoc]
    · rw [P.isPushout.inr_desc_assoc, hBaseA, P.inr_ι_assoc]
      dsimp only [botMap]
      change _ = MarkedSSet.sharp.map i ▷ MarkedSSet.flat.obj D ≫ _
      rw [whiskerRight_fst_assoc]; rfl
  obtain ⟨l⟩ := ((hZ _ hPush).sq_hasLift hSqMA).exists_lift
  let lOver : MarkedSSet.diagramParameter ((MarkedSSet.sharpOver S).obj (Over.mk base))
      (MarkedSSet.flat.obj D) ⟶ Z := Over.homMk l.l l.fac_right
  let mOver := MarkedSSet.coefficientOverHomEquiv D (Over.mk base) Z lOver
  refine ⟨⟨mOver.left, ?_, ?_⟩⟩
  · have hmA : iOver ≫ mOver = aOver := by
      apply (MarkedSSet.coefficientOverHomEquiv D _ Z).symm.injective
      rw [← MarkedSSet.coefficientOverHomEquiv_precomp, Equiv.symm_apply_apply]
      apply Over.OverMorphism.ext
      change (MarkedSSet.sharp.map i ⊗ₘ 𝟙 _) ≫ l.l = fa.left
      rw [tensorHom_id]
      have h1 := congrArg (P.inr ≫ ·) l.fac_left
      rw [P.isPushout.inr_desc, ← Category.assoc, P.inr_ι] at h1
      exact h1
    exact congrArg Over.Hom.left hmA
  · have hmB : mOver ≫ coefficientRestrictionMap j Z = bOver := by
      apply (MarkedSSet.coefficientOverHomEquiv C _ Z).symm.injective
      rw [coefficientRestrictionMap_family, Equiv.symm_apply_apply]
      apply Over.OverMorphism.ext
      change (𝟙 _ ⊗ₘ MarkedSSet.flat.map j) ≫ l.l = fb.left
      rw [id_tensorHom]
      have h1 := congrArg (P.inl ≫ ·) l.fac_left
      rw [P.isPushout.inl_desc, ← Category.assoc, P.inl_ι] at h1
      exact h1
    exact congrArg Over.Hom.left hmB

/-! #### 5a-2: Strict naturality of `classifierCoefficientMap` along `k : C ⟶ D` -/

/-- Precomposition transformation `coefficientRepresentable D ⟶ coefficientRepresentable C`
induced by a simplicial map `k : C.1 ⟶ D.1`. -/
private def coefficientRepresentablePre {C D : SmallQuasicategory.{u}} (k : C.1 ⟶ D.1) :
    coefficientRepresentable D ⟶ coefficientRepresentable C :=
  let kOp : 𝟙_ SSet.{u + 1} ⟶ ((coefficientObject D) ⟶[SSet.{u + 1}] (coefficientObject C)) :=
    catInfinity.homPointEquiv C D k
  SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ (ρ_ _).inv ≫ (_ ◁ kOp) ≫ eComp SSet.{u + 1} x (coefficientObject D) (coefficientObject C))
    (by
      intro x y
      have hActD : (coefficientRepresentable D).presheaf.action x y =
          eComp SSet.{u + 1} x y (coefficientObject D) := by
        change (enrichedHomPresheaf (𝟙 _) (coefficientObject D)).action x y = _
        rw [enrichedHomPresheaf_action]
        change 𝟙 _ ▷ _ ≫ _ = _
        rw [id_whiskerRight, Category.id_comp]; rfl
      have hActC : (coefficientRepresentable C).presheaf.action x y =
          eComp SSet.{u + 1} x y (coefficientObject C) := by
        change (enrichedHomPresheaf (𝟙 _) (coefficientObject C)).action x y = _
        rw [enrichedHomPresheaf_action]
        change 𝟙 _ ▷ _ ≫ _ = _
        rw [id_whiskerRight, Category.id_comp]; rfl
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
      rcases p with ⟨f, g⟩
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (· ≫ ((ρ_ _).inv ≫ (_ ◁ kOp) ≫
          eComp SSet.{u + 1} x (coefficientObject D) (coefficientObject C))) hActD) d) ⟨f, g⟩
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (e_assoc SSet.{u + 1} x y (coefficientObject D) (coefficientObject C)) d)
        ⟨f, g, kOp.app d PUnit.unit⟩
      have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (((x ⟶[SSet.{u + 1}] y) ◁ ((ρ_ _).inv ≫ (_ ◁ kOp) ≫
          eComp SSet.{u + 1} y (coefficientObject D) (coefficientObject C))) ≫ ·) hActC.symm) d) ⟨f, g⟩
      exact h1.trans (h2.trans h3))

private theorem coefficientRepresentablePre_app_id {C D : SmallQuasicategory.{u}} (k : C.1 ⟶ D.1) :
    ((SimplicialPresheafDiagram.component (coefficientRepresentablePre k)
        (show ambientOppositeQuasicategories.{u} from op D)).app (op ⦋0⦌))
      ((catInfinity.homVertexEquiv D D).symm (𝟙 D.1)) =
      (catInfinity.homVertexEquiv C D).symm k := by
  let B := ambientOppositeQuasicategories.{u}
  have hPreComp : SimplicialPresheafDiagram.component (coefficientRepresentablePre k) (op D : B) =
      (ρ_ (D ⟶[SSet.{u + 1}] D)).inv ≫
        ((D ⟶[SSet.{u + 1}] D) ◁ catInfinity.homPointEquiv C D k) ≫
        (β_ (D ⟶[SSet.{u + 1}] D) (C ⟶[SSet.{u + 1}] D)).hom ≫
        eComp SSet.{u + 1} C D D := by
    change (ρ_ _).inv ≫ (_ ◁ catInfinity.homPointEquiv C D k) ≫
      eComp SSet.{u + 1} (op D : B) (op D : B) (op C : B) = _
    rw [eComp_op_eq]; rfl
  have hVal := ConcreteCategory.congr_hom (NatTrans.congr_app hPreComp (op ⦋0⦌))
    ((catInfinity.homVertexEquiv D D).symm (𝟙 D.1))
  have hComp := catInfinity.homVertexEquiv_symm_comp k (𝟙 D.1)
  rw [Category.comp_id] at hComp
  exact hVal.trans hComp

private theorem eval_at_homPointEquiv {C D : SmallQuasicategory.{u}} (k : C.1 ⟶ D.1) :
    (λ_ (catInfinity.lift C)).inv ≫
      (catInfinity.homPointEquiv C D k ▷ catInfinity.lift C) ≫
      ambientMarkedEvaluation.diagram.presheaf.action (coefficientObject D) (coefficientObject C) =
      (SSet.uliftFunctor.{u + 1, u}).map k := by
  have hBraid := ambientCoefficientEval_braiding C D
  have h1 : (λ_ (catInfinity.lift C)).inv ≫ (catInfinity.homPointEquiv C D k ▷ catInfinity.lift C) =
      (ρ_ (catInfinity.lift C)).inv ≫ (catInfinity.lift C ◁ catInfinity.homPointEquiv C D k) ≫
        (β_ (catInfinity.lift C) (C ⟶[SSet.{u + 1}] D)).hom := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, hBraid,
    ← uncurry_natural_left, catInfinity.homPointEquiv_homInclusion]
  change (ρ_ _).inv ≫ uncurry (curry ((ρ_ _).hom ≫ (SSet.uliftFunctor.{u + 1, u}).map k)) = _
  rw [uncurry_curry, Iso.inv_hom_id_assoc]

/-- The strict precomposition map `classifierCoefficientOver p D ⟶ classifierCoefficientOver p C`
induced by `k : C.1 ⟶ D.1`. -/
private def classifierCoefficientPre {S : SSet.{u + 1}} (p : S ⟶ catInfinity.{u}.op)
    {C D : SmallQuasicategory.{u}} (k : C.1 ⟶ D.1) :
    classifierCoefficientOver p D ⟶ classifierCoefficientOver p C :=
  (classifierCoefficientRepresentableIso p D).hom ≫
    (coherentUnstraighteningFunctor (ambientClassifierLabel p)).map (coefficientRepresentablePre k) ≫
    (classifierCoefficientRepresentableIso p C).inv

/-- **Strict naturality of `classifierCoefficientMap`**: precomposition on the classifier side
strictly intertwines `classifierCoefficientMap` with `coefficientRestrictionMap`. -/
private theorem classifierCoefficientPre_comp_map {S : SSet.{u + 1}} (p : S ⟶ catInfinity.{u}.op)
    (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (hp : CartesianFibrationClassifiedBy Z p) {C D : SmallQuasicategory.{u}} (k : C.1 ⟶ D.1) :
    classifierCoefficientPre p k ≫ classifierCoefficientMap p Z hZ hp C =
      classifierCoefficientMap p Z hZ hp D ≫
        coefficientRestrictionMap ((SSet.uliftFunctor.{u + 1, u}).map k) Z := by
  apply (MarkedSSet.coefficientOverHomEquiv (catInfinity.lift C) _ Z).symm.injective
  rw [classifierCoefficientMap_family, coefficientRestrictionMap_family,
    ← Category.id_comp (classifierCoefficientMap p Z hZ hp D), classifierCoefficientMap_family]
  rw [classifierCoefficientPre, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.id_comp]
  let φ := ambientClassifierLabel p
  let pre := (coherentUnstraighteningFunctor φ).map (coefficientRepresentablePre k)
  let eD := (classifierCoefficientRepresentableIso p D).hom
  have hParam : MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map (eD ≫ pre)) (𝟙 _) ≫
      coefficientEvaluationFamily p C =
      MarkedSSet.diagramParameterMap (𝟙 _) (MarkedSSet.flat.map ((SSet.uliftFunctor.{u + 1, u}).map k)) ≫
        MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map eD) (𝟙 _) ≫
        coefficientEvaluationFamily p D := by
    have hComp1 := (MarkedSSet.sharpCoefficientParameter S (catInfinity.lift C)).map_comp eD pre
    have hSwap : MarkedSSet.diagramParameterMap (𝟙 _)
          (MarkedSSet.flat.map ((SSet.uliftFunctor.{u + 1, u}).map k)) ≫
        MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map eD) (𝟙 _) =
        MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map eD) (𝟙 _) ≫
          MarkedSSet.diagramParameterMap (𝟙 _)
            (MarkedSSet.flat.map ((SSet.uliftFunctor.{u + 1, u}).map k)) := by
      apply Over.OverMorphism.ext
      change (𝟙 _ ⊗ₘ MarkedSSet.flat.map _) ≫ (((MarkedSSet.sharpOver S).map eD).left ⊗ₘ 𝟙 _) =
        (((MarkedSSet.sharpOver S).map eD).left ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ MarkedSSet.flat.map _)
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
        Category.comp_id, Category.id_comp]
    rw [← Category.assoc _ _ (coefficientEvaluationFamily p D), hSwap, Category.assoc]
    change MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map (eD ≫ pre)) (𝟙 _) ≫ _ = _
    have hSplit : MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map (eD ≫ pre)) (𝟙 _) =
        MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map eD) (𝟙 _) ≫
          MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map pre) (𝟙 _) := hComp1
    rw [hSplit, Category.assoc]
    congr 1
    apply Over.OverMorphism.ext; apply MarkedSSet.hom_ext
    change (pre.left ⊗ₘ 𝟙 (catInfinity.lift C)) ≫
        coherentUnstraighteningParameterizedMap (coefficientRepresentable C).presheaf φ
          (coefficientEvaluation C) =
      (𝟙 _ ⊗ₘ (SSet.uliftFunctor.{u + 1, u}).map k) ≫
        coherentUnstraighteningParameterizedMap (coefficientRepresentable D).presheaf φ
          (coefficientEvaluation D)
    rw [tensorHom_id, id_tensorHom]
    have hL : (pre.left ▷ catInfinity.lift C) ≫
        coherentUnstraighteningParameterizedMap (coefficientRepresentable C).presheaf φ
          (coefficientEvaluation C) =
        coherentUnstraighteningParameterizedMap (coefficientRepresentable D).presheaf φ
          ((SimplicialPresheaf.ParameterizedTransformation.ofTransformation
            (coefficientRepresentable D).presheaf (catInfinity.lift C) (coefficientRepresentablePre k)).comp
            (coefficientEvaluation C)) := by
      rw [coherentUnstraighteningParameterizedMap_comp,
        coherentUnstraighteningParameterizedMap_ofTransformation]
      have hLift : lift (fst _ _ ≫ (coherentUnstraighteningMap φ (coefficientRepresentablePre k)).left)
          (snd _ _) = pre.left ▷ catInfinity.lift C := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [pre, coherentUnstraighteningFunctor]
      rw [hLift]
    have hR : ((coefficientRepresentable D).presheaf.unstraightening φ).left ◁
        ((SSet.uliftFunctor.{u + 1, u}).map k) ≫
        coherentUnstraighteningParameterizedMap (coefficientRepresentable D).presheaf φ
          (coefficientEvaluation D) =
        coherentUnstraighteningParameterizedMap (coefficientRepresentable D).presheaf φ
          ((coefficientEvaluation D).reparameterize ((SSet.uliftFunctor.{u + 1, u}).map k)) :=
      (coherentUnstraighteningParameterizedMap_reparameterize _ _ _ _).symm
    rw [hL, hR]
    congr 1
    apply SimplicialPresheaf.ParameterizedTransformation.ext
    funext x
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
    rcases p with ⟨h, c⟩
    have hActComp := ConcreteCategory.congr_hom
      (NatTrans.congr_app (ambientMarkedEvaluation.{u}.diagram.presheaf.action_comp x
        (coefficientObject D) (coefficientObject C)) d)
      ⟨h, (catInfinity.homPointEquiv C D k).app d PUnit.unit, c⟩
    have hEvalK := ConcreteCategory.congr_hom (NatTrans.congr_app (eval_at_homPointEquiv k) d) c
    exact hActComp.trans (congrArg (fun v ↦ (ambientMarkedEvaluation.{u}.diagram.presheaf.action x
      (coefficientObject D)).app d ⟨h, v⟩) hEvalK)
  rw [← Category.assoc, ← Category.assoc, hParam]
  simp only [Category.assoc]; rfl

/-! #### 5a-3: Base-change naturality of `coherentUnstraighteningFunctor` and ambient `preAmb` -/

/-- Source-change isomorphism for `coherentUnstraighteningFunctor`, obtained by taking right
adjoints of `coherentStraighteningSourceChange`. -/
private def coherentUnstraighteningSourceChangeIso {T S : SSet.{v}} {B : SmallSimplicialCategory.{v}}
    (b : T ⟶ S) (ψ : coherentRealization.obj S ⟶ B) :
    coherentUnstraighteningFunctor ψ ⋙ Over.pullback b ≅
      coherentUnstraighteningFunctor (coherentRealization.map b ≫ ψ) :=
  Adjunction.rightAdjointUniq
    (((Over.mapPullbackAdj b).comp (coherentStraighteningAdjunction ψ)).ofNatIsoLeft
      (coherentStraighteningSourceChange b ψ))
    (coherentStraighteningAdjunction (coherentRealization.map b ≫ ψ))

/-- Pullback pasting isomorphism for `coherentUnstraightening`. -/
private def coherentUnstraighteningBaseChangeIso {T S : SSet.{v}} {B : SmallSimplicialCategory.{v}}
    (b : T ⟶ S) (ψ : coherentRealization.obj S ⟶ B) (a : B) :
    (Over.pullback b).obj (coherentUnstraightening ψ a) ≅
      coherentUnstraightening (coherentRealization.map b ≫ ψ) a := by
  let f := simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)
  let g := (coherentRealizationAdjunction.homEquiv S B) ψ
  have hBase : b ≫ g = (coherentRealizationAdjunction.homEquiv T B) (coherentRealization.map b ≫ ψ) :=
    (coherentRealizationAdjunction.homEquiv_naturality_left b ψ).symm
  let e : pullback (pullback.snd f g) b ≅
      pullback f ((coherentRealizationAdjunction.homEquiv T B) (coherentRealization.map b ≫ ψ)) :=
    pullbackLeftPullbackSndIso f g b ≪≫ pullback.congrHom rfl hBase
  exact Over.isoMk e (by
    change (pullbackLeftPullbackSndIso f g b).hom ≫ (pullback.congrHom rfl hBase).hom ≫
      pullback.snd f _ = pullback.snd (pullback.snd f g) b
    rw [show (pullback.congrHom rfl hBase).hom ≫ pullback.snd f _ = pullback.snd f (b ≫ g) by
      simp [pullback.congrHom]]
    exact (IsPullback.of_hasPullback (pullback.snd f g) b |>.paste_horiz
      (IsPullback.of_hasPullback f g)).isoPullback_hom_snd)

private theorem coherentUnstraighteningBaseChangeIso_hom_fst {T S : SSet.{v}}
    {B : SmallSimplicialCategory.{v}} (b : T ⟶ S) (ψ : coherentRealization.obj S ⟶ B) (a : B) :
    (coherentUnstraighteningBaseChangeIso b ψ a).hom.left ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
          ((coherentRealizationAdjunction.homEquiv T B) (coherentRealization.map b ≫ ψ)) =
      pullback.fst (coherentUnstraightening ψ a).hom b ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
          ((coherentRealizationAdjunction.homEquiv S B) ψ) := by
  dsimp only [coherentUnstraighteningBaseChangeIso, Over.isoMk]
  change ((pullbackLeftPullbackSndIso _ _ b).hom ≫ (pullback.congrHom rfl _).hom) ≫
    pullback.fst _ _ = _
  rw [Category.assoc, show (pullback.congrHom rfl _).hom ≫ pullback.fst _ _ = pullback.fst _ _ by
    simp [pullback.congrHom]]
  exact (IsPullback.of_hasPullback (coherentUnstraightening ψ a).hom b |>.paste_horiz
    (IsPullback.of_hasPullback _ _)).isoPullback_hom_fst

private theorem coherentStraighteningSourceChange_inv_component_local {T S : SSet.{v}}
    {B : SmallSimplicialCategory.{v}} (b : T ⟶ S) (ψ : coherentRealization.obj S ⟶ B)
    (P : Over T) (x : B) :
    SimplicialPresheafDiagram.component ((coherentStraighteningSourceChange b ψ).inv.app P) x =
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap
        (coherentRelativeConeSourceChange b ψ P.hom).inv
        (by
          have h := congrArg (fun k : B ⟶ coherentRelativeCone P.hom (coherentRealization.map b ≫ ψ) ↦
            k.obj x) (coherentRelativeConeSourceChange_base b ψ P.hom)
          have hInv := congrArg (fun k ↦ k.obj (coherentRelativeConeBase (P.hom ≫ b) ψ |>.obj x))
            (coherentRelativeConeSourceChange b ψ P.hom).hom_inv_id
          exact (congrArg ((coherentRelativeConeSourceChange b ψ P.hom).inv.obj) h.symm).trans hInv)
        (by
          have h := coherentRelativeConeSourceChange_apex b ψ P.hom
          have hInv := congrArg (fun k ↦ k.obj (coherentRelativeConeApex (P.hom ≫ b) ψ))
            (coherentRelativeConeSourceChange b ψ P.hom).hom_inv_id
          exact (congrArg ((coherentRelativeConeSourceChange b ψ P.hom).inv.obj) h.symm).trans hInv) := by
  have hL : SimplicialPresheafDiagram.component ((coherentStraighteningSourceChange b ψ).hom.app P) x ≫
      SimplicialPresheafDiagram.component ((coherentStraighteningSourceChange b ψ).inv.app P) x = 𝟙 _ := by
    rw [← SimplicialPresheafDiagram.component_comp,
      (coherentStraighteningSourceChange b ψ).hom_inv_id_app P,
      SimplicialPresheafDiagram.component_id]
  have ha : (coherentRelativeConeSourceChange b ψ P.hom).inv.obj
      ((coherentRelativeConeBase P.hom (coherentRealization.map b ≫ ψ)).obj x) =
      (coherentRelativeConeBase (P.hom ≫ b) ψ).obj x := by
    have h := congrArg (fun k : B ⟶ coherentRelativeCone P.hom (coherentRealization.map b ≫ ψ) ↦
      k.obj x) (coherentRelativeConeSourceChange_base b ψ P.hom)
    have hInv := congrArg (fun k ↦ k.obj ((coherentRelativeConeBase (P.hom ≫ b) ψ).obj x))
      (coherentRelativeConeSourceChange b ψ P.hom).hom_inv_id
    exact (congrArg ((coherentRelativeConeSourceChange b ψ P.hom).inv.obj) h.symm).trans hInv
  have hb : (coherentRelativeConeSourceChange b ψ P.hom).inv.obj
      (coherentRelativeConeApex P.hom (coherentRealization.map b ≫ ψ)) =
      coherentRelativeConeApex (P.hom ≫ b) ψ := by
    have h := coherentRelativeConeSourceChange_apex b ψ P.hom
    have hInv := congrArg (fun k ↦ k.obj (coherentRelativeConeApex (P.hom ≫ b) ψ))
      (coherentRelativeConeSourceChange b ψ P.hom).hom_inv_id
    exact (congrArg ((coherentRelativeConeSourceChange b ψ P.hom).inv.obj) h.symm).trans hInv
  have hR : SimplicialPresheafDiagram.component ((coherentStraighteningSourceChange b ψ).hom.app P) x ≫
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap
        (coherentRelativeConeSourceChange b ψ P.hom).inv ha hb = 𝟙 _ := by
    rw [coherentStraighteningSourceChange_hom_component]
    have hComp := LeanFormalizations.Quasicategories.RightMappingComparison.homMap_comp
      (F := (coherentRelativeConeSourceChange b ψ P.hom).hom)
      (G := (coherentRelativeConeSourceChange b ψ P.hom).inv)
      (H := EnrichedFunctor.id SSet.{v} _) (coherentRelativeConeSourceChange b ψ P.hom).hom_inv_id
      (congrArg (fun k : B ⟶ coherentRelativeCone P.hom (coherentRealization.map b ≫ ψ) ↦ k.obj x)
        (coherentRelativeConeSourceChange_base b ψ P.hom))
      (coherentRelativeConeSourceChange_apex b ψ P.hom) ha hb rfl rfl
    exact hComp
  have : IsIso (SimplicialPresheafDiagram.component ((coherentStraighteningSourceChange b ψ).hom.app P) x) :=
    ⟨⟨SimplicialPresheafDiagram.component ((coherentStraighteningSourceChange b ψ).inv.app P) x,
      hL, by rw [← SimplicialPresheafDiagram.component_comp,
        (coherentStraighteningSourceChange b ψ).inv_hom_id_app P,
        SimplicialPresheafDiagram.component_id]⟩⟩
  exact (cancel_epi _).1 (hL.trans hR.symm)

private theorem coherentUnstraighteningSourceChangeIso_representable {T S : SSet.{v}}
    {B : SmallSimplicialCategory.{v}} (b : T ⟶ S) (ψ : coherentRealization.obj S ⟶ B) (a : B) :
    (coherentUnstraighteningSourceChangeIso b ψ).hom.app (coherentRepresentableDiagram a) ≫
        (coherentRepresentableUnstraighteningIso (coherentRealization.map b ≫ ψ) a).hom =
      (Over.pullback b).map (coherentRepresentableUnstraighteningIso ψ a).hom ≫
        (coherentUnstraighteningBaseChangeIso b ψ a).hom := by
  let φ := coherentRealization.map b ≫ ψ
  let P := (Over.pullback b).obj (coherentRepresentableUnstraightening ψ a)
  let eUnst := coherentUnstraighteningSourceChangeIso b ψ
  let eIdφ : coherentUnstraightening (φ ≫ 𝟙 B) a ≅ coherentUnstraightening φ a :=
    eqToIso (congrArg (fun ξ ↦ coherentUnstraightening ξ a) (Category.comp_id φ))
  let eIdψ : coherentUnstraightening (ψ ≫ 𝟙 B) a ≅ coherentUnstraightening ψ a :=
    eqToIso (congrArg (fun ξ ↦ coherentUnstraightening ξ a) (Category.comp_id ψ))
  let compφ := coherentRepresentableUnstraighteningComparison φ a
  let compψ := coherentRepresentableUnstraighteningComparison ψ a
  have hIsoφ : (coherentRepresentableUnstraighteningIso φ a).hom = compφ ≫ eIdφ.hom := rfl
  have hIsoψ : (coherentRepresentableUnstraighteningIso ψ a).hom = compψ ≫ eIdψ.hom := rfl
  rw [hIsoφ, hIsoψ]
  let m : Over.mk P.hom ⟶ P := Over.homMk (𝟙 P.left) (Category.id_comp _)
  have hExtOver : ∀ (u v : P ⟶ coherentUnstraightening (φ ≫ 𝟙 B) a),
      m ≫ u = m ≫ v → u = v := fun u v h ↦
    Over.OverMorphism.ext (by
      have h' := congrArg Over.Hom.left h
      change 𝟙 P.left ≫ u.left = 𝟙 P.left ≫ v.left at h'
      rwa [Category.id_comp, Category.id_comp] at h')
  rw [← Category.assoc]
  have hRHS : ((Over.pullback b).map (compψ ≫ eIdψ.hom)) ≫
      (coherentUnstraighteningBaseChangeIso b ψ a).hom =
      (((Over.pullback b).map compψ) ≫ (Over.pullback b).map eIdψ.hom ≫
        (coherentUnstraighteningBaseChangeIso b ψ a).hom ≫ eIdφ.inv) ≫ eIdφ.hom := by
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hRHS]
  congr 1
  apply hExtOver
  apply (coherentUnstraighteningHomEquiv P.hom φ (𝟙 B) a).injective
  let F₁ := coherentUnstraighteningHomEquiv P.hom φ (𝟙 B) a (m ≫ eUnst.hom.app (coherentRepresentableDiagram a) ≫ compφ)
  let F₂ := coherentUnstraighteningHomEquiv P.hom φ (𝟙 B) a
    (m ≫ (Over.pullback b).map compψ ≫ (Over.pullback b).map eIdψ.hom ≫
      (coherentUnstraighteningBaseChangeIso b ψ a).hom ≫ eIdφ.inv)
  change F₁ = F₂
  -- Compare `F₁` and `F₂` via `homMap` using bijectivity of `relativeEvalMarked`.
  obtain ⟨g₁, hg₁⟩ := (relativeEvalMarked_bijective P.hom φ (𝟙 B) a).2 F₁
  obtain ⟨g₂, hg₂⟩ := (relativeEvalMarked_bijective P.hom φ (𝟙 B) a).2 F₂
  rw [← hg₁, ← hg₂]
  congr 1
  apply (coherentStraighteningMarkedEquiv P.hom φ (enrichedHomPresheaf (𝟙 B) a)).injective
  apply SimplicialPresheaf.Transformation.ext_mapValue
  intro x
  change SimplicialPresheaf.Transformation.mapValue
      (coherentStraighteningMarkedToTransformation P.hom φ _ g₁) x =
    SimplicialPresheaf.Transformation.mapValue
      (coherentStraighteningMarkedToTransformation P.hom φ _ g₂) x
  rw [markedToTransformation_value, markedToTransformation_value,
    ← relativeEvalMarked_forward, ← relativeEvalMarked_forward]
  have hEq1 : ∀ {H₁ H₂ : {F : coherentRelativeCone P.hom φ ⟶ B //
      coherentRelativeConeBase P.hom φ ≫ F = 𝟙 B ∧ F.obj (coherentRelativeConeApex P.hom φ) = a}},
      H₁ = H₂ →
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap H₁.val
        (congrArg (fun k : B ⟶ B ↦ k.obj x) H₁.property.1) H₁.property.2 =
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap H₂.val
        (congrArg (fun k : B ⟶ B ↦ k.obj x) H₂.property.1) H₂.property.2 := by
    rintro _ _ rfl; rfl
  rw [hEq1 hg₁, hEq1 hg₂]
  -- Compute `F₁`'s homMap via `coherentRepresentableUnstraighteningComparison_probe` + `rightAdjointUniq`.
  let m' : (Over.map b).obj (Over.mk P.hom) ⟶ coherentRepresentableUnstraightening ψ a :=
    ((Over.mapPullbackAdj b).homEquiv (Over.mk P.hom) (coherentRepresentableUnstraightening ψ a)).symm m
  have hF₁_eq : F₁ = relativeEvalMarked P.hom φ (𝟙 B) a
      (coherentUnstraighteningHomEquiv P.hom φ
        (SimplicialPresheaf.Correspondence.inclusion (enrichedHomPresheaf (𝟙 B) a))
        (SimplicialPresheaf.Correspondence.apex (enrichedHomPresheaf (𝟙 B) a))
        (m ≫ eUnst.hom.app (coherentRepresentableDiagram a))) := by
    dsimp only [F₁]
    rw [← Category.assoc, coherentRepresentableUnstraighteningComparison_probe]
    exact (coherentUnstraighteningHomEquiv P.hom φ (𝟙 B) a).apply_symm_apply _
  have hLHS : LeanFormalizations.Quasicategories.RightMappingComparison.homMap F₁.val
      (congrArg (fun k : B ⟶ B ↦ k.obj x) F₁.property.1) F₁.property.2 =
      SimplicialPresheafDiagram.component
        ((coherentStraighteningSourceChange b ψ).inv.app (Over.mk P.hom) ≫
          coherentStraighteningHomEquiv ψ ((Over.map b).obj (Over.mk P.hom))
            (coherentRepresentableDiagram a) m') x := by
    rw [hEq1 hF₁_eq, relativeEvalMarked_forward]
    have hComp := coherentStraighteningHomEquiv_mk_component φ P.hom (coherentRepresentableDiagram a)
      (m ≫ eUnst.hom.app (coherentRepresentableDiagram a)) x
    dsimp only at hComp
    refine hComp.symm.trans (congrArg (fun τ ↦ SimplicialPresheafDiagram.component τ x) ?_)
    -- By `Adjunction.rightAdjointUniq`:
    let adj₁ := ((Over.mapPullbackAdj b).comp (coherentStraighteningAdjunction ψ)).ofNatIsoLeft
      (coherentStraighteningSourceChange b ψ)
    let adj₂ := coherentStraighteningAdjunction φ
    have hUniq : (adj₂.homEquiv (Over.mk P.hom) (coherentRepresentableDiagram a)).symm
        (m ≫ eUnst.hom.app (coherentRepresentableDiagram a)) =
        (adj₁.homEquiv (Over.mk P.hom) (coherentRepresentableDiagram a)).symm m :=
      (adj₂.homEquiv_naturality_left_symm m (eUnst.hom.app _)).trans
        ((congrArg (_ ≫ ·) (Adjunction.homEquiv_symm_rightAdjointUniq_hom_app adj₁ adj₂ _)).trans
          (adj₁.homEquiv_counit _ _ m).symm)
    have hSym2 : (adj₂.homEquiv (Over.mk P.hom) (coherentRepresentableDiagram a)).symm
        (m ≫ eUnst.hom.app (coherentRepresentableDiagram a)) =
        coherentStraighteningHomEquiv φ (Over.mk P.hom) (coherentRepresentableDiagram a)
          (m ≫ eUnst.hom.app (coherentRepresentableDiagram a)) :=
      coherentStraighteningAdjunction_homEquiv_symm φ _ _ _
    have hSym1 : (adj₁.homEquiv (Over.mk P.hom) (coherentRepresentableDiagram a)).symm m =
        (coherentStraighteningSourceChange b ψ).inv.app (Over.mk P.hom) ≫
          coherentStraighteningHomEquiv ψ ((Over.map b).obj (Over.mk P.hom))
            (coherentRepresentableDiagram a) m' := by
      dsimp only [adj₁]
      rw [Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Adjunction.comp_homEquiv,
        Equiv.symm_trans_apply]
      exact congrArg (_ ≫ ·) (coherentStraighteningAdjunction_homEquiv_symm ψ _ _ m')
    exact hSym2.symm.trans (hUniq.trans hSym1)
  -- Compute `F₂.val = (coherentRelativeConeSourceChange b ψ P.hom).inv ≫ F_ψ.val`.
  let F_ψ := coherentUnstraighteningHomEquiv (P.hom ≫ b) ψ (𝟙 B) a (m' ≫ compψ)
  have hF₂_val : F₂.val = (coherentRelativeConeSourceChange b ψ P.hom).inv ≫ F_ψ.val := by
    apply pushout.hom_ext
    · have hInl : pushout.inl (coherentRealization.map (simplicialJoinInl P.left (Δ[0] : SSet.{v})))
          (coherentRealization.map P.hom ≫ φ) ≫ (coherentRelativeConeSourceChange b ψ P.hom).inv =
          pushout.inl (coherentRealization.map (simplicialJoinInl P.left (Δ[0] : SSet.{v})))
            (coherentRealization.map (P.hom ≫ b) ≫ ψ) := by
        rw [Iso.comp_inv_eq]
        exact (coherentRelativeConeSourceChange_inl b ψ P.hom).symm
      have hL_leg := coherentUnstraighteningHomEquiv_coneLeg P.hom φ (𝟙 B) a
        (m ≫ (Over.pullback b).map compψ ≫ (Over.pullback b).map eIdψ.hom ≫
          (coherentUnstraighteningBaseChangeIso b ψ a).hom ≫ eIdφ.inv)
      have hR_leg := coherentUnstraighteningHomEquiv_coneLeg (P.hom ≫ b) ψ (𝟙 B) a (m' ≫ compψ)
      refine hL_leg.trans ((congrArg (fun k ↦ (coherentRealizationAdjunction.homEquiv _ B).symm
        ((simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) P.left) k).val) ?_).trans
        (hR_leg.symm.trans ((congrArg (· ≫ F_ψ.val) hInl.symm).trans (Category.assoc _ _ _))))
      -- Compare the underlying maps to `simplicialOvercategory (coherentUnstraighteningNervePoint a)`.
      have hEqTo : ∀ {ξ₁ ξ₂ : coherentRealization.obj T ⟶ B} (h : ξ₁ = ξ₂),
          (eqToIso (congrArg (fun ξ ↦ coherentUnstraightening ξ a) h)).inv.left ≫
            pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
              ((coherentRealizationAdjunction.homEquiv T B) ξ₁) =
            pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
              ((coherentRealizationAdjunction.homEquiv T B) ξ₂) := by
        rintro _ _ rfl; exact Category.id_comp _
      have hEqToS : ∀ {ξ₁ ξ₂ : coherentRealization.obj S ⟶ B} (h : ξ₁ = ξ₂),
          (eqToIso (congrArg (fun ξ ↦ coherentUnstraightening ξ a) h)).hom.left ≫
            pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
              ((coherentRealizationAdjunction.homEquiv S B) ξ₂) =
            pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
              ((coherentRealizationAdjunction.homEquiv S B) ξ₁) := by
        rintro _ _ rfl; exact Category.id_comp _
      change (m.left ≫ ((Over.pullback b).map compψ).left ≫ ((Over.pullback b).map eIdψ.hom).left ≫
        (coherentUnstraighteningBaseChangeIso b ψ a).hom.left ≫ eIdφ.inv.left) ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) _ =
        (m'.left ≫ compψ.left) ≫
          pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) _
      simp only [Category.assoc]
      dsimp only [eIdφ]
      rw [hEqTo (Category.comp_id φ), coherentUnstraighteningBaseChangeIso_hom_fst]
      have hPullMap : ∀ {R₁ R₂ : Over S} (k : R₁ ⟶ R₂),
          ((Over.pullback b).map k).left ≫ pullback.fst R₂.hom b =
            pullback.fst R₁.hom b ≫ k.left := fun k ↦ pullback.lift_fst _ _ _
      rw [← Category.assoc ((Over.pullback b).map eIdψ.hom).left, hPullMap eIdψ.hom,
        Category.assoc]
      dsimp only [eIdψ]
      rw [hEqToS (Category.comp_id ψ),
        ← Category.assoc ((Over.pullback b).map compψ).left, hPullMap compψ, Category.assoc]
      have hm' : m'.left = m.left ≫ pullback.fst _ b := by
        dsimp only [m', m]
        rw [(Over.mapPullbackAdj b).homEquiv_counit]
        exact (Category.id_comp _).trans (Category.id_comp _).symm
      rw [hm', Category.assoc]
    · rw [F₂.property.1]
      have hBase : coherentRelativeConeBase P.hom φ ≫ (coherentRelativeConeSourceChange b ψ P.hom).inv =
          coherentRelativeConeBase (P.hom ≫ b) ψ := by
        rw [Iso.comp_inv_eq]
        exact (coherentRelativeConeSourceChange_base b ψ P.hom).symm
      rw [← Category.assoc, hBase, F_ψ.property.1]
  have hRHS_hm : LeanFormalizations.Quasicategories.RightMappingComparison.homMap F₂.val
      (congrArg (fun k : B ⟶ B ↦ k.obj x) F₂.property.1) F₂.property.2 =
      SimplicialPresheafDiagram.component
        ((coherentStraighteningSourceChange b ψ).inv.app (Over.mk P.hom) ≫
          coherentStraighteningHomEquiv ψ ((Over.map b).obj (Over.mk P.hom))
            (coherentRepresentableDiagram a) m') x := by
    rw [SimplicialPresheafDiagram.component_comp,
      coherentStraighteningSourceChange_inv_component_local]
    have hFψ_eq : F_ψ = relativeEvalMarked (P.hom ≫ b) ψ (𝟙 B) a
        (coherentUnstraighteningHomEquiv (P.hom ≫ b) ψ
          (SimplicialPresheaf.Correspondence.inclusion (enrichedHomPresheaf (𝟙 B) a))
          (SimplicialPresheaf.Correspondence.apex (enrichedHomPresheaf (𝟙 B) a)) m') := by
      dsimp only [F_ψ]
      rw [coherentRepresentableUnstraighteningComparison_probe]
      exact (coherentUnstraighteningHomEquiv (P.hom ≫ b) ψ (𝟙 B) a).apply_symm_apply _
    have hFψ_hm : LeanFormalizations.Quasicategories.RightMappingComparison.homMap F_ψ.val
        (congrArg (fun k : B ⟶ B ↦ k.obj x) F_ψ.property.1) F_ψ.property.2 =
        SimplicialPresheafDiagram.component
          (coherentStraighteningHomEquiv ψ ((Over.map b).obj (Over.mk P.hom))
            (coherentRepresentableDiagram a) m') x := by
      have hCong : ∀ {H₁ H₂ : {F : coherentRelativeCone (P.hom ≫ b) ψ ⟶ B //
          coherentRelativeConeBase (P.hom ≫ b) ψ ≫ F = 𝟙 B ∧
            F.obj (coherentRelativeConeApex (P.hom ≫ b) ψ) = a}},
          H₁ = H₂ →
          LeanFormalizations.Quasicategories.RightMappingComparison.homMap H₁.val
            (congrArg (fun k : B ⟶ B ↦ k.obj x) H₁.property.1) H₁.property.2 =
          LeanFormalizations.Quasicategories.RightMappingComparison.homMap H₂.val
            (congrArg (fun k : B ⟶ B ↦ k.obj x) H₂.property.1) H₂.property.2 := by
        rintro _ _ rfl; rfl
      rw [hCong hFψ_eq, relativeEvalMarked_forward]
      exact (coherentStraighteningHomEquiv_mk_component ψ (P.hom ≫ b)
        (coherentRepresentableDiagram a) m' x).symm
    rw [← hFψ_hm]
    exact (LeanFormalizations.Quasicategories.RightMappingComparison.homMap_comp
      hF₂_val.symm _ _ _ _ _ _).symm
  exact hLHS.trans hRHS_hm.symm

/-- The counit coherent label on `ambientOppositeCatInfinity.{u}`. -/
private abbrev ambientCounitLabel :
    coherentRealization.obj ambientOppositeCatInfinity.{u} ⟶ ambientOppositeQuasicategories.{u} :=
  coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u}

private theorem ambientCounitLabel_homEquiv :
    (coherentRealizationAdjunction.homEquiv _ _) ambientCounitLabel.{u} =
      𝟙 ambientOppositeCatInfinity.{u} := by
  have h : (coherentRealizationAdjunction.homEquiv _ _).symm (𝟙 ambientOppositeCatInfinity.{u}) =
      ambientCounitLabel.{u} := by
    rw [coherentRealizationAdjunction.homEquiv_counit, coherentRealization.map_id, Category.id_comp]
  rw [← h, Equiv.apply_symm_apply]

/-- Pullback-by-identity iso identifying `Over(op C)` with `coherentUnstraightening ambientCounitLabel (op C)`. -/
private def overPointToCoherentIso (C : SmallQuasicategory.{u}) :
    Over.mk (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject C))) ≅
      coherentUnstraightening ambientCounitLabel.{u} (coefficientObject C) := by
  let f := simplicialOvercategoryProjection
    (coherentUnstraighteningNervePoint (coefficientObject C))
  let hPb : IsPullback (𝟙 _) f f ((coherentRealizationAdjunction.homEquiv _ _) ambientCounitLabel.{u}) :=
    (IsPullback.of_id_fst (f := f)).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [ambientCounitLabel_homEquiv])
  exact Over.isoMk hPb.isoPullback hPb.isoPullback_hom_snd

private theorem overPointToCoherentIso_hom_fst (C : SmallQuasicategory.{u}) :
    (overPointToCoherentIso C).hom.left ≫
      pullback.fst (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject C)))
        ((coherentRealizationAdjunction.homEquiv _ _) ambientCounitLabel.{u}) = 𝟙 _ := by
  dsimp only [overPointToCoherentIso, Over.isoMk]
  change (IsPullback.isoPullback _).hom ≫ pullback.fst _ _ = _
  rw [IsPullback.isoPullback_hom_fst]
  rfl

/-- Identification of the point slice `Over(op C)` over `ambientOppositeCatInfinity` with the
coherent unstraightening of `coefficientRepresentable C`. -/
private def overPointUnstraighteningIso (C : SmallQuasicategory.{u}) :
    Over.mk (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject C))) ≅
      coherentRepresentableUnstraightening ambientCounitLabel.{u} (coefficientObject C) :=
  overPointToCoherentIso C ≪≫
    (coherentRepresentableUnstraighteningIso ambientCounitLabel.{u} (coefficientObject C)).symm

/-- Ambient precomposition map `Over(op D) ⟶ Over(op C)` over `ambientOppositeCatInfinity.{u}`
induced by `k : C.1 ⟶ D.1`. -/
private def preAmb {C D : SmallQuasicategory.{u}} (k : C.1 ⟶ D.1) :
    Over.mk (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject D))) ⟶
      Over.mk (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject C))) :=
  (overPointUnstraighteningIso D).hom ≫
    (coherentUnstraighteningFunctor ambientCounitLabel.{u}).map (coefficientRepresentablePre k) ≫
    (overPointUnstraighteningIso C).inv

/-- Canonical isomorphism over `S` identifying the pullback of `Over(op C)` along
`pAmb = p ≫ catInfinity.oppositeIso.hom` with `classifierCoefficientOver p C`. -/
private def classifierOverAmbIso {S : SSet.{u + 1}} (p : S ⟶ catInfinity.{u}.op)
    (C : SmallQuasicategory.{u}) :
    (Over.pullback (p ≫ catInfinity.oppositeIso.{u}.hom)).obj
        (Over.mk (simplicialOvercategoryProjection
          (coherentUnstraighteningNervePoint (coefficientObject C)))) ≅
      classifierCoefficientOver p C := by
  let b := p ≫ catInfinity.oppositeIso.{u}.hom
  let f := simplicialOvercategoryProjection
    (coherentUnstraighteningNervePoint (coefficientObject C))
  have hb : coherentRealization.map b ≫ ambientCounitLabel.{u} = ambientClassifierLabel p :=
    (coherentRealizationAdjunction.homEquiv_counit _ _ b).symm
  let e1 : (Over.pullback b).obj (Over.mk f) ≅
      coherentUnstraightening (ambientClassifierLabel p) (coefficientObject C) := by
    have hBase : b = (coherentRealizationAdjunction.homEquiv S _) (ambientClassifierLabel p) :=
      (Equiv.apply_symm_apply _ _).symm
    let ePull : pullback f b ≅
        pullback f ((coherentRealizationAdjunction.homEquiv S _) (ambientClassifierLabel p)) :=
      pullback.congrHom rfl hBase
    exact Over.isoMk ePull (by
      change (pullback.congrHom rfl hBase).hom ≫ pullback.snd f _ = pullback.snd f b
      simp [pullback.congrHom])
  exact e1 ≪≫
    (coherentRepresentableUnstraighteningIso (ambientClassifierLabel p) (coefficientObject C)).symm ≪≫
    (classifierCoefficientRepresentableIso p C).symm

/-- Pulling `preAmb k` back along `p ≫ catInfinity.oppositeIso.hom` strictly recovers
`classifierCoefficientPre p k` under `classifierOverAmbIso`. -/
private theorem preAmb_pullback {S : SSet.{u + 1}} (p : S ⟶ catInfinity.{u}.op)
    {C D : SmallQuasicategory.{u}} (k : C.1 ⟶ D.1) :
    (Over.pullback (p ≫ catInfinity.oppositeIso.{u}.hom)).map (preAmb k) ≫
        (classifierOverAmbIso p C).hom =
      (classifierOverAmbIso p D).hom ≫ classifierCoefficientPre p k := by
  let b := p ≫ catInfinity.oppositeIso.{u}.hom
  let ψ := ambientCounitLabel.{u}
  have hb : coherentRealization.map b ≫ ψ = ambientClassifierLabel p :=
    (coherentRealizationAdjunction.homEquiv_counit _ _ b).symm
  let eEq : coherentUnstraighteningFunctor (coherentRealization.map b ≫ ψ) ≅
      coherentUnstraighteningFunctor (ambientClassifierLabel p) :=
    eqToIso (congrArg coherentUnstraighteningFunctor hb)
  let eUnst : coherentUnstraighteningFunctor ψ ⋙ Over.pullback b ≅
      coherentUnstraighteningFunctor (ambientClassifierLabel p) :=
    coherentUnstraighteningSourceChangeIso b ψ ≪≫ eEq
  have hCompat (A : SmallQuasicategory.{u}) :
      (Over.pullback b).map (overPointUnstraighteningIso A).hom ≫
        eUnst.hom.app (coefficientRepresentable A) =
      (classifierOverAmbIso p A).hom ≫ (classifierCoefficientRepresentableIso p A).hom := by
    -- Unfold `overPointUnstraighteningIso` and `classifierOverAmbIso`, and reduce to
    -- `coherentUnstraighteningSourceChangeIso_representable`.
    let fA := simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject A))
    have hRep := coherentUnstraighteningSourceChangeIso_representable b ψ (coefficientObject A)
    have hRepInv : (Over.pullback b).map
          (coherentRepresentableUnstraighteningIso ψ (coefficientObject A)).inv ≫
        (coherentUnstraighteningSourceChangeIso b ψ).hom.app (coefficientRepresentable A) =
        (coherentUnstraighteningBaseChangeIso b ψ (coefficientObject A)).hom ≫
          (coherentRepresentableUnstraighteningIso (coherentRealization.map b ≫ ψ)
            (coefficientObject A)).inv := by
      rw [Iso.eq_comp_inv, Category.assoc, hRep, ← Category.assoc,
        ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    have hEqRep : eEq.hom.app (coefficientRepresentable A) =
        (coherentRepresentableUnstraighteningIso (coherentRealization.map b ≫ ψ)
          (coefficientObject A)).hom ≫
        eqToHom (congrArg (fun ξ ↦ coherentUnstraightening ξ (coefficientObject A)) hb) ≫
        (coherentRepresentableUnstraighteningIso (ambientClassifierLabel p)
          (coefficientObject A)).inv := by
      -- Prove generically by `subst` on `hb`.
      have key : ∀ {ξ₁ ξ₂ : coherentRealization.obj S ⟶ ambientOppositeQuasicategories.{u}}
          (h : ξ₁ = ξ₂),
          (eqToIso (congrArg coherentUnstraighteningFunctor h)).hom.app (coefficientRepresentable A) =
            (coherentRepresentableUnstraighteningIso ξ₁ (coefficientObject A)).hom ≫
            eqToHom (congrArg (fun ξ ↦ coherentUnstraightening ξ (coefficientObject A)) h) ≫
            (coherentRepresentableUnstraighteningIso ξ₂ (coefficientObject A)).inv := by
        rintro _ _ rfl
        simp
      exact key hb
    -- Compare the two maps `(Over.pullback b).obj (Over.mk fA) ⟶ coherentUnstraightening (ambientClassifierLabel p) (coefficientObject A)`.
    dsimp only [overPointUnstraighteningIso, classifierOverAmbIso, eUnst, Iso.trans_hom,
      Iso.symm_hom, NatTrans.comp_app]
    rw [CategoryTheory.Functor.map_comp, Category.assoc,
      ← Category.assoc ((Over.pullback b).map (coherentRepresentableUnstraighteningIso ψ _).inv),
      hRepInv, Category.assoc, Category.assoc, hEqRep, ← Category.assoc,
      Iso.inv_hom_id_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← Category.assoc, ← Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · -- Both sides project to `pullback.fst fA b`.
      let eqHb : coherentUnstraightening (coherentRealization.map b ≫ ψ) (coefficientObject A) ⟶
          coherentUnstraightening (ambientClassifierLabel p) (coefficientObject A) :=
        eqToHom (congrArg (fun ξ ↦ coherentUnstraightening ξ (coefficientObject A)) hb)
      have hL1 : eqHb.left ≫
          pullback.fst fA ((coherentRealizationAdjunction.homEquiv S _) (ambientClassifierLabel p)) =
          pullback.fst fA ((coherentRealizationAdjunction.homEquiv S _) (coherentRealization.map b ≫ ψ)) := by
        have key : ∀ {ξ₁ ξ₂ : coherentRealization.obj S ⟶ ambientOppositeQuasicategories.{u}} (h : ξ₁ = ξ₂),
            (eqToHom (congrArg (fun ξ ↦ coherentUnstraightening ξ (coefficientObject A)) h)).left ≫
              pullback.fst fA ((coherentRealizationAdjunction.homEquiv S _) ξ₂) =
            pullback.fst fA ((coherentRealizationAdjunction.homEquiv S _) ξ₁) := by
          rintro _ _ rfl; exact Category.id_comp _
        exact key hb
      let eCong : pullback fA b ≅
          pullback fA ((coherentRealizationAdjunction.homEquiv S _) (ambientClassifierLabel p)) :=
        pullback.congrHom rfl (Equiv.apply_symm_apply _ _).symm
      change ((((Over.pullback b).map (overPointToCoherentIso A).hom).left ≫
        (coherentUnstraighteningBaseChangeIso b ψ _).hom.left) ≫ eqHb.left) ≫ pullback.fst fA _ =
        eCong.hom ≫ pullback.fst fA _
      simp only [Category.assoc]
      rw [hL1, coherentUnstraighteningBaseChangeIso_hom_fst,
        show eCong.hom ≫ pullback.fst fA _ = pullback.fst fA b by
          dsimp only [eCong, pullback.congrHom]; exact pullback.lift_fst _ _ _]
      have hPull : ((Over.pullback b).map (overPointToCoherentIso A).hom).left ≫
          pullback.fst (coherentUnstraightening ψ (coefficientObject A)).hom b =
          pullback.fst fA b ≫ (overPointToCoherentIso A).hom.left := pullback.lift_fst _ _ _
      rw [← Category.assoc, hPull, Category.assoc]
      exact (congrArg (pullback.fst fA b ≫ ·) (overPointToCoherentIso_hom_fst A)).trans
        (Category.comp_id _)
    · -- Both sides have the same `.w` over `S`.
      have hL := Over.w ((Over.pullback b).map (overPointToCoherentIso A).hom ≫
        (coherentUnstraighteningBaseChangeIso b ψ (coefficientObject A)).hom ≫
        eqToHom (congrArg (fun ξ ↦ coherentUnstraightening ξ (coefficientObject A)) hb))
      have hR : (pullback.congrHom (f₁ := fA) (g₁ := b) rfl (Equiv.apply_symm_apply _ _).symm).hom ≫
          pullback.snd fA ((coherentRealizationAdjunction.homEquiv S _) (ambientClassifierLabel p)) =
          pullback.snd fA b := by
        dsimp only [pullback.congrHom]; exact pullback.lift_snd _ _ _
      exact hL.trans hR.symm
  -- Assemble from naturality of `eUnst.hom` and `hCompat`.
  dsimp only [preAmb, classifierCoefficientPre]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  have hCompatC_inv : (Over.pullback b).map (overPointUnstraighteningIso C).inv ≫
      (classifierOverAmbIso p C).hom =
      eUnst.hom.app (coefficientRepresentable C) ≫ (classifierCoefficientRepresentableIso p C).inv := by
    apply (cancel_epi ((Over.pullback b).map (overPointUnstraighteningIso C).hom)).1
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc, hCompat C,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  calc (Over.pullback b).map (overPointUnstraighteningIso D).hom ≫
        (Over.pullback b).map ((coherentUnstraighteningFunctor ψ).map (coefficientRepresentablePre k)) ≫
        (Over.pullback b).map (overPointUnstraighteningIso C).inv ≫ (classifierOverAmbIso p C).hom
    _ = (Over.pullback b).map (overPointUnstraighteningIso D).hom ≫
        ((Over.pullback b).map ((coherentUnstraighteningFunctor ψ).map (coefficientRepresentablePre k)) ≫
          eUnst.hom.app (coefficientRepresentable C)) ≫
        (classifierCoefficientRepresentableIso p C).inv := by
        rw [hCompatC_inv]; simp only [Category.assoc]
    _ = ((Over.pullback b).map (overPointUnstraighteningIso D).hom ≫
          eUnst.hom.app (coefficientRepresentable D)) ≫
        (coherentUnstraighteningFunctor (ambientClassifierLabel p)).map (coefficientRepresentablePre k) ≫
        (classifierCoefficientRepresentableIso p C).inv := by
        have hNat : (Over.pullback b).map
            ((coherentUnstraighteningFunctor ψ).map (coefficientRepresentablePre k)) ≫
            eUnst.hom.app (coefficientRepresentable C) =
            eUnst.hom.app (coefficientRepresentable D) ≫
              (coherentUnstraighteningFunctor (ambientClassifierLabel p)).map
                (coefficientRepresentablePre k) :=
          eUnst.hom.naturality (coefficientRepresentablePre k)
        rw [hNat]; simp only [Category.assoc]
    _ = (classifierOverAmbIso p D).hom ≫
        (classifierCoefficientRepresentableIso p D).hom ≫
        (coherentUnstraighteningFunctor (ambientClassifierLabel p)).map (coefficientRepresentablePre k) ≫
        (classifierCoefficientRepresentableIso p C).inv := by
        rw [hCompat D]; simp only [Category.assoc]

/-- `fiberVertexHom` is injective on vertices of `rightMappingSpace`. -/
private theorem fiberVertexHom_injective (A Z : SmallQuasicategory.{u + 1}) :
    Function.Injective (fiberVertexHom A Z) := by
  intro w₁ w₂ h
  have h1 := (coherentNerveEdgeEquiv (show ambientOppositeQuasicategories.{u + 1} from op Z) (op A)).injective h
  have h2 := congrArg Subtype.val h1
  have h3 := (cancel_epi (simplicialJoinStdIso.{u + 2} 0 0).inv).1 h2
  have h4 := (simplicialOvercategoryFiberHomEquiv _ _ Δ[0]).injective (Subtype.ext h3)
  exact SSet.yonedaEquiv.symm.injective h4

/-- Any two homotopic points of `Δ[1]` are strictly equal (since `Δ[1]` is the nerve of `Fin 2`,
where all isomorphisms are identities). -/
private theorem areHomotopic_eq_of_stdSimplex_one {f g : (Δ[0] : SSet.{v}) ⟶ (Δ[1] : SSet.{v})}
    (h : AreHomotopic f g) : f = g := by
  obtain ⟨iso⟩ := h
  let ev : functorSimplicialSet (Δ[0] : SSet.{v}) Δ[1] ⟶ Δ[1] :=
    { app := fun d ↦ ↾fun s ↦ SSet.yonedaEquiv
        (lift (stdSimplex.isTerminalObj₀.from (stdSimplex.obj d.unop)) (𝟙 (stdSimplex.obj d.unop)) ≫
          functorSimplicialSetSimplexEquiv Δ[0] Δ[1] d.unop s)
      naturality := fun {d e} α ↦ by
        apply ConcreteCategory.hom_ext; intro s
        change SSet.yonedaEquiv _ = ((Δ[1] : SSet.{v}).map α) (SSet.yonedaEquiv _)
        have hY : ((Δ[1] : SSet.{v}).map α) (SSet.yonedaEquiv
            (lift (stdSimplex.isTerminalObj₀.from (stdSimplex.obj d.unop)) (𝟙 (stdSimplex.obj d.unop)) ≫
              functorSimplicialSetSimplexEquiv Δ[0] Δ[1] d.unop s)) =
            SSet.yonedaEquiv (stdSimplex.map α.unop ≫
              lift (stdSimplex.isTerminalObj₀.from (stdSimplex.obj d.unop)) (𝟙 (stdSimplex.obj d.unop)) ≫
              functorSimplicialSetSimplexEquiv Δ[0] Δ[1] d.unop s) :=
          SSet.yonedaEquiv_naturality _ _
        rw [hY]
        congr 1 }
  let iso' := (mapHomotopyCategory ev).mapIso iso
  have hEv (a : (Δ[0] : SSet.{v}) ⟶ Δ[1]) :
      ev.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv Δ[0] Δ[1]).symm a) = SSet.yonedaEquiv a := by
    change SSet.yonedaEquiv (lift (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 Δ[0]) ≫
      functorSimplicialSetSimplexEquiv Δ[0] Δ[1] ⦋0⦌ ((functorSimplicialSetVertexEquiv Δ[0] Δ[1]).symm a)) =
      SSet.yonedaEquiv a
    congr 1
    have hEq : lift (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{v})) (𝟙 Δ[0]) =
        lift (𝟙 Δ[0]) (stdSimplex.isTerminalObj₀.from Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq]
    have hV := functorSimplicialSetVertexEquiv_apply ((functorSimplicialSetVertexEquiv Δ[0] Δ[1]).symm a)
    rw [Equiv.apply_symm_apply] at hV
    exact hV.symm
  have hHomEq : ∀ {x y : (Δ[1] : SSet.{v}) _⦋0⦌},
      Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) → x = y := by
    intro x y ⟨eIso⟩
    obtain ⟨e1, _⟩ := exists_homMk_eq eIso.hom
    obtain ⟨e2, _⟩ := exists_homMk_eq eIso.inv
    have hle1 : x.down.toOrderHom 0 ≤ y.down.toOrderHom 0 := by
      have h0 : x.down.toOrderHom 0 = e1.edge.down.toOrderHom 0 :=
        congrArg (fun z : (Δ[1] : SSet.{v}) _⦋0⦌ ↦ z.down.toOrderHom 0) e1.src_eq.symm
      have h1 : y.down.toOrderHom 0 = e1.edge.down.toOrderHom 1 :=
        congrArg (fun z : (Δ[1] : SSet.{v}) _⦋0⦌ ↦ z.down.toOrderHom 0) e1.tgt_eq.symm
      rw [h0, h1]
      exact e1.edge.down.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
    have hle2 : y.down.toOrderHom 0 ≤ x.down.toOrderHom 0 := by
      have h0 : y.down.toOrderHom 0 = e2.edge.down.toOrderHom 0 :=
        congrArg (fun z : (Δ[1] : SSet.{v}) _⦋0⦌ ↦ z.down.toOrderHom 0) e2.src_eq.symm
      have h1 : x.down.toOrderHom 0 = e2.edge.down.toOrderHom 1 :=
        congrArg (fun z : (Δ[1] : SSet.{v}) _⦋0⦌ ↦ z.down.toOrderHom 0) e2.tgt_eq.symm
      rw [h0, h1]
      exact e2.edge.down.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
    apply ULift.ext
    apply SimplexCategory.Hom.ext; ext i; fin_cases i
    exact le_antisymm hle1 hle2
  apply SSet.yonedaEquiv.injective
  rw [← hEv f, ← hEv g]
  exact hHomEq ⟨iso'⟩

/-- The identity vertex of `simplicialOvercategory (const y)`. -/
private def overcategoryIdVertex {C : SSet.{v}} (y : C _⦋0⦌) :
    (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌ :=
  (simplicialOvercategoryIsoShared (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)).inv.app (op ⦋0⦌)
    (pointOvercategoryIdentity y)

private theorem simplicialOvercategoryProjection_overcategoryIdVertex {C : SSet.{v}} (y : C _⦋0⦌) :
    (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)).app (op ⦋0⦌)
      (overcategoryIdVertex y) = y := by
  dsimp only [overcategoryIdVertex]
  have hProj := (simplicialOvercategoryIsoShared (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)).inv_comp_eq.2
    (simplicialOvercategoryIsoShared_projection (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)).symm
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hProj (op ⦋0⦌)) (pointOvercategoryIdentity y)
  exact h1.trans (leftJoinExtensionsProjection_app_identity y)

private theorem isFinal_overcategoryIdVertex {C : SSet.{v}} [C.Quasicategory] (y : C _⦋0⦌) :
    IsFinal (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C))
      (overcategoryIdVertex y) :=
  (isFinal_pointOvercategoryIdentity y).map_iso
    (simplicialOvercategoryIsoShared (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)).symm

private theorem overcategoryVertexEdgeMap_overcategoryIdVertex {C : SSet.{v}} (y : C _⦋0⦌) :
    overcategoryVertexEdgeMap (overcategoryIdVertex y) = SSet.const y := by
  dsimp only [overcategoryVertexEdgeMap]
  rw [simplicialOvercategoryVertexEquiv_apply_val]
  have h1 : SSet.yonedaEquiv.symm (overcategoryIdVertex y) =
      SSet.yonedaEquiv.symm (pointOvercategoryIdentity y) ≫
        (simplicialOvercategoryIsoShared (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)).inv := by
    apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]; rfl
  have h2 := (simplicialOvercategoryIsoShared_homEquiv (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)
    (SSet.yonedaEquiv.symm (overcategoryIdVertex y))).symm
  rw [h1, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h2
  have h3 : (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{v})).homEquiv
      Δ[0] (Under.mk (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C))).symm
      (SSet.yonedaEquiv.symm (pointOvercategoryIdentity y))).right = SSet.const y := by
    let g : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[0] : SSet.{v})).obj Δ[0] ⟶
        Under.mk (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C) :=
      Under.homMk (SSet.const y) (SSet.comp_const _ _)
    have hg : ((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{v})).homEquiv
        Δ[0] (Under.mk (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C))) g =
        SSet.yonedaEquiv.symm (pointOvercategoryIdentity y) := by
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm (pointOvercategoryIdentity y))
      rw [Equiv.apply_symm_apply]
      apply Under.UnderMorphism.ext
      have hApp := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right
        g (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})))
      exact hApp.trans ((SSet.comp_const _ _).trans (pointOvercategoryIdentity_right y).symm)
    exact (congrArg (fun k ↦ (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction
      (Δ[0] : SSet.{v})).homEquiv Δ[0] (Under.mk (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C))).symm k).right)
      hg.symm).trans (congrArg Under.Hom.right (Equiv.symm_apply_apply _ g))
  rw [h1, h2.trans h3, SSet.comp_const]

/-- Evaluates `fiberVertexHom A Z w` as `homMap` on any edge equal to the join-unpacked edge of `w`. -/
private theorem fiberVertexHom_eq_homMap (A Z : SmallQuasicategory.{u + 1})
    (w : (HigherToposTheory.rightMappingSpace
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op Z))
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) _⦋0⦌)
    {eW : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    (heW : eW = (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
      (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).val)
    (hSrc : (SSet.yonedaEquiv eW).obj coherentIntervalSource = op Z)
    (hTgt : (SSet.yonedaEquiv eW).obj coherentIntervalTarget = op A) :
    fiberVertexHom A Z w =
      SSet.unitHomEquiv _ (coherentIntervalPathIso.{u + 2}.hom ≫
        LeanFormalizations.Quasicategories.RightMappingComparison.homMap
          (SSet.yonedaEquiv eW) hSrc hTgt) := by
  subst heW
  exact coherentNerveEdgeEquiv_apply _

set_option maxHeartbeats 600000 in
/-- Evaluating `preAmb k` at `overcategoryIdVertex (op D)` gives the vertex of
`rightMappingSpace (op D) (op C)` whose extracted functor is strictly `k`. -/
private theorem preAmb_at_identity {C D : SmallQuasicategory.{u + 1}} (k : C.1 ⟶ D.1) :
    let x_D := coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op D)
    let x_C := coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C)
    let y_k := (preAmb k).left.app (op ⦋0⦌) (overcategoryIdVertex x_D)
    have hy_k : (simplicialOvercategoryProjection (SSet.const x_C : (Δ[0] : SSet.{u + 2}) ⟶ _)).app
        (op ⦋0⦌) y_k = x_D := by
      have hw := ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (preAmb k)) (op ⦋0⦌))
        (overcategoryIdVertex x_D)
      exact hw.trans (simplicialOvercategoryProjection_overcategoryIdVertex x_D)
    let w_k : (HigherToposTheory.rightMappingSpace x_D x_C) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const y_k) (𝟙 _)
        (by rw [SSet.const_comp, Category.id_comp, hy_k]))
    fiberVertexFunctor C D w_k = k := by
  intro x_D x_C y_k hy_k w_k
  let B := ambientOppositeQuasicategories.{u + 1}
  let ψ := ambientCounitLabel.{u + 1}
  let p₀ : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} := SSet.const x_D
  let cone := coherentRelativeCone p₀ ψ
  let j₀ : cosimplicialThickening.obj ⦋1⦌ ⟶ cone :=
    (coherentRealizationStdSimplexIso.app ⦋1⦌).inv ≫
      coherentRealization.map (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
      pushout.inl (coherentRealization.map (simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0]))
        (coherentRealization.map p₀ ≫ ψ)
  have hj₀_src : j₀.obj coherentIntervalSource = (coherentRelativeConeBase p₀ ψ).obj (op D) := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide)
    have hNat := coherentRealizationStdSimplexIso.inv.naturality (SimplexCategory.δ (1 : Fin 2))
    have hComp : cosimplicialThickening.map (SimplexCategory.δ (1 : Fin 2)) ≫ j₀ =
        (coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫ coherentRealization.map p₀ ≫ ψ ≫
          coherentRelativeConeBase p₀ ψ := by
      dsimp only [j₀]
      have hNat' : cosimplicialThickening.map (SimplexCategory.δ (1 : Fin 2)) ≫
          (coherentRealizationStdSimplexIso.app ⦋1⦌).inv =
          (coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
            coherentRealization.map (stdSimplex.δ (1 : Fin 2)) := hNat
      rw [← Category.assoc, ← Category.assoc, hNat', Category.assoc, Category.assoc,
        ← Category.assoc (coherentRealization.map (stdSimplex.δ (1 : Fin 2))),
        ← coherentRealization.map_comp, h1, pushout.condition, Category.assoc]
    have hSrc := congrArg (fun F : cosimplicialThickening.obj ⦋0⦌ ⟶ cone ↦ F.obj (ordinalZero 0)) hComp
    have hGen := coherentRealizationAdjunction_generator ψ p₀
    have hEval : ((coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
        coherentRealization.map p₀ ≫ ψ).obj (ordinalZero 0) = op D := by
      have hPt : ((coherentRealizationAdjunction.homEquiv _ B) ψ).app (op ⦋0⦌) (SSet.yonedaEquiv p₀) = x_D := by
        rw [ambientCounitLabel_homEquiv]; exact SSet.yonedaEquiv_const x_D
      have hEq := hGen.symm.trans hPt
      have hV := congrArg (coherentNerveVertexEquiv B) hEq
      rw [Equiv.apply_symm_apply] at hV
      exact (coherentNerveVertexEquiv_eval _).symm.trans hV
    exact hSrc.trans (congrArg (coherentRelativeConeBase p₀ ψ).obj hEval)
  have hj₀_tgt : j₀.obj coherentIntervalTarget = coherentRelativeConeApex p₀ ψ := by
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    have hNat := coherentRealizationStdSimplexIso.inv.naturality (SimplexCategory.δ (0 : Fin 2))
    have hComp : cosimplicialThickening.map (SimplexCategory.δ (0 : Fin 2)) ≫ j₀ =
        (coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
          coherentRealization.map (simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0]) ≫
          pushout.inl _ _ := by
      dsimp only [j₀]
      have hNat' : cosimplicialThickening.map (SimplexCategory.δ (0 : Fin 2)) ≫
          (coherentRealizationStdSimplexIso.app ⦋1⦌).inv =
          (coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
            coherentRealization.map (stdSimplex.δ (0 : Fin 2)) := hNat
      rw [← Category.assoc, ← Category.assoc, hNat', Category.assoc, Category.assoc,
        ← Category.assoc (coherentRealization.map (stdSimplex.δ (0 : Fin 2))),
        ← coherentRealization.map_comp, h0]
    have hTgt := congrArg (fun F : cosimplicialThickening.obj ⦋0⦌ ⟶ cone ↦ F.obj (ordinalZero 0)) hComp
    have hVtx : ((coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
        coherentRealization.map (simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0])).obj (ordinalZero 0) =
        coherentConeVertex (Δ[0] : SSet.{u + 2}) := by
      have hGen := coherentRealizationAdjunction_generator (𝟙 (coherentRealization.obj
        (simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[0]))) (simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0])
      rw [Category.comp_id] at hGen
      have hV := congrArg (coherentNerveVertexEquiv _) hGen
      have h1 : ((coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
          coherentRealization.map (simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0])).obj (ordinalZero 0) =
          coherentNerveVertexEquiv _ ((coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
            coherentRealization.map (simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0])) :=
        (coherentNerveVertexEquiv_eval _).symm
      refine h1.trans (hV.symm.trans ?_)
      rw [coherentNerveVertexEquiv_apply]
      have hRad := rightMappingAdjoint_vertex coherentRealizationObjectsIso coherentRealizationAdjunction
        ((coherentRealizationAdjunction.homEquiv _ _) (𝟙 (coherentRealization.obj
          (simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[0]))))
        (a := SSet.yonedaEquiv (simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0])) rfl
      rw [Equiv.symm_apply_apply] at hRad
      exact hRad.symm
    exact hTgt.trans (congrArg (fun z ↦ (pushout.inl
      (coherentRealization.map (simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0]))
      (coherentRealization.map p₀ ≫ ψ)).obj z) hVtx)
  let gen : 𝟙_ SSet.{u + 2} ⟶
      ((coherentStraighteningFunctor ψ).obj (Over.mk p₀)).presheaf.value (op D) :=
    coherentIntervalPathIso.{u + 2}.hom ≫
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap j₀ hj₀_src hj₀_tgt
  -- Universal extraction formula for any `A` and any vertex `w` of `rightMappingSpace x_D (op A)`:
  have hExtract : ∀ (A : SmallQuasicategory.{u + 1})
      (w : (HigherToposTheory.rightMappingSpace x_D
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) _⦋0⦌),
      let m_w : Over.mk p₀ ⟶ Over.mk (simplicialOvercategoryProjection
          (coherentUnstraighteningNervePoint (coefficientObject A))) :=
        Over.homMk (SSet.yonedaEquiv.symm w ≫ pullback.fst _ _)
          ((Category.assoc _ _ _).trans
            ((congrArg (SSet.yonedaEquiv.symm w ≫ ·) (pullback.condition)).trans (SSet.comp_const _ _)))
      fiberVertexHom A D w =
        SSet.unitHomEquiv _ (gen ≫ SimplicialPresheafDiagram.component
          (coherentStraighteningHomEquiv ψ (Over.mk p₀) (coefficientRepresentable A)
            (m_w ≫ (overPointUnstraighteningIso A).hom)) (op D)) := by
    intro A w m_w
    let mRep := m_w ≫ (overPointUnstraighteningIso A).hom
    let compA := coherentRepresentableUnstraighteningComparison ψ (coefficientObject A)
    let F_w := coherentUnstraighteningHomEquiv p₀ ψ (𝟙 B) (coefficientObject A) (mRep ≫ compA)
    have hFw_comp : SimplicialPresheafDiagram.component
        (coherentStraighteningHomEquiv ψ (Over.mk p₀) (coefficientRepresentable A) mRep) (op D) =
        LeanFormalizations.Quasicategories.RightMappingComparison.homMap F_w.val
          (congrArg (fun k : B ⟶ B ↦ k.obj (op D)) F_w.property.1) F_w.property.2 := by
      have h1 : F_w = relativeEvalMarked p₀ ψ (𝟙 B) (coefficientObject A)
          (coherentUnstraighteningHomEquiv p₀ ψ
            (SimplicialPresheaf.Correspondence.inclusion (enrichedHomPresheaf (𝟙 B) (coefficientObject A)))
            (SimplicialPresheaf.Correspondence.apex (enrichedHomPresheaf (𝟙 B) (coefficientObject A)))
            mRep) := by
        dsimp only [F_w]
        rw [coherentRepresentableUnstraighteningComparison_probe]
        exact (coherentUnstraighteningHomEquiv p₀ ψ (𝟙 B) (coefficientObject A)).apply_symm_apply _
      have hCong : ∀ {H₁ H₂ : {F : coherentRelativeCone p₀ ψ ⟶ B //
          coherentRelativeConeBase p₀ ψ ≫ F = 𝟙 B ∧
            F.obj (coherentRelativeConeApex p₀ ψ) = coefficientObject A}},
          H₁ = H₂ →
          LeanFormalizations.Quasicategories.RightMappingComparison.homMap H₁.val
            (congrArg (fun k : B ⟶ B ↦ k.obj (op D)) H₁.property.1) H₁.property.2 =
          LeanFormalizations.Quasicategories.RightMappingComparison.homMap H₂.val
            (congrArg (fun k : B ⟶ B ↦ k.obj (op D)) H₂.property.1) H₂.property.2 := by
        rintro _ _ rfl; rfl
      rw [hCong h1, relativeEvalMarked_forward]
      exact (coherentStraighteningHomEquiv_mk_component ψ p₀ (coefficientRepresentable A) mRep (op D)).symm
    have hJComp : j₀ ≫ F_w.val = SSet.yonedaEquiv
        ((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).val) := by
      have hLeg := coherentUnstraighteningHomEquiv_coneLeg p₀ ψ (𝟙 B) (coefficientObject A) (mRep ≫ compA)
      -- Simplify `mRep ≫ compA` to `m_w ≫ e1 ≫ eId.inv` and read off `pullback.fst`.
      have hMapEq : (mRep ≫ compA).left ≫
          pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint (coefficientObject A)))
            ((coherentRealizationAdjunction.homEquiv _ B) (ψ ≫ 𝟙 B)) =
          SSet.yonedaEquiv.symm w ≫ pullback.fst _ _ := by
        let eId : coherentUnstraightening (ψ ≫ 𝟙 B) (coefficientObject A) ≅
            coherentUnstraightening ψ (coefficientObject A) :=
          eqToIso (congrArg (fun ξ ↦ coherentUnstraightening ξ (coefficientObject A)) (Category.comp_id ψ))
        have hIso : (coherentRepresentableUnstraighteningIso ψ (coefficientObject A)).hom =
            compA ≫ eId.hom := rfl
        have hCancel : (overPointUnstraighteningIso A).hom ≫ compA ≫ eId.hom =
            (overPointToCoherentIso A).hom := by
          dsimp only [overPointUnstraighteningIso]
          rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, ← hIso, Iso.inv_hom_id, Category.comp_id]
        have hEqTo : ∀ {ξ₁ ξ₂ : coherentRealization.obj ambientOppositeCatInfinity.{u + 1} ⟶ B} (h : ξ₁ = ξ₂),
            (eqToIso (congrArg (fun ξ ↦ coherentUnstraightening ξ (coefficientObject A)) h)).hom.left ≫
              pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint (coefficientObject A)))
                ((coherentRealizationAdjunction.homEquiv _ B) ξ₂) =
            pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint (coefficientObject A)))
              ((coherentRealizationAdjunction.homEquiv _ B) ξ₁) := by
          rintro _ _ rfl; exact Category.id_comp _
        have h2 : mRep ≫ compA ≫ eId.hom = m_w ≫ (overPointToCoherentIso A).hom := by
          dsimp only [mRep]; rw [Category.assoc, hCancel]
        calc (mRep ≫ compA).left ≫
              pullback.fst (simplicialOvercategoryProjection
                (coherentUnstraighteningNervePoint (coefficientObject A)))
                ((coherentRealizationAdjunction.homEquiv _ B) (ψ ≫ 𝟙 B))
          _ = (mRep ≫ compA).left ≫ eId.hom.left ≫
              pullback.fst (simplicialOvercategoryProjection
                (coherentUnstraighteningNervePoint (coefficientObject A)))
                ((coherentRealizationAdjunction.homEquiv _ B) ψ) :=
              congrArg ((mRep ≫ compA).left ≫ ·) (hEqTo (Category.comp_id ψ)).symm
          _ = (mRep ≫ compA ≫ eId.hom).left ≫
              pullback.fst (simplicialOvercategoryProjection
                (coherentUnstraighteningNervePoint (coefficientObject A)))
                ((coherentRealizationAdjunction.homEquiv _ B) ψ) := by
              simp only [Over.comp_left, Category.assoc]
          _ = (m_w ≫ (overPointToCoherentIso A).hom).left ≫
              pullback.fst (simplicialOvercategoryProjection
                (coherentUnstraighteningNervePoint (coefficientObject A)))
                ((coherentRealizationAdjunction.homEquiv _ B) ψ) :=
              congrArg (fun k ↦ k.left ≫ pullback.fst _ _) h2
          _ = m_w.left ≫ (overPointToCoherentIso A).hom.left ≫
              pullback.fst (simplicialOvercategoryProjection
                (coherentUnstraighteningNervePoint (coefficientObject A)))
                ((coherentRealizationAdjunction.homEquiv _ B) ψ) := by
              simp only [Over.comp_left, Category.assoc]
          _ = m_w.left :=
              (congrArg (m_w.left ≫ ·) (overPointToCoherentIso_hom_fst A)).trans (Category.comp_id _)
          _ = SSet.yonedaEquiv.symm w ≫ pullback.fst _ _ := rfl
      rw [hMapEq] at hLeg
      have hFiberVal : ((simplicialOvercategoryHomEquiv
          (coherentUnstraighteningNervePoint (coefficientObject A)) Δ[0])
          (SSet.yonedaEquiv.symm w ≫ pullback.fst _ _)).val =
          (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).val := rfl
      rw [hFiberVal] at hLeg
      have hGen := coherentRealizationAdjunction_generator
        ((coherentRealizationAdjunction.homEquiv _ B).symm
          (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).val)
        (simplicialJoinStdIso.{u + 2} 0 0).inv
      rw [Equiv.apply_symm_apply] at hGen
      dsimp only [j₀]
      rw [Category.assoc, Category.assoc, hLeg, ← hGen]
      exact (SSet.yonedaEquiv_comp (simplicialJoinStdIso.{u + 2} 0 0).inv _).symm
    -- Finish `hExtract` by `coherentNerveEdgeEquiv_apply` and `homMap_comp`.
    let eW : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).val
    have hSrcE : (SSet.yonedaEquiv eW).obj coherentIntervalSource = op D := by
      rw [← hJComp]
      exact (congrArg F_w.val.obj hj₀_src).trans
        (congrArg (fun k : B ⟶ B ↦ k.obj (op D)) F_w.property.1)
    have hTgtE : (SSet.yonedaEquiv eW).obj coherentIntervalTarget = op A := by
      rw [← hJComp]
      exact (congrArg F_w.val.obj hj₀_tgt).trans F_w.property.2
    have hCompHM := LeanFormalizations.Quasicategories.RightMappingComparison.homMap_comp
      (F := j₀) (G := F_w.val) (H := SSet.yonedaEquiv eW)
      hJComp hj₀_src hj₀_tgt
      (congrArg (fun k : B ⟶ B ↦ k.obj (op D)) F_w.property.1) F_w.property.2
      hSrcE hTgtE
    have hFiberEq : fiberVertexHom A D w =
        SSet.unitHomEquiv _ (coherentIntervalPathIso.{u + 2}.hom ≫
          LeanFormalizations.Quasicategories.RightMappingComparison.homMap
            (SSet.yonedaEquiv eW) hSrcE hTgtE) :=
      fiberVertexHom_eq_homMap A D w rfl hSrcE hTgtE
    refine hFiberEq.trans ?_
    refine (congrArg (fun f ↦ SSet.unitHomEquiv _ (coherentIntervalPathIso.{u + 2}.hom ≫ f))
      hCompHM.symm).trans ?_
    dsimp only [gen]
    rw [Category.assoc, ← hFw_comp]
    rfl
  -- Now compare `w_id` (at `A = D`) and `w_k` (at `A = C`) using `hExtract`.
  let w_id : (HigherToposTheory.rightMappingSpace x_D x_D) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const (overcategoryIdVertex x_D)) (𝟙 _)
      (by rw [SSet.const_comp, Category.id_comp, simplicialOvercategoryProjection_overcategoryIdVertex]))
  have hwid_fst : (pullback.fst (simplicialOvercategoryProjection
      (SSet.const x_D : (Δ[0] : SSet.{u + 2}) ⟶ _)) (SSet.const x_D)).app (op ⦋0⦌) w_id =
      overcategoryIdVertex x_D := by
    dsimp only [w_id]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hwid_fun : fiberVertexFunctor D D w_id = 𝟙 D.1 :=
    fiberVertexFunctor_of_const_edge D w_id (by
      rw [hwid_fst]; exact overcategoryVertexEdgeMap_overcategoryIdVertex x_D)
  have hwid_hom : fiberVertexHom D D w_id = (catInfinity.homVertexEquiv D D).symm (𝟙 D.1) := by
    have h1 := congrArg (catInfinity.homVertexEquiv D D).symm hwid_fun
    rw [Equiv.symm_apply_apply] at h1
    exact h1
  let m_id : Over.mk p₀ ⟶ Over.mk (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject D))) :=
    Over.homMk (SSet.yonedaEquiv.symm w_id ≫ pullback.fst _ _)
      ((Category.assoc _ _ _).trans
        ((congrArg (SSet.yonedaEquiv.symm w_id ≫ ·) pullback.condition).trans (SSet.comp_const _ _)))
  let m_k : Over.mk p₀ ⟶ Over.mk (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject C))) :=
    Over.homMk (SSet.yonedaEquiv.symm w_k ≫ pullback.fst _ _)
      ((Category.assoc _ _ _).trans
        ((congrArg (SSet.yonedaEquiv.symm w_k ≫ ·) pullback.condition).trans (SSet.comp_const _ _)))
  have hwk_fst : m_k.left = m_id.left ≫ (preAmb k).left := by
    change SSet.yonedaEquiv.symm w_k ≫ pullback.fst _ _ =
      (SSet.yonedaEquiv.symm w_id ≫ pullback.fst _ _) ≫ (preAmb k).left
    have h1 : SSet.yonedaEquiv.symm w_k ≫ pullback.fst _ _ = SSet.const y_k := by
      dsimp only [w_k]; rw [Equiv.symm_apply_apply, pullback.lift_fst]
    have h2 : SSet.yonedaEquiv.symm w_id ≫ pullback.fst _ _ = SSet.const (overcategoryIdVertex x_D) := by
      dsimp only [w_id]; rw [Equiv.symm_apply_apply, pullback.lift_fst]
    rw [h1, h2, SSet.const_comp]; rfl
  have hm_eq : m_k ≫ (overPointUnstraighteningIso C).hom =
      m_id ≫ (overPointUnstraighteningIso D).hom ≫
      (coherentUnstraighteningFunctor ψ).map (coefficientRepresentablePre k) := by
    have h1 : m_k = m_id ≫ preAmb k := Over.OverMorphism.ext hwk_fst
    rw [h1]; dsimp only [preAmb]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
  have hExtK := hExtract C w_k
  have hExtId := hExtract D w_id
  dsimp only at hExtK hExtId
  change fiberVertexHom C D w_k = SSet.unitHomEquiv _ (gen ≫ SimplicialPresheafDiagram.component
    (coherentStraighteningHomEquiv ψ (Over.mk p₀) (coefficientRepresentable C)
      (m_k ≫ (overPointUnstraighteningIso C).hom)) (op D)) at hExtK
  change fiberVertexHom D D w_id = SSet.unitHomEquiv _ (gen ≫ SimplicialPresheafDiagram.component
    (coherentStraighteningHomEquiv ψ (Over.mk p₀) (coefficientRepresentable D)
      (m_id ≫ (overPointUnstraighteningIso D).hom)) (op D)) at hExtId
  let τ₁ := coherentStraighteningHomEquiv ψ (Over.mk p₀) (coefficientRepresentable D)
    (m_id ≫ (overPointUnstraighteningIso D).hom)
  let τ₂ := coefficientRepresentablePre k
  have hStEq : coherentStraighteningHomEquiv ψ (Over.mk p₀) (coefficientRepresentable C)
      (m_k ≫ (overPointUnstraighteningIso C).hom) = τ₁ ≫ τ₂ := by
    refine (congrArg (coherentStraighteningHomEquiv ψ (Over.mk p₀) (coefficientRepresentable C)) hm_eq).trans ?_
    rw [← Category.assoc]
    exact coherentStraighteningHomEquiv_naturality_diagram ψ (Over.mk p₀)
      (m_id ≫ (overPointUnstraighteningIso D).hom) τ₂
  have hHomK : fiberVertexHom C D w_k = (catInfinity.homVertexEquiv C D).symm k := by
    have hK1 : fiberVertexHom C D w_k =
        SSet.unitHomEquiv _ (gen ≫
          SimplicialPresheafDiagram.component τ₁ (op D) ≫
          SimplicialPresheafDiagram.component τ₂ (op D)) := by
      refine hExtK.trans ?_
      refine (congrArg (fun τ ↦ SSet.unitHomEquiv _ (gen ≫ SimplicialPresheafDiagram.component τ (op D))) hStEq).trans ?_
      exact congrArg (fun f ↦ SSet.unitHomEquiv _ (gen ≫ f))
        (SimplicialPresheafDiagram.component_comp τ₁ τ₂ (op D))
    have hK2 : fiberVertexHom C D w_k =
        SSet.unitHomEquiv _ ((gen ≫ SimplicialPresheafDiagram.component τ₁ (op D)) ≫
          SimplicialPresheafDiagram.component τ₂ (op D)) :=
      hK1.trans (congrArg (SSet.unitHomEquiv _) (Category.assoc _ _ _).symm)
    have hUnitComp : SSet.unitHomEquiv _ ((gen ≫ SimplicialPresheafDiagram.component τ₁ (op D)) ≫
        SimplicialPresheafDiagram.component τ₂ (op D)) =
        ((SimplicialPresheafDiagram.component τ₂ (op D)).app (op ⦋0⦌))
          (SSet.unitHomEquiv _ (gen ≫ SimplicialPresheafDiagram.component τ₁ (op D))) := rfl
    refine hK2.trans (hUnitComp.trans ((congrArg
      ((SimplicialPresheafDiagram.component τ₂ (op D)).app (op ⦋0⦌))
      (hExtId.symm.trans hwid_hom)).trans ?_))
    exact coefficientRepresentablePre_app_id k
  change catInfinity.homVertexEquiv C D (fiberVertexHom C D w_k) = k
  rw [hHomK, Equiv.apply_symm_apply]

/-- Coherent cylinder homotopy over `ambientOppositeCatInfinity.{u + 1}` between
`r_D0 : Over(edgePosetDiagram δ₀) ⟶ Over(op qcPoint)` and
`r_D1 ≫ preAmb δ₀ : Over(edgePosetDiagram δ₀) ⟶ Over(op qcPoint)`. -/
private theorem exists_coherentCylinder_qD :
    let δ₀ : qcPoint.{u}.1 ⟶ qcArrow.{u}.1 := stdSimplex.δ (0 : Fin 2)
    let q_D : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} := edgePosetDiagram δ₀
    let r_D0 : simplicialOvercategory q_D ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero δ₀)
    let r_D1 : simplicialOvercategory q_D ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u})) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) (edgePosetDiagram_δ_one δ₀)
    ∃ H_D : simplicialOvercategory q_D ⊗ coherentIso.{u + 2} ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})),
      H_D ≫ simplicialOvercategoryProjection _ =
        fst _ _ ≫ simplicialOvercategoryProjection q_D ∧
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H_D = r_D0 ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H_D = r_D1 ≫ (preAmb δ₀).left := by
  intro δ₀ q_D r_D0 r_D1
  let x_1 := coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})
  let x_0 := coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcPoint.{u})
  have : ambientOppositeCatInfinity.{u + 1}.Quasicategory := quasicategory_ambientOppositeCatInfinity
  have : (simplicialOvercategory q_D).Quasicategory := quasicategory_simplicialOvercategory q_D
  have : (simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u}))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hrD1_triv : trivialKanFibrations r_D1 :=
    Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      (stdSimplex.δ (1 : Fin 2))
      ((isLeftAnodyne_iff_leftAnodyneExtensions _).1 isLeftAnodyne_stdSimplex_δ_one)
      (edgePosetDiagram_δ_one δ₀)
  obtain ⟨t_D, ht_D⟩ := exists_lift_vertex_of_trivialKanFibrations hrD1_triv (overcategoryIdVertex x_1)
  have ht_D_final : IsFinal (simplicialOvercategory q_D) t_D := by
    have hCat : categoricalEquivalences r_D1 :=
      categoricalEquivalence_of_rlp_monomorphisms
        (by rwa [← trivialKanFibrations_eq_rlp_monomorphisms])
    exact (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hCat t_D).2
      (ht_D.symm ▸ isFinal_overcategoryIdVertex x_1)
  have ht_D_proj : (simplicialOvercategoryProjection q_D).app (op ⦋0⦌) t_D = x_1 := by
    have hProj := simplicialOvercategoryRestrict_projection (stdSimplex.δ (1 : Fin 2))
      (edgePosetDiagram_δ_one δ₀)
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hProj (op ⦋0⦌)) t_D
    exact h1.symm.trans ((congrArg ((simplicialOvercategoryProjection _).app (op ⦋0⦌)) ht_D).trans
      (simplicialOvercategoryProjection_overcategoryIdVertex x_1))
  -- Lift `t_D` to the strict fiber over `x_1`, and compare `r_D0 t_D` with `(preAmb δ₀)(r_D1 t_D)`.
  let w_D : (simplicialOvercategoryFiber q_D (SSet.const x_1)) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const t_D) (𝟙 _)
      (by rw [SSet.const_comp, Category.id_comp, ht_D_proj]))
  let w₁ : (HigherToposTheory.rightMappingSpace x_1 x_0) _⦋0⦌ :=
    (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
      (edgePosetDiagram_δ_zero δ₀) (SSet.const x_1)).app (op ⦋0⦌) w_D
  let w_id_check : (HigherToposTheory.rightMappingSpace x_1 x_1) _⦋0⦌ :=
    (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
      (edgePosetDiagram_δ_one δ₀) (SSet.const x_1)).app (op ⦋0⦌) w_D
  have hw_id_fst : (pullback.fst (simplicialOvercategoryProjection (SSet.const x_1 : (Δ[0] : SSet.{u + 2}) ⟶ _))
      (SSet.const x_1)).app (op ⦋0⦌) w_id_check = overcategoryIdVertex x_1 := by
    have hFst := simplicialOvercategoryFiberRestrict_fst (stdSimplex.δ (1 : Fin 2))
      (edgePosetDiagram_δ_one δ₀) (SSet.const x_1)
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hFst (op ⦋0⦌)) w_D
    have h2 : (pullback.fst (simplicialOvercategoryProjection q_D) (SSet.const x_1)).app (op ⦋0⦌) w_D = t_D := by
      dsimp only [w_D]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    exact h1.trans ((congrArg (r_D1.app (op ⦋0⦌)) h2).trans ht_D)
  have hw₁_fst : (pullback.fst (simplicialOvercategoryProjection (SSet.const x_0 : (Δ[0] : SSet.{u + 2}) ⟶ _))
      (SSet.const x_1)).app (op ⦋0⦌) w₁ = r_D0.app (op ⦋0⦌) t_D := by
    have hFst := simplicialOvercategoryFiberRestrict_fst (stdSimplex.δ (0 : Fin 2))
      (edgePosetDiagram_δ_zero δ₀) (SSet.const x_1)
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hFst (op ⦋0⦌)) w_D
    have h2 : (pullback.fst (simplicialOvercategoryProjection q_D) (SSet.const x_1)).app (op ⦋0⦌) w_D = t_D := by
      dsimp only [w_D]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    exact h1.trans (congrArg (r_D0.app (op ⦋0⦌)) h2)
  have hHom1 : AreHomotopic (fiberVertexFunctor qcPoint.{u} qcArrow.{u} w₁) δ₀ := by
    have h := areHomotopic_fiberVertexFunctor_of_edgeRestrict δ₀ w_D
    dsimp only at h
    have hId : fiberVertexFunctor qcArrow.{u} qcArrow.{u} w_id_check = 𝟙 qcArrow.{u}.1 :=
      fiberVertexFunctor_of_const_edge qcArrow.{u} w_id_check
        (by rw [hw_id_fst]; exact overcategoryVertexEdgeMap_overcategoryIdVertex x_1)
    rw [hId, Category.comp_id] at h
    exact h
  have hFun1 : fiberVertexFunctor qcPoint.{u} qcArrow.{u} w₁ = δ₀ :=
    areHomotopic_eq_of_stdSimplex_one hHom1
  have hpre := preAmb_at_identity δ₀
  dsimp only at hpre
  let y₂ := (preAmb δ₀).left.app (op ⦋0⦌) (overcategoryIdVertex x_1)
  have hy₂ : (simplicialOvercategoryProjection (SSet.const x_0 : (Δ[0] : SSet.{u + 2}) ⟶ _)).app
      (op ⦋0⦌) y₂ = x_1 := by
    have hw := ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (preAmb δ₀)) (op ⦋0⦌))
      (overcategoryIdVertex x_1)
    exact hw.trans (simplicialOvercategoryProjection_overcategoryIdVertex x_1)
  let w₂ : (HigherToposTheory.rightMappingSpace x_1 x_0) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const y₂) (𝟙 _)
      (by rw [SSet.const_comp, Category.id_comp, hy₂]))
  have hw₂_fst : (pullback.fst (simplicialOvercategoryProjection (SSet.const x_0 : (Δ[0] : SSet.{u + 2}) ⟶ _))
      (SSet.const x_1)).app (op ⦋0⦌) w₂ = y₂ := by
    dsimp only [w₂]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hw_eq : w₁ = w₂ := by
    apply fiberVertexHom_injective qcPoint.{u} qcArrow.{u}
    apply (catInfinity.homVertexEquiv qcPoint.{u} qcArrow.{u}).injective
    exact hFun1.trans hpre.symm
  have hEqVert : r_D0.app (op ⦋0⦌) t_D = (r_D1 ≫ (preAmb δ₀).left).app (op ⦋0⦌) t_D := by
    calc r_D0.app (op ⦋0⦌) t_D
      _ = (pullback.fst (simplicialOvercategoryProjection (SSet.const x_0 : (Δ[0] : SSet.{u + 2}) ⟶ _))
            (SSet.const x_1)).app (op ⦋0⦌) w₁ := hw₁_fst.symm
      _ = (pullback.fst (simplicialOvercategoryProjection (SSet.const x_0 : (Δ[0] : SSet.{u + 2}) ⟶ _))
            (SSet.const x_1)).app (op ⦋0⦌) w₂ := congrArg _ hw_eq
      _ = y₂ := hw₂_fst
      _ = (r_D1 ≫ (preAmb δ₀).left).app (op ⦋0⦌) t_D := by
          change (preAmb δ₀).left.app (op ⦋0⦌) (overcategoryIdVertex x_1) =
            (preAmb δ₀).left.app (op ⦋0⦌) (r_D1.app (op ⦋0⦌) t_D)
          rw [ht_D]
  have hf₀ : r_D0 ≫ simplicialOvercategoryProjection _ = simplicialOvercategoryProjection q_D :=
    simplicialOvercategoryRestrict_projection (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero δ₀)
  have hf₁ : (r_D1 ≫ (preAmb δ₀).left) ≫ simplicialOvercategoryProjection _ =
      simplicialOvercategoryProjection q_D := by
    have hw : (preAmb δ₀).left ≫ simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) =
        simplicialOvercategoryProjection
          (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u})) := Over.w (preAmb δ₀)
    rw [Category.assoc, hw]
    exact simplicialOvercategoryRestrict_projection (stdSimplex.δ (1 : Fin 2)) (edgePosetDiagram_δ_one δ₀)
  exact exists_coherentCylinder_rightFibration_lifts_of_isFinal ht_D_final
    (isRightFibration_simplicialOvercategoryProjection _) hf₀ hf₁
    (SSet.const (r_D0.app (op ⦋0⦌) t_D))
    (by rw [SSet.const_comp, ← ConcreteCategory.congr_hom (NatTrans.congr_app hf₀ (op ⦋0⦌)) t_D]; rfl)
    (by rw [SSet.comp_const])
    (by rw [SSet.comp_const, hEqVert]; rfl)

end PartBStep1

end

end HigherToposTheory.EtaleSliceFullFaithfulness
