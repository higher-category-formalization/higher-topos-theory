module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep2a
import all HigherToposTheory.Chapter2.CartesianFiberSequences
import all HigherToposTheory.Chapter2.CartesianInitialObjects
import all HigherToposTheory.Chapter2.CovariantBaseChangeEquivalence
import all HigherToposTheory.Chapter2.StrongInitiality
import all HigherToposTheory.Chapter3.MarkedMappingSpaces
import all HigherToposTheory.Chapter4.HFinalVertexSubcategory
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentCartesianProduct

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

/-! ### Section 6b: Generic Kan/mapping-space lemmas for Part B Step 2b -/

section PartBStep2bGeneric

/-- A right fibration pulls a categorical equivalence back to a categorical equivalence on the total
spaces (direct consequence of `IsCartesianFibration.isCategoricalEquivalence_pullback_fst`). -/
private theorem isCategoricalEquivalence_pullback_fst_of_rightFibration {X S T : SSet.{v}}
    {p : X ⟶ T} {j : S ⟶ T} (hp : rightFibrations p) (hj : categoricalEquivalences j) :
    categoricalEquivalences (pullback.fst p j) := by
  have hCart : IsCartesianFibration p :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1
      ((isRightFibration_iff_rightFibrations p).2 hp)).1
  exact (hCart.isCategoricalEquivalence_pullback_fst
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences j hj)).categoricalEquivalences

/-- A Kan fibration between Kan complexes whose strict vertex fibers are all contractible has a
simplicial homotopy inverse. -/
private theorem hasSimplicialHomotopyInverse_of_fibration_contractibleFibers
    {A B : SSet.{v}} [A.KanComplex] [B.KanComplex] (f : A ⟶ B) [Fibration f]
    (hFib : ∀ b : B _⦋0⦌,
      HasSimplicialHomotopyInverse (terminal.from (pullback f (SSet.const b : (Δ[0] : SSet.{v}) ⟶ B)))) :
    HasSimplicialHomotopyInverse f := by
  have hRF_f : rightFibrations f :=
    (isRightFibration_iff_rightFibrations f).1
      ((fibration_iff_isLeftFibration_and_isRightFibration f).1 inferInstance).2
  have hRF_id : rightFibrations (𝟙 B) := rightFibrations.of_isIso (𝟙 B)
  have hPW : RightFibrationPointwiseEquivalence
      (Over.homMk f (Category.comp_id f) : Over.mk f ⟶ Over.mk (𝟙 B)) := by
    intro b
    let rIso : (Δ[0] : SSet.{v}) ≅ pullback (𝟙 B) b := (IsPullback.of_id_snd (f := b)).isoPullback
    let tIso : pullback (𝟙 B) b ≅ ⊤_ SSet.{v} :=
      rIso.symm ≪≫ stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
    have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
    have : (pullback f b).KanComplex := kanComplex_pullback_of_rightFibrations f hRF_f b
    have : (pullback (𝟙 B) b).KanComplex := kanComplex_pullback_of_rightFibrations (𝟙 B) hRF_id b
    have : (⊤_ SSet.{v}).KanComplex :=
      kanComplex_of_iso (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).inv
    have hb : b = SSet.const (SSet.yonedaEquiv b) := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have hTerm : HasSimplicialHomotopyInverse (terminal.from (pullback f b)) := by
      let eB := pullback.congrHom (rfl : f = f) hb
      have : (pullback f (SSet.const (SSet.yonedaEquiv b) : (Δ[0] : SSet.{v}) ⟶ B)).KanComplex :=
        kanComplex_pullback_of_rightFibrations f hRF_f _
      have hEq : terminal.from (pullback f b) =
          eB.hom ≫ terminal.from (pullback f (SSet.const (SSet.yonedaEquiv b) : (Δ[0] : SSet.{v}) ⟶ B)) :=
        terminal.hom_ext _ _
      rw [hEq]
      exact hasSimplicialHomotopyInverse_comp (hasSimplicialHomotopyInverse_of_isIso eB.hom)
        (hFib (SSet.yonedaEquiv b))
    have hVFM : vertexFiberMap f (𝟙 B) f (Category.comp_id f) b =
        terminal.from (pullback f b) ≫ tIso.inv := by
      apply (cancel_mono tIso.hom).1
      rw [Category.assoc, tIso.inv_hom_id, Category.comp_id]
      exact terminal.hom_ext _ _
    change HasSimplicialHomotopyInverse (vertexFiberMap f (𝟙 B) f (Category.comp_id f) b)
    rw [hVFM]
    exact hasSimplicialHomotopyInverse_comp hTerm (hasSimplicialHomotopyInverse_of_isIso tIso.inv)
  have hCat : categoricalEquivalences f :=
    ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence
      (Over.homMk f (Category.comp_id f) : Over.mk f ⟶ Over.mk (𝟙 B)) hRF_f hRF_id).1 hPW).categoricalEquivalences
  exact (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f).1 hCat

set_option maxHeartbeats 1200000 in
/-- For any quasicategory `C` and vertex `V : C _⦋0⦌`, the identity arrow `id_V` is initial in the
strict source fiber `pullback (arrowEndpoint C 0) (SSet.const V)`. -/
private theorem isInitial_fixedSourceArrowFiber_id {C : SSet.{v}} [C.Quasicategory] (V : C _⦋0⦌) :
    let Fib := pullback (arrowEndpoint C 0) (SSet.const V : (Δ[0] : SSet.{v}) ⟶ C)
    let idV : Fib _⦋0⦌ := SSet.yonedaEquiv (pullback.lift (SSet.const V ≫ constArrowFunctor C) (𝟙 _)
      (by rw [Category.assoc, constArrowFunctor_comp_arrowEndpoint, Category.comp_id, Category.id_comp]))
    IsInitial Fib idV := by
  intro Fib idV
  have : C.op.Quasicategory := quasicategory_op
  have : SSet.opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  -- Identify `((ihom Δ[1]).obj C).op ≅ (ihom Δ[1]).obj C.op` sending `arrowEndpoint C 0` to `arrowEndpoint C.op 1`.
  let ePre : (ihom (Δ[1] : SSet.{v}).op).obj C.op ≅ (ihom (Δ[1] : SSet.{v})).obj C.op :=
    { hom := (pre (stdSimplex.opIso.{v} ⦋1⦌).inv).app C.op
      inv := (pre (stdSimplex.opIso.{v} ⦋1⦌).hom).app C.op
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl }
  let eArr : ((ihom (Δ[1] : SSet.{v})).obj C).op ≅ (ihom (Δ[1] : SSet.{v})).obj C.op :=
    WeakExponentialLimit.ihomOpIso (Δ[1] : SSet.{v}) C ≪≫ ePre
  have heArr0 : eArr.hom ≫ arrowEndpoint C.op 1 = SSet.opFunctor.map (arrowEndpoint C 0) := by
    dsimp only [eArr, ePre]
    rw [Iso.trans_hom, Category.assoc]
    have hPre : (pre (stdSimplex.opIso.{v} ⦋1⦌).inv).app C.op ≫ arrowEndpoint C.op 1 =
        evalAtVertex (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) C.op := by
      change (pre (stdSimplex.opIso.{v} ⦋1⦌).inv).app C.op ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C.op = _
      rw [comp_evalAtVertex, ← Category.id_comp ((pre _).app C.op), uncurry_pre_app, uncurry_id_eq_ev,
        ← Category.id_comp (evalAtVertex _ C.op), comp_evalAtVertex, uncurry_id_eq_ev, ← Category.assoc]
      congr 1
    rw [hPre]
    exact WeakExponentialLimit.ihomOpIso_evalAtVertex (Δ[1] : SSet.{v}) C (stdSimplex.obj₀Equiv.symm 0)
  have hOpConst : (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.const V : (Δ[0] : SSet.{v}) ⟶ C) =
      SSet.const (opObjEquiv.symm V) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    apply opObjEquiv.injective; rfl
  let pOp := SSet.opFunctor.map (arrowEndpoint C 0)
  let cOp := SSet.opFunctor.map (SSet.const V : (Δ[0] : SSet.{v}) ⟶ C)
  have hInv1 : eArr.inv ≫ pOp = arrowEndpoint C.op 1 ≫ 𝟙 C.op := by
    rw [Iso.inv_comp_eq, Category.comp_id, heArr0]
  have hConstIso : (stdSimplex.opIso.{v} ⦋0⦌).hom ≫ SSet.const (opObjEquiv.symm V) = cOp ≫ 𝟙 C.op := by
    rw [← hOpConst, Iso.hom_inv_id_assoc, Category.comp_id]
  have hConstInv : (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ cOp = SSet.const (opObjEquiv.symm V) ≫ 𝟙 C.op := by
    rw [hOpConst, Category.comp_id]
  let ePull : pullback pOp cOp ≅ fixedTargetArrowFiber (SSet.const (opObjEquiv.symm V) : (Δ[0] : SSet.{v}) ⟶ C.op) :=
    { hom := pullback.map pOp cOp (arrowEndpoint C.op 1) (SSet.const (opObjEquiv.symm V))
        eArr.hom (stdSimplex.opIso.{v} ⦋0⦌).hom (𝟙 C.op) (by rw [heArr0, Category.comp_id]) hConstIso
      inv := pullback.map (arrowEndpoint C.op 1) (SSet.const (opObjEquiv.symm V)) pOp cOp
        eArr.inv (stdSimplex.opIso.{v} ⦋0⦌).inv (𝟙 C.op) hInv1.symm hConstInv.symm
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, eArr.hom_inv_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
            Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, eArr.inv_hom_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
            Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp] }
  let eFib : Fib.op ≅ fixedTargetArrowFiber (SSet.const (opObjEquiv.symm V) : (Δ[0] : SSet.{v}) ⟶ C.op) :=
    PreservesPullback.iso SSet.opFunctor.{v} (arrowEndpoint C 0) (SSet.const V) ≪≫ ePull
  have hImage : eFib.hom.app (op ⦋0⦌) (opObjEquiv.symm idV) =
      fixedTargetIdVertex (opObjEquiv.symm V) := by
    apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
    · rw [← SSet.yonedaEquiv_symm_comp]
      dsimp only [fixedTargetIdVertex]; rw [Equiv.symm_apply_apply, pullback.lift_fst]
      have hFst : eFib.hom ≫ pullback.fst (arrowEndpoint C.op 1) (SSet.const (opObjEquiv.symm V)) =
          SSet.opFunctor.map (pullback.fst (arrowEndpoint C 0) (SSet.const V)) ≫ eArr.hom := by
        dsimp only [eFib, ePull]
        rw [Iso.trans_hom, Category.assoc, pullback.lift_fst, PreservesPullback.iso_hom_fst_assoc]
      rw [Category.assoc, hFst]
      have hPt : SSet.yonedaEquiv.symm (opObjEquiv.symm idV) ≫
          SSet.opFunctor.map (pullback.fst (arrowEndpoint C 0) (SSet.const V)) =
          (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.const V ≫ constArrowFunctor C) := by
        have hY : SSet.yonedaEquiv.symm (opObjEquiv.symm idV) =
            (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.yonedaEquiv.symm idV) := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
          apply opObjEquiv.injective
          change Fib.map _ idV = Fib.map _ idV
          congr 1
        rw [hY, Category.assoc, ← SSet.opFunctor.map_comp]
        congr 2; dsimp only [idV]; rw [Equiv.symm_apply_apply, pullback.lift_fst]
      rw [← Category.assoc, hPt, Category.assoc]
      apply MonoidalClosed.uncurry_injective
      dsimp only [eArr, ePre, Iso.trans_hom]
      rw [← Category.assoc (SSet.opFunctor.map _), ← Category.assoc (stdSimplex.opIso.{v} ⦋0⦌).inv,
        uncurry_natural_left]
      have hPreU : uncurry ((pre (stdSimplex.opIso.{v} ⦋1⦌).inv).app C.op) =
          ((stdSimplex.opIso.{v} ⦋1⦌).inv ▷ _) ≫ (ihom.ev (Δ[1] : SSet.{v}).op).app C.op := by
        rw [← Category.id_comp ((pre _).app C.op), uncurry_pre_app, uncurry_id_eq_ev]
      rw [hPreU, ← uncurry_id_eq_ev (A := (Δ[1] : SSet.{v}).op),
        ← Category.assoc (stdSimplex.opIso.{v} ⦋0⦌).inv,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      have hComp : ((Δ[1] : SSet.{v}) ◁ ((stdSimplex.opIso.{v} ⦋0⦌).inv ≫
            SSet.opFunctor.map (SSet.const V ≫ constArrowFunctor C))) ≫
          ((Δ[1] : SSet.{v}) ◁ (WeakExponentialLimit.ihomOpIso (Δ[1] : SSet.{v}) C).hom) ≫
          ((stdSimplex.opIso.{v} ⦋1⦌).inv ▷ _) ≫
          uncurry (𝟙 ((ihom (Δ[1] : SSet.{v}).op).obj C.op)) =
          SSet.const (opObjEquiv.symm V) := by
        have hEv : ((Δ[1] : SSet.{v}).op ◁ (WeakExponentialLimit.ihomOpIso (Δ[1] : SSet.{v}) C).hom) ≫
            uncurry (𝟙 ((ihom (Δ[1] : SSet.{v}).op).obj C.op)) =
            inv (CartesianMonoidalCategory.prodComparison SSet.opFunctor.{v} (Δ[1] : SSet.{v})
              ((ihom (Δ[1] : SSet.{v})).obj C)) ≫
            SSet.opFunctor.map ((ihom.ev (Δ[1] : SSet.{v})).app C) := by
          rw [uncurry_id_eq_ev]
          exact uncurry_expComparison SSet.opFunctor.{v} (Δ[1] : SSet.{v}) C
        have hSwap : ((Δ[1] : SSet.{v}) ◁ (WeakExponentialLimit.ihomOpIso (Δ[1] : SSet.{v}) C).hom) ≫
            ((stdSimplex.opIso.{v} ⦋1⦌).inv ▷ _) =
            ((stdSimplex.opIso.{v} ⦋1⦌).inv ▷ _) ≫
            ((Δ[1] : SSet.{v}).op ◁ (WeakExponentialLimit.ihomOpIso (Δ[1] : SSet.{v}) C).hom) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc ((Δ[1] : SSet.{v}) ◁ (WeakExponentialLimit.ihomOpIso _ _).hom),
          hSwap, Category.assoc ((stdSimplex.opIso.{v} ⦋1⦌).inv ▷ _), hEv]
        have hNatProd : ((Δ[1] : SSet.{v}) ◁ ((stdSimplex.opIso.{v} ⦋0⦌).inv ≫
              SSet.opFunctor.map (SSet.const V ≫ constArrowFunctor C))) ≫
            ((stdSimplex.opIso.{v} ⦋1⦌).inv ▷ _) ≫
            inv (CartesianMonoidalCategory.prodComparison SSet.opFunctor.{v} (Δ[1] : SSet.{v})
              ((ihom (Δ[1] : SSet.{v})).obj C)) =
            (((stdSimplex.opIso.{v} ⦋1⦌).inv ⊗ₘ (stdSimplex.opIso.{v} ⦋0⦌).inv) ≫
              inv (CartesianMonoidalCategory.prodComparison SSet.opFunctor.{v} (Δ[1] : SSet.{v}) Δ[0])) ≫
            SSet.opFunctor.map ((Δ[1] : SSet.{v}) ◁ (SSet.const V ≫ constArrowFunctor C)) := by
          have hP : SSet.opFunctor.map ((Δ[1] : SSet.{v}) ◁ (SSet.const V ≫ constArrowFunctor C)) ≫
              CartesianMonoidalCategory.prodComparison SSet.opFunctor.{v} (Δ[1] : SSet.{v})
                ((ihom (Δ[1] : SSet.{v})).obj C) =
              CartesianMonoidalCategory.prodComparison SSet.opFunctor.{v} (Δ[1] : SSet.{v}) Δ[0] ≫
                ((Δ[1] : SSet.{v}).op ◁ SSet.opFunctor.map (SSet.const V ≫ constArrowFunctor C)) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [CartesianMonoidalCategory.prodComparison_fst, ← SSet.opFunctor.map_comp]
            · simp [CartesianMonoidalCategory.prodComparison_snd, ← SSet.opFunctor.map_comp]
          rw [← Category.assoc ((Δ[1] : SSet.{v}) ◁ _), IsIso.comp_inv_eq, Category.assoc,
            Category.assoc, hP, IsIso.inv_hom_id_assoc]
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc _ (inv _), ← Category.assoc _ ((stdSimplex.opIso.{v} ⦋1⦌).inv ▷ _ ≫ _),
          hNatProd, Category.assoc, ← SSet.opFunctor.map_comp]
        have hConstArr : ((Δ[1] : SSet.{v}) ◁ ((SSet.const V : (Δ[0] : SSet.{v}) ⟶ C) ≫ constArrowFunctor C)) ≫
            (ihom.ev (Δ[1] : SSet.{v})).app C = SSet.const V := by
          rw [← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id, constArrowFunctor,
            uncurry_natural_left, uncurry_curry]
          simp [SSet.comp_const]
        rw [hConstArr]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
        apply opObjEquiv.injective; rfl
      rw [hComp, constArrowFunctor, uncurry_natural_left,
        uncurry_curry, whiskerLeft_snd, SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hFinId : IsFinal (fixedTargetArrowFiber (SSet.const (opObjEquiv.symm V) : (Δ[0] : SSet.{v}) ⟶ C.op))
      (fixedTargetIdVertex (opObjEquiv.symm V)) := by
    rw [isFinal_fixedTargetArrowFiber_iff_isIso]
    have hSimp : fixedTargetArrowSimplex (fixedTargetIdVertex (opObjEquiv.symm V)) =
        (Edge.id (opObjEquiv.symm V)).edge := by
      dsimp only [fixedTargetArrowSimplex, fixedTargetIdVertex]
      rw [Equiv.symm_apply_apply, pullback.lift_fst, constArrowFunctor, uncurry_natural_left,
        uncurry_curry, whiskerLeft_snd, SSet.comp_const, SSet.comp_const]
      have hConst : (SSet.const (opObjEquiv.symm V) : (Δ[1] : SSet.{v}) ⟶ C.op) =
          stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm (opObjEquiv.symm V) := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      rw [hConst, SSet.stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply]; rfl
    exact isIso_homMk_of_edge_eq (Edge.id (opObjEquiv.symm V)) _ hSimp.symm
      (by rw [HomotopyCategory.homMk_id]; infer_instance)
  have hFinOp : IsFinal Fib.op (opObjEquiv.symm idV) := by
    have hRFop : rightFibrations (arrowTargetPullbackSource (SSet.const (opObjEquiv.symm V) : (Δ[0] : SSet.{v}) ⟶ C.op)) := by
      have hBif := isBifibration_arrowTargetPullbackProj (SSet.const (opObjEquiv.symm V) : (Δ[0] : SSet.{v}) ⟶ C.op)
      have h := (isBifibration_iff_isRightFibration (p := arrowTargetPullbackProj (SSet.const (opObjEquiv.symm V)))
        stdSimplex.isTerminalObj₀).1 hBif
      have hEq : arrowTargetPullbackSource (SSet.const (opObjEquiv.symm V) : (Δ[0] : SSet.{v}) ⟶ C.op) =
          arrowTargetPullbackProj (SSet.const (opObjEquiv.symm V)) ≫ snd (Δ[0] : SSet.{v}) C.op := by
        rw [arrowTargetPullbackProj, lift_snd]
      have hIso : IsIso (snd (Δ[0] : SSet.{v}) C.op) :=
        ⟨lift (stdSimplex.isTerminalObj₀.from C.op) (𝟙 C.op),
          CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
          by simp⟩
      rw [hEq]
      exact rightFibrations.comp_mem _ _ ((isRightFibration_iff_rightFibrations _).1 h)
        (rightFibrations.of_isIso _)
    have : InnerFibration (arrowTargetPullbackSource (SSet.const (opObjEquiv.symm V) : (Δ[0] : SSet.{v}) ⟶ C.op)) :=
      (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hRFop)
    have : (fixedTargetArrowFiber (SSet.const (opObjEquiv.symm V) : (Δ[0] : SSet.{v}) ⟶ C.op)).Quasicategory :=
      quasicategory_of_innerFibration (arrowTargetPullbackSource (SSet.const (opObjEquiv.symm V) : (Δ[0] : SSet.{v}) ⟶ C.op))
    have : Fib.op.Quasicategory := quasicategory_of_iso eFib
    have hEqFinal : IsFinal (fixedTargetArrowFiber (SSet.const (opObjEquiv.symm V) : (Δ[0] : SSet.{v}) ⟶ C.op))
        (eFib.hom.app (op ⦋0⦌) (opObjEquiv.symm idV)) := by
      rw [hImage]; exact hFinId
    have hTrans : ∀ {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
        (f : A ⟶ B) [IsIso f] (a : A _⦋0⦌),
        IsFinal B (f.app (op ⦋0⦌) a) → IsFinal A a :=
      fun f _ a h ↦ (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso f) a).2 h
    exact hTrans eFib.hom (opObjEquiv.symm idV) hEqFinal
  exact (isInitial_iff_isFinal_op idV).2 hFinOp

set_option maxHeartbeats 600000 in
/-- **Key Step 2b lemma:** For any quasicategory `C`, vertex `v₀ : C _⦋0⦌`, and arrow `f : Fun(Δ¹, C) _⦋0⦌`,
source evaluation `arrowEndpoint C 0 : Hom^R_{Fun(Δ¹, C)}(id_v₀, f) ⟶ Hom^R_C(v₀, f(0))` has a
simplicial homotopy inverse. -/
private theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_arrowEndpoint_zero
    {C : SSet.{v}} [C.Quasicategory] (v₀ : C _⦋0⦌) (f : ((ihom (Δ[1] : SSet.{v})).obj C) _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (rightMappingSpaceMap (arrowEndpoint C 0) ((constArrowFunctor C).app (op ⦋0⦌) v₀) f) := by
  let q : (ihom (Δ[1] : SSet.{v})).obj C ⟶ C := arrowEndpoint C 0
  let idV : ((ihom (Δ[1] : SSet.{v})).obj C) _⦋0⦌ := (constArrowFunctor C).app (op ⦋0⦌) v₀
  have hCart : IsCartesianFibration q := by
    have h := (isBifibration_arrowEndpoint C).isCartesianFibration_snd
    rwa [lift_snd] at h
  have : InnerFibration q := hCart.innerFibration
  have : ((ihom (Δ[1] : SSet.{v})).obj C).Quasicategory := quasicategory_of_innerFibration q
  have : (rightMappingSpace idV f).KanComplex := rightMappingSpace_kanComplex idV f
  have : (rightMappingSpace (q.app (op ⦋0⦌) idV) (q.app (op ⦋0⦌) f)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have : Fibration (rightMappingSpaceMap q idV f) := fibration_rightMappingSpaceMap q idV f
  apply hasSimplicialHomotopyInverse_of_fibration_contractibleFibers (rightMappingSpaceMap q idV f)
  intro α
  -- Unpack `α` as a 1-simplex `e_α : Δ[1] ⟶ C` from `q idV` to `q f`.
  let e_α : (Δ[1] : SSet.{v}) ⟶ C :=
    (simplicialJoinStdIso.{v} 0 0).inv ≫
      (simplicialOvercategoryFiberHomEquiv (SSet.const (q.app (op ⦋0⦌) f))
        (SSet.const (q.app (op ⦋0⦌) idV)) Δ[0] (SSet.yonedaEquiv.symm α)).val
  have he_α_0 : e_α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = q.app (op ⦋0⦌) idV := by
    have h1 := (simplicialOvercategoryFiberHomEquiv (SSet.const (q.app (op ⦋0⦌) f))
      (SSet.const (q.app (op ⦋0⦌) idV)) Δ[0] (SSet.yonedaEquiv.symm α)).property.1
    have hδ : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide)
    have h2 : stdSimplex.δ (1 : Fin 2) ≫ e_α = SSet.const (q.app (op ⦋0⦌) idV) := by
      dsimp only [e_α]; rw [← Category.assoc, hδ, h1, SSet.comp_const]
    have h3 := congrArg SSet.yonedaEquiv h2
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h3
    exact h3
  have he_α_1 : e_α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = q.app (op ⦋0⦌) f := by
    have h1 := (simplicialOvercategoryFiberHomEquiv (SSet.const (q.app (op ⦋0⦌) f))
      (SSet.const (q.app (op ⦋0⦌) idV)) Δ[0] (SSet.yonedaEquiv.symm α)).property.2
    have hδ : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ e_α = SSet.const (q.app (op ⦋0⦌) f) := by
      dsimp only [e_α]; rw [← Category.assoc, hδ, h1]
    have h3 := congrArg SSet.yonedaEquiv h2
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h3
    exact h3
  -- Lift `e_α` to a `q`-Cartesian edge `eLift : Δ[1] ⟶ Fun(Δ¹, C)` ending at `f`.
  have he_α_1' : SSet.yonedaEquiv.symm f ≫ q = stdSimplex.δ (0 : Fin 2) ≫ e_α := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, stdSimplex.δ_zero_eq_const,
      SSet.const_comp, he_α_1]
  obtain ⟨eLift, heLift_1', heLift_proj, heLift_cart⟩ := hCart.2 e_α (SSet.yonedaEquiv.symm f) he_α_1'
  have heLift_1 : eLift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = f := by
    have h := congrArg SSet.yonedaEquiv heLift_1'
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h
    exact h
  have hx : (eLift ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = q.app (op ⦋0⦌) idV := by
    rw [heLift_proj]; exact he_α_0
  have hBaseEq : cartesianFiberSequenceBaseVertex q eLift hx heLift_1 = α := by
    apply SSet.yonedaEquiv.symm.injective
    apply (rightMappingSpaceHomEquiv (Δ[0] : SSet.{v}) (q.app (op ⦋0⦌) idV) (q.app (op ⦋0⦌) f)).injective
    apply Subtype.ext
    rw [SSet.yonedaEquiv_symm_zero, cartesianFiberSequenceBaseVertex,
      rightMappingSpaceHomEquiv_const_edgeVertex]
    rw [heLift_proj]
    dsimp only [e_α]; rw [Iso.hom_inv_id_assoc]; rfl
  -- By HTT Prop 2.4.4.2, the strict fiber over `α` is homotopy equivalent to `Hom^R_{q⁻¹(v₀)}(idV, eLift(0))`.
  obtain ⟨g, hg⟩ := exists_hasSimplicialHomotopyInverse_of_isLocallyPCartesianEdge q eLift hx heLift_1
    heLift_cart.isLocallyCartesianEdge
  have hqV : q.app (op ⦋0⦌) idV = v₀ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (constArrowFunctor_comp_arrowEndpoint C 0) (op ⦋0⦌)) v₀
  -- Show `cartesianFiberSequenceFiber q eLift hx` is contractible because `idV` is initial in `q⁻¹(v₀)`!
  have hInitFib : LeanFormalizations.Quasicategories.IsInitial
      (pullback q (SSet.const (q.app (op ⦋0⦌) idV) : (Δ[0] : SSet.{v}) ⟶ C))
      (strictFiberVertex q idV rfl) := by
    have hAux : ∀ {w : C _⦋0⦌} (hw : w = v₀)
        (v' : (pullback q (SSet.const w : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌),
        (pullback.fst q (SSet.const w)).app (op ⦋0⦌) v' = idV →
        LeanFormalizations.Quasicategories.IsInitial
          (pullback q (SSet.const w : (Δ[0] : SSet.{v}) ⟶ C)) v' := by
      rintro w rfl v' hv'
      have hEq : v' = SSet.yonedaEquiv (pullback.lift (SSet.const w ≫ constArrowFunctor C) (𝟙 _)
          (by rw [Category.assoc, constArrowFunctor_comp_arrowEndpoint, Category.comp_id, Category.id_comp])) := by
        apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
        · rw [Equiv.symm_apply_apply, pullback.lift_fst, SSet.yonedaEquiv_symm_comp, hv',
            SSet.const_comp, SSet.yonedaEquiv_symm_zero]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hEq]
      exact isInitial_fixedSourceArrowFiber_id w
    refine hAux hqV _ ?_
    dsimp only [strictFiberVertex]
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have : (pullback q (SSet.const (q.app (op ⦋0⦌) idV) : (Δ[0] : SSet.{v}) ⟶ C)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd q _)
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : (⊤_ SSet.{v}).KanComplex :=
    kanComplex_of_iso (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).inv
  have : (cartesianFiberSequenceFiber q eLift hx).KanComplex := kanComplex_cartesianFiberSequenceFiber q eLift hx
  have hContrFiber : HasSimplicialHomotopyInverse (terminal.from (cartesianFiberSequenceFiber q eLift hx)) := by
    have hTriv : trivialKanFibrations (terminal.from (cartesianFiberSequenceFiber q eLift hx)) := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms]
      exact rlp_terminal_from_rightMappingSpace_of_isInitial hInitFib _
    exact (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse _).1 hTriv
  have : (rightMappingSpaceMapFiber q idV f (cartesianFiberSequenceBaseVertex q eLift hx heLift_1)).KanComplex :=
    kanComplex_rightMappingSpaceMapFiber q idV f _
  have : (pullback (rightMappingSpaceMap q idV f) (SSet.const α : (Δ[0] : SSet.{v}) ⟶ _)).KanComplex :=
    kanComplex_rightMappingSpaceMapFiber q idV f α
  have hContrBase : HasSimplicialHomotopyInverse
      (terminal.from (rightMappingSpaceMapFiber q idV f (cartesianFiberSequenceBaseVertex q eLift hx heLift_1))) := by
    have hEq : terminal.from (rightMappingSpaceMapFiber q idV f (cartesianFiberSequenceBaseVertex q eLift hx heLift_1)) =
        g ≫ terminal.from (cartesianFiberSequenceFiber q eLift hx) := terminal.hom_ext _ _
    rw [hEq]
    exact hasSimplicialHomotopyInverse_comp hg hContrFiber
  exact hBaseEq ▸ hContrBase

/-- The strict two-sided arrow fiber `Hom^□_C(x, y) := pullback (arrowTargetPullbackSource (const y)) (const x)`. -/
private abbrev twoSidedArrowFiber {C : SSet.{v}} (x y : C _⦋0⦌) : SSet.{v} :=
  pullback (arrowTargetPullbackSource (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C))
    (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)

/-- Functorial action of `F : C ⟶ D` on strict two-sided arrow fibers. -/
private def twoSidedArrowFiberMap {C D : SSet.{v}} (F : C ⟶ D) (x y : C _⦋0⦌) :
    twoSidedArrowFiber x y ⟶ twoSidedArrowFiber (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) :=
  pullback.lift
    (pullback.fst _ _ ≫ pullback.lift (pullback.fst _ _ ≫ (ihom Δ[1]).map F) (pullback.snd _ _)
      (by
        rw [Category.assoc]
        have h1 : (ihom (Δ[1] : SSet.{v})).map F ≫ arrowEndpoint D 1 = arrowEndpoint C 1 ≫ F := by
          change (ihom (Δ[1] : SSet.{v})).map F ≫ evalAtVertex _ D = evalAtVertex _ C ≫ F
          rw [comp_evalAtVertex, ← Category.id_comp ((ihom (Δ[1] : SSet.{v})).map F),
            uncurry_natural_right, uncurry_id_eq_ev, ← Category.assoc,
            ← Category.id_comp (evalAtVertex _ C), comp_evalAtVertex, uncurry_id_eq_ev]
        rw [h1, ← Category.assoc, pullback.condition, Category.assoc, SSet.const_comp]))
    (pullback.snd _ _)
    (by
      dsimp only [arrowTargetPullbackSource]
      rw [Category.assoc, pullback.lift_fst_assoc]
      have h0 : (ihom (Δ[1] : SSet.{v})).map F ≫ arrowEndpoint D 0 = arrowEndpoint C 0 ≫ F := by
        change (ihom (Δ[1] : SSet.{v})).map F ≫ evalAtVertex _ D = evalAtVertex _ C ≫ F
        rw [comp_evalAtVertex, ← Category.id_comp ((ihom (Δ[1] : SSet.{v})).map F),
          uncurry_natural_right, uncurry_id_eq_ev, ← Category.assoc,
          ← Category.id_comp (evalAtVertex _ C), comp_evalAtVertex, uncurry_id_eq_ev]
      rw [Category.assoc (pullback.fst (arrowEndpoint C 1) _), h0,
        ← Category.assoc (pullback.fst (arrowEndpoint C 1) _),
        ← Category.assoc (pullback.fst (pullback.fst (arrowEndpoint C 1) (SSet.const y) ≫ arrowEndpoint C 0) _),
        pullback.condition, Category.assoc, SSet.const_comp])

/-- The canonical comparison `rightMappingSpace x y ⟶ twoSidedArrowFiber x y` induced by
`overcategoryToFixedTargetArrowFiber (SSet.const y)`. -/
private def overToTwoSidedArrowFiber {C : SSet.{v}} (x y : C _⦋0⦌) :
    rightMappingSpace x y ⟶ twoSidedArrowFiber x y :=
  vertexFiberMap (simplicialOvercategoryProjection (SSet.const y))
    (arrowTargetPullbackSource (SSet.const y))
    (overcategoryToFixedTargetArrowFiber (SSet.const y))
    (overcategoryToFixedTargetArrowFiber_source (SSet.const y))
    (SSet.const x)

/-- For any quasicategory `C` and vertices `x, y`, `overToTwoSidedArrowFiber x y` has a simplicial
homotopy inverse. -/
private theorem hasSimplicialHomotopyInverse_overToTwoSidedArrowFiber {C : SSet.{v}}
    [C.Quasicategory] (x y : C _⦋0⦌) :
    HasSimplicialHomotopyInverse (overToTwoSidedArrowFiber x y) := by
  have hRF1 : rightFibrations (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)) :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hRF2 : rightFibrations (arrowTargetPullbackSource (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)) := by
    have hBif := isBifibration_arrowTargetPullbackProj (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)
    have h := (isBifibration_iff_isRightFibration (p := arrowTargetPullbackProj (SSet.const y))
      stdSimplex.isTerminalObj₀).1 hBif
    have hEq : arrowTargetPullbackSource (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C) =
        arrowTargetPullbackProj (SSet.const y) ≫ snd (Δ[0] : SSet.{v}) C := by
      rw [arrowTargetPullbackProj, lift_snd]
    have hIso : IsIso (snd (Δ[0] : SSet.{v}) C) :=
      ⟨lift (stdSimplex.isTerminalObj₀.from C) (𝟙 C),
        CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
        by simp⟩
    rw [hEq]
    exact rightFibrations.comp_mem _ _ ((isRightFibration_iff_rightFibrations _).1 h)
      (rightFibrations.of_isIso _)
  have hCat : categoricalEquivalences (overcategoryToFixedTargetArrowFiber (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)) :=
    categoricalEquivalences_overcategoryToFixedTargetArrowFiber (SSet.const y)
  have hPW := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence
    (Over.homMk (overcategoryToFixedTargetArrowFiber (SSet.const y))
      (overcategoryToFixedTargetArrowFiber_source (SSet.const y)) :
      Over.mk (simplicialOvercategoryProjection (SSet.const y)) ⟶
        Over.mk (arrowTargetPullbackSource (SSet.const y))) hRF1 hRF2).2
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hCat)
  exact hPW (SSet.const x)

/-- Naturality of `overToTwoSidedArrowFiber` under any simplicial map `F : C ⟶ D`. -/
private theorem overToTwoSidedArrowFiber_naturality {C D : SSet.{v}} (F : C ⟶ D) (x y : C _⦋0⦌) :
    overToTwoSidedArrowFiber x y ≫ twoSidedArrowFiberMap F x y =
      rightMappingSpaceMap F x y ≫ overToTwoSidedArrowFiber (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · apply MonoidalClosed.uncurry_injective
      -- Both sides send `w : rightMappingSpace x y` to the fat-join cylinder of `w` postcomposed with `F`!
      simp only [overToTwoSidedArrowFiber, twoSidedArrowFiberMap, vertexFiberMap,
        Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      let pL := pullback.fst (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C))
        (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)
      let pR := pullback.fst (simplicialOvercategoryProjection (SSet.const (F.app (op ⦋0⦌) y) : (Δ[0] : SSet.{v}) ⟶ D))
        (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{v}) ⟶ D)
      have hUncF : uncurry (pL ≫ overcategoryToFixedTargetArrowFiber (SSet.const y) ≫
            pullback.fst (arrowEndpoint C 1) (SSet.const y) ≫ (ihom (Δ[1] : SSet.{v})).map F) =
          uncurry (pL ≫ overcategoryToFixedTargetArrowFiber (SSet.const y) ≫
            pullback.fst (arrowEndpoint C 1) (SSet.const y)) ≫ F := by
        rw [← Category.assoc (overcategoryToFixedTargetArrowFiber _), ← Category.assoc pL,
          uncurry_natural_right]
      change uncurry (pL ≫ overcategoryToFixedTargetArrowFiber (SSet.const y) ≫
            pullback.fst (arrowEndpoint C 1) (SSet.const y) ≫ (ihom (Δ[1] : SSet.{v})).map F) =
        uncurry (rightMappingSpaceMap F x y ≫ pR ≫
            overcategoryToFixedTargetArrowFiber (SSet.const (F.app (op ⦋0⦌) y)) ≫
            pullback.fst (arrowEndpoint D 1) (SSet.const (F.app (op ⦋0⦌) y)))
      rw [hUncF]
      dsimp only [overcategoryToFixedTargetArrowFiber]
      rw [Category.assoc (fatOvercategoryComparison (SSet.const y)),
        ← Category.assoc pL (fatOvercategoryComparison (SSet.const y)),
        fatOvercategoryFixedTargetIso_hom_fst,
        Category.assoc (fatOvercategoryComparison (SSet.const (F.app (op ⦋0⦌) y))),
        ← Category.assoc pR (fatOvercategoryComparison (SSet.const (F.app (op ⦋0⦌) y))),
        ← Category.assoc (rightMappingSpaceMap F x y),
        fatOvercategoryFixedTargetIso_hom_fst,
        Category.assoc, Category.assoc]
      congr 2
      rw [fatOvercategoryHomEquiv_comparison, ← Category.assoc (rightMappingSpaceMap F x y) pR,
        fatOvercategoryHomEquiv_comparison, Category.assoc]
      congr 1
      have hNat := rightMappingSpaceMap_homEquiv F x y (𝟙 (rightMappingSpace x y))
      rw [Category.id_comp] at hNat
      exact hNat.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Hence for any quasicategory `C`, `V : C _⦋0⦌`, and `f : Fun(Δ¹, C) _⦋0⦌`, source evaluation
`twoSidedArrowFiberMap (arrowEndpoint C 0) id_V f` ALSO has a simplicial homotopy inverse! -/
private theorem hasSimplicialHomotopyInverse_twoSidedArrowFiberMap_arrowEndpoint_zero
    {C : SSet.{v}} [C.Quasicategory] (V : C _⦋0⦌) (f : ((ihom (Δ[1] : SSet.{v})).obj C) _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (twoSidedArrowFiberMap (arrowEndpoint C 0) ((constArrowFunctor C).app (op ⦋0⦌) V) f) := by
  let q := arrowEndpoint C 0
  let idV := (constArrowFunctor C).app (op ⦋0⦌) V
  have : ((ihom (Δ[1] : SSet.{v})).obj C).Quasicategory := inferInstance
  have hRF1 : rightFibrations (arrowTargetPullbackSource (SSet.const f : (Δ[0] : SSet.{v}) ⟶ _)) := by
    have hBif := isBifibration_arrowTargetPullbackProj (SSet.const f : (Δ[0] : SSet.{v}) ⟶ _)
    have h := (isBifibration_iff_isRightFibration (p := arrowTargetPullbackProj (SSet.const f))
      stdSimplex.isTerminalObj₀).1 hBif
    have hEq : arrowTargetPullbackSource (SSet.const f : (Δ[0] : SSet.{v}) ⟶ _) =
        arrowTargetPullbackProj (SSet.const f) ≫ snd (Δ[0] : SSet.{v}) _ := by
      rw [arrowTargetPullbackProj, lift_snd]
    have hIso : IsIso (snd (Δ[0] : SSet.{v}) ((ihom (Δ[1] : SSet.{v})).obj C)) :=
      ⟨lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
        CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
        by simp⟩
    rw [hEq]
    exact rightFibrations.comp_mem _ _ ((isRightFibration_iff_rightFibrations _).1 h)
      (rightFibrations.of_isIso _)
  have hRF2 : rightFibrations (arrowTargetPullbackSource (SSet.const (q.app (op ⦋0⦌) f) : (Δ[0] : SSet.{v}) ⟶ C)) := by
    have hBif := isBifibration_arrowTargetPullbackProj (SSet.const (q.app (op ⦋0⦌) f) : (Δ[0] : SSet.{v}) ⟶ C)
    have h := (isBifibration_iff_isRightFibration (p := arrowTargetPullbackProj (SSet.const (q.app (op ⦋0⦌) f)))
      stdSimplex.isTerminalObj₀).1 hBif
    have hEq : arrowTargetPullbackSource (SSet.const (q.app (op ⦋0⦌) f) : (Δ[0] : SSet.{v}) ⟶ C) =
        arrowTargetPullbackProj (SSet.const (q.app (op ⦋0⦌) f)) ≫ snd (Δ[0] : SSet.{v}) C := by
      rw [arrowTargetPullbackProj, lift_snd]
    have hIso : IsIso (snd (Δ[0] : SSet.{v}) C) :=
      ⟨lift (stdSimplex.isTerminalObj₀.from C) (𝟙 C),
        CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
        by simp⟩
    rw [hEq]
    exact rightFibrations.comp_mem _ _ ((isRightFibration_iff_rightFibrations _).1 h)
      (rightFibrations.of_isIso _)
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : (rightMappingSpace idV f).KanComplex := rightMappingSpace_kanComplex idV f
  have : (rightMappingSpace (q.app (op ⦋0⦌) idV) (q.app (op ⦋0⦌) f)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have : (twoSidedArrowFiber idV f).KanComplex := kanComplex_pullback_of_rightFibrations _ hRF1 _
  have : (twoSidedArrowFiber (q.app (op ⦋0⦌) idV) (q.app (op ⦋0⦌) f)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hRF2 _
  have h1 : categoricalEquivalences (overToTwoSidedArrowFiber idV f) :=
    (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      (hasSimplicialHomotopyInverse_overToTwoSidedArrowFiber idV f)
  have h2 : categoricalEquivalences (rightMappingSpaceMap q idV f) :=
    (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      (hasSimplicialHomotopyInverse_rightMappingSpaceMap_arrowEndpoint_zero V f)
  have h3 : categoricalEquivalences (overToTwoSidedArrowFiber (q.app (op ⦋0⦌) idV) (q.app (op ⦋0⦌) f)) :=
    (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      (hasSimplicialHomotopyInverse_overToTwoSidedArrowFiber _ _)
  have hComp : categoricalEquivalences (overToTwoSidedArrowFiber idV f ≫ twoSidedArrowFiberMap q idV f) := by
    rw [overToTwoSidedArrowFiber_naturality]
    exact categoricalEquivalences.comp_mem _ _ h2 h3
  exact (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (categoricalEquivalences.of_precomp _ _ h1 hComp)

set_option maxHeartbeats 600000 in
/-- A 2-simplex family `H : A ⊗ Δ[2] ⟶ S` whose `δ 2`-face is constant at `v` and whose vertex `2`
is constant at `w` gives a simplicial homotopy in `twoSidedArrowFiber v w` between its `δ 1`-face
and its `δ 0`-face. -/
private theorem simplicialHomotopy_twoSidedArrowFiber_of_triangle {A S : SSet.{v}}
    {v w : S _⦋0⦌} (H : A ⊗ (Δ[2] : SSet.{v}) ⟶ S)
    (f g : A ⟶ twoSidedArrowFiber v w)
    (h2 : (A ◁ stdSimplex.δ (2 : Fin 3)) ≫ H = SSet.const v)
    (h1 : (A ◁ stdSimplex.δ (1 : Fin 3)) ≫ H =
      (β_ A (Δ[1] : SSet.{v})).hom ≫ MonoidalClosed.uncurry (f ≫ pullback.fst _ _ ≫ pullback.fst _ _))
    (h0 : (A ◁ stdSimplex.δ (0 : Fin 3)) ≫ H =
      (β_ A (Δ[1] : SSet.{v})).hom ≫ MonoidalClosed.uncurry (g ≫ pullback.fst _ _ ≫ pullback.fst _ _)) :
    Nonempty (SSet.Homotopy f g) := by
  -- Define `sqToΔ2 : Δ[1] ⊗ Δ[1] ⟶ Δ[2]` sending `(s, t) ↦ if s = 1 then 2 else t`.
  let sqToΔ2 : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ Δ[2] :=
    { app := fun d ↦ TypeCat.ofHom fun p ↦
        ULift.up (SimplexCategory.Hom.mk ⟨fun j ↦
          if p.1.down.toOrderHom j = 1 then (2 : Fin 3)
          else Fin.castSucc (p.2.down.toOrderHom j), fun a b hab ↦ by
            have h1 := p.1.down.toOrderHom.monotone hab
            have h2 := p.2.down.toOrderHom.monotone hab
            by_cases ha : p.1.down.toOrderHom a = 1
            · have hb : p.1.down.toOrderHom b = 1 :=
                le_antisymm (Fin.le_last _) (ha ▸ h1)
              simp [ha, hb]
            · by_cases hb : p.1.down.toOrderHom b = 1
              · simp [ha, hb]; exact Fin.le_last _
              · simp [ha, hb]; exact h2⟩)
      naturality := fun _ _ _ ↦ by ext ⟨p1, p2⟩; apply stdSimplex.ext; intro j; rfl }
  -- Build cylinder `K : A ⊗ Δ[1] ⟶ twoSidedArrowFiber v w` by currying `(A ⊗ Δ[1]) ⊗ Δ[1] ⟶ A ⊗ Δ[2] ⟶ S`.
  let K_body : (Δ[1] : SSet.{v}) ⊗ (A ⊗ (Δ[1] : SSet.{v})) ⟶ S :=
    lift (snd _ _ ≫ fst A _) (lift (fst _ _) (snd _ _ ≫ snd A _) ≫ sqToΔ2) ≫ H
  have hK_1 : curry K_body ≫ arrowEndpoint S 1 = SSet.const w := by
    change curry K_body ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) S = SSet.const w
    rw [comp_evalAtVertex, uncurry_curry]
    dsimp only [K_body]
    have hpt : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (A ⊗ (Δ[1] : SSet.{v}))) ≫
        lift (snd _ _ ≫ fst A _) (lift (fst _ _) (snd _ _ ≫ snd A _) ≫ sqToΔ2) =
        (fst A (Δ[1] : SSet.{v})) ≫ SSet.ι₁ ≫ (A ◁ stdSimplex.δ (0 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp only [SSet.ι₁, Category.assoc, lift_snd_assoc, whiskerLeft_snd, lift_snd]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
        apply stdSimplex.ext; intro j
        change (if (1 : Fin 2) = 1 then (2 : Fin 3) else Fin.castSucc (p.2.down.toOrderHom j)) = 2; rfl
    rw [← Category.assoc, hpt, Category.assoc, Category.assoc, h0]
    have hEval1 : SSet.ι₁ ≫ (β_ A (Δ[1] : SSet.{v})).hom ≫
        MonoidalClosed.uncurry (g ≫ pullback.fst _ _ ≫ pullback.fst _ _) = SSet.const w := by
      have h : (SSet.ι₁ ≫ (β_ A (Δ[1] : SSet.{v})).hom) ≫
          MonoidalClosed.uncurry (g ≫ pullback.fst _ _ ≫ pullback.fst _ _) =
          (g ≫ pullback.fst _ _ ≫ pullback.fst _ _) ≫ arrowEndpoint S 1 := by
        change _ = _ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) S
        rw [comp_evalAtVertex]; congr 1
      rw [← Category.assoc, h, Category.assoc, Category.assoc, pullback.condition, SSet.comp_const,
        SSet.comp_const, SSet.comp_const]
    rw [hEval1, SSet.comp_const]
  have hK_0 : curry K_body ≫ arrowEndpoint S 0 = SSet.const v := by
    change curry K_body ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) S = SSet.const v
    rw [comp_evalAtVertex, uncurry_curry]
    dsimp only [K_body]
    have hpt : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (A ⊗ (Δ[1] : SSet.{v}))) ≫
        lift (snd _ _ ≫ fst A _) (lift (fst _ _) (snd _ _ ≫ snd A _) ≫ sqToΔ2) =
        A ◁ stdSimplex.δ (2 : Fin 3) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, lift_snd, whiskerLeft_snd]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
        apply stdSimplex.ext; intro j
        change (if (0 : Fin 2) = 1 then (2 : Fin 3) else Fin.castSucc (p.2.down.toOrderHom j)) =
          (SimplexCategory.δ (2 : Fin 3)).toOrderHom (p.2.down.toOrderHom j)
        generalize p.2.down.toOrderHom j = k; fin_cases k <;> rfl
    rw [← Category.assoc, hpt, h2]
  let K : A ⊗ (Δ[1] : SSet.{v}) ⟶ twoSidedArrowFiber v w :=
    pullback.lift
      (pullback.lift (curry K_body) (stdSimplex.isTerminalObj₀.from _) (by rw [hK_1, SSet.comp_const]))
      (stdSimplex.isTerminalObj₀.from _)
      (by dsimp only [arrowTargetPullbackSource]; rw [pullback.lift_fst_assoc, hK_0, SSet.comp_const])
  refine ⟨simplicialHomotopyOfCylinder K ?_ ?_⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · apply MonoidalClosed.uncurry_injective
        dsimp only [K]; rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst,
          uncurry_natural_left, uncurry_curry]
        dsimp only [K_body]
        have h0' : ((Δ[1] : SSet.{v}) ◁ SSet.ι₀) ≫
            lift (snd _ _ ≫ fst A _) (lift (fst _ _) (snd _ _ ≫ snd A _) ≫ sqToΔ2) =
            (β_ (Δ[1] : SSet.{v}) A).hom ≫ (A ◁ stdSimplex.δ (1 : Fin 3)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.ι₀]
          · simp only [SSet.ι₀, Category.assoc, lift_snd, whiskerLeft_snd]
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
            apply stdSimplex.ext; intro j
            change (if p.1.down.toOrderHom j = 1 then (2 : Fin 3) else 0) =
              (SimplexCategory.δ (1 : Fin 3)).toOrderHom (p.1.down.toOrderHom j)
            generalize p.1.down.toOrderHom j = k; fin_cases k <;> rfl
        rw [← Category.assoc, h0', Category.assoc, h1, ← Category.assoc, SymmetricCategory.symmetry,
          Category.id_comp, Category.assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · apply MonoidalClosed.uncurry_injective
        dsimp only [K]; rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst,
          uncurry_natural_left, uncurry_curry]
        dsimp only [K_body]
        have h1' : ((Δ[1] : SSet.{v}) ◁ SSet.ι₁) ≫
            lift (snd _ _ ≫ fst A _) (lift (fst _ _) (snd _ _ ≫ snd A _) ≫ sqToΔ2) =
            (β_ (Δ[1] : SSet.{v}) A).hom ≫ (A ◁ stdSimplex.δ (0 : Fin 3)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.ι₁]
          · simp only [SSet.ι₁, Category.assoc, lift_snd, whiskerLeft_snd]
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
            apply stdSimplex.ext; intro j
            change (if p.1.down.toOrderHom j = 1 then (2 : Fin 3) else 1) =
              (SimplexCategory.δ (0 : Fin 3)).toOrderHom (p.1.down.toOrderHom j)
            generalize p.1.down.toOrderHom j = k; fin_cases k <;> rfl
        rw [← Category.assoc, h1', Category.assoc, h0, ← Category.assoc, SymmetricCategory.symmetry,
          Category.id_comp, Category.assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end PartBStep2bGeneric

end

end HigherToposTheory.EtaleSliceFullFaithfulness