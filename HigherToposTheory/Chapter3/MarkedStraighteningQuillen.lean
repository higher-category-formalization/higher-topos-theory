module

public import HigherToposTheory.Chapter3.MarkedProjectiveEnrichedModel
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
public import HigherToposTheory.Chapter3.MarkedStraighteningCofibrations
import HigherToposTheory.Chapter3.MarkedSmallObject
import HigherToposTheory.Chapter3.MarkedStrongHomotopy
import HigherToposTheory.Chapter3.MarkedPushoutProducts
import HigherToposTheory.Chapter3.MarkedModelTransport
import all HigherToposTheory.Chapter3.CartesianFibrationExtension
import Mathlib.Tactic.TFAE

/-!
# Marked straightening preserves Cartesian equivalences and is left Quillen

[HTT Corollary 3.2.1.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=196)
(April 9, 2017, printed p. 178). Marked straightening `St⁺_φ` carries every
Cartesian equivalence in `MarkedSSetOver S` to an objectwise Cartesian
equivalence. Combined with Proposition 3.2.1.7
(`coherentMarkedStraightening_map_projectiveCofibration`), the adjunction
`(St⁺_φ, Un⁺_φ)` is a Quillen adjunction between the Cartesian model on
`MarkedSSetOver S` and the projective model on `MarkedSimplicialPresheafDiagram B`.
-/

universe u

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}

private theorem markedAnodyne_flatToSharp_coherentIso_whiskerRight (X : MarkedSSet.{u}) :
    MarkedSSet.markedAnodyne (MarkedSSet.flatToSharp.app coherentIso.{u} ▷ X) := by
  have : coherentIso.{u}.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ j hj ↦ coherentIso.rlp_terminal_from j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))
  have hj : MarkedSSet.markedAnodyne (MarkedSSet.flatToSharp.app coherentIso.{u}) :=
    MarkedSSet.markedAnodyne_flatToSharp coherentIso.{u}
  have hX : MarkedSSet.cofibrations (initial.to X) := by
    rw [MarkedSSet.cofibrations_iff]
    let : PreservesColimits MarkedSSet.forget :=
      MarkedSSet.sharpAdjunction.leftAdjoint_preservesColimits
    let hInit : IsInitial (⊥_ MarkedSSet.{u}).obj :=
      initialIsInitial.isInitialObj MarkedSSet.forget _
    let e : (⊥_ MarkedSSet.{u}).obj ≅ ⊥_ SSet.{u} := hInit.uniqueUpToIso initialIsInitial
    have hcomp : (initial.to X).hom = e.hom ≫ initial.to X.obj := hInit.hom_ext _ _
    rw [hcomp]
    infer_instance
  let P := Functor.PushoutObjObj.ofIsInitialRight (MonoidalCategory.curriedTensor MarkedSSet.{u})
    (MarkedSSet.flatToSharp.app coherentIso.{u}) (initial.to X) initialIsInitial
  exact (MarkedSSet.markedAnodyne_pushoutProduct_iff P).1 (MarkedSSet.markedAnodyne_pushoutProduct hj hX)

private theorem markedAnodyne_sharpCoherentEndpoint (X : MarkedSSet.{u})
    (v : coherentIso.{u} _⦋0⦌) :
    MarkedSSet.markedAnodyne
      (lift ((MarkedSSet.sharpHomEquiv X _).symm (SSet.const v)) (𝟙 X) :
        X ⟶ MarkedSSet.sharp.obj coherentIso.{u} ⊗ X) := by
  have h := MarkedSSet.markedAnodyne_coherentEndpoint X v
  let b := (β_ X (MarkedSSet.sharp.obj coherentIso.{u})).hom
  have hEq : (lift ((MarkedSSet.sharpHomEquiv X _).symm (SSet.const v)) (𝟙 X) :
      X ⟶ MarkedSSet.sharp.obj coherentIso.{u} ⊗ X) =
      MarkedSSet.coherentEndpoint X v ≫ b := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MarkedSSet.coherentEndpoint, b]
  rw [hEq]
  exact (MarkedSSet.markedAnodyne.cancel_right_of_respectsIso _ b).2 h

/-- Every projective trivial cofibration of marked diagrams is an objectwise Cartesian equivalence. -/
theorem projectiveTrivialCofibrations_le_objectwiseCartesianEquivalences
    {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G)
    (hf : MarkedSimplicialPresheafDiagram.projectiveTrivialCofibrations B f) :
    MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences B f := by
  obtain ⟨M, _, hW, hF, _⟩ := MarkedSimplicialPresheafDiagram.exists_projectiveModelCategory B
  let : ModelCategory (MarkedSimplicialPresheafDiagram B) := M
  have htriv : trivialCofibrations (MarkedSimplicialPresheafDiagram B) f := by
    rw [← fibrations_llp, hF]
    exact hf
  exact hW ▸ htriv.2

private def constFlatMap (X : MarkedSSet.{u}) {K : SSet.{u}} (v : K _⦋0⦌) :
    X ⟶ MarkedSSet.flat.obj K where
  hom := SSet.const v
  map_mem {e} _ := ⟨v, by rw [SSet.comp_const]⟩

private theorem coherentMarkedStraightening_stronglyHomotopic_localization_eq
    [ModelCategory MarkedSSet.{u}]
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences)
    (φ : coherentRealization.obj S ⟶ B) {X Y : MarkedSSetOver S}
    {f g : X ⟶ Y} (hfg : MarkedSSet.StronglyHomotopic f g) (b : B) :
    let Q := (weakEquivalences MarkedSSet.{u}).Q
    Q.map (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor φ).map f) b) =
      Q.map (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor φ).map g) b) := by
  intro Q
  obtain ⟨k, hk₀, hk₁⟩ := (MarkedSSet.stronglyHomotopic_iff_coherentIso f g).1 hfg
  let H_data := MarkedSSet.flatMapOverEquiv coherentIso.{u} X Y k
  let C_flat : MarkedSSetOver S := Over.mk (snd (MarkedSSet.flat.obj coherentIso.{u}) X.left ≫ X.hom)
  let C_sharp : MarkedSSetOver S := Over.mk (snd (MarkedSSet.sharp.obj coherentIso.{u}) X.left ≫ X.hom)
  let H : C_flat ⟶ Y := Over.homMk H_data.1 H_data.2
  let ι₀ : X ⟶ C_flat := Over.homMk
    (lift (constFlatMap X.left coherentIso.x₀) (𝟙 X.left)) (by simp [C_flat])
  let ι₁ : X ⟶ C_flat := Over.homMk
    (lift (constFlatMap X.left coherentIso.x₁) (𝟙 X.left)) (by simp [C_flat])
  let pr : C_flat ⟶ X := Over.homMk (snd _ _) rfl
  let j : C_flat ⟶ C_sharp := Over.homMk (MarkedSSet.flatToSharp.app coherentIso.{u} ▷ X.left)
    (by simp [C_flat, C_sharp])
  have h₀pr : ι₀ ≫ pr = 𝟙 X := Over.OverMorphism.ext (lift_snd _ _)
  have h₁pr : ι₁ ≫ pr = 𝟙 X := Over.OverMorphism.ext (lift_snd _ _)
  have h₀H : ι₀ ≫ H = f := by
    apply Over.OverMorphism.ext
    have hcomp := MarkedSSet.flatMapOverEquiv_comp_parameter X Y
      (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) k
    rw [hk₀, MarkedSSet.flatMapOverEquiv_vertex] at hcomp
    have hfac : ι₀.left =
        lift (constFlatMap X.left (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 X.left) ≫
        MarkedSSet.flat.map (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ▷ X.left := by
      apply CartesianMonoidalCategory.hom_ext
      · apply MarkedSSet.hom_ext
        change SSet.const coherentIso.x₀ =
          SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫
            (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u})
        exact (SSet.comp_const _ _).symm
      · simp [ι₀]
    change ι₀.left ≫ H_data.1 = f.left
    rw [hfac, Category.assoc, ← hcomp, lift_snd_assoc, Category.id_comp]
  have h₁H : ι₁ ≫ H = g := by
    apply Over.OverMorphism.ext
    have hcomp := MarkedSSet.flatMapOverEquiv_comp_parameter X Y
      (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) k
    rw [hk₁, MarkedSSet.flatMapOverEquiv_vertex] at hcomp
    have hfac : ι₁.left =
        lift (constFlatMap X.left (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 X.left) ≫
        MarkedSSet.flat.map (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ▷ X.left := by
      apply CartesianMonoidalCategory.hom_ext
      · apply MarkedSSet.hom_ext
        change SSet.const coherentIso.x₁ =
          SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫
            (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u})
        exact (SSet.comp_const _ _).symm
      · simp [ι₁]
    change ι₁.left ≫ H_data.1 = g.left
    rw [hfac, Category.assoc, ← hcomp, lift_snd_assoc, Category.id_comp]
  have hjW : weakEquivalences MarkedSSet.{u}
      (MarkedSimplicialPresheafDiagram.component ((coherentMarkedStraighteningFunctor φ).map j) b) := by
    rw [hW]
    exact projectiveTrivialCofibrations_le_objectwiseCartesianEquivalences _
      (coherentMarkedStraightening_map_projectiveTrivialCofibration φ j
        (markedAnodyne_flatToSharp_coherentIso_whiskerRight X.left)) b
  have hcompW : weakEquivalences MarkedSSet.{u}
      (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor φ).map (ι₀ ≫ j)) b) := by
    rw [hW]
    have hma : MarkedSSet.markedAnodyne (ι₀ ≫ j).left := by
      have heq : (ι₀ ≫ j).left =
          lift ((MarkedSSet.sharpHomEquiv X.left _).symm (SSet.const coherentIso.x₀)) (𝟙 X.left) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply MarkedSSet.hom_ext
          change SSet.const coherentIso.x₀ ≫ 𝟙 _ = SSet.const coherentIso.x₀
          exact Category.comp_id _
        · simp [ι₀, j]
      rw [heq]
      exact markedAnodyne_sharpCoherentEndpoint X.left coherentIso.x₀
    exact projectiveTrivialCofibrations_le_objectwiseCartesianEquivalences _
      (coherentMarkedStraightening_map_projectiveTrivialCofibration φ (ι₀ ≫ j) hma) b
  have hι₀W : weakEquivalences MarkedSSet.{u}
      (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor φ).map ι₀) b) := by
    apply (weakEquivalences MarkedSSet.{u}).of_postcomp _ _ hjW
    have hfc : MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor φ).map ι₀) b ≫
        MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor φ).map j) b =
        MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor φ).map (ι₀ ≫ j)) b := by
      rw [Functor.map_comp]
      exact ((MarkedSimplicialPresheafDiagram.evaluateAt b).map_comp _ _).symm
    rwa [hfc]
  let St := coherentMarkedStraighteningFunctor φ ⋙ MarkedSimplicialPresheafDiagram.evaluateAt b
  have : IsIso (Q.map (St.map ι₀)) :=
    Localization.inverts Q (weakEquivalences MarkedSSet.{u}) _ hι₀W
  have : IsIso (Q.map (St.map pr)) :=
    (isIso_comp_left_iff (Q.map (St.map ι₀)) (Q.map (St.map pr))).1 (by
      rw [← Q.map_comp, ← St.map_comp, h₀pr, St.map_id, Q.map_id]; infer_instance)
  have hEq : Q.map (St.map ι₀) = Q.map (St.map ι₁) := by
    rw [← cancel_mono (Q.map (St.map pr)), ← Q.map_comp, ← Q.map_comp,
      ← St.map_comp, ← St.map_comp, h₀pr, h₁pr]
  change Q.map (St.map f) = Q.map (St.map g)
  rw [← h₀H, ← h₁H, St.map_comp, St.map_comp, Q.map_comp, Q.map_comp, hEq]

private theorem coherentMarkedStraightening_map_cartesianEquivalence_of_fibrant
    (φ : coherentRealization.obj S ⟶ B) {X Y : MarkedSSetOver S}
    (hX : MarkedSSet.markedAnodyne.rlp X.hom) (hY : MarkedSSet.markedAnodyne.rlp Y.hom)
    (f : X ⟶ Y) (hf : MarkedSSet.IsCartesianEquivalence f) :
    MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences B
      ((coherentMarkedStraighteningFunctor φ).map f) := by
  obtain ⟨hp, hmX⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural X.left X.hom.hom).1 hX
  obtain ⟨hq, hmY⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural Y.left Y.hom.hom).1 hY
  let X' := MarkedSSetOver.mk (MarkedSSet.natural X.hom.hom hp) X.hom.hom
  let Y' := MarkedSSetOver.mk (MarkedSSet.natural Y.hom.hom hq) Y.hom.hom
  let eX : X ≅ X' := Over.isoMk (eqToIso hmX) (MarkedSSet.hom_ext (by
    change MarkedSSet.forget.map (eqToHom hmX) ≫ X.hom.hom = X.hom.hom
    rw [eqToHom_map]; exact Category.id_comp _))
  let eY : Y ≅ Y' := Over.isoMk (eqToIso hmY) (MarkedSSet.hom_ext (by
    change MarkedSSet.forget.map (eqToHom hmY) ≫ Y.hom.hom = Y.hom.hom
    rw [eqToHom_map]; exact Category.id_comp _))
  let f' : X' ⟶ Y' := eX.inv ≫ f ≫ eY.hom
  have hf' : MarkedSSet.IsCartesianEquivalence f' :=
    (MarkedSSet.cartesianEquivalences S).comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso eX.inv)
      ((MarkedSSet.cartesianEquivalences S).comp_mem _ _ hf
        (MarkedSSet.isCartesianEquivalence_of_isIso eY.hom))
  obtain ⟨r', hL, hR⟩ := ((MarkedSSet.cartesianEquivalence_tfae hp hq f').out 1 2).1 hf'
  obtain ⟨MM, _, hW, _, _, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory MarkedSSet.{u} := MM
  let Q := (weakEquivalences MarkedSSet.{u}).Q
  intro b
  let St := coherentMarkedStraighteningFunctor φ ⋙ MarkedSimplicialPresheafDiagram.evaluateAt b
  have hQL : Q.map (St.map f') ≫ Q.map (St.map r') = 𝟙 _ := by
    rw [← Q.map_comp, ← St.map_comp]
    refine (coherentMarkedStraightening_stronglyHomotopic_localization_eq hW φ hL b).trans ?_
    change Q.map (St.map (𝟙 X')) = 𝟙 _
    rw [St.map_id, Q.map_id]
  have hQR : Q.map (St.map r') ≫ Q.map (St.map f') = 𝟙 _ := by
    rw [← Q.map_comp, ← St.map_comp]
    refine (coherentMarkedStraightening_stronglyHomotopic_localization_eq hW φ hR b).trans ?_
    change Q.map (St.map (𝟙 Y')) = 𝟙 _
    rw [St.map_id, Q.map_id]
  have hIso' : IsIso (Q.map (St.map f')) := ⟨⟨Q.map (St.map r'), hQL, hQR⟩⟩
  have hfac : f = eX.hom ≫ f' ≫ eY.inv := by simp [f']
  have hIso : IsIso (Q.map (St.map f)) := by
    rw [hfac, St.map_comp, St.map_comp, Q.map_comp, Q.map_comp]
    infer_instance
  rw [← hW, ← weakEquivalence_iff]
  exact (weakEquivalence_iff_localization_isIso _).2 hIso

/-- HTT Corollary 3.2.1.16. Marked coherent straightening carries every Cartesian
equivalence in `MarkedSSetOver S` to an objectwise Cartesian equivalence. -/
theorem coherentMarkedStraightening_map_objectwiseCartesianEquivalence
    (φ : coherentRealization.obj S ⟶ B) {X Y : MarkedSSetOver S}
    (f : X ⟶ Y) (hf : MarkedSSet.IsCartesianEquivalence f) :
    MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences B
      ((coherentMarkedStraighteningFunctor φ).map f) := by
  let dX := MorphismProperty.factorizationData MarkedSSet.markedAnodyne
    MarkedSSet.markedAnodyne.rlp X.hom
  let X' : MarkedSSetOver S := Over.mk dX.p
  let iX : X ⟶ X' := Over.homMk dX.i dX.fac
  have hiX : MarkedSSet.markedAnodyne iX.left := dX.hi
  have hX' : MarkedSSet.markedAnodyne.rlp X'.hom := dX.hp
  let P : MarkedSSetOver S := pushout iX f
  let jY : Y ⟶ P := pushout.inr iX f
  let jX' : X' ⟶ P := pushout.inl iX f
  have hjY : MarkedSSet.markedAnodyne jY.left := by
    have hpo : IsPushout f.left iX.left jY.left jX'.left :=
      ((IsPushout.of_hasPushout iX f).map (Over.forget _)).flip
    exact MarkedSSet.markedAnodyne.of_isPushout hpo hiX
  let dP := MorphismProperty.factorizationData MarkedSSet.markedAnodyne
    MarkedSSet.markedAnodyne.rlp P.hom
  let Y' : MarkedSSetOver S := Over.mk dP.p
  let kP : P ⟶ Y' := Over.homMk dP.i dP.fac
  have hkP : MarkedSSet.markedAnodyne kP.left := dP.hi
  have hY' : MarkedSSet.markedAnodyne.rlp Y'.hom := dP.hp
  let iY : Y ⟶ Y' := jY ≫ kP
  let f' : X' ⟶ Y' := jX' ≫ kP
  have hiY : MarkedSSet.markedAnodyne iY.left :=
    MarkedSSet.markedAnodyne.comp_mem _ _ hjY hkP
  have hsq : iX ≫ f' = f ≫ iY := by
    dsimp only [f', iY, jX', jY]
    rw [← Category.assoc, pushout.condition, Category.assoc]
  have hiX_cart : MarkedSSet.IsCartesianEquivalence iX :=
    MarkedSSet.isCartesianEquivalence_of_markedAnodyne iX hiX
  have hiY_cart : MarkedSSet.IsCartesianEquivalence iY :=
    MarkedSSet.isCartesianEquivalence_of_markedAnodyne iY hiY
  have hf'_cart : MarkedSSet.IsCartesianEquivalence f' :=
    (MarkedSSet.cartesianEquivalences S).of_precomp iX f' hiX_cart
      (hsq.symm ▸ (MarkedSSet.cartesianEquivalences S).comp_mem f iY hf hiY_cart)
  have hf'_st := coherentMarkedStraightening_map_cartesianEquivalence_of_fibrant φ hX' hY' f' hf'_cart
  have hiX_st := projectiveTrivialCofibrations_le_objectwiseCartesianEquivalences _
    (coherentMarkedStraightening_map_projectiveTrivialCofibration φ iX hiX)
  have hiY_st := projectiveTrivialCofibrations_le_objectwiseCartesianEquivalences _
    (coherentMarkedStraightening_map_projectiveTrivialCofibration φ iY hiY)
  obtain ⟨MM, _, hW, _, _, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory MarkedSSet.{u} := MM
  intro b
  let St := coherentMarkedStraighteningFunctor φ ⋙ MarkedSimplicialPresheafDiagram.evaluateAt b
  have hcomm : St.map iX ≫ St.map f' = St.map f ≫ St.map iY := by
    rw [← St.map_comp, ← St.map_comp, hsq]
  rw [← hW]
  apply (weakEquivalences MarkedSSet.{u}).of_postcomp (St.map f) (St.map iY) (hW.symm ▸ hiY_st b)
  rw [← hcomm]
  exact (weakEquivalences MarkedSSet.{u}).comp_mem _ _ (hW.symm ▸ hiX_st b) (hW.symm ▸ hf'_st b)

/-- The marked straightening-unstraightening adjunction `(St⁺_φ, Un⁺_φ)` is a Quillen
adjunction between the Cartesian model on `MarkedSSetOver S` and the projective model on
`MarkedSimplicialPresheafDiagram B`. -/
theorem isQuillenAdjunction_coherentMarkedStraightening
    (φ : coherentRealization.obj S ⟶ B)
    [ModelCategory (MarkedSSetOver S)]
    (hSC : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = MarkedSSet.cofibrationsOver S)
    (hSW : weakEquivalences (MarkedSSetOver S) = MarkedSSet.cartesianEquivalences S)
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    (hBC : HomotopicalAlgebra.cofibrations (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.projectiveCofibrations B)
    (hBW : weakEquivalences (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences B) :
    IsQuillenAdjunction (coherentMarkedStraighteningAdjunction φ) where
  map_cofibration {X Y} f hf := by
    rw [hBC]
    exact coherentMarkedStraightening_map_projectiveCofibration φ f (hSC ▸ hf)
  map_trivialCofibration {X Y} f hf := by
    refine ⟨?_, ?_⟩
    · rw [hBC]
      exact coherentMarkedStraightening_map_projectiveCofibration φ f (hSC ▸ hf.1)
    · rw [hBW]
      have hfW : MarkedSSet.cartesianEquivalences S f := hSW ▸ hf.2
      exact coherentMarkedStraightening_map_objectwiseCartesianEquivalence φ f hfW

end

end HigherToposTheory
