module

public import HigherToposTheory.Chapter7.PosetPresheafMappingSections
public import HigherToposTheory.Chapter7.RelativeNerveMappingSections
public import HigherToposTheory.Chapter5.StrictArrowDiagrams
public import HigherToposTheory.Chapter4.StrictKanPullbacks
public import HigherToposTheory.Chapter4.ColimitSectionCriterion
public import HigherToposTheory.Chapter1.OppositeEdgeHomotopies

import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Chapter3.RelativeNerveBaseChange
import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
import HigherToposTheory.Chapter3.RelativeNerveQuillen
import HigherToposTheory.Chapter4.OppositeSectionSpaces
import HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
import all HigherToposTheory.Chapter7.RelativeSheafificationMappingSpace
import all HigherToposTheory.Chapter4.ColimitSectionCriterion
import all HigherToposTheory.Chapter4.FatOvercategory
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter5.StrictArrowDiagrams
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter7.PosetPresheafMappingSections
import all LeanFormalizations.Quasicategories.LastOuterHornFilling
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

/-!
# Strict presheaf arrow comparison and constant-diagram evaluation at top

This module bridges strict simplicial presheaves on a small poset `P` with the quasicategory of
presheaves of spaces `Fun(ULift (nerve P).op, spaces.{u})`:

1. `simplicialGeometricWeakEquivalences_fatEdgeRestriction_iff_isIso_opPostcompose`:
   For any quasicategory `C`, edge `e : x ⟶ y`, and vertex `z`, restricting fat sections along
   `δ 1 : Δ[0] ⟶ Δ[1]` is a geometric weak equivalence iff postcomposition with `opEdge e` on
   the opposite right mapping space is an isomorphism in `toKanHomotopyCategory`.
2. `simplicialGeometricWeakEquivalences_strictPresheafArrow_iff` and
   `isIso_opPostcompose_strictPresheafArrow_iff`:
   For a morphism `α : F ⟶ H` between projectively cofibrant, objectwise Kan presheaves on `Pᵒᵖ`
   and an objectwise Kan presheaf `G : Pᵒᵖ ⥤ SSet.{u}`, the induced edge in `Fun(S, spaces.{u})`
   induces a geometric weak equivalence on mapping spaces into `G` iff the strict mapping-space
   precomposition `simplicialPresheafMappingPrecomp G α` is a geometric weak equivalence.
3. `isIso_rightMappingSpaceMap_op_evalAtTop_const`:
   When `P` has a top element `⊤`, evaluation at `⊤` induces an isomorphism in
   `toKanHomotopyCategory` on opposite right mapping spaces from `G` to any constant diagram `K`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
  HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeNerve
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev UL := SSet.uliftFunctor.{u + 1, u}

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

local instance : simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private theorem opOpIso_hom_nat {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.opFunctor.map (SSet.opFunctor.map f) ≫ (SSet.opFunctorCompOpFunctorIso.app Y).hom =
      (SSet.opFunctorCompOpFunctorIso.app X).hom ≫ f :=
  SSet.opFunctorCompOpFunctorIso.hom.naturality f

private theorem opOpIso_inv_nat {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ (SSet.opFunctorCompOpFunctorIso.app Y).inv =
      (SSet.opFunctorCompOpFunctorIso.app X).inv ≫ SSet.opFunctor.map (SSet.opFunctor.map f) :=
  SSet.opFunctorCompOpFunctorIso.inv.naturality f

/-! ### Section 1: Projective cofibrancy and opposite simplicial presheaf mapping spaces -/

section PresheafOpComparison

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

/-- The relative-nerve left adjoint `Over (nerve C) ⥤ (C ⥤ SSet.{u})` lands in projectively
cofibrant diagrams. -/
theorem isCofibrant_leftAdjoint {C : Type u} [SmallCategory C] (X : Over (nerve C)) :
    IsCofibrant (leftAdjointFunctor.obj X) := by
  rw [isCofibrant_iff]
  have : PreservesColimits (leftAdjointFunctor (C := C)) :=
    RelativeNerve.adjunction.leftAdjoint_preservesColimits
  have hInit : IsInitial (leftAdjointFunctor.obj (⊥_ Over (nerve C))) :=
    initialIsInitial.isInitialObj leftAdjointFunctor _
  let e : (⊥_ (C ⥤ SSet.{u})) ≅ leftAdjointFunctor.obj (⊥_ Over (nerve C)) :=
    initialIsInitial.uniqueUpToIso hInit
  have hfac : initial.to (leftAdjointFunctor.obj X) =
      e.hom ≫ leftAdjointFunctor.map (initial.to X) := initial.hom_ext _ _
  rw [hfac]
  have hcof : Cofibration (leftAdjointFunctor.map (initial.to X)) := by
    rw [cofibration_iff, ← trivialFibrations_llp]
    intro P Q p hp
    have htriv : ∀ c, trivialKanFibrations (p.app c) := fun c ↦ by
      have hfib : projectiveFibrations C SSet.{u} p :=
        (projectiveKanQuillenModelCategory_fibrations C) ▸ hp.1
      have hweq : diagramWeakEquivalences C SSet.{u} p :=
        (projectiveKanQuillenModelCategory_weakEquivalences C) ▸ hp.2
      let : Fibration (p.app c) := (projectiveFibrations_iff p).1 hfib c
      have hw : WeakEquivalence (p.app c) := (diagramWeakEquivalences_iff p).1 hweq c
      have hrlp := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration
        (p.app c)).2 ((weakEquivalence_iff _).1 hw)
      exact (trivialKanFibrations_iff (p.app c)).2 fun n ↦ hrlp (SSet.boundary n).ι inferInstance
    have hmono : Mono (initial.to X).left := by
      have hbot : IsInitial (⊥_ Over (nerve C)).left :=
        initialIsInitial.isInitialObj (Over.forget (nerve C)) _
      let e0 : (⊥_ SSet.{u}) ≅ (⊥_ Over (nerve C)).left :=
        initialIsInitial.uniqueUpToIso hbot
      have heq : initial.to X.left = e0.hom ≫ (initial.to X).left := initial.hom_ext _ _
      have : Mono (e0.hom ≫ (initial.to X).left) := heq ▸ inferInstance
      have : Mono (e0.inv ≫ e0.hom ≫ (initial.to X).left) := mono_comp _ _
      rwa [Iso.inv_hom_id_assoc] at this
    exact hasLiftingProperty_leftAdjoint_map (initial.to X) hmono p htriv
  rw [cofibration_iff]
  exact (cofibrations (C ⥤ SSet.{u})).comp_mem _ _
    ((cofibrations (C ⥤ SSet.{u})).of_isIso e.hom) ((cofibration_iff _).1 hcof)

private theorem rlp_monomorphisms_opFunctor_map {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) :
    (monomorphisms SSet.{u}).rlp (SSet.opFunctor.map p) := by
  intro A B i hi
  constructor
  intro u v sq
  let i' : A.op ⟶ B.op := SSet.opFunctor.map i
  have hi' : Mono i' := SSet.opEquivalence.functor.map_mono i
  let u' : A.op ⟶ X := SSet.opFunctor.map u ≫ (SSet.opFunctorCompOpFunctorIso.app X).hom
  let v' : B.op ⟶ Y := SSet.opFunctor.map v ≫ (SSet.opFunctorCompOpFunctorIso.app Y).hom
  have hsq' : CommSq u' i' p v' := ⟨by
    dsimp only [u', v', i']
    rw [Category.assoc, ← opOpIso_hom_nat p, ← Category.assoc, ← SSet.opFunctor.map_comp,
      sq.w, SSet.opFunctor.map_comp, Category.assoc]⟩
  obtain ⟨l⟩ := ((hp i' hi').sq_hasLift hsq').exists_lift
  have htri (Z : SSet.{u}) :
      (SSet.opFunctorCompOpFunctorIso.app Z.op).inv ≫
        SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app Z).hom = 𝟙 Z.op := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro z; rfl
  refine ⟨⟨(SSet.opFunctorCompOpFunctorIso.app B).inv ≫ SSet.opFunctor.map l.l, ?_, ?_⟩⟩
  · rw [← Category.assoc, opOpIso_inv_nat i, Category.assoc, ← SSet.opFunctor.map_comp,
      l.fac_left]
    dsimp only [u']
    rw [SSet.opFunctor.map_comp, ← Category.assoc, ← opOpIso_inv_nat u, Category.assoc,
      htri X, Category.comp_id]
  · rw [Category.assoc, ← SSet.opFunctor.map_comp, l.fac_right]
    dsimp only [v']
    rw [SSet.opFunctor.map_comp, ← Category.assoc, ← opOpIso_inv_nat v, Category.assoc,
      htri Y, Category.comp_id]

/-- Objectwise simplicial opposite preserves projective cofibrations. -/
theorem cofibration_whiskerRight_opFunctor {C : Type u} [SmallCategory C]
    {P Q : C ⥤ SSet.{u}} (f : P ⟶ Q) [Cofibration f] :
    Cofibration (Functor.whiskerRight f SSet.opFunctor) := by
  rw [cofibration_iff, ← trivialFibrations_llp]
  intro A B p hp
  let pOp : A ⋙ SSet.opFunctor ⟶ B ⋙ SSet.opFunctor := Functor.whiskerRight p SSet.opFunctor
  have hpOp : trivialFibrations (C ⥤ SSet.{u}) pOp := by
    have hfib : fibrations (C ⥤ SSet.{u}) pOp := by
      rw [projectiveKanQuillenModelCategory_fibrations, projectiveFibrations_iff]
      intro c
      have hfib_p : projectiveFibrations C SSet.{u} p :=
        (projectiveKanQuillenModelCategory_fibrations C) ▸ hp.1
      have hweq_p : diagramWeakEquivalences C SSet.{u} p :=
        (projectiveKanQuillenModelCategory_weakEquivalences C) ▸ hp.2
      let : Fibration (p.app c) := (projectiveFibrations_iff p).1 hfib_p c
      have hw : WeakEquivalence (p.app c) := (diagramWeakEquivalences_iff p).1 hweq_p c
      have hrlp := rlp_monomorphisms_opFunctor_map
        ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration (p.app c)).2
          ((weakEquivalence_iff _).1 hw))
      rw [← modelCategoryQuillen.cofibrations_eq, cofibrations_rlp] at hrlp
      exact (fibration_iff _).2 hrlp.1
    have hweq : weakEquivalences (C ⥤ SSet.{u}) pOp := by
      rw [projectiveKanQuillenModelCategory_weakEquivalences, diagramWeakEquivalences_iff]
      intro c
      have hweq_p : diagramWeakEquivalences C SSet.{u} p :=
        (projectiveKanQuillenModelCategory_weakEquivalences C) ▸ hp.2
      have hw : WeakEquivalence (p.app c) := (diagramWeakEquivalences_iff p).1 hweq_p c
      rw [weakEquivalence_iff]
      exact (simplicialGeometricWeakEquivalences_opFunctor_map_iff (p.app c)).2
        ((weakEquivalence_iff _).1 hw)
    exact ⟨hfib, hweq⟩
  have hlp : HasLiftingProperty f pOp :=
    ((trivialFibrations_llp (C := C ⥤ SSet.{u})) ▸ (cofibration_iff f).1 inferInstance) _ hpOp
  constructor
  intro u v sq
  let jObj (X : C ⥤ SSet.{u}) : X ⋙ SSet.opFunctor ⋙ SSet.opFunctor ≅ X :=
    NatIso.ofComponents (fun c ↦ SSet.opFunctorCompOpFunctorIso.app (X.obj c))
      fun g ↦ opOpIso_hom_nat (X.map g)
  have hsq' : CommSq ((jObj P).inv ≫ Functor.whiskerRight u SSet.opFunctor) f pOp
      ((jObj Q).inv ≫ Functor.whiskerRight v SSet.opFunctor) := ⟨by
    apply NatTrans.ext; funext c
    change (SSet.opFunctorCompOpFunctorIso.app (P.obj c)).inv ≫
        SSet.opFunctor.map (u.app c) ≫ SSet.opFunctor.map (p.app c) =
      f.app c ≫ (SSet.opFunctorCompOpFunctorIso.app (Q.obj c)).inv ≫ SSet.opFunctor.map (v.app c)
    rw [← SSet.opFunctor.map_comp]
    have hwc : u.app c ≫ p.app c = SSet.opFunctor.map (f.app c) ≫ v.app c :=
      congrArg (fun t : P ⋙ SSet.opFunctor ⟶ B ↦ t.app c) sq.w
    rw [hwc, SSet.opFunctor.map_comp, ← Category.assoc, ← opOpIso_inv_nat (f.app c), Category.assoc]⟩
  obtain ⟨l⟩ := (hlp.sq_hasLift hsq').exists_lift
  have htri (Z : SSet.{u}) :
      SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app Z).inv ≫
        (SSet.opFunctorCompOpFunctorIso.app (SSet.opFunctor.obj Z)).hom =
      𝟙 (SSet.opFunctor.obj Z) := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro z; rfl
  refine ⟨⟨Functor.whiskerRight l.l SSet.opFunctor ≫ (jObj A).hom, ?_, ?_⟩⟩
  · apply NatTrans.ext; funext c
    change SSet.opFunctor.map (f.app c) ≫ SSet.opFunctor.map (l.l.app c) ≫
        (SSet.opFunctorCompOpFunctorIso.app (A.obj c)).hom = u.app c
    rw [← SSet.opFunctor.map_comp_assoc]
    have hfl : f.app c ≫ l.l.app c =
        (SSet.opFunctorCompOpFunctorIso.app (P.obj c)).inv ≫ SSet.opFunctor.map (u.app c) :=
      congrArg (fun t : P ⟶ A ⋙ SSet.opFunctor ↦ t.app c) l.fac_left
    rw [hfl, SSet.opFunctor.map_comp, Category.assoc, opOpIso_hom_nat (u.app c), ← Category.assoc]
    exact (congrArg (· ≫ u.app c) (htri (P.obj c))).trans (Category.id_comp _)
  · apply NatTrans.ext; funext c
    change (SSet.opFunctor.map (l.l.app c) ≫
        (SSet.opFunctorCompOpFunctorIso.app (A.obj c)).hom) ≫ p.app c = v.app c
    rw [Category.assoc, ← opOpIso_hom_nat (p.app c), ← Category.assoc, ← SSet.opFunctor.map_comp]
    have hfr : l.l.app c ≫ SSet.opFunctor.map (p.app c) =
        (SSet.opFunctorCompOpFunctorIso.app (Q.obj c)).inv ≫ SSet.opFunctor.map (v.app c) :=
      congrArg (fun t : Q ⟶ B ⋙ SSet.opFunctor ↦ t.app c) l.fac_right
    rw [hfr, SSet.opFunctor.map_comp, Category.assoc, opOpIso_hom_nat (v.app c), ← Category.assoc]
    exact (congrArg (· ≫ v.app c) (htri (Q.obj c))).trans (Category.id_comp _)

/-- Objectwise simplicial opposite preserves projectively cofibrant presheaves. -/
theorem isCofibrant_comp_opFunctor {C : Type u} [SmallCategory C]
    (P : C ⥤ SSet.{u}) [IsCofibrant P] :
    IsCofibrant (P ⋙ SSet.opFunctor) := by
  rw [isCofibrant_iff]
  let E : (C ⥤ SSet.{u}) ≌ (C ⥤ SSet.{u}) := SSet.opEquivalence.{u}.congrRight
  have : PreservesColimits E.functor := E.toAdjunction.leftAdjoint_preservesColimits
  have hInit : IsInitial (E.functor.obj (⊥_ (C ⥤ SSet.{u}))) :=
    initialIsInitial.isInitialObj E.functor _
  let e : (⊥_ (C ⥤ SSet.{u})) ≅ E.functor.obj (⊥_ (C ⥤ SSet.{u})) :=
    initialIsInitial.uniqueUpToIso hInit
  have hfac : initial.to (P ⋙ SSet.opFunctor) =
      e.hom ≫ Functor.whiskerRight (initial.to P) SSet.opFunctor := initial.hom_ext _ _
  rw [hfac]
  have hcof : Cofibration (Functor.whiskerRight (initial.to P) SSet.opFunctor) :=
    cofibration_whiskerRight_opFunctor (initial.to P)
  rw [cofibration_iff]
  exact (cofibrations (C ⥤ SSet.{u})).comp_mem _ _
    ((cofibrations (C ⥤ SSet.{u})).of_isIso e.hom) ((cofibration_iff _).1 hcof)

private abbrev O := SSet.opFunctor.{u}
private abbrev opFF : (O.{u}).FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
private abbrev opProd (A B : SSet.{u}) := Functor.Monoidal.μIso O A B

private def presheafTensorOpIso {C : Type u} [Category.{u} C] (P : C ⥤ SSet.{u}) (T : SSet.{u}) :
    presheafTensor (P ⋙ O) T.op ≅ presheafTensor P T ⋙ O :=
  NatIso.ofComponents (fun c ↦ opProd (P.obj c) T) fun f ↦
    (Functor.LaxMonoidal.μ_natural_left O (P.map f) T).symm

private def mappingOpTests {C : Type u} [Category.{u} C] (P G : C ⥤ SSet.{u}) (T : SSet.{u}) :
    (T ⟶ simplicialPresheafMappingSpace P G) ≃
      (T.op ⟶ simplicialPresheafMappingSpace (P ⋙ O) (G ⋙ O)) :=
  (simplicialPresheafMappingEquiv P G T).trans <|
    (Equiv.mk
      (fun α ↦ (presheafTensorOpIso P T).hom ≫ Functor.whiskerRight α O)
      (fun β ↦
        { app c := opFF.preimage ((presheafTensorOpIso P T).inv.app c ≫ β.app c)
          naturality c d f := opFF.map_injective (by
            simp only [Functor.map_comp, opFF.map_preimage]
            have h1 : O.map ((presheafTensor P T).map f) ≫ (presheafTensorOpIso P T).inv.app d =
                (presheafTensorOpIso P T).inv.app c ≫ (presheafTensor (P ⋙ O) T.op).map f :=
              (presheafTensorOpIso P T).inv.naturality f
            have h2 := β.naturality f
            change O.map ((presheafTensor P T).map f) ≫ (presheafTensorOpIso P T).inv.app d ≫ β.app d =
              ((presheafTensorOpIso P T).inv.app c ≫ β.app c) ≫ O.map (G.map f)
            rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]
            rfl) })
      (fun α ↦ by
        apply NatTrans.ext; funext c
        apply opFF.map_injective
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, opFF.map_preimage,
          Iso.inv_hom_id_app_assoc])
      (fun β ↦ by
        apply NatTrans.ext; funext c
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, opFF.map_preimage,
          Iso.hom_inv_id_app_assoc])).trans
      (simplicialPresheafMappingEquiv (P ⋙ O) (G ⋙ O) T.op).symm

private theorem mappingOpTests_val {C : Type u} [Category.{u} C] (P G : C ⥤ SSet.{u}) (T : SSet.{u})
    (f : T ⟶ simplicialPresheafMappingSpace P G) :
    simplicialPresheafMappingEquiv (P ⋙ O) (G ⋙ O) T.op (mappingOpTests P G T f) =
      (presheafTensorOpIso P T).hom ≫
        Functor.whiskerRight (simplicialPresheafMappingEquiv P G T f) O := by
  simp [mappingOpTests]

private theorem simplicialPresheafMappingEquiv_parameter {C : Type u} [Category.{u} C]
    (P G : C ⥤ SSet.{u}) {T U : SSet.{u}} (k : T ⟶ U)
    (f : U ⟶ simplicialPresheafMappingSpace P G) :
    simplicialPresheafMappingEquiv P G T (k ≫ f) =
      presheafTensorMapRight P k ≫ simplicialPresheafMappingEquiv P G U f := by
  apply (simplicialPresheafMappingEquiv P G T).symm.injective
  rw [Equiv.symm_apply_apply]
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x
  apply NatTrans.ext; funext c
  have h1 : SSet.yonedaEquiv.symm x ≫ k = SSet.yonedaEquiv.symm (k.app n x) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h2 := congrArg (fun g : U ⟶ simplicialPresheafMappingSpace P G ↦
    (g.app n (k.app n x)).app c) ((simplicialPresheafMappingEquiv P G U).symm_apply_apply f)
  have hR : (((simplicialPresheafMappingEquiv P G T).symm
      (presheafTensorMapRight P k ≫ simplicialPresheafMappingEquiv P G U f)).app n x).app c =
      (P.obj c ◁ SSet.yonedaEquiv.symm x) ≫ (P.obj c ◁ k) ≫ (simplicialPresheafMappingEquiv P G U f).app c := rfl
  have hL : ((k ≫ f).app n x).app c = (f.app n (k.app n x)).app c := rfl
  rw [hL, hR, ← whiskerLeft_comp_assoc, h1]
  exact h2.symm

private theorem simplicialPresheafMappingEquiv_precomp {C : Type u} [Category.{u} C]
    {P Q : C ⥤ SSet.{u}} (G : C ⥤ SSet.{u}) (α : P ⟶ Q) {T : SSet.{u}}
    (f : T ⟶ simplicialPresheafMappingSpace Q G) :
    simplicialPresheafMappingEquiv P G T (f ≫ simplicialPresheafMappingPrecomp G α) =
      presheafTensorMapLeft α T ≫ simplicialPresheafMappingEquiv Q G T f := by
  apply (simplicialPresheafMappingEquiv P G T).symm.injective
  rw [Equiv.symm_apply_apply]
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x
  apply NatTrans.ext; funext c
  have h2 := congrArg (fun g : T ⟶ simplicialPresheafMappingSpace Q G ↦ (g.app n x).app c)
    ((simplicialPresheafMappingEquiv Q G T).symm_apply_apply f)
  have hL : ((f ≫ simplicialPresheafMappingPrecomp G α).app n x).app c =
      (α.app c ▷ stdSimplex.obj n.unop) ≫ (f.app n x).app c := rfl
  have hR : (((simplicialPresheafMappingEquiv P G T).symm
      (presheafTensorMapLeft α T ≫ simplicialPresheafMappingEquiv Q G T f)).app n x).app c =
      (P.obj c ◁ SSet.yonedaEquiv.symm x) ≫ (α.app c ▷ T) ≫ (simplicialPresheafMappingEquiv Q G T f).app c := rfl
  rw [hL, hR, whisker_exchange_assoc]
  exact congrArg (α.app c ▷ stdSimplex.obj n.unop ≫ ·) h2.symm

private theorem mappingOpTests_parameter {C : Type u} [Category.{u} C] (P G : C ⥤ SSet.{u})
    {T U : SSet.{u}} (k : T ⟶ U) (f : U ⟶ simplicialPresheafMappingSpace P G) :
    mappingOpTests P G T (k ≫ f) = O.map k ≫ mappingOpTests P G U f := by
  apply (simplicialPresheafMappingEquiv (P ⋙ O) (G ⋙ O) T.op).injective
  rw [mappingOpTests_val, simplicialPresheafMappingEquiv_parameter,
    simplicialPresheafMappingEquiv_parameter, mappingOpTests_val]
  apply NatTrans.ext; funext c
  change (opProd (P.obj c) T).hom ≫ O.map (P.obj c ◁ k ≫ _) =
    (P.obj c).op ◁ O.map k ≫ (opProd (P.obj c) U).hom ≫ O.map _
  rw [O.map_comp, ← Category.assoc]
  exact congrArg (· ≫ O.map _) (Functor.LaxMonoidal.μ_natural_right O (P.obj c) k).symm

private def mappingSpaceOpHom {C : Type u} [Category.{u} C] (P G : C ⥤ SSet.{u}) :
    (simplicialPresheafMappingSpace P G).op ⟶ simplicialPresheafMappingSpace (P ⋙ O) (G ⋙ O) :=
  mappingOpTests P G _ (𝟙 _)

private theorem mappingSpaceOpHom_probe {C : Type u} [Category.{u} C] (P G : C ⥤ SSet.{u})
    {T : SSet.{u}} (f : T ⟶ simplicialPresheafMappingSpace P G) :
    O.map f ≫ mappingSpaceOpHom P G = mappingOpTests P G T f := by
  rw [mappingSpaceOpHom, ← mappingOpTests_parameter, Category.comp_id]

private theorem mappingSpaceOpHom_isIso {C : Type u} [Category.{u} C] (P G : C ⥤ SSet.{u}) :
    IsIso (mappingSpaceOpHom P G) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let e := SSet.opFunctorCompOpFunctorIso.app T
  let L : (T.op ⟶ simplicialPresheafMappingSpace P G) ≃
      (T ⟶ (simplicialPresheafMappingSpace P G).op) :=
    opFF.homEquiv.trans (Iso.homCongr e (Iso.refl _))
  let R : (T.op ⟶ simplicialPresheafMappingSpace P G) ≃
      (T ⟶ simplicialPresheafMappingSpace (P ⋙ O) (G ⋙ O)) :=
    (mappingOpTests P G T.op).trans (Iso.homCongr e (Iso.refl _))
  have h (f : T ⟶ (simplicialPresheafMappingSpace P G).op) :
      R (L.symm f) = f ≫ mappingSpaceOpHom P G := by
    let f' := L.symm f
    have hf : L f' = f := L.apply_symm_apply f
    rw [← hf]
    change (e.inv ≫ mappingOpTests P G T.op f' ≫ 𝟙 _) =
      (e.inv ≫ O.map f' ≫ 𝟙 _) ≫ mappingSpaceOpHom P G
    rw [Category.comp_id, Category.comp_id, Category.assoc, mappingSpaceOpHom_probe]
  have he := (L.symm.trans R).bijective
  change Function.Bijective (fun f ↦ R (L.symm f)) at he
  exact (funext h) ▸ he

/-- The simplicial opposite of `Map(P, G)` is isomorphic to `Map(P ⋙ op, G ⋙ op)`. -/
def simplicialPresheafMappingSpaceOpIso {C : Type u} [Category.{u} C] (P G : C ⥤ SSet.{u}) :
    (simplicialPresheafMappingSpace P G).op ≅
      simplicialPresheafMappingSpace (P ⋙ SSet.opFunctor) (G ⋙ SSet.opFunctor) :=
  @asIso _ _ _ _ (mappingSpaceOpHom P G) (mappingSpaceOpHom_isIso P G)

/-- `simplicialPresheafMappingSpaceOpIso` intertwines precomposition. -/
theorem simplicialPresheafMappingSpaceOpIso_precomp {C : Type u} [Category.{u} C]
    {P Q : C ⥤ SSet.{u}} (G : C ⥤ SSet.{u}) (α : P ⟶ Q) :
    SSet.opFunctor.map (simplicialPresheafMappingPrecomp G α) ≫
        (simplicialPresheafMappingSpaceOpIso P G).hom =
      (simplicialPresheafMappingSpaceOpIso Q G).hom ≫
        simplicialPresheafMappingPrecomp (G ⋙ SSet.opFunctor) (Functor.whiskerRight α SSet.opFunctor) := by
  change O.map (simplicialPresheafMappingPrecomp G α) ≫ mappingSpaceOpHom P G =
    mappingSpaceOpHom Q G ≫ simplicialPresheafMappingPrecomp (G ⋙ O) (Functor.whiskerRight α O)
  rw [mappingSpaceOpHom_probe]
  apply (simplicialPresheafMappingEquiv (P ⋙ O) (G ⋙ O) _).injective
  rw [mappingOpTests_val, simplicialPresheafMappingEquiv_precomp]
  conv_lhs => rw [← Category.id_comp (simplicialPresheafMappingPrecomp G α)]
  rw [simplicialPresheafMappingEquiv_precomp]
  change (presheafTensorOpIso P _).hom ≫ Functor.whiskerRight _ O =
    presheafTensorMapLeft (Functor.whiskerRight α O) _ ≫
      simplicialPresheafMappingEquiv (Q ⋙ O) (G ⋙ O) _ (mappingOpTests Q G _ (𝟙 _))
  rw [mappingOpTests_val]
  apply NatTrans.ext; funext c
  change (opProd (P.obj c) _).hom ≫ O.map (α.app c ▷ _ ≫ _) =
    O.map (α.app c) ▷ _ ≫ (opProd (Q.obj c) _).hom ≫ O.map _
  rw [O.map_comp, ← Category.assoc]
  exact congrArg (· ≫ O.map _) (Functor.LaxMonoidal.μ_natural_left O (α.app c) _).symm

/-- Precomposition on simplicial presheaf mapping spaces is a geometric weak equivalence iff
its objectwise opposite is one. -/
theorem simplicialGeometricWeakEquivalences_mappingPrecomp_opFunctor_iff
    {C : Type u} [Category.{u} C] {P Q : C ⥤ SSet.{u}} (G : C ⥤ SSet.{u}) (α : P ⟶ Q) :
    simplicialGeometricWeakEquivalences
        (simplicialPresheafMappingPrecomp (G ⋙ SSet.opFunctor)
          (Functor.whiskerRight α SSet.opFunctor)) ↔
      simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp G α) := by
  rw [← simplicialGeometricWeakEquivalences_opFunctor_map_iff (simplicialPresheafMappingPrecomp G α)]
  exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk (simplicialPresheafMappingSpaceOpIso Q G)
      (simplicialPresheafMappingSpaceOpIso P G)
      (simplicialPresheafMappingSpaceOpIso_precomp G α).symm)).symm

end PresheafOpComparison

/-! ### Section 2: Fat edge section restriction vs opposite right-mapping-space postcomposition -/

section FatEdgeToOpPostcompose

private theorem opEdge_yonedaEquiv_symm {C : SSet.{u}} {x y : C _⦋0⦌} (e : SSet.Edge x y) :
    SSet.yonedaEquiv.symm (opEdge e).edge =
      (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv ≫ SSet.opFunctor.map (SSet.yonedaEquiv.symm e.edge) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  rw [LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap, Equiv.apply_symm_apply]
  rfl

private def undercategoryReindexIso {K K' X X' : SSet.{u}} (p : K ⟶ X) (p' : K' ⟶ X')
    (eK : K ≅ K') (eX : X ≅ X') (h : p ≫ eX.hom = eK.hom ≫ p') :
    simplicialUndercategory p ≅ simplicialUndercategory p' := by
  let homMap : simplicialUndercategory p ⟶ simplicialUndercategory p' :=
    (simplicialUndercategoryHomEquiv p' _).symm
      ⟨simplicialJoinBifunctor.map (eK.inv ×ₘ 𝟙 _) ≫
          (simplicialUndercategoryHomEquiv p _ (𝟙 _)).val ≫ eX.hom, by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
          ← Category.assoc (simplicialJoinInl K _),
          (simplicialUndercategoryHomEquiv p _ (𝟙 _)).property, h, Iso.inv_hom_id_assoc]⟩
  let invMap : simplicialUndercategory p' ⟶ simplicialUndercategory p :=
    (simplicialUndercategoryHomEquiv p _).symm
      ⟨simplicialJoinBifunctor.map (eK.hom ×ₘ 𝟙 _) ≫
          (simplicialUndercategoryHomEquiv p' _ (𝟙 _)).val ≫ eX.inv, by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
          ← Category.assoc (simplicialJoinInl K' _),
          (simplicialUndercategoryHomEquiv p' _ (𝟙 _)).property, ← Category.assoc eK.hom, ← h,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  refine ⟨homMap, invMap, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv p _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    dsimp only [invMap]
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [← simplicialJoinBifunctor.map_comp_assoc]
    have hprod : (𝟙 K ×ₘ homMap) ≫ (eK.hom ×ₘ 𝟙 _) = (eK.hom ×ₘ 𝟙 _) ≫ (𝟙 K' ×ₘ homMap) := by
      simp only [prod_comp, Category.id_comp, Category.comp_id]
    rw [hprod, simplicialJoinBifunctor.map_comp_assoc,
      ← Category.assoc (simplicialJoinBifunctor.map (𝟙 K' ×ₘ homMap)),
      ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id]
    dsimp only [homMap]
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp_assoc]
    have hid : (eK.hom ×ₘ 𝟙 (simplicialUndercategory p)) ≫
        (eK.inv ×ₘ 𝟙 (simplicialUndercategory p)) = 𝟙 _ := by
      simp only [prod_comp, Iso.hom_inv_id, Category.comp_id]; rfl
    rw [hid, simplicialJoinBifunctor.map_id, Category.id_comp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  · apply (simplicialUndercategoryHomEquiv p' _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    dsimp only [homMap]
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [← simplicialJoinBifunctor.map_comp_assoc]
    have hprod : (𝟙 K' ×ₘ invMap) ≫ (eK.inv ×ₘ 𝟙 _) = (eK.inv ×ₘ 𝟙 _) ≫ (𝟙 K ×ₘ invMap) := by
      simp only [prod_comp, Category.id_comp, Category.comp_id]
    rw [hprod, simplicialJoinBifunctor.map_comp_assoc,
      ← Category.assoc (simplicialJoinBifunctor.map (𝟙 K ×ₘ invMap)),
      ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id]
    dsimp only [invMap]
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp_assoc]
    have hid : (eK.inv ×ₘ 𝟙 (simplicialUndercategory p')) ≫
        (eK.hom ×ₘ 𝟙 (simplicialUndercategory p')) = 𝟙 _ := by
      simp only [prod_comp, Iso.inv_hom_id, Category.comp_id]; rfl
    rw [hid, simplicialJoinBifunctor.map_id, Category.id_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]

private theorem undercategoryReindexIso_hom_projection {K K' X X' : SSet.{u}}
    (p : K ⟶ X) (p' : K' ⟶ X') (eK : K ≅ K') (eX : X ≅ X') (h : p ≫ eX.hom = eK.hom ≫ p') :
    (undercategoryReindexIso p p' eK eX h).hom ≫ simplicialUndercategoryProjection p' =
      simplicialUndercategoryProjection p ≫ eX.hom := by
  rw [simplicialUndercategoryProjection_homEquiv, undercategoryReindexIso]
  dsimp only
  rw [Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    ← Category.assoc (simplicialJoinInr K _), ← simplicialUndercategoryProjection_homEquiv,
    Category.id_comp]

private theorem undercategoryReindexIso_hom_homEquiv {K K' X X' T : SSet.{u}}
    (p : K ⟶ X) (p' : K' ⟶ X') (eK : K ≅ K') (eX : X ≅ X') (h : p ≫ eX.hom = eK.hom ≫ p')
    (x : T ⟶ simplicialUndercategory p) :
    (simplicialUndercategoryHomEquiv p' T (x ≫ (undercategoryReindexIso p p' eK eX h).hom)).val =
      simplicialJoinBifunctor.map (eK.inv ×ₘ 𝟙 T) ≫
        (simplicialUndercategoryHomEquiv p T x).val ≫ eX.hom := by
  rw [simplicialUndercategoryHomEquiv_naturality, undercategoryReindexIso]
  dsimp only
  rw [Equiv.apply_symm_apply]
  dsimp only
  rw [← simplicialJoinBifunctor.map_comp_assoc]
  have hprod : (𝟙 K' ×ₘ x) ≫ (eK.inv ×ₘ 𝟙 _) = (eK.inv ×ₘ 𝟙 T) ≫ (𝟙 K ×ₘ x) := by
    simp only [prod_comp, Category.id_comp, Category.comp_id]
  rw [hprod, simplicialJoinBifunctor.map_comp_assoc,
    ← Category.assoc (simplicialJoinBifunctor.map (𝟙 K ×ₘ x)),
    ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id]

private def overcategoryFiberOpToUndercategoryFiber {K K' C : SSet.{u}}
    (g : K ⟶ C.op) (h : K' ⟶ C) (eK : K.op ≅ K') (z : C _⦋0⦌)
    (hgh : SSet.opFunctor.map g ≫ (SSet.opFunctorCompOpFunctorIso.app C).hom = eK.hom ≫ h) :
    SSet.opFunctor.obj (simplicialOvercategoryFiber g
        (SSet.const (SSet.opObjEquiv.symm z) : Δ[0] ⟶ C.op)) ≅
      simplicialUndercategoryFiber h (SSet.const z : Δ[0] ⟶ C) := by
  let dC := SSet.opFunctorCompOpFunctorIso.app C
  let p0 : (Δ[0] : SSet.{u}).op ≅ Δ[0] := SSet.stdSimplex.opIso.{u} ⦋0⦌
  have hz : SSet.opFunctor.map (SSet.const (SSet.opObjEquiv.symm z) : Δ[0] ⟶ C.op) ≫ dC.hom =
      p0.hom ≫ SSet.const z := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro a; rfl
  exact opPullbackIso
    (simplicialOvercategoryOpIso g ≪≫ undercategoryReindexIso (SSet.opFunctor.map g) h eK dC hgh)
    dC p0
    (by
      rw [Iso.trans_hom, Category.assoc, undercategoryReindexIso_hom_projection,
        ← Category.assoc, simplicialOvercategoryOpIso_projection])
    hz

private theorem overcategoryFiberOp_cartesianEdge_square {C : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ C) (f' : (Δ[1] : SSet.{u}) ⟶ C.op) (z : C _⦋0⦌)
    (hδ : SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) ≫ (SSet.stdSimplex.opIso.{u} ⦋1⦌).hom =
      (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom ≫ stdSimplex.δ (1 : Fin 2))
    (hf' : SSet.opFunctor.map f' ≫ (SSet.opFunctorCompOpFunctorIso.app C).hom =
      (SSet.stdSimplex.opIso.{u} ⦋1⦌).hom ≫ f)
    (hδf' : SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2) ≫ f') ≫
        (SSet.opFunctorCompOpFunctorIso.app C).hom =
      (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom ≫ (stdSimplex.δ (1 : Fin 2) ≫ f)) :
    SSet.opFunctor.map
        (cartesianEdgeFiberSquareTop f' (SSet.const (SSet.opObjEquiv.symm z) : Δ[0] ⟶ C.op)) ≫
      (overcategoryFiberOpToUndercategoryFiber
        (stdSimplex.δ (0 : Fin 2) ≫ f') (stdSimplex.δ (1 : Fin 2) ≫ f)
        (SSet.stdSimplex.opIso.{u} ⦋0⦌) z hδf').hom =
    (overcategoryFiberOpToUndercategoryFiber f' f
      (SSet.stdSimplex.opIso.{u} ⦋1⦌) z hf').hom ≫
      simplicialUndercategoryFiberRestrict f (stdSimplex.δ (1 : Fin 2))
        (SSet.const z : Δ[0] ⟶ C) := by
  let p0 : (Δ[0] : SSet.{u}).op ≅ Δ[0] := SSet.stdSimplex.opIso.{u} ⦋0⦌
  let p1 : (Δ[1] : SSet.{u}).op ≅ Δ[1] := SSet.stdSimplex.opIso.{u} ⦋1⦌
  let zOp : (Δ[0] : SSet.{u}) ⟶ C.op := SSet.const (SSet.opObjEquiv.symm z)
  let fibTop := pullback.fst (simplicialOvercategoryProjection f') zOp
  let fibBot := pullback.fst (simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ f')) zOp
  let eTop := overcategoryFiberOpToUndercategoryFiber f' f p1 z hf'
  let eBot := overcategoryFiberOpToUndercategoryFiber
    (stdSimplex.δ (0 : Fin 2) ≫ f') (stdSimplex.δ (1 : Fin 2) ≫ f) p0 z hδf'
  apply pullback.hom_ext
  · have hTopFst : eTop.hom ≫ pullback.fst (simplicialUndercategoryProjection f) (SSet.const z) =
        SSet.opFunctor.map fibTop ≫
          (simplicialOvercategoryOpIso f').hom ≫
            (undercategoryReindexIso (SSet.opFunctor.map f') f p1
              (SSet.opFunctorCompOpFunctorIso.app C) hf').hom := by
      dsimp only [eTop, overcategoryFiberOpToUndercategoryFiber, fibTop]
      rw [opPullbackIso_hom_fst, Iso.trans_hom]
    have hBotFst : eBot.hom ≫
          pullback.fst (simplicialUndercategoryProjection (stdSimplex.δ (1 : Fin 2) ≫ f))
            (SSet.const z) =
        SSet.opFunctor.map fibBot ≫
          (simplicialOvercategoryOpIso (stdSimplex.δ (0 : Fin 2) ≫ f')).hom ≫
            (undercategoryReindexIso (SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2) ≫ f'))
              (stdSimplex.δ (1 : Fin 2) ≫ f) p0
              (SSet.opFunctorCompOpFunctorIso.app C) hδf').hom := by
      dsimp only [eBot, overcategoryFiberOpToUndercategoryFiber, fibBot]
      rw [opPullbackIso_hom_fst, Iso.trans_hom]
    dsimp only [simplicialUndercategoryFiberRestrict]
    rw [Category.assoc, hBotFst, Category.assoc, simplicialUndercategoryFiberChange_fst]
    apply (simplicialUndercategoryHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ f) _).injective
    apply Subtype.ext
    rw [← SSet.opFunctor.map_comp_assoc]
    have hl : cartesianEdgeFiberSquareTop f' zOp ≫ fibBot =
        fibTop ≫ simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) rfl := by
      dsimp only [cartesianEdgeFiberSquareTop, fibTop, fibBot]
      exact simplicialOvercategoryFiberRestrict_fst (stdSimplex.δ (0 : Fin 2)) rfl zOp
    rw [hl, SSet.opFunctor.map_comp_assoc, ← Category.assoc (SSet.opFunctor.map fibTop),
      ← Category.assoc (SSet.opFunctor.map fibTop ≫ _),
      undercategoryReindexIso_hom_homEquiv,
      ← Category.assoc eTop.hom, hTopFst]
    have hChg : (simplicialUndercategoryHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ f) _
        (simplicialUndercategoryChange f (stdSimplex.δ (1 : Fin 2)) (𝟙 C) (by simp))).val =
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫
          (simplicialUndercategoryHomEquiv f _ (𝟙 _)).val := by
      rw [← Category.id_comp (simplicialUndercategoryChange f (stdSimplex.δ (1 : Fin 2)) (𝟙 C) _),
        simplicialUndercategoryHomEquiv_change, Category.comp_id]
    conv_rhs => rw [simplicialUndercategoryHomEquiv_naturality, hChg]
    rw [← simplicialJoinBifunctor.map_comp_assoc]
    have hswap : (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.opFunctor.map fibTop ≫
          (simplicialOvercategoryOpIso f').hom ≫
          (undercategoryReindexIso (SSet.opFunctor.map f') f p1
            (SSet.opFunctorCompOpFunctorIso.app C) hf').hom)) ≫
        (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (simplicialUndercategory f)) =
        (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫
        (𝟙 (Δ[1] : SSet.{u}) ×ₘ (SSet.opFunctor.map fibTop ≫
          (simplicialOvercategoryOpIso f').hom ≫
          (undercategoryReindexIso (SSet.opFunctor.map f') f p1
            (SSet.opFunctorCompOpFunctorIso.app C) hf').hom)) := by
      simp only [prod_comp, Category.id_comp, Category.comp_id]
    conv_rhs =>
      rw [hswap, simplicialJoinBifunctor.map_comp_assoc,
        ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id,
        ← Category.assoc (SSet.opFunctor.map fibTop),
        undercategoryReindexIso_hom_homEquiv]
    have hLHS := simplicialOvercategoryOpIso_homEquiv (stdSimplex.δ (0 : Fin 2) ≫ f')
      (fibTop ≫ simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) rfl)
    have hRHS := simplicialOvercategoryOpIso_homEquiv f' fibTop
    have hJoinNat' : (LeanFormalizations.Quasicategories.simplicialJoinOpIso
          (pullback (simplicialOvercategoryProjection f') zOp) Δ[0]).inv ≫
        SSet.opFunctor.map (simplicialJoinBifunctor.map
          (𝟙 (pullback (simplicialOvercategoryProjection f') zOp) ×ₘ stdSimplex.δ (0 : Fin 2))) =
        simplicialJoinBifunctor.map (SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) ×ₘ 𝟙 _) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso
          (pullback (simplicialOvercategoryProjection f') zOp) Δ[1]).inv := by
      simpa only [SSet.opFunctor.map_id, bookSimplicialJoinOpIso] using
        (bookSimplicialJoinOpIso_inv_naturality
          (𝟙 (pullback (simplicialOvercategoryProjection f') zOp)) (stdSimplex.δ (0 : Fin 2))).symm
    rw [← SSet.opFunctor.map_comp, hLHS, hRHS,
      simplicialOvercategoryHomEquiv_restrict,
      SSet.opFunctor.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      ← Category.assoc]
    rw [Category.assoc (simplicialJoinBifunctor.map (p0.inv ×ₘ _)), hJoinNat']
    have hδinv : stdSimplex.δ (1 : Fin 2) ≫ p1.inv =
        p0.inv ≫ SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc, hδ, Iso.inv_hom_id_assoc]
    simp only [Category.assoc]
    rw [← simplicialJoinBifunctor.map_comp_assoc, ← simplicialJoinBifunctor.map_comp_assoc]
    congr 2
    simp only [prod_comp, Category.id_comp, Category.comp_id, hδinv]
  · dsimp only [eTop, eBot, overcategoryFiberOpToUndercategoryFiber,
      simplicialUndercategoryFiberRestrict]
    rw [Category.assoc, opPullbackIso_hom_snd, Category.assoc,
      simplicialUndercategoryFiberChange_snd, opPullbackIso_hom_snd,
      ← SSet.opFunctor.map_comp_assoc]
    have hsnd : cartesianEdgeFiberSquareTop f' zOp ≫
        pullback.snd (simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ f')) zOp =
        pullback.snd (simplicialOvercategoryProjection f') zOp := by
      dsimp only [cartesianEdgeFiberSquareTop]
      exact simplicialOvercategoryFiberRestrict_snd (stdSimplex.δ (0 : Fin 2)) rfl zOp
    rw [hsnd]

/-- Restricting fat sections over an edge `e : x ⟶ y` in a quasicategory `C` along `δ 1` is a
geometric weak equivalence iff postcomposition with `opEdge e` on the opposite right mapping space
is an isomorphism in `toKanHomotopyCategory`. -/
theorem simplicialGeometricWeakEquivalences_fatEdgeRestriction_iff_isIso_opPostcompose
    {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : SSet.Edge x y) (z : C _⦋0⦌) :
    letI : C.op.Quasicategory := quasicategory_op
    simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2))
          (fatOvercategoryProjection (SSet.const z : Δ[0] ⟶ C))
          (SSet.yonedaEquiv.symm e.edge)) ↔
      IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
          (SSet.opObjEquiv.symm z) (opEdge e))) := by
  let f : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e.edge
  let f' : (Δ[1] : SSet.{u}) ⟶ C.op := SSet.yonedaEquiv.symm (opEdge e).edge
  let : C.op.Quasicategory := quasicategory_op
  let : (sectionSpace (fatOvercategoryProjection (SSet.const z : Δ[0] ⟶ C)) f).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration _
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection _)) f
  let : (sectionSpace (fatOvercategoryProjection (SSet.const z : Δ[0] ⟶ C))
      (stdSimplex.δ (1 : Fin 2) ≫ f)).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration _
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection _)) _
  let : (simplicialUndercategoryFiber f (SSet.const z : Δ[0] ⟶ C)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber f (SSet.const z)
  let : (simplicialUndercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ f)
      (SSet.const z : Δ[0] ⟶ C)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ (SSet.const z)
  have h1 : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2))
        (fatOvercategoryProjection (SSet.const z : Δ[0] ⟶ C)) f) ↔
      HasSimplicialHomotopyInverse
        (simplicialUndercategoryFiberRestrict f (stdSimplex.δ (1 : Fin 2))
          (SSet.const z : Δ[0] ⟶ C)) := by
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
      isIso_toKanHomotopyCategory_map_iff_of_kan]
    exact (homotopyInverse_iff_of_square
      (coneFiberToFatPointSections_restriction f z (stdSimplex.δ (1 : Fin 2)))
      (coneFiberToFatPointSections_inverse f z)
      (coneFiberToFatPointSections_inverse (stdSimplex.δ (1 : Fin 2) ≫ f) z)).symm
  have h2 : HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrict f (stdSimplex.δ (1 : Fin 2))
        (SSet.const z : Δ[0] ⟶ C)) ↔
      HasSimplicialHomotopyInverse
        (cartesianEdgeFiberSquareTop f' (SSet.const (SSet.opObjEquiv.symm z) : Δ[0] ⟶ C.op)) := by
    let p0 : (Δ[0] : SSet.{u}).op ≅ Δ[0] := SSet.stdSimplex.opIso.{u} ⦋0⦌
    let p1 : (Δ[1] : SSet.{u}).op ≅ Δ[1] := SSet.stdSimplex.opIso.{u} ⦋1⦌
    let dC := SSet.opFunctorCompOpFunctorIso.app C
    have hδ : SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) ≫ p1.hom =
        p0.hom ≫ stdSimplex.δ (1 : Fin 2) := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro a
      apply SSet.stdSimplex.ext; intro i
      have h0 : (SSet.opObjEquiv a).down.toOrderHom i.rev = 0 := Fin.eq_zero _
      change Fin.rev ((SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.opObjEquiv a).down.toOrderHom i.rev)) =
        (SimplexCategory.δ (1 : Fin 2)).toOrderHom (Fin.rev ((SSet.opObjEquiv a).down.toOrderHom i.rev))
      rw [h0]; decide
    have hf' : SSet.opFunctor.map f' ≫ dC.hom = p1.hom ≫ f := by
      have h := congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ C.op ↦ SSet.opFunctor.map k ≫ dC.hom)
        (opEdge_yonedaEquiv_symm e)
      change SSet.opFunctor.map f' ≫ dC.hom =
        SSet.opFunctor.map (p1.inv ≫ SSet.opFunctor.map f) ≫ dC.hom at h
      rw [h, SSet.opFunctor.map_comp, Category.assoc, opOpIso_hom_nat f, ← Category.assoc]
      have hp1 : SSet.opFunctor.map p1.inv ≫ (SSet.opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u})).hom =
          p1.hom := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro a
        apply SSet.stdSimplex.ext; intro i; rfl
      rw [hp1]
    have hδf' : SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2) ≫ f') ≫ dC.hom =
        p0.hom ≫ (stdSimplex.δ (1 : Fin 2) ≫ f) := by
      rw [SSet.opFunctor.map_comp, Category.assoc, hf', ← Category.assoc, hδ, Category.assoc]
    let eTop := overcategoryFiberOpToUndercategoryFiber f' f p1 z hf'
    let eBot := overcategoryFiberOpToUndercategoryFiber
      (stdSimplex.δ (0 : Fin 2) ≫ f') (stdSimplex.δ (1 : Fin 2) ≫ f) p0 z hδf'
    have hsq : SSet.opFunctor.map
          (cartesianEdgeFiberSquareTop f' (SSet.const (SSet.opObjEquiv.symm z) : Δ[0] ⟶ C.op)) ≫
          eBot.hom =
        eTop.hom ≫
          simplicialUndercategoryFiberRestrict f (stdSimplex.δ (1 : Fin 2))
            (SSet.const z : Δ[0] ⟶ C) :=
      overcategoryFiberOp_cartesianEdge_square f f' z hδ hf' hδf'
    let : (simplicialOvercategoryFiber f'
        (SSet.const (SSet.opObjEquiv.symm z) : Δ[0] ⟶ C.op)).KanComplex :=
      kanComplex_simplicialOvercategoryFiber _ _
    let : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ f')
        (SSet.const (SSet.opObjEquiv.symm z) : Δ[0] ⟶ C.op)).KanComplex :=
      kanComplex_simplicialOvercategoryFiber _ _
    rw [← isIso_toKanHomotopyCategory_map_iff_of_kan,
      ← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
      ← isIso_toKanHomotopyCategory_map_iff_of_kan,
      ← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
      ← simplicialGeometricWeakEquivalences_opFunctor_map_iff
        (cartesianEdgeFiberSquareTop f' (SSet.const (SSet.opObjEquiv.symm z) : Δ[0] ⟶ C.op))]
    exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk eTop eBot hsq.symm)).symm
  rw [h1, h2]
  exact rightMappingSpacePostcompose_iff_cartesianEdgeFiberSquareTop (SSet.opObjEquiv.symm z) (opEdge e)

end FatEdgeToOpPostcompose

/-! ### Section 3: Strict presheaf arrow precomposition comparison for posets -/

section StrictPresheafArrowComparison

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

@[expose] def strictArrowObj {C : Type u} [SmallCategory C] (F H : C ⥤ SSet.{u})
    (x : C × ULift.{u} (Fin 2)) : SSet.{u} :=
  if x.2.down = 0 then F.obj x.1 else H.obj x.1

@[expose] def strictArrowMap {C : Type u} [SmallCategory C] {F H : C ⥤ SSet.{u}} (α : F ⟶ H)
    {x y : C × ULift.{u} (Fin 2)} (f : x ⟶ y) :
    strictArrowObj F H x ⟶ strictArrowObj F H y :=
  if hx : x.2.down = 0 then
    if hy : y.2.down = 0 then
      eqToHom (by simp [strictArrowObj, hx]) ≫ F.map f.1 ≫ eqToHom (by simp [strictArrowObj, hy])
    else
      eqToHom (by simp [strictArrowObj, hx]) ≫ F.map f.1 ≫ α.app y.1 ≫ eqToHom (by simp [strictArrowObj, hy])
  else
    if hy : y.2.down = 0 then
      False.elim (by
        have hle : x.2.down ≤ y.2.down := ULift.up_le.1 (leOfHom f.2)
        rw [hy] at hle; exact hx (Fin.le_zero_iff.1 hle))
    else
      eqToHom (by simp [strictArrowObj, hx]) ≫ H.map f.1 ≫ eqToHom (by simp [strictArrowObj, hy])

/-- The strict functor on `C × [1]` encoding a natural transformation `α : F ⟶ H`. -/
@[expose] def strictArrowDiagram {C : Type u} [SmallCategory C] {F H : C ⥤ SSet.{u}} (α : F ⟶ H) :
    C × ULift.{u} (Fin 2) ⥤ SSet.{u} where
  obj := strictArrowObj F H
  map := strictArrowMap α
  map_id x := by
    dsimp only [strictArrowMap]
    by_cases hx : x.2.down = 0 <;> simp [hx]
  map_comp {x y z} f g := by
    dsimp only [strictArrowMap]
    by_cases hx : x.2.down = 0 <;> by_cases hy : y.2.down = 0 <;> by_cases hz : z.2.down = 0
    · simp [hx, hy, hz]
    · simp [hx, hy, hz, Category.assoc]
    · exfalso
      have hle : y.2.down ≤ z.2.down := ULift.up_le.1 (leOfHom g.2)
      rw [hz] at hle; exact hy (Fin.le_zero_iff.1 hle)
    · simp [hx, hy, hz, Category.assoc]
    · exfalso
      have hle : x.2.down ≤ y.2.down := ULift.up_le.1 (leOfHom f.2)
      rw [hy] at hle; exact hx (Fin.le_zero_iff.1 hle)
    · exfalso
      have hle : x.2.down ≤ y.2.down := ULift.up_le.1 (leOfHom f.2)
      rw [hy] at hle; exact hx (Fin.le_zero_iff.1 hle)
    · exfalso
      have hle : y.2.down ≤ z.2.down := ULift.up_le.1 (leOfHom g.2)
      rw [hz] at hle; exact hy (Fin.le_zero_iff.1 hle)
    · simp [hx, hy, hz]

theorem prodIntervalIncl_zero_strictArrowDiagram {C : Type u} [SmallCategory C] {F H : C ⥤ SSet.{u}}
    (α : F ⟶ H) : prodIntervalIncl C 0 ⋙ strictArrowDiagram α = F := by
  refine CategoryTheory.Functor.hext (fun c ↦ ?_) (fun c d f ↦ ?_)
  · simp [strictArrowDiagram, strictArrowObj, prodIntervalIncl]
  · simp [strictArrowDiagram, strictArrowMap, prodIntervalIncl]

theorem prodIntervalIncl_one_strictArrowDiagram {C : Type u} [SmallCategory C] {F H : C ⥤ SSet.{u}}
    (α : F ⟶ H) : prodIntervalIncl C 1 ⋙ strictArrowDiagram α = H := by
  refine CategoryTheory.Functor.hext (fun c ↦ ?_) (fun c d f ↦ ?_)
  · simp [strictArrowDiagram, strictArrowObj, prodIntervalIncl]
  · simp [strictArrowDiagram, strictArrowMap, prodIntervalIncl]

theorem kanComplex_strictArrowDiagram {C : Type u} [SmallCategory C] {F H : C ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hH : ∀ c, (H.obj c).KanComplex) (α : F ⟶ H)
    (x : C × ULift.{u} (Fin 2)) : ((strictArrowDiagram α).obj x).KanComplex := by
  dsimp only [strictArrowDiagram, strictArrowObj]
  split_ifs
  · exact hF x.1
  · exact hH x.1

@[expose] def strictArrowToTargetApp {C : Type u} [SmallCategory C] {F H : C ⥤ SSet.{u}}
    (α : F ⟶ H) (x : C × ULift.{u} (Fin 2)) :
    (strictArrowDiagram α).obj x ⟶ (CategoryTheory.Prod.fst C (ULift.{u} (Fin 2)) ⋙ H).obj x :=
  if hx : x.2.down = 0 then
    eqToHom (by simp [strictArrowDiagram, strictArrowObj, hx]) ≫ α.app x.1
  else
    eqToHom (by simp [strictArrowDiagram, strictArrowObj, hx])

/-- The canonical natural transformation `strictArrowDiagram α ⟶ Prod.fst ⋙ H` (equals `α` at `0`
and `𝟙 H` at `1`). -/
@[expose] def strictArrowDiagramToTarget {C : Type u} [SmallCategory C] {F H : C ⥤ SSet.{u}}
    (α : F ⟶ H) : strictArrowDiagram α ⟶ CategoryTheory.Prod.fst C (ULift.{u} (Fin 2)) ⋙ H where
  app := strictArrowToTargetApp α
  naturality {x y} f := by
    dsimp only [strictArrowDiagram, strictArrowMap, strictArrowToTargetApp]
    by_cases hx : x.2.down = 0 <;> by_cases hy : y.2.down = 0
    · simp [hx, hy, α.naturality]
    · simp [hx, hy]
    · exfalso
      have hle : x.2.down ≤ y.2.down := ULift.up_le.1 (leOfHom f.2)
      rw [hy] at hle; exact hx (Fin.le_zero_iff.1 hle)
    · simp [hx, hy]

/-- Isomorphism `ULift (nerve P).op ≅ ULift (nerve Pᵒᵖ)` for any small category `P`. -/
def uliftNerveOpPosetIso (P : Type u) [SmallCategory P] :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve Pᵒᵖ) :=
  SSet.uliftFunctor.mapIso (nerveOpIso P).symm

/-- The diagram `Δ[1] ⟶ Fun(ULift (nerve P).op, spaces.{u})` associated to a natural
transformation `α : F ⟶ H` between objectwise Kan presheaves on `Pᵒᵖ`. -/
def strictPresheafArrowDiagram {P : Type u} [PartialOrder P] {F H : Pᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hH : ∀ c, (H.obj c).KanComplex) (α : F ⟶ H) :
    (Δ[1] : SSet.{u + 1}) ⟶
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op)).obj spaces.{u} :=
  curry (((uliftNerveOpPosetIso P).hom ▷ Δ[1]) ≫
    strictKanArrowDiagram (strictArrowDiagram α) (kanComplex_strictArrowDiagram hF hH α))

private theorem strictKanDiagramNerve_congr {C : Type u} [SmallCategory C]
    {F₁ F₂ : C ⥤ SSet.{u}} (hEq : F₁ = F₂)
    (hF₁ : ∀ c, (F₁.obj c).KanComplex) (hF₂ : ∀ c, (F₂.obj c).KanComplex) :
    strictKanDiagramNerve F₁ hF₁ = strictKanDiagramNerve F₂ hF₂ := by
  subst hEq; rfl

theorem δ_one_strictPresheafArrowDiagram {P : Type u} [PartialOrder P] {F H : Pᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hH : ∀ c, (H.obj c).KanComplex) (α : F ⟶ H) :
    stdSimplex.δ (1 : Fin 2) ≫ strictPresheafArrowDiagram hF hH α =
      SSet.const (functionSpaceVertexEquiv _ spaces.{u}
        ((uliftNerveOpPosetIso P).hom ≫ strictKanDiagramNerve F hF)) := by
  let S := UL.obj (nerve P).op
  apply uncurry_injective
  rw [uncurry_natural_left, strictPresheafArrowDiagram, uncurry_curry]
  have hL : (S ◁ stdSimplex.δ (1 : Fin 2)) ≫ ((uliftNerveOpPosetIso P).hom ▷ Δ[1]) =
      fst S Δ[0] ≫ (uliftNerveOpPosetIso P).hom ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
        Category.assoc, Category.assoc, SSet.ι₀_fst, Category.comp_id]
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, Category.assoc,
        SSet.ι₀_snd, stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  rw [← Category.assoc, hL, Category.assoc, Category.assoc, ι₀_strictKanArrowDiagram]
  have hR : uncurry (SSet.const (X := Δ[0]) (functionSpaceVertexEquiv S spaces.{u}
      ((uliftNerveOpPosetIso P).hom ≫ strictKanDiagramNerve F hF))) =
      fst S Δ[0] ≫ (uliftNerveOpPosetIso P).hom ≫ strictKanDiagramNerve F hF := by
    simpa only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
      uncurry_functionSpaceDiagramPoint ((uliftNerveOpPosetIso P).hom ≫ strictKanDiagramNerve F hF) Δ[0]
  rw [hR]
  exact congrArg (fst S Δ[0] ≫ (uliftNerveOpPosetIso P).hom ≫ ·)
    (strictKanDiagramNerve_congr (prodIntervalIncl_zero_strictArrowDiagram α) _ hF)

theorem δ_zero_strictPresheafArrowDiagram {P : Type u} [PartialOrder P] {F H : Pᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hH : ∀ c, (H.obj c).KanComplex) (α : F ⟶ H) :
    stdSimplex.δ (0 : Fin 2) ≫ strictPresheafArrowDiagram hF hH α =
      SSet.const (functionSpaceVertexEquiv _ spaces.{u}
        ((uliftNerveOpPosetIso P).hom ≫ strictKanDiagramNerve H hH)) := by
  let S := UL.obj (nerve P).op
  apply uncurry_injective
  rw [uncurry_natural_left, strictPresheafArrowDiagram, uncurry_curry]
  have hL : (S ◁ stdSimplex.δ (0 : Fin 2)) ≫ ((uliftNerveOpPosetIso P).hom ▷ Δ[1]) =
      fst S Δ[0] ≫ (uliftNerveOpPosetIso P).hom ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
        Category.assoc, Category.assoc, SSet.ι₁_fst, Category.comp_id]
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, Category.assoc,
        SSet.ι₁_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  rw [← Category.assoc, hL, Category.assoc, Category.assoc, ι₁_strictKanArrowDiagram]
  have hR : uncurry (SSet.const (X := Δ[0]) (functionSpaceVertexEquiv S spaces.{u}
      ((uliftNerveOpPosetIso P).hom ≫ strictKanDiagramNerve H hH))) =
      fst S Δ[0] ≫ (uliftNerveOpPosetIso P).hom ≫ strictKanDiagramNerve H hH := by
    simpa only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
      uncurry_functionSpaceDiagramPoint ((uliftNerveOpPosetIso P).hom ≫ strictKanDiagramNerve H hH) Δ[0]
  rw [hR]
  exact congrArg (fst S Δ[0] ≫ (uliftNerveOpPosetIso P).hom ≫ ·)
    (strictKanDiagramNerve_congr (prodIntervalIncl_one_strictArrowDiagram α) _ hH)

/-- The edge in `Fun(ULift (nerve P).op, spaces.{u})` associated to `α : F ⟶ H`. -/
def strictPresheafArrowEdge {P : Type u} [PartialOrder P] {F H : Pᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hH : ∀ c, (H.obj c).KanComplex) (α : F ⟶ H) :
    SSet.Edge
      (functionSpaceVertexEquiv _ spaces.{u}
        ((uliftNerveOpPosetIso P).hom ≫ strictKanDiagramNerve F hF))
      (functionSpaceVertexEquiv _ spaces.{u}
        ((uliftNerveOpPosetIso P).hom ≫ strictKanDiagramNerve H hH)) where
  edge := SSet.yonedaEquiv (strictPresheafArrowDiagram hF hH α)
  src_eq := by
    have h := SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2))
      (strictPresheafArrowDiagram hF hH α)
    change ((ihom _).obj spaces.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv (strictPresheafArrowDiagram hF hH α)) = _
    rw [show ((ihom _).obj spaces.{u}).δ (1 : Fin 2)
        (SSet.yonedaEquiv (strictPresheafArrowDiagram hF hH α)) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ strictPresheafArrowDiagram hF hH α) from h.symm]
    rw [δ_one_strictPresheafArrowDiagram, SSet.yonedaEquiv_const]
  tgt_eq := by
    have h := SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2))
      (strictPresheafArrowDiagram hF hH α)
    change ((ihom _).obj spaces.{u}).δ (0 : Fin 2)
      (SSet.yonedaEquiv (strictPresheafArrowDiagram hF hH α)) = _
    rw [show ((ihom _).obj spaces.{u}).δ (0 : Fin 2)
        (SSet.yonedaEquiv (strictPresheafArrowDiagram hF hH α)) =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ strictPresheafArrowDiagram hF hH α) from h.symm]
    rw [δ_zero_strictPresheafArrowDiagram, SSet.yonedaEquiv_const]

private theorem sectionSpaceRestriction_eqToHom_iff {E S A B : SSet.{u}}
    (p : E ⟶ S) (i : A ⟶ B) {g₁ g₂ : B ⟶ S} (hg : g₁ = g₂) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p g₁) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p g₂) := by
  subst hg; rfl

private theorem geometric_sectionSpaceRestriction_strictKanG_iff {C : Type u} [SmallCategory C]
    {A B : SSet.{u}} (j : A ⟶ B) (β : B ⟶ nerve C) (G : C ⥤ SSet.{u})
    (hG : ∀ c, (G.obj c).KanComplex) :
    simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (UL.map j) pointedSpacesProjection.{u}
          (UL.map β ≫ strictKanDiagramNerve G hG)) ↔
      simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction j (relativeNerveProjection (G ⋙ SSet.opFunctor)) β) := by
  have hGop : ∀ c, ((G ⋙ SSet.opFunctor).obj c).KanComplex := fun c ↦ by
    let : (G.obj c).KanComplex := hG c
    exact inferInstanceAs (G.obj c).op.KanComplex
  have hpG : leftFibrations (relativeNerveProjection (G ⋙ SSet.opFunctor)) :=
    leftFibrations_relativeNerveProjection _ hGop
  let : (sectionSpace pointedSpacesProjection.{u} (UL.map β ≫ strictKanDiagramNerve G hG)).KanComplex :=
    kanComplex_sectionSpace_left leftFibrations_pointedSpacesProjection.{u} _
  let : (sectionSpace pointedSpacesProjection.{u}
      (UL.map j ≫ UL.map β ≫ strictKanDiagramNerve G hG)).KanComplex :=
    kanComplex_sectionSpace_left leftFibrations_pointedSpacesProjection.{u} _
  let : (sectionSpace (relativeNerveProjection (G ⋙ SSet.opFunctor)) β).KanComplex :=
    kanComplex_sectionSpace_left hpG _
  let : (sectionSpace (relativeNerveProjection (G ⋙ SSet.opFunctor)) (j ≫ β)).KanComplex :=
    kanComplex_sectionSpace_left hpG _
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    isIso_toKanHomotopyCategory_map_iff_of_kan,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    isIso_toKanHomotopyCategory_map_iff_of_kan]
  rw [sectionRestriction_iff_comp leftFibrations_pointedSpacesProjection.{u}
    (strictKanDiagramNerve G hG) (UL.map β) (UL.map j)]
  have hClass := (strictKanDiagram_relativeNerve_classifies G hG).sectionRestriction_iff
    (UL.map β) (UL.map j)
  dsimp only [Over.mk_hom] at hClass
  rw [← hClass]
  have h := hasSimplicialHomotopyInverse_uliftSectionRestriction_iff j hpG β
    (Iso.refl (UL.obj A)) (Iso.refl (UL.obj B)) (UL.map j) (by simp)
  rw [Iso.refl_inv, Category.id_comp] at h
  exact h

private theorem strictKanDiagramComparison_covariant {C : Type u} [SmallCategory C]
    (K : C ⥤ SSet.{u}) (hK : ∀ c, (K.obj c).KanComplex) :
    covariantHEquivalences (UL.obj (nerve C)) (strictKanDiagramComparison K hK) := by
  have hKop : ∀ c, ((K ⋙ SSet.opFunctor).obj c).KanComplex := fun c ↦ by
    let : (K.obj c).KanComplex := hK c
    exact inferInstanceAs (K.obj c).op.KanComplex
  apply (covariantHEquivalences_iff_geometric_vertexFibres (strictKanDiagramComparison K hK)
    (leftFibrations_uliftFunctor_map (leftFibrations_relativeNerveProjection _ hKop))
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      leftFibrations_pointedSpacesProjection.{u})).2
  intro v
  have hw := geometric_liftOpposite_vertexFiberMap
    (relativeNerveToCoherentUnstraightening (K ⋙ SSet.opFunctor))
    (relativeNerveToCoherentUnstraightening_pointwise _ hKop)
    (SSet.opFunctorCompOpFunctorIso.app (UL.obj (nerve C))) v
  change simplicialGeometricWeakEquivalences
    (((Over.pullback v).map (strictKanDiagramComparison K hK)).left)
  rw [strictKanDiagramComparison, Functor.map_comp, Functor.map_comp, Over.comp_left,
    Over.comp_left, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact hw

private theorem strictArrow_relNerve_sectionSpace_iff {P : Type u} [PartialOrder P]
    {F H : Pᵒᵖ ⥤ SSet.{u}} (hF : ∀ c, (F.obj c).KanComplex) (hH : ∀ c, (H.obj c).KanComplex)
    [IsCofibrant F] [IsCofibrant H] (α : F ⟶ H)
    (G : Pᵒᵖ ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex)
    (hj1_weq : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction
        (relativeNerveReindex (prodIntervalIncl Pᵒᵖ 1) (strictArrowDiagram α ⋙ SSet.opFunctor))
        (relativeNerveProjection (G ⋙ SSet.opFunctor))
        (relativeNerveProjection (strictArrowDiagram α ⋙ SSet.opFunctor) ≫
          nerveMap (CategoryTheory.Prod.fst _ _)))) :
    simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction
          (relativeNerveReindex (prodIntervalIncl Pᵒᵖ 0) (strictArrowDiagram α ⋙ SSet.opFunctor))
          (relativeNerveProjection (G ⋙ SSet.opFunctor))
          (relativeNerveProjection (strictArrowDiagram α ⋙ SSet.opFunctor) ≫
            nerveMap (CategoryTheory.Prod.fst _ _))) ↔
      simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp G α) := by
  let K_op := strictArrowDiagram α ⋙ SSet.opFunctor
  let F_op := F ⋙ SSet.opFunctor
  let H_op := H ⋙ SSet.opFunctor
  let G_op := G ⋙ SSet.opFunctor
  have hFop : ∀ c, (F_op.obj c).KanComplex := fun c ↦ by
    let : (F.obj c).KanComplex := hF c; exact inferInstanceAs (F.obj c).op.KanComplex
  have hHop : ∀ c, (H_op.obj c).KanComplex := fun c ↦ by
    let : (H.obj c).KanComplex := hH c; exact inferInstanceAs (H.obj c).op.KanComplex
  have hGop : ∀ c, (G_op.obj c).KanComplex := fun c ↦ by
    let : (G.obj c).KanComplex := hG c; exact inferInstanceAs (G.obj c).op.KanComplex
  let β : relativeNerve K_op ⟶ nerve Pᵒᵖ :=
    relativeNerveProjection K_op ≫ nerveMap (CategoryTheory.Prod.fst _ _)
  let τ_op : K_op ⟶ CategoryTheory.Prod.fst _ _ ⋙ H_op :=
    Functor.whiskerRight (strictArrowDiagramToTarget α) SSet.opFunctor
  let πH : relativeNerve K_op ⟶ relativeNerve H_op :=
    relativeNerveMap τ_op ≫ relativeNerveReindex (CategoryTheory.Prod.fst _ _) H_op
  have hπH_proj : πH ≫ relativeNerveProjection H_op = β := by
    dsimp only [πH, β]
    rw [Category.assoc, (isPullback_relativeNerveReindex (CategoryTheory.Prod.fst _ _) H_op).w,
      relativeNerveMap_projection_assoc]
  have hEq0 : prodIntervalIncl Pᵒᵖ 0 ⋙ K_op = F_op := by
    dsimp only [K_op, F_op]; rw [← Functor.assoc, prodIntervalIncl_zero_strictArrowDiagram]
  have hEq1 : prodIntervalIncl Pᵒᵖ 1 ⋙ K_op = H_op := by
    dsimp only [K_op, H_op]; rw [← Functor.assoc, prodIntervalIncl_one_strictArrowDiagram]
  let eF_iso : prodIntervalIncl Pᵒᵖ 0 ⋙ K_op ≅ F_op := eqToIso hEq0
  let eH_iso : prodIntervalIncl Pᵒᵖ 1 ⋙ K_op ≅ H_op := eqToIso hEq1
  have hj1_πH : relativeNerveReindex (prodIntervalIncl Pᵒᵖ 1) K_op ≫ πH =
      relativeNerveMap eH_iso.hom := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    refine RelativeNerve.Simplex.ext_value rfl (fun k ↦ ?_)
    apply heq_of_eq
    have hApp : eH_iso.hom.app (s.base.obj k) =
        SSet.opFunctor.map (strictArrowToTargetApp α (s.base.obj k, ULift.up 1)) := by
      dsimp only [eH_iso, strictArrowToTargetApp]
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp [hne]; rfl
    exact congrArg (s.value k ≫ ·) hApp.symm
  have hj0_πH : relativeNerveReindex (prodIntervalIncl Pᵒᵖ 0) K_op ≫ πH =
      relativeNerveMap eF_iso.hom ≫ relativeNerveMap (Functor.whiskerRight α SSet.opFunctor) := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    refine RelativeNerve.Simplex.ext_value rfl (fun k ↦ ?_)
    apply heq_of_eq
    have hApp : eF_iso.hom.app (s.base.obj k) ≫ SSet.opFunctor.map (α.app (s.base.obj k)) =
        SSet.opFunctor.map (strictArrowToTargetApp α (s.base.obj k, ULift.up 0)) := by
      dsimp only [eF_iso, strictArrowToTargetApp]
      simp
    change s.value k ≫ SSet.opFunctor.map (strictArrowToTargetApp α (s.base.obj k, ULift.up 0)) =
      (s.value k ≫ eF_iso.hom.app (s.base.obj k)) ≫ SSet.opFunctor.map (α.app (s.base.obj k))
    rw [Category.assoc, hApp]
  let X_K : Over (nerve Pᵒᵖ) := Over.mk β
  let X_F : Over (nerve Pᵒᵖ) := Over.mk (relativeNerveProjection F_op)
  let X_H : Over (nerve Pᵒᵖ) := Over.mk (relativeNerveProjection H_op)
  let X_0 : Over (nerve Pᵒᵖ) := Over.mk (relativeNerveProjection (prodIntervalIncl Pᵒᵖ 0 ⋙ K_op))
  let X_1 : Over (nerve Pᵒᵖ) := Over.mk (relativeNerveProjection (prodIntervalIncl Pᵒᵖ 1 ⋙ K_op))
  let J₀ : X_0 ⟶ X_K := Over.homMk (relativeNerveReindex (prodIntervalIncl Pᵒᵖ 0) K_op) (by
    change relativeNerveReindex (prodIntervalIncl Pᵒᵖ 0) K_op ≫
      relativeNerveProjection K_op ≫ nerveMap (CategoryTheory.Prod.fst _ _) = _
    rw [← Category.assoc, (isPullback_relativeNerveReindex (prodIntervalIncl Pᵒᵖ 0) K_op).w]
    rfl)
  let J₁ : X_1 ⟶ X_K := Over.homMk (relativeNerveReindex (prodIntervalIncl Pᵒᵖ 1) K_op) (by
    change relativeNerveReindex (prodIntervalIncl Pᵒᵖ 1) K_op ≫
      relativeNerveProjection K_op ≫ nerveMap (CategoryTheory.Prod.fst _ _) = _
    rw [← Category.assoc, (isPullback_relativeNerveReindex (prodIntervalIncl Pᵒᵖ 1) K_op).w]
    rfl)
  let piH : X_K ⟶ X_H := Over.homMk πH hπH_proj
  have hJ1_weq : simplicialGeometricWeakEquivalences.{u}
      ((sectionSpaceFunctor (relativeNerveProjection G_op)).map J₁.op) := by
    rw [sectionSpaceFunctor_map_op_eq]
    exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ _).2 hj1_weq
  have hpiH_weq : simplicialGeometricWeakEquivalences.{u}
      ((sectionSpaceFunctor (relativeNerveProjection G_op)).map piH.op) := by
    have hcomp : J₁ ≫ piH = relativeNerveFunctor.map eH_iso.hom := by
      apply Over.OverMorphism.ext; exact hj1_πH
    have : IsIso (J₁ ≫ piH) := by rw [hcomp]; infer_instance
    have hId : simplicialGeometricWeakEquivalences.{u}
        ((sectionSpaceFunctor (relativeNerveProjection G_op)).map piH.op ≫
          (sectionSpaceFunctor (relativeNerveProjection G_op)).map J₁.op) := by
      rw [← Functor.map_comp, ← op_comp]
      exact MorphismProperty.of_isIso _ _
    exact simplicialGeometricWeakEquivalences.{u}.of_postcomp _ _ hJ1_weq hId
  have hStep5 :
      simplicialGeometricWeakEquivalences.{u}
        (sectionSpaceRestriction (relativeNerveReindex (prodIntervalIncl Pᵒᵖ 0) K_op)
          (relativeNerveProjection G_op) β) ↔
      simplicialGeometricWeakEquivalences.{u}
        ((sectionSpaceFunctor (relativeNerveProjection G_op)).map
          (relativeNerveFunctor.map (Functor.whiskerRight α SSet.opFunctor)).op) := by
    have hJ0_eq : simplicialGeometricWeakEquivalences.{u}
          (sectionSpaceRestriction (relativeNerveReindex (prodIntervalIncl Pᵒᵖ 0) K_op)
            (relativeNerveProjection G_op) β) ↔
        simplicialGeometricWeakEquivalences.{u}
          ((sectionSpaceFunctor (relativeNerveProjection G_op)).map J₀.op) := by
      rw [sectionSpaceFunctor_map_op_eq]
      exact (simplicialGeometricWeakEquivalences.{u}.cancel_right_of_respectsIso _ _).symm
    rw [hJ0_eq]
    have hcomp : J₀ ≫ piH =
        relativeNerveFunctor.map eF_iso.hom ≫
          relativeNerveFunctor.map (Functor.whiskerRight α SSet.opFunctor) := by
      apply Over.OverMorphism.ext; exact hj0_πH
    have hF_iso : IsIso ((sectionSpaceFunctor (relativeNerveProjection G_op)).map
        (relativeNerveFunctor.map eF_iso.hom).op) := inferInstance
    constructor
    · intro h
      have h1 : simplicialGeometricWeakEquivalences.{u}
          ((sectionSpaceFunctor (relativeNerveProjection G_op)).map (J₀ ≫ piH).op) := by
        rw [op_comp, Functor.map_comp]
        exact simplicialGeometricWeakEquivalences.{u}.comp_mem _ _ hpiH_weq h
      rw [hcomp, op_comp, Functor.map_comp] at h1
      exact (simplicialGeometricWeakEquivalences.{u}.cancel_right_of_respectsIso _ _).1 h1
    · intro h
      have h1 : simplicialGeometricWeakEquivalences.{u}
          ((sectionSpaceFunctor (relativeNerveProjection G_op)).map (J₀ ≫ piH).op) := by
        rw [hcomp, op_comp, Functor.map_comp]
        exact (simplicialGeometricWeakEquivalences.{u}.cancel_right_of_respectsIso _ _).2 h
      rw [op_comp, Functor.map_comp] at h1
      exact simplicialGeometricWeakEquivalences.{u}.of_precomp _ _ hpiH_weq h1
  rw [hStep5, RelativeNerve.simplicialGeometricWeakEquivalences_sectionSpaceFunctor_map_iff]
  let εF := (RelativeNerve.adjunction (C := Pᵒᵖ)).counit.app F_op
  let εH := (RelativeNerve.adjunction (C := Pᵒᵖ)).counit.app H_op
  have hεF_weq : WeakEquivalence εF := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_weakEquivalences,
      diagramWeakEquivalences_iff]
    intro c; rw [weakEquivalence_iff]
    exact simplicialGeometricWeakEquivalences_counit_app F_op hFop c
  have hεH_weq : WeakEquivalence εH := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_weakEquivalences,
      diagramWeakEquivalences_iff]
    intro c; rw [weakEquivalence_iff]
    exact simplicialGeometricWeakEquivalences_counit_app H_op hHop c
  have : IsCofibrant ((relativeNerveFunctor ⋙ leftAdjointFunctor).obj F_op) :=
    isCofibrant_leftAdjoint _
  have : IsCofibrant ((relativeNerveFunctor ⋙ leftAdjointFunctor).obj H_op) :=
    isCofibrant_leftAdjoint _
  have : IsCofibrant ((𝟭 (Pᵒᵖ ⥤ SSet.{u})).obj F_op) := isCofibrant_comp_opFunctor F
  have : IsCofibrant ((𝟭 (Pᵒᵖ ⥤ SSet.{u})).obj H_op) := isCofibrant_comp_opFunctor H
  have hMap_εF := weakEquivalence_mappingPrecomp hGop εF
  have hMap_εH := weakEquivalence_mappingPrecomp hGop εH
  have hNat : leftAdjointFunctor.map (relativeNerveFunctor.map (Functor.whiskerRight α SSet.opFunctor)) ≫
      εH = εF ≫ Functor.whiskerRight α SSet.opFunctor :=
    (RelativeNerve.adjunction (C := Pᵒᵖ)).counit.naturality (Functor.whiskerRight α SSet.opFunctor)
  have hPre_nat :
      simplicialPresheafMappingPrecomp G_op εH ≫
        simplicialPresheafMappingPrecomp G_op
          (leftAdjointFunctor.map (relativeNerveFunctor.map (Functor.whiskerRight α SSet.opFunctor))) =
      simplicialPresheafMappingPrecomp G_op (Functor.whiskerRight α SSet.opFunctor) ≫
        simplicialPresheafMappingPrecomp G_op εF := by
    rw [← simplicialPresheafMappingPrecomp_comp, ← simplicialPresheafMappingPrecomp_comp, hNat]
  rw [← simplicialGeometricWeakEquivalences_mappingPrecomp_opFunctor_iff G α]
  constructor
  · intro h
    have h1 := simplicialGeometricWeakEquivalences.{u}.comp_mem _ _ hMap_εH h
    rw [hPre_nat] at h1
    exact simplicialGeometricWeakEquivalences.{u}.of_postcomp _ _ hMap_εF h1
  · intro h
    have h1 := simplicialGeometricWeakEquivalences.{u}.comp_mem _ _ h hMap_εF
    rw [← hPre_nat] at h1
    exact simplicialGeometricWeakEquivalences.{u}.of_precomp _ _ hMap_εH h1

private theorem covariantHEquivalences_pullback_of_leftFibrations
    {B B' E₁ E₂ E₁' E₂' : SSet.{u}}
    {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B} {p₁' : E₁' ⟶ B'} {p₂' : E₂' ⟶ B'}
    {j : B' ⟶ B} {f : E₁ ⟶ E₂} {f' : E₁' ⟶ E₂'}
    {k₁ : E₁' ⟶ E₁} {k₂ : E₂' ⟶ E₂}
    (hf : f ≫ p₂ = p₁) (hf' : f' ≫ p₂' = p₁')
    (hsq : f' ≫ k₂ = k₁ ≫ f)
    (hp₁ : leftFibrations p₁) (hp₂ : leftFibrations p₂)
    (hp₁' : leftFibrations p₁') (hp₂' : leftFibrations p₂')
    (hpb₁ : IsPullback k₁ p₁' p₁ j) (hpb₂ : IsPullback k₂ p₂' p₂ j)
    (hcov : covariantHEquivalences B (Over.homMk f hf : Over.mk p₁ ⟶ Over.mk p₂)) :
    covariantHEquivalences B' (Over.homMk f' hf' : Over.mk p₁' ⟶ Over.mk p₂') := by
  apply (covariantHEquivalences_iff_geometric_vertexFibres _ hp₁' hp₂').2
  intro v
  let w : (Δ[0] : SSet.{u}) ⟶ B := v ≫ j
  have hw : simplicialGeometricWeakEquivalences
      (((Over.pullback w).map (Over.homMk f hf : Over.mk p₁ ⟶ Over.mk p₂)).left) :=
    (covariantHEquivalences_iff_geometric_vertexFibres _ hp₁ hp₂).1 hcov w
  let pbL := (IsPullback.of_hasPullback p₁' v).paste_horiz hpb₁
  let pbR := (IsPullback.of_hasPullback p₂' v).paste_horiz hpb₂
  let isoL := pbL.isoPullback
  let isoR := pbR.isoPullback
  have hsq_fib : (((Over.pullback v).map (Over.homMk f' hf' : Over.mk p₁' ⟶ Over.mk p₂')).left) ≫
        isoR.hom =
      isoL.hom ≫ (((Over.pullback w).map (Over.homMk f hf : Over.mk p₁ ⟶ Over.mk p₂)).left) := by
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ isoR.hom ≫ pullback.fst _ _ =
        isoL.hom ≫ pullback.lift _ _ _ ≫ pullback.fst _ _
      dsimp only [Over.mk_hom, w]
      rw [pbR.isoPullback_hom_fst, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
        pbL.isoPullback_hom_fst_assoc]
      exact congrArg (pullback.fst p₁' v ≫ ·) hsq
    · change pullback.lift _ _ _ ≫ isoR.hom ≫ pullback.snd _ _ =
        isoL.hom ≫ pullback.lift _ _ _ ≫ pullback.snd _ _
      dsimp only [Over.mk_hom, w]
      rw [pbR.isoPullback_hom_snd, pullback.lift_snd, pullback.lift_snd,
        pbL.isoPullback_hom_snd]
  exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk isoL isoR hsq_fib.symm)).2 hw

private theorem sectionSpaceHomEquiv_eqToHom_local {E S A B : SSet.{u}} (p : E ⟶ S)
    {g₁ g₂ : A ⟶ S} {hg : g₁ = g₂} (x : B ⟶ sectionSpace p g₁) :
    (sectionSpaceHomEquiv p g₂ B (x ≫ eqToHom (congrArg (sectionSpace p) hg))).val =
      (sectionSpaceHomEquiv p g₁ B x).val := by
  subst hg; simp

private theorem sectionSpaceRestriction_pointed_square
    {A B C D : SSet.{u + 1}}
    (f₁ : A ⟶ B) (g₁ : B ⟶ D) (f₂ : A ⟶ C) (g₂ : C ⟶ D)
    (hsq : f₁ ≫ g₁ = f₂ ≫ g₂) (h : D ⟶ spaces.{u})
    {hA : A ⟶ spaces.{u}} {hC : C ⟶ spaces.{u}}
    (hEqC : g₂ ≫ h = hC) (hEqA : f₁ ≫ g₁ ≫ h = hA)
    (hEqA' : f₂ ≫ hC = hA) :
    sectionSpaceRestriction g₁ pointedSpacesProjection.{u} h ≫
      sectionSpaceRestriction f₁ pointedSpacesProjection.{u} (g₁ ≫ h) ≫
        eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hEqA) =
    (sectionSpaceRestriction g₂ pointedSpacesProjection.{u} h ≫
      eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hEqC)) ≫
      sectionSpaceRestriction f₂ pointedSpacesProjection.{u} hC ≫
        eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hEqA') := by
  subst hEqC
  have hEqA'' : f₁ ≫ g₁ ≫ h = f₂ ≫ g₂ ≫ h := by rw [← Category.assoc, hsq, Category.assoc]
  have hEq0 : ∀ {k₁ k₂ : A ⟶ spaces.{u}} (hk : k₁ = k₂)
      (h1 : f₁ ≫ g₁ ≫ h = k₁) (h2 : f₂ ≫ g₂ ≫ h = k₁)
      (h1' : f₁ ≫ g₁ ≫ h = k₂) (h2' : f₂ ≫ g₂ ≫ h = k₂),
      (sectionSpaceRestriction g₁ pointedSpacesProjection.{u} h ≫
        sectionSpaceRestriction f₁ pointedSpacesProjection.{u} (g₁ ≫ h) ≫
          eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) h1) =
        sectionSpaceRestriction g₂ pointedSpacesProjection.{u} h ≫
          sectionSpaceRestriction f₂ pointedSpacesProjection.{u} (g₂ ≫ h) ≫
            eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) h2)) →
      sectionSpaceRestriction g₁ pointedSpacesProjection.{u} h ≫
        sectionSpaceRestriction f₁ pointedSpacesProjection.{u} (g₁ ≫ h) ≫
          eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) h1') =
      sectionSpaceRestriction g₂ pointedSpacesProjection.{u} h ≫
        sectionSpaceRestriction f₂ pointedSpacesProjection.{u} (g₂ ≫ h) ≫
          eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) h2') := by
    rintro _ _ rfl _ _ _ _ hgoal; exact hgoal
  rw [eqToHom_refl, Category.comp_id]
  refine hEq0 hEqA rfl hEqA''.symm hEqA hEqA' ?_
  apply (sectionSpaceHomEquiv pointedSpacesProjection.{u} (f₁ ≫ g₁ ≫ h) _).injective
  apply Subtype.ext
  rw [← Category.assoc (sectionSpaceRestriction g₁ _ _),
    ← Category.assoc (sectionSpaceRestriction g₂ _ _),
    sectionSpaceHomEquiv_eqToHom_local (hg := rfl),
    sectionSpaceHomEquiv_eqToHom_local (hg := hEqA''.symm),
    sectionSpaceHomEquiv_comp_restriction, sectionSpaceHomEquiv_comp_restriction,
    ← Category.id_comp (sectionSpaceRestriction g₁ _ _), sectionSpaceHomEquiv_comp_restriction,
    ← Category.id_comp (sectionSpaceRestriction g₂ _ _), sectionSpaceHomEquiv_comp_restriction]
  simp only [← comp_whiskerRight_assoc, hsq]

private theorem strictArrow_cK_covariant
    {P : Type u} [PartialOrder P] {F H : Pᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hH : ∀ c, (H.obj c).KanComplex) (α : F ⟶ H) :
    let S := UL.obj (nerve P).op
    let eP := uliftNerveOpPosetIso P
    let K := strictArrowDiagram α
    let hK := kanComplex_strictArrowDiagram hF hH α
    let K_op := K ⋙ SSet.opFunctor
    let b := strictPresheafArrowDiagram hF hH α
    let eK : S ⊗ Δ[1] ≅ UL.obj (nerve (Pᵒᵖ × ULift.{u} (Fin 2))) :=
      (tensorRight Δ[1]).mapIso eP ≪≫ nerveProdIntervalIso Pᵒᵖ
    ∀ (huncurry_b : uncurry b = eK.hom ≫ strictKanDiagramNerve K hK),
    let pbIso : classifiedFamilyTotal b ≅
        pullback pointedSpacesProjection.{u} (strictKanDiagramNerve K hK) :=
      { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ eK.hom)
          ((pullback.condition.trans (congrArg (pullback.snd _ _ ≫ ·) huncurry_b)).trans
            (Category.assoc _ _ _).symm)
        inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ eK.inv)
          (by
            rw [pullback.condition, Category.assoc]
            have hinv : eK.inv ≫ uncurry b = strictKanDiagramNerve K hK := by
              rw [huncurry_b, Iso.inv_hom_id_assoc]
            exact congrArg (pullback.snd _ _ ≫ ·) hinv.symm)
        hom_inv_id := by apply pullback.hom_ext <;> simp
        inv_hom_id := by apply pullback.hom_ext <;> simp }
    let cK_map : UL.obj (relativeNerve K_op) ⟶ classifiedFamilyTotal b :=
      (strictKanDiagramComparison K hK).left ≫ pbIso.inv
    ∀ (hcK_proj : cK_map ≫ pullback.snd pointedSpacesProjection.{u} (uncurry b) =
        UL.map (relativeNerveProjection K_op) ≫ eK.inv),
    covariantHEquivalences (S ⊗ Δ[1])
      (Over.homMk cK_map hcK_proj :
        Over.mk (UL.map (relativeNerveProjection K_op) ≫ eK.inv) ⟶
          Over.mk (pullback.snd pointedSpacesProjection.{u} (uncurry b))) := by
  intro S eP K hK K_op b eK huncurry_b pbIso cK_map hcK_proj
  let fK := strictKanDiagramComparison K hK
  have hfK : covariantHEquivalences (UL.obj (nerve (Pᵒᵖ × ULift.{u} (Fin 2)))) fK :=
    strictKanDiagramComparison_covariant K hK
  have hbase : covariantHEquivalences (S ⊗ Δ[1]) ((Over.map eK.inv).map fK) := by
    apply covariantHEquivalences_of_baseIso eK
    let A := Over.mk (UL.map (relativeNerveProjection K_op))
    let B := Over.mk (pullback.snd pointedSpacesProjection.{u} (strictKanDiagramNerve K hK))
    let e1 : (Over.map eK.hom).obj ((Over.map eK.inv).obj A) ≅ A :=
      Over.isoMk (Iso.refl _) (by simp [A])
    let e2 : (Over.map eK.hom).obj ((Over.map eK.inv).obj B) ≅ B :=
      Over.isoMk (Iso.refl _) (by simp [B])
    have hcomm : (Over.map eK.hom).map ((Over.map eK.inv).map fK) =
        e1.hom ≫ fK ≫ e2.inv := by
      apply Over.OverMorphism.ext
      change fK.left = 𝟙 _ ≫ fK.left ≫ 𝟙 _
      simp
    have hfK_eq : covariantHEquivalences (UL.obj (nerve (Pᵒᵖ × ULift.{u} (Fin 2))))
        (e1.hom ≫ fK ≫ e2.inv) := by
      change SimplicialMap.IsCategoricalEquivalence ((simplicialRelativeLeftConeFunctor _).map _)
      rw [Functor.map_comp, Functor.map_comp]
      exact SimplicialMap.IsCategoricalEquivalence.comp
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _)
        (SimplicialMap.IsCategoricalEquivalence.comp hfK
          (SimplicialMap.IsCategoricalEquivalence.of_isIso _))
    exact hcomm.symm ▸ hfK_eq
  let gIso : Over.mk (pullback.snd pointedSpacesProjection.{u} (strictKanDiagramNerve K hK) ≫ eK.inv) ≅
      Over.mk (pullback.snd pointedSpacesProjection.{u} (uncurry b)) :=
    Over.isoMk pbIso.symm (by dsimp only [pbIso]; simp)
  have hfac : (Over.homMk cK_map hcK_proj :
        Over.mk (UL.map (relativeNerveProjection K_op) ≫ eK.inv) ⟶
          Over.mk (pullback.snd pointedSpacesProjection.{u} (uncurry b))) =
      (Over.map eK.inv).map fK ≫ gIso.hom := by
    apply Over.OverMorphism.ext; rfl
  have hcomp : covariantHEquivalences (S ⊗ Δ[1]) ((Over.map eK.inv).map fK ≫ gIso.hom) := by
    change SimplicialMap.IsCategoricalEquivalence ((simplicialRelativeLeftConeFunctor _).map _)
    rw [Functor.map_comp]
    exact SimplicialMap.IsCategoricalEquivalence.comp hbase
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _)
  exact hfac.symm ▸ hcomp

private theorem strictArrow_classifiedFamily_relNerve_iff
    {P : Type u} [PartialOrder P] {F H : Pᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hH : ∀ c, (H.obj c).KanComplex)
    (α : F ⟶ H) (G : Pᵒᵖ ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex) (i : Fin 2) :
    let eP := uliftNerveOpPosetIso P
    let G_sp := eP.hom ≫ strictKanDiagramNerve G hG
    let b := strictPresheafArrowDiagram hF hH α
    let K_op := strictArrowDiagram α ⋙ SSet.opFunctor
    simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (classifiedFamilyRestrict (stdSimplex.δ i) b)
          pointedSpacesProjection.{u} (classifiedFamilyBaseProj b ≫ G_sp)) ↔
      simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (UL.map (relativeNerveReindex (prodIntervalIncl Pᵒᵖ i.rev) K_op))
          pointedSpacesProjection.{u}
          (UL.map (relativeNerveProjection K_op ≫ nerveMap (CategoryTheory.Prod.fst _ _)) ≫
            strictKanDiagramNerve G hG)) := by
  dsimp only
  let S := UL.obj (nerve P).op
  let eP := uliftNerveOpPosetIso P
  let K := strictArrowDiagram α
  have hK := kanComplex_strictArrowDiagram hF hH α
  let K_op := K ⋙ SSet.opFunctor
  have hKop : ∀ c, (K_op.obj c).KanComplex := fun c ↦ by
    let : (K.obj c).KanComplex := hK c; exact inferInstanceAs (K.obj c).op.KanComplex
  let G_sp : S ⟶ spaces.{u} := eP.hom ≫ strictKanDiagramNerve G hG
  let b := strictPresheafArrowDiagram hF hH α
  let eK : S ⊗ (Δ[1] : SSet.{u + 1}) ≅ UL.obj (nerve (Pᵒᵖ × ULift.{u} (Fin 2))) :=
    (tensorRight (Δ[1] : SSet.{u + 1})).mapIso eP ≪≫ nerveProdIntervalIso Pᵒᵖ
  have huncurry_b : uncurry b = eK.hom ≫ strictKanDiagramNerve K hK := by
    dsimp only [b, strictPresheafArrowDiagram]
    rw [uncurry_curry, strictKanArrowDiagram]
    dsimp only [eK]
    rw [Iso.trans_hom, Category.assoc]
    rfl
  let pbIso : classifiedFamilyTotal b ≅
      pullback pointedSpacesProjection.{u} (strictKanDiagramNerve K hK) :=
    { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ eK.hom) (by
        rw [pullback.condition, Category.assoc]
        exact congrArg (pullback.snd pointedSpacesProjection.{u} (uncurry b) ≫ ·) huncurry_b)
      inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ eK.inv) (by
        rw [pullback.condition, Category.assoc]
        have hinv : eK.inv ≫ uncurry b = strictKanDiagramNerve K hK := by
          rw [huncurry_b, Iso.inv_hom_id_assoc]
        exact (congrArg (pullback.snd pointedSpacesProjection.{u} (strictKanDiagramNerve K hK) ≫ ·) hinv).symm)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · simp [Category.assoc]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · simp [Category.assoc] }
  let cK_map : UL.obj (relativeNerve K_op) ⟶ classifiedFamilyTotal b :=
    (strictKanDiagramComparison K hK).left ≫ pbIso.inv
  have hcK_proj : cK_map ≫ pullback.snd pointedSpacesProjection.{u} (uncurry b) =
      UL.map (relativeNerveProjection K_op) ≫ eK.inv := by
    dsimp only [cK_map, pbIso]
    rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
    exact congrArg (· ≫ eK.inv) (Over.w (strictKanDiagramComparison K hK))
  have hcK_base : cK_map ≫ classifiedFamilyBaseProj b =
      UL.map (relativeNerveProjection K_op ≫ nerveMap (CategoryTheory.Prod.fst _ _)) ≫ eP.inv := by
    dsimp only [classifiedFamilyBaseProj]
    rw [← Category.assoc, hcK_proj, Category.assoc]
    have hfst : eK.inv ≫ fst S Δ[1] =
        UL.map (nerveMap (CategoryTheory.Prod.fst _ _)) ≫ eP.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc]
      have h1 : eK.hom ≫ UL.map (nerveMap (CategoryTheory.Prod.fst _ _)) =
          fst S Δ[1] ≫ eP.hom := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨s, t⟩
        exact congrArg ULift.up (ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl))
      rw [h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hfst, UL.map_comp, Category.assoc]
  have hcK_cov : covariantHEquivalences (S ⊗ Δ[1])
      (Over.homMk cK_map hcK_proj :
        Over.mk (UL.map (relativeNerveProjection K_op) ≫ eK.inv) ⟶
          Over.mk (pullback.snd pointedSpacesProjection.{u} (uncurry b))) :=
    strictArrow_cK_covariant hF hH α huncurry_b hcK_proj
  let ιMap : (Pᵒᵖ ⥤ Pᵒᵖ × ULift.{u} (Fin 2)) := prodIntervalIncl Pᵒᵖ i.rev
  let j_inc : relativeNerve (ιMap ⋙ K_op) ⟶ relativeNerve K_op :=
    relativeNerveReindex ιMap K_op
  let eI : S ⊗ (Δ[0] : SSet.{u + 1}) ≅ UL.obj (nerve Pᵒᵖ) :=
    { hom := fst S Δ[0] ≫ eP.hom
      inv := lift eP.inv (stdSimplex.isTerminalObj₀.from _)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by simp }
  have : IsIso eI.inv := eI.isIso_inv
  have hδ_eK : (S ◁ stdSimplex.δ i) ≫ eK.hom = eI.hom ≫ UL.map (nerveMap ιMap) := by
    fin_cases i
    · dsimp only [eK, eI, ιMap]
      change (S ◁ stdSimplex.δ (0 : Fin 2)) ≫ (eP.hom ▷ Δ[1]) ≫ (nerveProdIntervalIso Pᵒᵖ).hom = _
      have h1 : (S ◁ stdSimplex.δ (0 : Fin 2)) ≫ (eP.hom ▷ Δ[1]) =
          fst S Δ[0] ≫ eP.hom ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
            ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
            Category.assoc, Category.assoc, SSet.ι₁_fst, Category.comp_id]
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
            CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, Category.assoc,
            SSet.ι₁_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]
      rw [← Category.assoc, h1, Category.assoc, Category.assoc, ι₁_nerveProdIntervalIso]; rfl
    · dsimp only [eK, eI, ιMap]
      change (S ◁ stdSimplex.δ (1 : Fin 2)) ≫ (eP.hom ▷ Δ[1]) ≫ (nerveProdIntervalIso Pᵒᵖ).hom = _
      have h1 : (S ◁ stdSimplex.δ (1 : Fin 2)) ≫ (eP.hom ▷ Δ[1]) =
          fst S Δ[0] ≫ eP.hom ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
            ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
            Category.assoc, Category.assoc, SSet.ι₀_fst, Category.comp_id]
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
            CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, Category.assoc,
            SSet.ι₀_snd, stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]
      rw [← Category.assoc, h1, Category.assoc, Category.assoc, ι₀_nerveProdIntervalIso]; rfl
  have hproj_i : UL.map j_inc ≫ UL.map (relativeNerveProjection K_op) ≫ eK.inv =
      UL.map (relativeNerveProjection (ιMap ⋙ K_op)) ≫ eI.inv ≫ (S ◁ stdSimplex.δ i) := by
    rw [← Category.assoc, ← UL.map_comp, (isPullback_relativeNerveReindex ιMap K_op).w,
      UL.map_comp, Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, hδ_eK, Iso.inv_hom_id_assoc]
  have hcomm_ci : (UL.map j_inc ≫ cK_map ≫ pullback.fst _ _) ≫ pointedSpacesProjection.{u} =
      (UL.map (relativeNerveProjection (ιMap ⋙ K_op)) ≫ eI.inv) ≫
        uncurry (stdSimplex.δ i ≫ b) := by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc cK_map,
      hcK_proj, ← Category.assoc (UL.map j_inc), hproj_i, Category.assoc, Category.assoc,
      uncurry_natural_left, Category.assoc]
  let c_i : UL.obj (relativeNerve (ιMap ⋙ K_op)) ⟶ classifiedFamilyTotal (stdSimplex.δ i ≫ b) :=
    pullback.lift (UL.map j_inc ≫ cK_map ≫ pullback.fst _ _)
      (UL.map (relativeNerveProjection (ιMap ⋙ K_op)) ≫ eI.inv) hcomm_ci
  have hc_i_sq : c_i ≫ classifiedFamilyRestrict (stdSimplex.δ i) b = UL.map j_inc ≫ cK_map := by
    apply pullback.hom_ext
    · dsimp only [c_i, classifiedFamilyRestrict]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.assoc]
      rfl
    · dsimp only [c_i, classifiedFamilyRestrict]
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      change (UL.map (relativeNerveProjection (ιMap ⋙ K_op)) ≫ eI.inv) ≫ (S ◁ stdSimplex.δ i) = _
      rw [Category.assoc, ← hproj_i, ← hcK_proj, Category.assoc]
      rfl
  have hc_i_proj : c_i ≫ pullback.snd pointedSpacesProjection.{u} (uncurry (stdSimplex.δ i ≫ b)) =
      UL.map (relativeNerveProjection (ιMap ⋙ K_op)) ≫ eI.inv := pullback.lift_snd _ _ _
  have hc_i_cov : covariantHEquivalences (S ⊗ Δ[0])
      (Over.homMk c_i hc_i_proj :
        Over.mk (UL.map (relativeNerveProjection (ιMap ⋙ K_op)) ≫ eI.inv) ⟶
          Over.mk (pullback.snd pointedSpacesProjection.{u} (uncurry (stdSimplex.δ i ≫ b)))) := by
    have hpb_L : IsPullback (UL.map j_inc) (UL.map (relativeNerveProjection (ιMap ⋙ K_op)) ≫ eI.inv)
        (UL.map (relativeNerveProjection K_op) ≫ eK.inv) (S ◁ stdSimplex.δ i) := by
      have h1 : IsPullback (UL.map j_inc) (UL.map (relativeNerveProjection (ιMap ⋙ K_op)))
          (UL.map (relativeNerveProjection K_op)) (UL.map (nerveMap ιMap)) :=
        (isPullback_relativeNerveReindex ιMap K_op).map UL
      refine h1.of_iso (Iso.refl _) (Iso.refl _) eI.symm eK.symm (by simp) (by simp) (by simp) ?_
      change UL.map (nerveMap ιMap) ≫ eK.inv = eI.inv ≫ (S ◁ stdSimplex.δ i)
      rw [Iso.comp_inv_eq, Category.assoc, hδ_eK, Iso.inv_hom_id_assoc]
    have hpb_R : IsPullback (classifiedFamilyRestrict (stdSimplex.δ i) b)
        (pullback.snd pointedSpacesProjection.{u} (uncurry (stdSimplex.δ i ≫ b)))
        (pullback.snd pointedSpacesProjection.{u} (uncurry b)) (S ◁ stdSimplex.δ i) := by
      refine IsPullback.of_right ?_ (by dsimp only [classifiedFamilyRestrict]; simp; rfl)
        (IsPullback.of_hasPullback pointedSpacesProjection.{u} (uncurry b))
      have hfst : classifiedFamilyRestrict (stdSimplex.δ i) b ≫
          pullback.fst pointedSpacesProjection.{u} (uncurry b) =
          pullback.fst pointedSpacesProjection.{u} (uncurry (stdSimplex.δ i ≫ b)) :=
        pullback.lift_fst _ _ _
      rw [hfst]
      have hpb0 := IsPullback.of_hasPullback pointedSpacesProjection.{u} (uncurry (stdSimplex.δ i ≫ b))
      have hun : uncurry (stdSimplex.δ i ≫ b) = (S ◁ stdSimplex.δ i) ≫ uncurry b :=
        uncurry_natural_left _ _
      exact hun ▸ hpb0
    exact covariantHEquivalences_pullback_of_leftFibrations hcK_proj hc_i_proj hc_i_sq
      (leftFibrations.comp_mem _ _
        (leftFibrations_uliftFunctor_map (leftFibrations_relativeNerveProjection _ hKop))
        (leftFibrations.of_isIso _))
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        leftFibrations_pointedSpacesProjection.{u})
      (leftFibrations.comp_mem _ _
        (leftFibrations_uliftFunctor_map (leftFibrations_relativeNerveProjection _ (fun _ ↦ hKop _)))
        (leftFibrations.of_isIso _))
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        leftFibrations_pointedSpacesProjection.{u})
      hpb_L hpb_R hcK_cov
  have hsec_K := simplicialGeometricWeakEquivalences_sectionSpaceRestriction_pointed_of_covariantHEquivalences
    (Over.homMk cK_map hcK_proj :
      Over.mk (UL.map (relativeNerveProjection K_op) ≫ eK.inv) ⟶
        Over.mk (pullback.snd pointedSpacesProjection.{u} (uncurry b)))
    hcK_cov (fst S Δ[1] ≫ G_sp)
  have hsec_i := simplicialGeometricWeakEquivalences_sectionSpaceRestriction_pointed_of_covariantHEquivalences
    (Over.homMk c_i hc_i_proj :
      Over.mk (UL.map (relativeNerveProjection (ιMap ⋙ K_op)) ≫ eI.inv) ⟶
        Over.mk (pullback.snd pointedSpacesProjection.{u} (uncurry (stdSimplex.δ i ≫ b))))
    hc_i_cov (fst S Δ[0] ≫ G_sp)
  have hBaseK : (UL.map (relativeNerveProjection K_op) ≫ eK.inv) ≫ fst S Δ[1] ≫ G_sp =
      UL.map (relativeNerveProjection K_op ≫ nerveMap (CategoryTheory.Prod.fst _ _)) ≫
        strictKanDiagramNerve G hG := by
    have h1 : (UL.map (relativeNerveProjection K_op) ≫ eK.inv) ≫ fst S Δ[1] =
        UL.map (relativeNerveProjection K_op ≫ nerveMap (CategoryTheory.Prod.fst _ _)) ≫ eP.inv := by
      rw [← hcK_proj, Category.assoc]; exact hcK_base
    rw [← Category.assoc, h1, Category.assoc]; dsimp only [G_sp]; rw [Iso.inv_hom_id_assoc]
  have hBaseK2 : pullback.snd pointedSpacesProjection.{u} (uncurry b) ≫ fst S Δ[1] ≫ G_sp =
      classifiedFamilyBaseProj b ≫ G_sp := by
    dsimp only [classifiedFamilyBaseProj]; rw [Category.assoc]
  have hBaseI2 : pullback.snd pointedSpacesProjection.{u} (uncurry (stdSimplex.δ i ≫ b)) ≫
      fst S Δ[0] ≫ G_sp =
      classifiedFamilyRestrict (stdSimplex.δ i) b ≫ classifiedFamilyBaseProj b ≫ G_sp := by
    rw [← Category.assoc]
    change classifiedFamilyBaseProj (stdSimplex.δ i ≫ b) ≫ G_sp = _
    rw [← classifiedFamilyRestrict_baseProj (stdSimplex.δ i) b, Category.assoc]
  have hEqK : cK_map ≫ classifiedFamilyBaseProj b ≫ G_sp =
      UL.map (relativeNerveProjection K_op ≫ nerveMap (CategoryTheory.Prod.fst _ _)) ≫
        strictKanDiagramNerve G hG := by
    rw [← hBaseK2, ← Category.assoc, hcK_proj, hBaseK]
  have hEqI : c_i ≫ classifiedFamilyRestrict (stdSimplex.δ i) b ≫ classifiedFamilyBaseProj b ≫ G_sp =
      UL.map j_inc ≫
        UL.map (relativeNerveProjection K_op ≫ nerveMap (CategoryTheory.Prod.fst _ _)) ≫
        strictKanDiagramNerve G hG := by
    rw [← Category.assoc, hc_i_sq, Category.assoc, hEqK]
  have hsq_sec :
      sectionSpaceRestriction (classifiedFamilyRestrict (stdSimplex.δ i) b)
          pointedSpacesProjection.{u} (classifiedFamilyBaseProj b ≫ G_sp) ≫
        (sectionSpaceRestriction c_i pointedSpacesProjection.{u}
            (classifiedFamilyRestrict (stdSimplex.δ i) b ≫ classifiedFamilyBaseProj b ≫ G_sp) ≫
          eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hEqI)) =
      (sectionSpaceRestriction cK_map pointedSpacesProjection.{u}
            (classifiedFamilyBaseProj b ≫ G_sp) ≫
          eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hEqK)) ≫
        sectionSpaceRestriction (UL.map j_inc) pointedSpacesProjection.{u}
          (UL.map (relativeNerveProjection K_op ≫ nerveMap (CategoryTheory.Prod.fst _ _)) ≫
            strictKanDiagramNerve G hG) := by
    simpa only [eqToHom_refl, Category.comp_id] using
      sectionSpaceRestriction_pointed_square c_i (classifiedFamilyRestrict (stdSimplex.δ i) b)
        (UL.map j_inc) cK_map hc_i_sq (classifiedFamilyBaseProj b ≫ G_sp) hEqK hEqI rfl
  have hV_K : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction cK_map pointedSpacesProjection.{u}
          (classifiedFamilyBaseProj b ≫ G_sp) ≫
        eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hEqK)) := by
    rw [simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
    exact (sectionSpaceRestriction_eqToHom_iff pointedSpacesProjection.{u} cK_map hBaseK2).1
      ((simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ _).1 hsec_K)
  have hV_i : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction c_i pointedSpacesProjection.{u}
          (classifiedFamilyRestrict (stdSimplex.δ i) b ≫ classifiedFamilyBaseProj b ≫ G_sp) ≫
        eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) hEqI)) := by
    rw [simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
    exact (sectionSpaceRestriction_eqToHom_iff pointedSpacesProjection.{u} c_i hBaseI2).1
      ((simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ _).1 hsec_i)
  constructor
  · intro h
    have hL := simplicialGeometricWeakEquivalences.comp_mem _ _ h hV_i
    rw [hsq_sec] at hL
    exact simplicialGeometricWeakEquivalences.of_precomp _ _ hV_K hL
  · intro h
    have hR := simplicialGeometricWeakEquivalences.comp_mem _ _ hV_K h
    rw [← hsq_sec] at hR
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hV_i hR

/-- For any morphism `α : F ⟶ H` between projectively cofibrant, objectwise Kan presheaves on a
small poset `Pᵒᵖ` and any objectwise Kan presheaf `G : Pᵒᵖ ⥤ SSet.{u}`, restricting fat sections
into `G` along the edge `strictPresheafArrowDiagram hF hH α` is a geometric weak equivalence iff
the strict mapping-space precomposition `simplicialPresheafMappingPrecomp G α` is one. -/
theorem simplicialGeometricWeakEquivalences_strictPresheafArrow_iff
    {P : Type u} [PartialOrder P] {F H : Pᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hH : ∀ c, (H.obj c).KanComplex)
    [IsCofibrant F] [IsCofibrant H] (α : F ⟶ H)
    (G : Pᵒᵖ ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex) :
    simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2))
          (fatOvercategoryProjection
            (SSet.const (functionSpaceVertexEquiv _ spaces.{u}
              ((uliftNerveOpPosetIso P).hom ≫ strictKanDiagramNerve G hG)) :
              Δ[0] ⟶ (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op)).obj spaces.{u}))
          (strictPresheafArrowDiagram hF hH α)) ↔
      simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp G α) := by
  let S := UL.obj (nerve P).op
  let eP := uliftNerveOpPosetIso P
  let K_op := strictArrowDiagram α ⋙ SSet.opFunctor
  let G_op := G ⋙ SSet.opFunctor
  let G_sp : S ⟶ spaces.{u} := eP.hom ≫ strictKanDiagramNerve G hG
  let b := strictPresheafArrowDiagram hF hH α
  let pFat := fatOvercategoryProjection
    (SSet.const (functionSpaceVertexEquiv S spaces.{u} G_sp) :
      Δ[0] ⟶ (ihom S).obj spaces.{u})
  let β : relativeNerve K_op ⟶ nerve Pᵒᵖ :=
    relativeNerveProjection K_op ≫ nerveMap (CategoryTheory.Prod.fst _ _)
  have hFat_iff (i : Fin 2) :
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction (stdSimplex.δ i) pFat b) ↔
      simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (classifiedFamilyRestrict (stdSimplex.δ i) b)
          pointedSpacesProjection.{u} (classifiedFamilyBaseProj b ≫ G_sp)) := by
    have hK_cmp := simplicialGeometricWeakEquivalences_diagramFatSectionToPointedSections_poset b G_sp
    have hI_cmp := simplicialGeometricWeakEquivalences_diagramFatSectionToPointedSections_poset
      (stdSimplex.δ i ≫ b) G_sp
    obtain ⟨Hnat⟩ := diagramFatSectionToPointedSections_naturality (stdSimplex.δ i) b G_sp
    have heq_iff := simplicialGeometricWeakEquivalences_iff_of_homotopy Hnat
    constructor
    · intro h
      have hL : simplicialGeometricWeakEquivalences
          (sectionSpaceRestriction (stdSimplex.δ i) pFat b ≫
            diagramFatSectionToPointedSections (stdSimplex.δ i ≫ b) G_sp) :=
        simplicialGeometricWeakEquivalences.comp_mem _ _ h hI_cmp
      have hR := heq_iff.2 hL
      have hPost := simplicialGeometricWeakEquivalences.of_precomp _ _ hK_cmp hR
      exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ _).1 hPost
    · intro h
      have hR : simplicialGeometricWeakEquivalences
          (diagramFatSectionToPointedSections b G_sp ≫
            sectionSpaceRestriction (classifiedFamilyRestrict (stdSimplex.δ i) b)
              pointedSpacesProjection.{u} (classifiedFamilyBaseProj b ≫ G_sp) ≫
            eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u})
              (by rw [← Category.assoc, classifiedFamilyRestrict_baseProj]))) :=
        simplicialGeometricWeakEquivalences.comp_mem _ _ hK_cmp
          (simplicialGeometricWeakEquivalences.comp_mem _ _ h (MorphismProperty.of_isIso _ _))
      have hL := heq_iff.1 hR
      exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hI_cmp hL
  have hFat0 : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2)) pFat b) := by
    have hpFat : rightFibrations pFat :=
      (isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection _)
    have hδ0 : rightAnodyneExtensions (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :=
      rightAnodyneExtensions_terminalEndpoint
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (rlp_monomorphisms_sectionSpaceRestriction_of_rightAnodyne hpFat hδ0 b))
  have hStep4 (i : Fin 2) :
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction (stdSimplex.δ i) pFat b) ↔
      simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (relativeNerveReindex (prodIntervalIncl Pᵒᵖ i.rev) K_op)
          (relativeNerveProjection G_op) β) :=
    (hFat_iff i).trans
      ((strictArrow_classifiedFamily_relNerve_iff hF hH α G hG i).trans
        (geometric_sectionSpaceRestriction_strictKanG_iff
          (relativeNerveReindex (prodIntervalIncl Pᵒᵖ i.rev) K_op) β G hG))
  have hj1_weq := (hStep4 0).1 hFat0
  rw [hStep4 1]
  exact strictArrow_relNerve_sectionSpace_iff hF hH α G hG hj1_weq

/-- Opposite right-mapping-space postcomposition form of
`simplicialGeometricWeakEquivalences_strictPresheafArrow_iff`. -/
theorem isIso_opPostcompose_strictPresheafArrow_iff
    {P : Type u} [PartialOrder P] {F H : Pᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hH : ∀ c, (H.obj c).KanComplex)
    [IsCofibrant F] [IsCofibrant H] (α : F ⟶ H)
    (G : Pᵒᵖ ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex) :
    letI : ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op)).obj spaces.{u}).op.Quasicategory :=
      quasicategory_op
    IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
          (SSet.opObjEquiv.symm (functionSpaceVertexEquiv _ spaces.{u}
            ((uliftNerveOpPosetIso P).hom ≫ strictKanDiagramNerve G hG)))
          (opEdge (strictPresheafArrowEdge hF hH α)))) ↔
      simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp G α) := by
  have hEdge : SSet.yonedaEquiv.symm (strictPresheafArrowEdge hF hH α).edge =
      strictPresheafArrowDiagram hF hH α := Equiv.symm_apply_apply _ _
  rw [← simplicialGeometricWeakEquivalences_fatEdgeRestriction_iff_isIso_opPostcompose, hEdge]
  exact simplicialGeometricWeakEquivalences_strictPresheafArrow_iff hF hH α G hG

end StrictPresheafArrowComparison

/-! ### Section 4: Constant-diagram evaluation at top -/

section ConstantDiagramEvalAtTop

/-- The vertex of `ULift (nerve P).op` corresponding to the top element `⊤ : P`. -/
def posetOpTopVertex (P : Type u) [PartialOrder P] [OrderTop P] :
    ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op) _⦋0⦌ :=
  (uliftNerveOpIso P).inv.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (op (⊤ : P))))

private theorem leftAnodyneExtensions_const_posetOpTopVertex (P : Type u) [PartialOrder P]
    [OrderTop P] :
    leftAnodyneExtensions
      (SSet.const (posetOpTopVertex P) :
        (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op) := by
  let topObj : AsSmall.{u + 1} Pᵒᵖ := AsSmall.up.obj (op (⊤ : P))
  have hInit : CategoryTheory.Limits.IsInitial topObj :=
    CategoryTheory.Limits.IsInitial.ofUniqueHom
      (fun X ↦ AsSmall.up.map (homOfLE (le_top : (AsSmall.down.obj X).unop ≤ (⊤ : P))).op)
      (fun _ _ ↦ ULift.ext (Subsingleton.elim _ _))
  have hNerve : leftAnodyneExtensions
      (SSet.const (nerveEquiv.symm topObj) : (Δ[0] : SSet.{u + 1}) ⟶ nerve (AsSmall.{u + 1} Pᵒᵖ)) :=
    ((isInitial_nerve_iff_nonempty_isInitial _).2 ⟨hInit⟩).leftAnodyneExtensions_point
  have heq : (SSet.const (posetOpTopVertex P) :
        (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op) =
      (SSet.const (nerveEquiv.symm topObj) : (Δ[0] : SSet.{u + 1}) ⟶ nerve (AsSmall.{u + 1} Pᵒᵖ)) ≫
        (uliftNerveOpIso P).inv := by
    rw [SSet.const_comp]; rfl
  rw [heq]
  intro A B p hp
  have : HasLiftingProperty
      (SSet.const (nerveEquiv.symm topObj) : (Δ[0] : SSet.{u + 1}) ⟶ nerve (AsSmall.{u + 1} Pᵒᵖ)) p :=
    hNerve p hp
  infer_instance

private theorem leftAnodyneExtensions_whiskerLeft_any {K A B : SSet.{u + 1}} {i : A ⟶ B}
    (hi : leftAnodyneExtensions i) : leftAnodyneExtensions (K ◁ i) := by
  intro X Y p hp
  have hpK : leftFibrations ((ihom K).map p) := leftFibrations_ihom_map K hp
  have hli : HasLiftingProperty i ((ihom K).map p) := hi _ hpK
  constructor
  intro u v sq
  have hsq' : CommSq (curry u) i ((ihom K).map p) (curry v) := ⟨by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry, sq.w]⟩
  obtain ⟨l⟩ := (hli.sq_hasLift hsq').exists_lift
  refine ⟨⟨uncurry l.l, ?_, ?_⟩⟩
  · rw [← uncurry_natural_left, l.fac_left, uncurry_curry]
  · rw [← uncurry_natural_right, l.fac_right, uncurry_curry]

/-- Naturality up to simplicial homotopy of `diagramFatSectionToPointedSections` under base change
`u : S₀ ⟶ S`. -/
private theorem leftFibration_homotopy_of_same_prism {A E B : SSet.{u}}
    {p : E ⟶ B} (hp : leftFibrations p)
    {L₁ L₂ : A ⊗ (Δ[1] : SSet.{u}) ⟶ E} {P : A ⊗ (Δ[1] : SSet.{u}) ⟶ B}
    (hL₁ : L₁ ≫ p = P) (hL₂ : L₂ ≫ p = P) (hinit : SSet.ι₀ ≫ L₁ = SSet.ι₀ ≫ L₂) :
    ∃ H : A ⊗ (Δ[1] : SSet.{u}) ⟶ E,
      H ≫ p = fst A Δ[1] ≫ SSet.ι₁ ≫ P ∧
      SSet.ι₀ ≫ H = SSet.ι₁ ≫ L₁ ∧
      SSet.ι₁ ≫ H = SSet.ι₁ ≫ L₂ := by
  have hfib : leftFibrations ((ihom A).map p) := leftFibrations_ihom_map A hp
  let horn : (Λ[2, (0 : Fin 3)] : SSet.{u}) ⟶ (ihom A).obj E :=
    SSet.horn₂₀.isPushout.desc (curry L₁) (curry L₂) (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
      have hδ : A ◁ (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
          fst A Δ[0] ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, SSet.ι₀_fst, Category.comp_id, CartesianMonoidalCategory.whiskerLeft_fst]
        · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [hδ, Category.assoc, Category.assoc, hinit])
  let base2 : (Δ[2] : SSet.{u}) ⟶ (ihom A).obj B := stdSimplex.σ (1 : Fin 2) ≫ curry P
  have hsq : CommSq horn (SSet.horn 2 (0 : Fin 3)).ι ((ihom A).map p) base2 := ⟨by
    apply SSet.horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₀.isPushout.inl_desc, ← Category.assoc, SSet.horn.ι_ι]
      have hds : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 Δ[1] :=
        stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))
      rw [show stdSimplex.δ (2 : Fin 3) ≫ base2 = curry P from by
        dsimp only [base2]; rw [← Category.assoc, hds, Category.id_comp]]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, uncurry_curry, hL₁]
    · rw [← Category.assoc, SSet.horn₂₀.isPushout.inr_desc, ← Category.assoc, SSet.horn.ι_ι]
      have hds : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 Δ[1] :=
        stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))
      rw [show stdSimplex.δ (1 : Fin 3) ≫ base2 = curry P from by
        dsimp only [base2]; rw [← Category.assoc, hds, Category.id_comp]]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, uncurry_curry, hL₂]⟩
  have hLift : HasLiftingProperty (SSet.horn 2 (0 : Fin 3)).ι ((ihom A).map p) :=
    hfib _ (leftHornInclusions.intro (0 : Fin 3) (by decide))
  obtain ⟨F⟩ := (hLift.sq_hasLift hsq).exists_lift
  refine ⟨uncurry (stdSimplex.δ (0 : Fin 3) ≫ F.l), ?_, ?_, ?_⟩
  · rw [← uncurry_natural_right, Category.assoc, F.fac_right]
    have hds : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2) := by
      have h0 : (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) : ⦋1⦌ ⟶ ⦋1⦌) =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
        ext i; fin_cases i <;> rfl
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
        stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = _
      rw [← stdSimplex.map_comp, h0, stdSimplex.map_comp]
      exact congrArg (· ≫ stdSimplex.δ (0 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [show stdSimplex.δ (0 : Fin 3) ≫ base2 =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2) ≫ curry P from by
      dsimp only [base2]; rw [← Category.assoc, hds, Category.assoc]]
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry]
    have hδ0 : A ◁ (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        fst A Δ[0] ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, SSet.ι₁_fst, Category.comp_id, CartesianMonoidalCategory.whiskerLeft_fst]
      · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [← Category.assoc, hδ0, ← Category.assoc, ← Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_fst, Category.assoc]
  · have hpt : SSet.ι₀ =
        lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
          (A ◁ (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
    have hpt1 : SSet.ι₁ =
        lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
          (A ◁ (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [hpt, hpt1, Category.assoc, Category.assoc, ← uncurry_natural_left, ← Category.assoc]
    have hsim : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]; congr 1; ext i; fin_cases i; rfl
    rw [hsim, Category.assoc]
    have hf2 : stdSimplex.δ (2 : Fin 3) ≫ F.l = curry L₁ := by
      have hEq := congrArg (SSet.horn₂₀.ι₀₁ ≫ ·) F.fac_left
      rw [← Category.assoc, SSet.horn.ι_ι, SSet.horn₂₀.isPushout.inl_desc] at hEq; exact hEq
    rw [hf2, uncurry_natural_left, uncurry_curry]
  · have hpt1 : SSet.ι₁ =
        lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
          (A ◁ (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [hpt1, Category.assoc, Category.assoc, ← uncurry_natural_left, ← Category.assoc]
    have hsim : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      rfl
    rw [hsim, Category.assoc]
    have hf1 : stdSimplex.δ (1 : Fin 3) ≫ F.l = curry L₂ := by
      have hEq := congrArg (SSet.horn₂₀.ι₀₂ ≫ ·) F.fac_left
      rw [← Category.assoc, SSet.horn.ι_ι] at hEq
      exact hEq.trans (SSet.horn₂₀.isPushout.inr_desc _ _ _)
    rw [hf1, uncurry_natural_left, uncurry_curry]

private theorem diagramFatSectionToPointedSections_baseChange_homotopy
    {S₀ S : SSet.{u + 1}} (u : S₀ ⟶ S) (G : S ⟶ spaces.{u})
    (b : (Δ[0] : SSet.{u + 1}) ⟶ (ihom S).obj spaces.{u})
    (b₀ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom S₀).obj spaces.{u})
    (hb₀ : b ≫ curry ((u ▷ _) ≫ uncurry (𝟙 ((ihom S).obj spaces.{u}))) = b₀)
    (hun_b₀ : uncurry b₀ = (u ▷ Δ[0]) ≫ uncurry b) :
    let preU : (ihom S).obj spaces.{u} ⟶ (ihom S₀).obj spaces.{u} :=
      curry ((u ▷ _) ≫ uncurry (𝟙 ((ihom S).obj spaces.{u})))
    let vG : ((ihom S).obj spaces.{u}) _⦋0⦌ := functionSpaceVertexEquiv S spaces.{u} G
    let vG₀ : ((ihom S₀).obj spaces.{u}) _⦋0⦌ := functionSpaceVertexEquiv S₀ spaces.{u} (u ≫ G)
    let hvG₀ : preU.app (op ⦋0⦌) vG = vG₀ := by
      apply SSet.yonedaEquiv.symm.injective; apply uncurry_injective
      rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, uncurry_natural_left, uncurry_curry,
        ← Category.assoc]
      have h1 : (S₀ ◁ SSet.const (X := Δ[0]) vG) ≫ (u ▷ _) = (u ▷ Δ[0]) ≫ (S ◁ SSet.const vG) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [h1, Category.assoc, ← uncurry_natural_left, Category.comp_id]
      have hun1 : uncurry (SSet.const (X := Δ[0]) vG) = fst S Δ[0] ≫ G := by
        simpa only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
          uncurry_functionSpaceDiagramPoint G Δ[0]
      have hun2 : uncurry (SSet.const (X := Δ[0]) vG₀) = fst S₀ Δ[0] ≫ u ≫ G := by
        simpa only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
          uncurry_functionSpaceDiagramPoint (u ≫ G) Δ[0]
      rw [hun1, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc,
        SSet.yonedaEquiv_symm_zero, hun2]
    let jTop : classifiedFamilyTotal b₀ ⟶ classifiedFamilyTotal b :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (u ▷ Δ[0])) (by
        rw [pullback.condition, Category.assoc]
        exact congrArg (pullback.snd pointedSpacesProjection.{u} (uncurry b₀) ≫ ·) hun_b₀)
    let fatPost : diagramFatSections b G ⟶ diagramFatSections b₀ (u ≫ G) :=
      (sectionSpaceHomEquiv _ b₀ _).symm
        ⟨(fatOvercategoryHomEquiv (SSet.const vG₀) _).symm
          ⟨(fatOvercategoryHomEquiv (SSet.const vG) _
              (sectionSpaceHomEquiv _ b _ (𝟙 _)).val).val ≫ preU, by
            rw [← Category.assoc, (fatOvercategoryHomEquiv (SSet.const vG) _ _).property,
              SSet.const_comp]
            exact congrArg SSet.const hvG₀⟩, by
          rw [fatOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, ← Category.assoc,
            ← fatOvercategoryProjection_homEquiv, (sectionSpaceHomEquiv _ b _ (𝟙 _)).property,
            Category.assoc, hb₀]⟩
    Nonempty (SSet.Homotopy
      (diagramFatSectionToPointedSections b G ≫
        sectionSpaceRestriction jTop pointedSpacesProjection.{u} (classifiedFamilyBaseProj b ≫ G) ≫
        eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u}) (by
          dsimp only [jTop, classifiedFamilyBaseProj]
          rw [← Category.assoc, ← Category.assoc, pullback.lift_snd,
            Category.assoc (pullback.snd _ _), CartesianMonoidalCategory.whiskerRight_fst,
            Category.assoc, Category.assoc, ← Category.assoc (pullback.snd _ _)])))
      (fatPost ≫ diagramFatSectionToPointedSections b₀ (u ≫ G))) := by
  intro preU vG vG₀ hvG₀ jTop fatPost
  let G₀ := u ≫ G
  let hK := exists_diagramFatSectionPrismLift b G
  let hK₀ := exists_diagramFatSectionPrismLift b₀ G₀
  let L₁ : (classifiedFamilyTotal b₀ ⊗ diagramFatSections b G) ⊗ Δ[1] ⟶
      simplicialUndercategory onePointSpaceVertex.{u} :=
    ((jTop ▷ diagramFatSections b G) ▷ Δ[1]) ≫ hK.choose
  let L₂ : (classifiedFamilyTotal b₀ ⊗ diagramFatSections b G) ⊗ Δ[1] ⟶
      simplicialUndercategory onePointSpaceVertex.{u} :=
    ((classifiedFamilyTotal b₀ ◁ fatPost) ▷ Δ[1]) ≫ hK₀.choose
  have hPrism : ((jTop ▷ diagramFatSections b G) ▷ Δ[1]) ≫ diagramFatSectionPrism b G (𝟙 _) =
      ((classifiedFamilyTotal b₀ ◁ fatPost) ▷ Δ[1]) ≫ diagramFatSectionPrism b₀ G₀ (𝟙 _) := by
    rw [diagramFatSectionPrism_parameter, Category.comp_id]
    dsimp only [diagramFatSectionPrism]
    have htest : (fatPointSectionTests b₀ vG₀ _ fatPost).val =
        (fatPointSectionTests b vG _ (𝟙 _)).val ≫ preU := by
      change (fatOvercategoryHomEquiv (SSet.const vG₀) _
        ((sectionSpaceHomEquiv _ b₀ _ fatPost).val)).val = _
      dsimp only [fatPost]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    rw [htest]
    have hun_preU {Z : SSet.{u + 1}} (f : Z ⟶ (ihom S).obj spaces.{u}) :
        uncurry (f ≫ preU) = (u ▷ Z) ≫ uncurry f := by
      dsimp only [preU]
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
      have h1 : (S₀ ◁ f) ≫ (u ▷ _) = (u ▷ Z) ≫ (S ◁ f) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [h1, Category.assoc, ← uncurry_natural_left, Category.comp_id]
    conv_rhs =>
      rw [← Category.assoc (insertPoint _ ▷ Δ[1]), ← Category.assoc _ _ preU, hun_preU]
    simp only [← Category.assoc]
    refine congrArg (· ≫ uncurry ((insertPoint _ ▷ Δ[1] ≫ fatJoinCylinder _ _) ≫
      (fatPointSectionTests b vG _ (𝟙 _)).val)) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp [jTop]
    · apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [jTop]
      · simp
  have hL₁ : L₁ ≫ pointedSpacesProjection.{u} =
      ((classifiedFamilyTotal b₀ ◁ fatPost) ▷ Δ[1]) ≫ diagramFatSectionPrism b₀ G₀ (𝟙 _) := by
    dsimp only [L₁]; rw [Category.assoc, hK.choose_spec.2, hPrism]
  have hL₂ : L₂ ≫ pointedSpacesProjection.{u} =
      ((classifiedFamilyTotal b₀ ◁ fatPost) ▷ Δ[1]) ≫ diagramFatSectionPrism b₀ G₀ (𝟙 _) := by
    dsimp only [L₂]; rw [Category.assoc, hK₀.choose_spec.2]
  have hinit : SSet.ι₀ ≫ L₁ = SSet.ι₀ ≫ L₂ := by
    dsimp only [L₁, L₂]
    rw [SSet.ι₀_comp_assoc, hK.choose_spec.1, SSet.ι₀_comp_assoc, hK₀.choose_spec.1,
      CartesianMonoidalCategory.whiskerRight_fst_assoc,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc, pullback.lift_fst]
  obtain ⟨Hraw, hHraw_p, hHraw_0, hHraw_1⟩ :=
    leftFibration_homotopy_of_same_prism leftFibrations_pointedSpacesProjection.{u} hL₁ hL₂ hinit
  have hHraw_proj : Hraw ≫ pointedSpacesProjection.{u} =
      fst _ Δ[1] ≫ fst _ _ ≫ classifiedFamilyBaseProj b₀ ≫ G₀ := by
    rw [hHraw_p, SSet.ι₁_comp_assoc, diagramFatSectionPrism_one,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  let Hsec : diagramFatSections b G ⊗ Δ[1] ⟶
      sectionSpace pointedSpacesProjection.{u} (classifiedFamilyBaseProj b₀ ≫ G₀) :=
    (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj b₀ ≫ G₀) _).symm
      ⟨(α_ _ _ _).inv ≫ Hraw, by rw [Category.assoc, hHraw_proj]; simp⟩
  refine ⟨{
    h := Hsec
    h₀ := ?_
    h₁ := ?_
    rel := ((Subcomplex.isInitialBot (X := diagramFatSections b G)).isInitialObj
      (tensorRight (Δ[1] : SSet.{u + 1}))).hom_ext _ _ }⟩
  · apply (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj b₀ ≫ G₀) _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter]
    dsimp only [Hsec]; rw [Equiv.apply_symm_apply, ← Category.assoc]
    have h0 : (classifiedFamilyTotal b₀ ◁ SSet.ι₀) ≫
        (α_ (classifiedFamilyTotal b₀) (diagramFatSections b G) Δ[1]).inv = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp
    rw [h0, hHraw_0]; dsimp only [L₁]
    change _ = (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj b₀ ≫ G₀) _
      (diagramFatSectionToPointedSections b G ≫
        sectionSpaceRestriction jTop pointedSpacesProjection.{u} (classifiedFamilyBaseProj b ≫ G) ≫
        eqToHom _)).val
    have hBaseEq : jTop ≫ classifiedFamilyBaseProj b ≫ G = classifiedFamilyBaseProj b₀ ≫ G₀ := by
      dsimp only [jTop, classifiedFamilyBaseProj, G₀]
      rw [← Category.assoc, ← Category.assoc, pullback.lift_snd,
        Category.assoc (pullback.snd _ _), CartesianMonoidalCategory.whiskerRight_fst,
        Category.assoc, Category.assoc, ← Category.assoc (pullback.snd _ _)]
    rw [SSet.ι₁_comp_assoc, sectionSpaceHomEquiv_comp_parameter,
      sectionSpaceHomEquiv_eqToHom_local (hg := hBaseEq),
      ← Category.id_comp (sectionSpaceRestriction jTop _ _),
      sectionSpaceHomEquiv_comp_restriction]
    simp only [← Category.assoc]
    have hcomm : (classifiedFamilyTotal b₀ ◁ diagramFatSectionToPointedSections b G) ≫
        (jTop ▷ sectionSpace pointedSpacesProjection.{u} (classifiedFamilyBaseProj b ≫ G)) =
        (jTop ▷ diagramFatSections b G) ≫
        (classifiedFamilyTotal b ◁ diagramFatSectionToPointedSections b G) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hcomm, Category.assoc, Category.assoc]
    rw [← sectionSpaceHomEquiv_comp_parameter, Category.comp_id]
    dsimp only [diagramFatSectionToPointedSections]
    rw [Equiv.apply_symm_apply]
  · apply (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj b₀ ≫ G₀) _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter]
    dsimp only [Hsec]; rw [Equiv.apply_symm_apply, ← Category.assoc]
    have h1 : (classifiedFamilyTotal b₀ ◁ SSet.ι₁) ≫
        (α_ (classifiedFamilyTotal b₀) (diagramFatSections b G) Δ[1]).inv = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp
    rw [h1, hHraw_1]; dsimp only [L₂]
    change _ = (sectionSpaceHomEquiv pointedSpacesProjection.{u} (classifiedFamilyBaseProj b₀ ≫ G₀) _
      (fatPost ≫ diagramFatSectionToPointedSections b₀ G₀)).val
    rw [SSet.ι₁_comp_assoc, sectionSpaceHomEquiv_comp_parameter]
    dsimp only [diagramFatSectionToPointedSections]; rw [Equiv.apply_symm_apply]

private theorem isIso_rightMappingSpaceMap_of_iso_local {A B : SSet.{u}} (e : A ≅ B)
    (x y : A _⦋0⦌) :
    IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom x y) := by
  have hx : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x :=
    congrArg (fun k : A ⟶ A ↦ k.app (op ⦋0⦌) x) e.hom_inv_id
  have hy : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) y) = y :=
    congrArg (fun k : A ⟶ A ↦ k.app (op ⦋0⦌) y) e.hom_inv_id
  refine ⟨LeanFormalizations.Quasicategories.rightMappingSpaceMap e.inv
      (e.hom.app (op ⦋0⦌) x) (e.hom.app (op ⦋0⦌) y) ≫
      eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace hx hy), ?_, ?_⟩
  · rw [← Category.assoc, ← rightMappingSpaceMap_comp]
    have hcomp : ∀ {k : A ⟶ A} (hk : k = 𝟙 A),
        LeanFormalizations.Quasicategories.rightMappingSpaceMap k x y ≫
          eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace
            (congrArg (fun t ↦ t.app (op ⦋0⦌) x) hk) (congrArg (fun t ↦ t.app (op ⦋0⦌) y) hk)) =
          𝟙 _ := by
      rintro _ rfl; rw [rightMappingSpaceMap_id, eqToHom_refl, Category.comp_id]
    exact hcomp e.hom_inv_id
  · rw [Category.assoc]
    have hcomp : ∀ {u1 v1 : A _⦋0⦌} (hu : u1 = x) (hv : v1 = y),
        eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace hu hv) ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom x y =
        LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom u1 v1 ≫
          eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace
            (congrArg (e.hom.app (op ⦋0⦌)) hu) (congrArg (e.hom.app (op ⦋0⦌)) hv)) := by
      rintro _ _ rfl rfl; simp
    rw [hcomp hx hy, ← Category.assoc, ← rightMappingSpaceMap_comp]
    have hcomp2 : ∀ {k : B ⟶ B} (hk : k = 𝟙 B),
        LeanFormalizations.Quasicategories.rightMappingSpaceMap k (e.hom.app (op ⦋0⦌) x) (e.hom.app (op ⦋0⦌) y) ≫
          eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace
            (congrArg (fun t ↦ t.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x)) hk)
            (congrArg (fun t ↦ t.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) y)) hk)) =
          𝟙 _ := by
      rintro _ rfl; rw [rightMappingSpaceMap_id, eqToHom_refl, Category.comp_id]
    exact hcomp2 e.inv_hom_id

private theorem isIso_rightMappingSpaceMap_op_of_undercategoryFiberPost
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (preU : C ⟶ D) (vG vK : C _⦋0⦌) (vG₀ vK₀ : D _⦋0⦌)
    (hvG₀ : preU.app (op ⦋0⦌) vG = vG₀) (hvK₀ : preU.app (op ⦋0⦌) vK = vK₀)
    (hfib_geo :
      let b : (Δ[0] : SSet.{u}) ⟶ C := SSet.const vK
      let b₀ : (Δ[0] : SSet.{u}) ⟶ D := SSet.const vK₀
      have hb₀ : b ≫ preU = b₀ := by
        dsimp only [b, b₀]; rw [SSet.const_comp]; exact congrArg SSet.const hvK₀
      simplicialGeometricWeakEquivalences
        (pullback.lift
          (pullback.fst _ _ ≫
            (simplicialUndercategoryHomEquiv b₀ _).symm
              ⟨(simplicialUndercategoryHomEquiv b _ (𝟙 _)).val ≫ preU, by
                rw [← Category.assoc, (simplicialUndercategoryHomEquiv b _ (𝟙 _)).property, hb₀]⟩)
          (pullback.snd _ _)
          (by
            rw [Category.assoc, simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
            dsimp only
            rw [← Category.assoc (pullback.fst _ _), ← Category.assoc (pullback.fst _ _ ≫ simplicialJoinInr _ _),
              Category.assoc (pullback.fst _ _), ← simplicialUndercategoryProjection_homEquiv,
              Category.id_comp, pullback.condition, Category.assoc, SSet.const_comp]
            exact congrArg (pullback.snd _ _ ≫ ·) (congrArg SSet.const hvG₀)) :
          simplicialUndercategoryFiber b (SSet.const vG) ⟶
            simplicialUndercategoryFiber b₀ (SSet.const vG₀))) :
    IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (SSet.opFunctor.map preU) (SSet.opObjEquiv.symm vG) (SSet.opObjEquiv.symm vK))) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let b : (Δ[0] : SSet.{u}) ⟶ C := SSet.const vK
  let b₀ : (Δ[0] : SSet.{u}) ⟶ D := SSet.const vK₀
  have hb₀ : b ≫ preU = b₀ := by
    dsimp only [b, b₀]; rw [SSet.const_comp]; exact congrArg SSet.const hvK₀
  let fiberPost :
      simplicialUndercategoryFiber b (SSet.const vG) ⟶
        simplicialUndercategoryFiber b₀ (SSet.const vG₀) :=
    pullback.lift
      (pullback.fst _ _ ≫
        (simplicialUndercategoryHomEquiv b₀ _).symm
          ⟨(simplicialUndercategoryHomEquiv b _ (𝟙 _)).val ≫ preU, by
            rw [← Category.assoc, (simplicialUndercategoryHomEquiv b _ (𝟙 _)).property, hb₀]⟩)
      (pullback.snd _ _)
      (by
        rw [Category.assoc, simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
        dsimp only
        rw [← Category.assoc (pullback.fst _ _), ← Category.assoc (pullback.fst _ _ ≫ simplicialJoinInr _ _),
          Category.assoc (pullback.fst _ _), ← simplicialUndercategoryProjection_homEquiv,
          Category.id_comp, pullback.condition, Category.assoc, SSet.const_comp]
        exact congrArg (pullback.snd _ _ ≫ ·) (congrArg SSet.const hvG₀))
  let p0 : (Δ[0] : SSet.{u}).op ≅ Δ[0] := SSet.stdSimplex.opIso.{u} ⦋0⦌
  have hb₀_op : SSet.opFunctor.map (SSet.const (SSet.opObjEquiv.symm vK₀) : Δ[0] ⟶ D.op) ≫
      (SSet.opFunctorCompOpFunctorIso.app D).hom = p0.hom ≫ b₀ := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro a; rfl
  have hb_op : SSet.opFunctor.map (SSet.const (SSet.opObjEquiv.symm vK) : Δ[0] ⟶ C.op) ≫
      (SSet.opFunctorCompOpFunctorIso.app C).hom = p0.hom ≫ b := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro a; rfl
  let eDom : SSet.opFunctor.obj (rightMappingSpace
        (SSet.opObjEquiv.symm vG) (SSet.opObjEquiv.symm vK)) ≅
      simplicialUndercategoryFiber b (SSet.const vG) :=
    overcategoryFiberOpToUndercategoryFiber (SSet.const (SSet.opObjEquiv.symm vK)) b p0 vG hb_op
  let vG₀' : D.op _⦋0⦌ := (SSet.opFunctor.map preU).app (op ⦋0⦌) (SSet.opObjEquiv.symm vG)
  let vK₀' : D.op _⦋0⦌ := (SSet.opFunctor.map preU).app (op ⦋0⦌) (SSet.opObjEquiv.symm vK)
  have hvG₀' : vG₀' = SSet.opObjEquiv.symm vG₀ := congrArg SSet.opObjEquiv.symm hvG₀
  have hvK₀' : vK₀' = SSet.opObjEquiv.symm vK₀ := congrArg SSet.opObjEquiv.symm hvK₀
  let eCod : SSet.opFunctor.obj (rightMappingSpace vG₀' vK₀') ≅
      simplicialUndercategoryFiber b₀ (SSet.const vG₀) :=
    (SSet.opFunctor.mapIso (eqToIso (congrArg₂ rightMappingSpace hvG₀' hvK₀'))) ≪≫
      overcategoryFiberOpToUndercategoryFiber
        (SSet.const (SSet.opObjEquiv.symm vK₀)) b₀ p0 vG₀ hb₀_op
  have hOp_post : SSet.opFunctor.map (rightMappingSpaceMap (SSet.opFunctor.map preU)
        (SSet.opObjEquiv.symm vG) (SSet.opObjEquiv.symm vK)) ≫ eCod.hom =
      eDom.hom ≫ fiberPost := by
    have heCod_fst : eCod.hom ≫ pullback.fst (simplicialUndercategoryProjection b₀) _ =
        SSet.opFunctor.map (eqToHom (congrArg₂ rightMappingSpace hvG₀' hvK₀') ≫
            pullback.fst _ _) ≫
          (simplicialOvercategoryOpIso _).hom ≫
            (undercategoryReindexIso _ b₀ p0 (SSet.opFunctorCompOpFunctorIso.app D) hb₀_op).hom := by
      dsimp only [eCod, overcategoryFiberOpToUndercategoryFiber]
      rw [Iso.trans_hom, Category.assoc, opPullbackIso_hom_fst, Iso.trans_hom,
        SSet.opFunctor.map_comp_assoc]
      rfl
    have heDom_fst : eDom.hom ≫ pullback.fst (simplicialUndercategoryProjection b) _ =
        SSet.opFunctor.map (pullback.fst _ _) ≫
          (simplicialOvercategoryOpIso _).hom ≫
            (undercategoryReindexIso _ b p0 (SSet.opFunctorCompOpFunctorIso.app C) hb_op).hom := by
      dsimp only [eDom, overcategoryFiberOpToUndercategoryFiber]
      rw [opPullbackIso_hom_fst, Iso.trans_hom]
    apply pullback.hom_ext
    · rw [Category.assoc, heCod_fst, Category.assoc, pullback.lift_fst]
      apply (simplicialUndercategoryHomEquiv b₀ _).injective
      apply Subtype.ext
      rw [← SSet.opFunctor.map_comp_assoc, ← Category.assoc (SSet.opFunctor.map _),
        undercategoryReindexIso_hom_homEquiv,
        ← Category.assoc eDom.hom, heDom_fst]
      conv_rhs =>
        rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
      dsimp only
      conv_rhs =>
        rw [← Category.assoc, ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id,
          ← Category.assoc (SSet.opFunctor.map _), undercategoryReindexIso_hom_homEquiv]
      have hLHS := simplicialOvercategoryOpIso_homEquiv
        (SSet.const (SSet.opObjEquiv.symm vK₀) : (Δ[0] : SSet.{u}) ⟶ D.op)
        (rightMappingSpaceMap (SSet.opFunctor.map preU)
            (SSet.opObjEquiv.symm vG) (SSet.opObjEquiv.symm vK) ≫
          eqToHom (congrArg₂ rightMappingSpace hvG₀' hvK₀') ≫
          pullback.fst
            (simplicialOvercategoryProjection (SSet.const (SSet.opObjEquiv.symm vK₀) : Δ[0] ⟶ D.op))
            (SSet.const (SSet.opObjEquiv.symm vG₀) : Δ[0] ⟶ D.op))
      have hRHS := simplicialOvercategoryOpIso_homEquiv
        (SSet.const (SSet.opObjEquiv.symm vK) : (Δ[0] : SSet.{u}) ⟶ C.op)
        (pullback.fst
          (simplicialOvercategoryProjection (SSet.const (SSet.opObjEquiv.symm vK) : Δ[0] ⟶ C.op))
          (SSet.const (SSet.opObjEquiv.symm vG) : Δ[0] ⟶ C.op))
      rw [hLHS, hRHS]
      have hprobe : (simplicialOvercategoryHomEquiv
          (SSet.const (SSet.opObjEquiv.symm vK₀) : Δ[0] ⟶ D.op) _
          (rightMappingSpaceMap (SSet.opFunctor.map preU)
              (SSet.opObjEquiv.symm vG) (SSet.opObjEquiv.symm vK) ≫
            eqToHom (congrArg₂ rightMappingSpace hvG₀' hvK₀') ≫
            pullback.fst
              (simplicialOvercategoryProjection (SSet.const (SSet.opObjEquiv.symm vK₀) : Δ[0] ⟶ D.op))
              (SSet.const (SSet.opObjEquiv.symm vG₀) : Δ[0] ⟶ D.op))).val =
          (simplicialOvercategoryHomEquiv (SSet.const (SSet.opObjEquiv.symm vK) : Δ[0] ⟶ C.op) _
            (pullback.fst
              (simplicialOvercategoryProjection (SSet.const (SSet.opObjEquiv.symm vK) : Δ[0] ⟶ C.op))
              (SSet.const (SSet.opObjEquiv.symm vG) : Δ[0] ⟶ C.op))).val ≫
            SSet.opFunctor.map preU := by
        have hEq := rightMappingSpaceMap_homEquiv
          (SSet.opFunctor.map preU) (SSet.opObjEquiv.symm vG) (SSet.opObjEquiv.symm vK) (𝟙 _)
        rw [Category.id_comp] at hEq
        have htr : ∀ {a₁ a₂ b₁ b₂ : D.op _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
            (k : rightMappingSpace (SSet.opObjEquiv.symm vG) (SSet.opObjEquiv.symm vK) ⟶
              rightMappingSpace a₁ b₁),
            (simplicialOvercategoryHomEquiv (SSet.const b₂ : Δ[0] ⟶ D.op) _
              (k ≫ eqToHom (congrArg₂ rightMappingSpace ha hb) ≫
                pullback.fst (simplicialOvercategoryProjection (SSet.const b₂ : Δ[0] ⟶ D.op))
                  (SSet.const a₂ : Δ[0] ⟶ D.op))).val =
            (simplicialOvercategoryHomEquiv (SSet.const b₁ : Δ[0] ⟶ D.op) _
              (k ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const b₁ : Δ[0] ⟶ D.op))
                (SSet.const a₁ : Δ[0] ⟶ D.op))).val := by
          rintro _ _ _ _ rfl rfl k; simp
        exact (htr hvG₀' hvK₀' _).trans hEq
      rw [hprobe, SSet.opFunctor.map_comp, Category.assoc, Category.assoc, opOpIso_hom_nat preU]
      simp only [← Category.assoc]
    · dsimp only [eDom, eCod, overcategoryFiberOpToUndercategoryFiber]
      rw [Iso.trans_hom, Category.assoc, Category.assoc, opPullbackIso_hom_snd, Category.assoc,
        pullback.lift_snd, opPullbackIso_hom_snd, Functor.mapIso_hom,
        ← SSet.opFunctor.map_comp_assoc, ← SSet.opFunctor.map_comp_assoc]
      congr 1
      exact congrArg SSet.opFunctor.map (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hOp_eq : SSet.opFunctor.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (SSet.opFunctor.map preU) (SSet.opObjEquiv.symm vG) (SSet.opObjEquiv.symm vK)) ≫
        SSet.opFunctor.map ((rightMappingSpaceIso vG₀' vK₀').inv) ≫ eCod.hom =
      SSet.opFunctor.map ((rightMappingSpaceIso (SSet.opObjEquiv.symm vG)
          (SSet.opObjEquiv.symm vK)).inv) ≫ eDom.hom ≫ fiberPost := by
    have hNat := rightMappingSpaceIso_naturality (SSet.opFunctor.map preU)
      (SSet.opObjEquiv.symm vG) (SSet.opObjEquiv.symm vK)
    have hNat' : LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map preU)
          (SSet.opObjEquiv.symm vG) (SSet.opObjEquiv.symm vK) ≫
          (rightMappingSpaceIso vG₀' vK₀').inv =
        (rightMappingSpaceIso (SSet.opObjEquiv.symm vG) (SSet.opObjEquiv.symm vK)).inv ≫
          rightMappingSpaceMap (SSet.opFunctor.map preU)
            (SSet.opObjEquiv.symm vG) (SSet.opObjEquiv.symm vK) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact ((Iso.inv_comp_eq _).2 hNat).symm
    rw [← Category.assoc, ← SSet.opFunctor.map_comp, hNat', SSet.opFunctor.map_comp,
      Category.assoc, hOp_post]
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
  apply (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).1
  have hgeo_R : simplicialGeometricWeakEquivalences.{u}
      (SSet.opFunctor.map ((rightMappingSpaceIso (SSet.opObjEquiv.symm vG)
          (SSet.opObjEquiv.symm vK)).inv) ≫ eDom.hom ≫ fiberPost) := by
    rw [← Category.assoc]
    exact simplicialGeometricWeakEquivalences.{u}.comp_mem _ _
      (MorphismProperty.of_isIso _ _)
      (show simplicialGeometricWeakEquivalences.{u} fiberPost from hfib_geo)
  rw [← hOp_eq] at hgeo_R
  exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
    (SSet.opFunctor.map ((rightMappingSpaceIso vG₀' vK₀').inv) ≫ eCod.hom)).1
    (by simpa [Category.assoc] using hgeo_R)

private theorem isIso_rightMappingSpaceMap_op_precomp_of_fatPost
    {S₀ S : SSet.{u + 1}} (u : S₀ ⟶ S) (K : spaces.{u} _⦋0⦌) (G : S ⟶ spaces.{u})
    (hfatPost_geo :
      let preU : (ihom S).obj spaces.{u} ⟶ (ihom S₀).obj spaces.{u} :=
        curry ((u ▷ _) ≫ uncurry (𝟙 ((ihom S).obj spaces.{u})))
      let vK := functionSpaceVertexEquiv S spaces.{u} (SSet.const K)
      let vG := functionSpaceVertexEquiv S spaces.{u} G
      let vG₀ := functionSpaceVertexEquiv S₀ spaces.{u} (u ≫ G)
      let b : (Δ[0] : SSet.{u + 1}) ⟶ (ihom S).obj spaces.{u} := SSet.const vK
      let b₀ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom S₀).obj spaces.{u} :=
        SSet.const (functionSpaceVertexEquiv S₀ spaces.{u} (SSet.const K))
      ∀ (_hvK₀ : preU.app (op ⦋0⦌) vK = functionSpaceVertexEquiv S₀ spaces.{u} (SSet.const K))
        (hvG₀ : preU.app (op ⦋0⦌) vG = vG₀)
        (hb₀ : b ≫ preU = b₀),
      simplicialGeometricWeakEquivalences
        ((sectionSpaceHomEquiv _ b₀ _).symm
          ⟨(fatOvercategoryHomEquiv (SSet.const vG₀) _).symm
            ⟨(fatOvercategoryHomEquiv (SSet.const vG) _
                (sectionSpaceHomEquiv _ b _ (𝟙 _)).val).val ≫ preU, by
              rw [← Category.assoc, (fatOvercategoryHomEquiv (SSet.const vG) _ _).property,
                SSet.const_comp]
              exact congrArg SSet.const hvG₀⟩, by
            rw [fatOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, ← Category.assoc,
              ← fatOvercategoryProjection_homEquiv, (sectionSpaceHomEquiv _ b _ (𝟙 _)).property,
              Category.assoc, hb₀]⟩ :
          diagramFatSections b G ⟶ diagramFatSections b₀ (u ≫ G))) :
    let preU : (ihom S).obj spaces.{u} ⟶ (ihom S₀).obj spaces.{u} :=
      curry ((u ▷ _) ≫ uncurry (𝟙 ((ihom S).obj spaces.{u})))
    IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (SSet.opFunctor.map preU)
        (SSet.opObjEquiv.symm (functionSpaceVertexEquiv S spaces.{u} G))
        (SSet.opObjEquiv.symm (functionSpaceVertexEquiv S spaces.{u} (SSet.const K))))) := by
  intro preU
  let : ((ihom S).obj spaces.{u}).Quasicategory := inferInstance
  let : ((ihom S₀).obj spaces.{u}).Quasicategory := inferInstance
  let : ((ihom S).obj spaces.{u}).op.Quasicategory := quasicategory_op
  let : ((ihom S₀).obj spaces.{u}).op.Quasicategory := quasicategory_op
  let vK : ((ihom S).obj spaces.{u}) _⦋0⦌ := functionSpaceVertexEquiv S spaces.{u} (SSet.const K)
  let vG : ((ihom S).obj spaces.{u}) _⦋0⦌ := functionSpaceVertexEquiv S spaces.{u} G
  let G₀ : S₀ ⟶ spaces.{u} := u ≫ G
  let vK₀ : ((ihom S₀).obj spaces.{u}) _⦋0⦌ := preU.app (op ⦋0⦌) vK
  let vG₀ : ((ihom S₀).obj spaces.{u}) _⦋0⦌ := preU.app (op ⦋0⦌) vG
  have hvK₀ : vK₀ = functionSpaceVertexEquiv S₀ spaces.{u} (SSet.const K) := by
    apply SSet.yonedaEquiv.symm.injective; apply uncurry_injective
    rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, uncurry_natural_left, uncurry_curry,
      ← Category.assoc]
    have h1 : (S₀ ◁ SSet.const (X := Δ[0]) vK) ≫ (u ▷ _) = (u ▷ Δ[0]) ≫ (S ◁ SSet.const vK) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h1, Category.assoc, ← uncurry_natural_left, Category.comp_id]
    have hun1 : uncurry (SSet.const (X := Δ[0]) vK) = SSet.const K := by
      simpa only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
        uncurry_functionSpaceDiagramPoint (SSet.const (X := S) K) Δ[0]
    have hun2 : uncurry (SSet.const (X := Δ[0]) (functionSpaceVertexEquiv S₀ spaces.{u} (SSet.const K))) =
        SSet.const K := by
      simpa only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
        uncurry_functionSpaceDiagramPoint (SSet.const (X := S₀) K) Δ[0]
    rw [hun1, SSet.comp_const, SSet.yonedaEquiv_symm_zero, hun2]
  have hvG₀ : vG₀ = functionSpaceVertexEquiv S₀ spaces.{u} G₀ := by
    apply SSet.yonedaEquiv.symm.injective; apply uncurry_injective
    rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, uncurry_natural_left, uncurry_curry,
      ← Category.assoc]
    have h1 : (S₀ ◁ SSet.const (X := Δ[0]) vG) ≫ (u ▷ _) = (u ▷ Δ[0]) ≫ (S ◁ SSet.const vG) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h1, Category.assoc, ← uncurry_natural_left, Category.comp_id]
    have hun1 : uncurry (SSet.const (X := Δ[0]) vG) = fst S Δ[0] ≫ G := by
      simpa only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
        uncurry_functionSpaceDiagramPoint G Δ[0]
    have hun2 : uncurry (SSet.const (X := Δ[0]) (functionSpaceVertexEquiv S₀ spaces.{u} G₀)) =
        fst S₀ Δ[0] ≫ G₀ := by
      simpa only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
        uncurry_functionSpaceDiagramPoint G₀ Δ[0]
    rw [hun1, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc,
      SSet.yonedaEquiv_symm_zero, hun2]
  let b : (Δ[0] : SSet.{u + 1}) ⟶ (ihom S).obj spaces.{u} := SSet.const vK
  let b₀ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom S₀).obj spaces.{u} :=
    SSet.const (functionSpaceVertexEquiv S₀ spaces.{u} (SSet.const K))
  have hb₀ : b ≫ preU = b₀ := by
    dsimp only [b, b₀]; rw [SSet.const_comp]; exact congrArg SSet.const hvK₀
  let fatPost : diagramFatSections b G ⟶ diagramFatSections b₀ G₀ :=
    (sectionSpaceHomEquiv _ b₀ _).symm
      ⟨(fatOvercategoryHomEquiv (SSet.const (functionSpaceVertexEquiv S₀ spaces.{u} G₀)) _).symm
        ⟨(fatOvercategoryHomEquiv (SSet.const vG) _
            (sectionSpaceHomEquiv _ b _ (𝟙 _)).val).val ≫ preU, by
          rw [← Category.assoc, (fatOvercategoryHomEquiv (SSet.const vG) _ _).property,
            SSet.const_comp]
          exact congrArg SSet.const hvG₀⟩, by
        rw [fatOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, ← Category.assoc,
          ← fatOvercategoryProjection_homEquiv, (sectionSpaceHomEquiv _ b _ (𝟙 _)).property,
          Category.assoc, hb₀]⟩
  have hfatPost_geo' : simplicialGeometricWeakEquivalences fatPost :=
    hfatPost_geo hvK₀ hvG₀ hb₀
  let fiberPost :
      simplicialUndercategoryFiber b (SSet.const vG) ⟶
        simplicialUndercategoryFiber b₀ (SSet.const (functionSpaceVertexEquiv S₀ spaces.{u} G₀)) :=
    pullback.lift
      (pullback.fst _ _ ≫
        (simplicialUndercategoryHomEquiv b₀ _).symm
          ⟨(simplicialUndercategoryHomEquiv b _ (𝟙 _)).val ≫ preU, by
            rw [← Category.assoc, (simplicialUndercategoryHomEquiv b _ (𝟙 _)).property, hb₀]⟩)
      (pullback.snd _ _)
      (by
        rw [Category.assoc, simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
        dsimp only
        rw [← Category.assoc (pullback.fst _ _), ← Category.assoc (pullback.fst _ _ ≫ simplicialJoinInr _ _),
          Category.assoc (pullback.fst _ _), ← simplicialUndercategoryProjection_homEquiv,
          Category.id_comp, pullback.condition, Category.assoc, SSet.const_comp]
        exact congrArg (pullback.snd _ _ ≫ ·) (congrArg SSet.const hvG₀))
  have hCone_nat : fiberPost ≫ coneFiberToFatPointSections b₀ (functionSpaceVertexEquiv S₀ spaces.{u} G₀) =
      coneFiberToFatPointSections b vG ≫ fatPost := by
    let T := simplicialUndercategoryFiber b (SSet.const vG)
    apply (fatSectionCylinderTests b₀ (functionSpaceVertexEquiv S₀ spaces.{u} G₀) T).injective
    apply Subtype.ext
    rw [coneFiberToFatPointSections_cylinder]
    have hL : thinConeProbe b₀ (functionSpaceVertexEquiv S₀ spaces.{u} G₀) fiberPost =
        thinConeProbe b vG (𝟙 T) ≫ preU := by
      dsimp only [thinConeProbe, fiberPost]
      rw [pullback.lift_fst, simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
      dsimp only
      rw [← Category.assoc, ← simplicialUndercategoryHomEquiv_naturality,
        Category.comp_id, Category.id_comp]
    rw [hL]
    have hR : (fatSectionCylinderTests b₀ (functionSpaceVertexEquiv S₀ spaces.{u} G₀) T
        (coneFiberToFatPointSections b vG ≫ fatPost)).val =
        (fatSectionCylinderTests b vG T (coneFiberToFatPointSections b vG)).val ≫ preU := by
      change (insertPoint (Δ[0] ⊗ T) ▷ Δ[1]) ≫ fatJoinCylinder (Δ[0] ⊗ T) Δ[0] ≫
        (fatOvercategoryHomEquiv _ _
          ((sectionSpaceHomEquiv _ b₀ T (coneFiberToFatPointSections b vG ≫ fatPost)).val)).val = _
      rw [sectionSpaceHomEquiv_comp_parameter]
      dsimp only [fatPost]
      rw [Equiv.apply_symm_apply, fatOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
      dsimp only
      rw [← Category.assoc (fatJoin.map _ _), ← fatOvercategoryHomEquiv_naturality,
        ← sectionSpaceHomEquiv_comp_parameter, Category.comp_id, ← Category.assoc, ← Category.assoc]
      rfl
    rw [hR, ← Category.assoc]
    exact congrArg (· ≫ preU) (by
      simpa only [Category.id_comp] using (coneFiberToFatPointSections_cylinder b vG (𝟙 T)).symm)
  have hfib_geo : simplicialGeometricWeakEquivalences fiberPost := by
    have h1 := simplicialGeometricWeakEquivalences_of_homotopyInverse
      (coneFiberToFatPointSections_inverse b vG)
    have h2 := simplicialGeometricWeakEquivalences_of_homotopyInverse
      (coneFiberToFatPointSections_inverse b₀ (functionSpaceVertexEquiv S₀ spaces.{u} G₀))
    have h3 : simplicialGeometricWeakEquivalences
        (fiberPost ≫ coneFiberToFatPointSections b₀ (functionSpaceVertexEquiv S₀ spaces.{u} G₀)) := by
      rw [hCone_nat]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _ h1 hfatPost_geo'
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _ h2 h3
  exact isIso_rightMappingSpaceMap_op_of_undercategoryFiberPost preU vG vK
    (functionSpaceVertexEquiv S₀ spaces.{u} G₀)
    (functionSpaceVertexEquiv S₀ spaces.{u} (SSet.const K))
    hvG₀ hvK₀ hfib_geo

private theorem leftAnodyneExtensions_constantFamilyLift
    {S₀ S : SSet.{u + 1}} (u : S₀ ⟶ S) (hu_la : leftAnodyneExtensions u) (K : spaces.{u} _⦋0⦌) :
    let b : (Δ[0] : SSet.{u + 1}) ⟶ (ihom S).obj spaces.{u} :=
      SSet.const (functionSpaceVertexEquiv S spaces.{u} (SSet.const K))
    let b₀ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom S₀).obj spaces.{u} :=
      SSet.const (functionSpaceVertexEquiv S₀ spaces.{u} (SSet.const K))
    ∀ (hun_b₀ : uncurry b₀ = (u ▷ Δ[0]) ≫ uncurry b),
    leftAnodyneExtensions (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (u ▷ Δ[0])) (by
      rw [pullback.condition, Category.assoc]
      exact congrArg (pullback.snd pointedSpacesProjection.{u} (uncurry b₀) ≫ ·) hun_b₀) :
      classifiedFamilyTotal b₀ ⟶ classifiedFamilyTotal b) := by
  intro b b₀ hun_b₀
  let EK := pullback pointedSpacesProjection.{u} (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  let jTop : classifiedFamilyTotal b₀ ⟶ classifiedFamilyTotal b :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (u ▷ Δ[0])) (by
      rw [pullback.condition, Category.assoc]
      exact congrArg (pullback.snd pointedSpacesProjection.{u} (uncurry b₀) ≫ ·) hun_b₀)
  have hun_b : uncurry b = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const K := by
    have hun1 : uncurry b = SSet.const K := by
      simpa only [b, functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
        uncurry_functionSpaceDiagramPoint (SSet.const (X := S) K) Δ[0]
    rw [hun1, SSet.comp_const]
  have hun_b₀' : uncurry b₀ = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const K := by
    have hun2 : uncurry b₀ = SSet.const K := by
      simpa only [b₀, functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
        uncurry_functionSpaceDiagramPoint (SSet.const (X := S₀) K) Δ[0]
    rw [hun2, SSet.comp_const]
  let isoB : classifiedFamilyTotal b ≅ EK ⊗ S :=
    { hom := lift
        (pullback.lift (pullback.fst _ _) (stdSimplex.isTerminalObj₀.from _) (by
          rw [pullback.condition]
          exact (congrArg (pullback.snd pointedSpacesProjection.{u} (uncurry b) ≫ ·) hun_b).trans
            (by rw [← Category.assoc, SSet.comp_const, SSet.comp_const])))
        (classifiedFamilyBaseProj b)
      inv := pullback.lift (fst EK S ≫ pullback.fst _ _)
        (lift (snd EK S) (stdSimplex.isTerminalObj₀.from _)) (by
          rw [Category.assoc, pullback.condition, hun_b, ← Category.assoc, SSet.comp_const,
            SSet.comp_const, SSet.comp_const])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply CartesianMonoidalCategory.hom_ext
          · simp [classifiedFamilyBaseProj]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · apply pullback.hom_ext
          · simp
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp [classifiedFamilyBaseProj] }
  let isoB₀ : classifiedFamilyTotal b₀ ≅ EK ⊗ S₀ :=
    { hom := lift
        (pullback.lift (pullback.fst _ _) (stdSimplex.isTerminalObj₀.from _) (by
          rw [pullback.condition]
          exact (congrArg (pullback.snd pointedSpacesProjection.{u} (uncurry b₀) ≫ ·) hun_b₀').trans
            (by rw [← Category.assoc, SSet.comp_const, SSet.comp_const])))
        (classifiedFamilyBaseProj b₀)
      inv := pullback.lift (fst EK S₀ ≫ pullback.fst _ _)
        (lift (snd EK S₀) (stdSimplex.isTerminalObj₀.from _)) (by
          rw [Category.assoc, pullback.condition, hun_b₀', ← Category.assoc, SSet.comp_const,
            SSet.comp_const, SSet.comp_const])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply CartesianMonoidalCategory.hom_ext
          · simp [classifiedFamilyBaseProj]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · apply pullback.hom_ext
          · simp
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp [classifiedFamilyBaseProj] }
  have hfac : jTop = isoB₀.hom ≫ (EK ◁ u) ≫ isoB.inv := by
    apply pullback.hom_ext
    · simp [jTop, isoB, isoB₀]
    · apply CartesianMonoidalCategory.hom_ext
      · simp [jTop, isoB, isoB₀, classifiedFamilyBaseProj]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hEK_u : leftAnodyneExtensions (EK ◁ u) := leftAnodyneExtensions_whiskerLeft_any hu_la
  change leftAnodyneExtensions jTop
  rw [hfac]
  have : IsIso isoB₀.hom := isoB₀.isIso_hom
  have : IsIso isoB.inv := isoB.isIso_inv
  intro X Y p hp
  have : HasLiftingProperty (EK ◁ u) p := hEK_u p hp
  infer_instance

private theorem isIso_rightMappingSpaceMap_op_evalAtTop_of_preU
    {P : Type u} [PartialOrder P] [OrderTop P]
    (K : spaces.{u} _⦋0⦌)
    (G : (SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op ⟶ spaces.{u})
    (hPreU :
      let S := UL.obj (nerve P).op
      let S₀ := UL.obj (nerve PUnit.{u + 1}).op
      let u : S₀ ⟶ S := stdSimplex.isTerminalObj₀.from S₀ ≫ SSet.const (posetOpTopVertex P)
      let preU : (ihom S).obj spaces.{u} ⟶ (ihom S₀).obj spaces.{u} :=
        curry ((u ▷ _) ≫ uncurry (𝟙 ((ihom S).obj spaces.{u})))
      IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (SSet.opFunctor.map preU)
          (SSet.opObjEquiv.symm (functionSpaceVertexEquiv S spaces.{u} G))
          (SSet.opObjEquiv.symm (functionSpaceVertexEquiv S spaces.{u} (SSet.const K)))))) :
    IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (SSet.opFunctor.map (evalAtVertex (posetOpTopVertex P) spaces.{u}))
        (SSet.opObjEquiv.symm (functionSpaceVertexEquiv _ spaces.{u} G))
        (SSet.opObjEquiv.symm (functionSpaceVertexEquiv _ spaces.{u} (SSet.const K))))) := by
  let S := UL.obj (nerve P).op
  let S₀ := UL.obj (nerve PUnit.{u + 1}).op
  let topV := posetOpTopVertex P
  let ev := evalAtVertex topV spaces.{u}
  let vK : ((ihom S).obj spaces.{u}) _⦋0⦌ := functionSpaceVertexEquiv S spaces.{u} (SSet.const K)
  let vG : ((ihom S).obj spaces.{u}) _⦋0⦌ := functionSpaceVertexEquiv S spaces.{u} G
  let e0 : S₀ ≅ (Δ[0] : SSet.{u + 1}) :=
    { hom := stdSimplex.isTerminalObj₀.from S₀
      inv := SSet.const (ULift.up (SSet.opObjEquiv.symm (nerveEquiv.symm PUnit.unit)))
      hom_inv_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨x⟩
        apply ULift.ext; apply SSet.opObjEquiv.injective
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have : IsIso e0.hom := e0.isIso_hom
  let u : S₀ ⟶ S := e0.hom ≫ SSet.const topV
  let preU : (ihom S).obj spaces.{u} ⟶ (ihom S₀).obj spaces.{u} :=
    curry ((u ▷ _) ≫ uncurry (𝟙 ((ihom S).obj spaces.{u})))
  let pt0 : S₀ _⦋0⦌ := e0.inv.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))
  let ev0 : (ihom S₀).obj spaces.{u} ≅ spaces.{u} :=
    { hom := evalAtVertex pt0 spaces.{u}
      inv := curry (snd S₀ spaces.{u})
      hom_inv_id := by
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry]
        change (S₀ ◁ evalAtVertex pt0 spaces.{u}) ≫ snd S₀ spaces.{u} =
          uncurry (𝟙 ((ihom S₀).obj spaces.{u}))
        rw [CartesianMonoidalCategory.whiskerLeft_snd,
          show evalAtVertex pt0 spaces.{u} = lift (SSet.const pt0) (𝟙 _) ≫ uncurry (𝟙 _) from by
            simpa only [Category.id_comp] using comp_evalAtVertex pt0 (𝟙 ((ihom S₀).obj spaces.{u})),
          ← Category.assoc]
        have hlift : snd S₀ ((ihom S₀).obj spaces.{u}) ≫
            lift (SSet.const pt0) (𝟙 ((ihom S₀).obj spaces.{u})) =
            𝟙 (S₀ ⊗ (ihom S₀).obj spaces.{u}) := by
          apply CartesianMonoidalCategory.hom_ext
          · apply (cancel_mono e0.hom).1
            exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp
        rw [hlift, Category.id_comp]
      inv_hom_id := by
        rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd] }
  have : IsIso ev0.hom := ev0.isIso_hom
  have : IsIso ev0.inv := ev0.isIso_inv
  have hev_fac : ev = preU ≫ ev0.hom := by
    apply (cancel_mono ev0.inv).1
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
    change (S₀ ◁ ev) ≫ snd S₀ spaces.{u} =
      (u ▷ (ihom S).obj spaces.{u}) ≫ uncurry (𝟙 ((ihom S).obj spaces.{u}))
    rw [CartesianMonoidalCategory.whiskerLeft_snd,
      show ev = lift (SSet.const topV) (𝟙 _) ≫ uncurry (𝟙 _) from by
        simpa only [Category.id_comp] using comp_evalAtVertex topV (𝟙 ((ihom S).obj spaces.{u})),
      ← Category.assoc]
    congr 1
  have hcast : ∀ {f g : ((ihom S).obj spaces.{u}).op ⟶ spaces.{u}.op}, f = g →
      IsIso (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        f (SSet.opObjEquiv.symm vG) (SSet.opObjEquiv.symm vK))) →
      IsIso (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        g (SSet.opObjEquiv.symm vG) (SSet.opObjEquiv.symm vK))) := by
    rintro f _ rfl h; exact h
  apply hcast (congrArg SSet.opFunctor.map hev_fac.symm)
  rw [SSet.opFunctor.map_comp, rightMappingSpaceMap_comp, Functor.map_comp]
  have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap
      (SSet.opFunctor.map ev0.hom)
      ((SSet.opFunctor.map preU).app (op ⦋0⦌) (SSet.opObjEquiv.symm vG))
      ((SSet.opFunctor.map preU).app (op ⦋0⦌) (SSet.opObjEquiv.symm vK))) :=
    isIso_rightMappingSpaceMap_of_iso_local (SSet.opFunctor.mapIso ev0) _ _
  infer_instance

private theorem simplicialGeometricWeakEquivalences_poset_evalAtTop_fatPost
    {P : Type u} [PartialOrder P] [OrderTop P]
    (K : spaces.{u} _⦋0⦌)
    (G : (SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op ⟶ spaces.{u}) :
    let S := UL.obj (nerve P).op
    let S₀ := UL.obj (nerve PUnit.{u + 1}).op
    let u : S₀ ⟶ S := stdSimplex.isTerminalObj₀.from S₀ ≫ SSet.const (posetOpTopVertex P)
    let preU : (ihom S).obj spaces.{u} ⟶ (ihom S₀).obj spaces.{u} :=
      curry ((u ▷ _) ≫ uncurry (𝟙 ((ihom S).obj spaces.{u})))
    let vK := functionSpaceVertexEquiv S spaces.{u} (SSet.const K)
    let vG := functionSpaceVertexEquiv S spaces.{u} G
    let vG₀ := functionSpaceVertexEquiv S₀ spaces.{u} (u ≫ G)
    let b : (Δ[0] : SSet.{u + 1}) ⟶ (ihom S).obj spaces.{u} := SSet.const vK
    let b₀ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom S₀).obj spaces.{u} :=
      SSet.const (functionSpaceVertexEquiv S₀ spaces.{u} (SSet.const K))
    ∀ (_hvK₀ : preU.app (op ⦋0⦌) vK = functionSpaceVertexEquiv S₀ spaces.{u} (SSet.const K))
      (hvG₀ : preU.app (op ⦋0⦌) vG = vG₀)
      (hb₀ : b ≫ preU = b₀),
    simplicialGeometricWeakEquivalences
      ((sectionSpaceHomEquiv _ b₀ _).symm
        ⟨(fatOvercategoryHomEquiv (SSet.const vG₀) _).symm
          ⟨(fatOvercategoryHomEquiv (SSet.const vG) _
              (sectionSpaceHomEquiv _ b _ (𝟙 _)).val).val ≫ preU, by
            rw [← Category.assoc, (fatOvercategoryHomEquiv (SSet.const vG) _ _).property,
              SSet.const_comp]
            exact congrArg SSet.const hvG₀⟩, by
          rw [fatOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, ← Category.assoc,
            ← fatOvercategoryProjection_homEquiv, (sectionSpaceHomEquiv _ b _ (𝟙 _)).property,
            Category.assoc, hb₀]⟩ :
        diagramFatSections b G ⟶ diagramFatSections b₀ (u ≫ G)) := by
  intro S S₀ u preU vK vG vG₀ b b₀ _hvK₀ hvG₀ hb₀
  let e0 : S₀ ≅ (Δ[0] : SSet.{u + 1}) :=
    { hom := stdSimplex.isTerminalObj₀.from S₀
      inv := SSet.const (ULift.up (SSet.opObjEquiv.symm (nerveEquiv.symm PUnit.unit)))
      hom_inv_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨x⟩
        apply ULift.ext; apply SSet.opObjEquiv.injective
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have : IsIso e0.hom := e0.isIso_hom
  have hun_b₀ : uncurry b₀ = (u ▷ Δ[0]) ≫ uncurry b := by
    have hun1 : uncurry b = SSet.const K := by
      simpa only [b, functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
        uncurry_functionSpaceDiagramPoint (SSet.const (X := S) K) Δ[0]
    have hun2 : uncurry b₀ = SSet.const K := by
      simpa only [b₀, functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
        uncurry_functionSpaceDiagramPoint (SSet.const (X := S₀) K) Δ[0]
    rw [hun1, hun2, SSet.comp_const]
  let G₀ : S₀ ⟶ spaces.{u} := u ≫ G
  let jTop : classifiedFamilyTotal b₀ ⟶ classifiedFamilyTotal b :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (u ▷ Δ[0])) (by
      rw [pullback.condition, Category.assoc]
      exact congrArg (pullback.snd pointedSpacesProjection.{u} (uncurry b₀) ≫ ·) hun_b₀)
  have hjTop_base : jTop ≫ classifiedFamilyBaseProj b = classifiedFamilyBaseProj b₀ ≫ u := by
    dsimp only [jTop, classifiedFamilyBaseProj]
    rw [← Category.assoc, pullback.lift_snd, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      ← Category.assoc]
  have hu_la : leftAnodyneExtensions u := by
    change leftAnodyneExtensions (e0.hom ≫ SSet.const (posetOpTopVertex P))
    have htop := leftAnodyneExtensions_const_posetOpTopVertex P
    intro X Y p hp
    have : HasLiftingProperty (SSet.const (posetOpTopVertex P) : (Δ[0] : SSet.{u + 1}) ⟶ S) p :=
      htop p hp
    infer_instance
  have hjTop_la : leftAnodyneExtensions jTop :=
    leftAnodyneExtensions_constantFamilyLift u hu_la K hun_b₀
  have hjTop_cov : covariantHEquivalences S
      (Over.homMk jTop hjTop_base :
        Over.mk (classifiedFamilyBaseProj b₀ ≫ u) ⟶ Over.mk (classifiedFamilyBaseProj b)) :=
    covariantHEquivalences_of_isLeftAnodyne _ ((isLeftAnodyne_iff_leftAnodyneExtensions jTop).2 hjTop_la)
  have hR_weq : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction jTop pointedSpacesProjection.{u} (classifiedFamilyBaseProj b ≫ G) ≫
        eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u})
          (by rw [← Category.assoc, hjTop_base, Category.assoc]))) :=
    simplicialGeometricWeakEquivalences_sectionSpaceRestriction_pointed_of_covariantHEquivalences
      (Over.homMk jTop hjTop_base :
        Over.mk (classifiedFamilyBaseProj b₀ ≫ u) ⟶ Over.mk (classifiedFamilyBaseProj b))
      hjTop_cov G
  obtain ⟨Hnat⟩ := diagramFatSectionToPointedSections_baseChange_homotopy u G b b₀ hb₀ hun_b₀
  have hL_cmp := simplicialGeometricWeakEquivalences_diagramFatSectionToPointedSections_poset b G
  have hR_cmp := simplicialGeometricWeakEquivalences_diagramFatSectionToPointedSections_poset b₀ G₀
  have hComp := (simplicialGeometricWeakEquivalences_iff_of_homotopy Hnat).1
    (simplicialGeometricWeakEquivalences.comp_mem _ _ hL_cmp hR_weq)
  exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hR_cmp hComp

/-- For any small poset `P` with top element `⊤`, any space `K : spaces.{u} _⦋0⦌`, and any
presheaf `G : ULift (nerve P).op ⟶ spaces.{u}`, evaluation at `⊤` induces an isomorphism in
`toKanHomotopyCategory` on opposite right mapping spaces from `G` to the constant diagram `K`. -/
theorem isIso_rightMappingSpaceMap_op_evalAtTop_const
    {P : Type u} [PartialOrder P] [OrderTop P]
    (K : spaces.{u} _⦋0⦌)
    (G : (SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op ⟶ spaces.{u}) :
    IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (SSet.opFunctor.map (evalAtVertex (posetOpTopVertex P) spaces.{u}))
        (SSet.opObjEquiv.symm (functionSpaceVertexEquiv _ spaces.{u} G))
        (SSet.opObjEquiv.symm (functionSpaceVertexEquiv _ spaces.{u} (SSet.const K))))) :=
  isIso_rightMappingSpaceMap_op_evalAtTop_of_preU K G
    (isIso_rightMappingSpaceMap_op_precomp_of_fatPost
      (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (posetOpTopVertex P)) K G
      (simplicialGeometricWeakEquivalences_poset_evalAtTop_fatPost K G))

end ConstantDiagramEvalAtTop

end

end HigherToposTheory
