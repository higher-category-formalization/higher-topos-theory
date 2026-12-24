module

import HigherToposTheory.Chapter1.CoendQuillenBifunctor
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type

/-!
# A moving coend pushout-product

At the terminal object of the walking order, the map of representables from
the initial to the terminal object evaluates to the inclusion of the empty
set into a singleton. The free map in the other variable comes from the
inclusion of a singleton into a two-element set. The original coend
pushout-product compares with the pushout-product of these two maps.
-/

open CategoryTheory Limits MonoidalCategory Opposite HomotopicalAlgebra
open HigherToposTheory

namespace CoendQuillenBifunctorExample

private abbrev J := Fin 2
private abbrev Sets := Type
private abbrev T : Sets ⥤ Sets ⥤ Sets := tensoringLeft Sets

local instance : ModelCategory Sets := trivialModelStructure Sets
local instance (K : Type) [SmallCategory K] : ModelCategory (K ⥤ Sets) :=
  trivialModelStructure _

private theorem tensorQuillen : IsLeftQuillenBifunctor T := by
  refine ⟨?_, ?_, ?_⟩
  · intro X
    have := (ihom.adjunction X).isLeftAdjoint
    infer_instance
  · intro Y
    change PreservesColimitsOfSize.{0, 0} (tensorRight Y)
    have := (ihom.adjunction Y).isLeftAdjoint
    have := Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight Y)
    infer_instance
  · intro X X' Y Y' f g p _ _
    refine ⟨⟨trivial⟩, ?_⟩
    rintro (hf | hg)
    · have : IsIso f := (weakEquivalence_iff f).mp hf
      have : IsIso ((T.map f).app Y) := NatIso.isIso_app_of_isIso (T.map f) Y
      have := p.isPushout.isIso_inr_of_isIso
      refine ⟨trivial, (isIso_comp_left_iff p.inr p.ι).1 ?_⟩
      rw [p.inr_ι]
      infer_instance
    · have : IsIso g := (weakEquivalence_iff g).mp hg
      have : IsIso ((T.obj X).map g) := inferInstance
      have := p.isPushout.isIso_inl_of_isIso
      refine ⟨trivial, (isIso_comp_left_iff p.inl p.ι).1 ?_⟩
      rw [p.inl_ι]
      infer_instance

private theorem projective_fibrations :
    fibrations (J ⥤ Sets) = projectiveFibrations J Sets := by
  ext F G f
  exact ⟨fun _ _ ↦ trivial, fun _ ↦ trivial⟩

private theorem pointwise_weak (K : Type) [SmallCategory K] :
    weakEquivalences (K ⥤ Sets) = diagramWeakEquivalences K Sets := by
  ext F G f
  exact NatTrans.isIso_iff_isIso_app f

private theorem injective_cofibrations :
    cofibrations (Jᵒᵖ ⥤ Sets) = injectiveCofibrations Jᵒᵖ Sets := by
  ext F G f
  exact ⟨fun _ _ ↦ trivial, fun _ ↦ trivial⟩

private def oneToTwo : Fin 1 ⟶ Fin 2 := TypeCat.ofHom (fun _ ↦ 0)

private def changeWeight :
    yoneda.obj (0 : J) ⟶ yoneda.obj (1 : J) :=
  yoneda.map (homOfLE (by decide : (0 : J) ≤ 1))

private theorem changeWeight_not_iso : ¬ IsIso changeWeight := by
  intro _
  have := NatIso.isIso_app_of_isIso changeWeight (op (1 : J))
  have h : (1 : J) ⟶ (0 : J) := (inv (changeWeight.app (op (1 : J)))) (𝟙 _)
  exact (by decide : ¬ (1 : J) ≤ 0) (leOfHom h)

private noncomputable abbrev freeMap :=
  (evaluationLeftAdjoint Sets (1 : J)).map oneToTwo

private noncomputable abbrev coendPushoutProduct :=
  (Functor.PushoutObjObj.ofHasPushout (diagramCoend T) freeMap changeWeight).ι

private theorem coendQuillen : IsLeftQuillenBifunctor (diagramCoend (J := J) T) :=
  diagramCoend_isLeftQuillenBifunctor T tensorQuillen projective_fibrations
    (pointwise_weak J) injective_cofibrations (pointwise_weak Jᵒᵖ)

example :
    ¬ IsIso changeWeight ∧ Cofibration coendPushoutProduct ∧
      Nonempty (Arrow.mk
        (Functor.PushoutObjObj.ofHasPushout T oneToTwo (changeWeight.app (op (1 : J)))).ι ≅
          Arrow.mk coendPushoutProduct) := by
  exact ⟨changeWeight_not_iso, (coendQuillen.2.2 freeMap changeWeight
    (Functor.PushoutObjObj.ofHasPushout (diagramCoend T) freeMap changeWeight)
      ⟨trivial⟩ ⟨trivial⟩).1,
    ⟨freeCoendPushoutProductIso T tensorQuillen.2.1
      (1 : J) oneToTwo changeWeight⟩⟩

private def swapTwo : Fin 2 ⟶ Fin 2 := TypeCat.ofHom (Equiv.swap 0 1)

private noncomputable abbrev freeSwap :=
  (evaluationLeftAdjoint Sets (1 : J)).map swapTwo

example :
    IsIso (Functor.PushoutObjObj.ofHasPushout (diagramCoend T) freeSwap changeWeight).ι ∧
      IsIso (Functor.PushoutObjObj.ofHasPushout (diagramCoend T) freeMap
        (𝟙 (yoneda.obj (0 : J)))).ι := by
  have : IsIso swapTwo :=
    (CategoryTheory.isIso_iff_bijective swapTwo).2 (Equiv.swap 0 1).bijective
  let p := Functor.PushoutObjObj.ofHasPushout (diagramCoend T) freeSwap changeWeight
  let q := Functor.PushoutObjObj.ofHasPushout (diagramCoend T) freeMap
    (𝟙 (yoneda.obj (0 : J)))
  exact ⟨((coendQuillen.2.2 freeSwap changeWeight p ⟨trivial⟩ ⟨trivial⟩).2
      (.inl ((weakEquivalence_iff _).mpr (inferInstanceAs (IsIso freeSwap))))).2,
    ((coendQuillen.2.2 freeMap (𝟙 _) q ⟨trivial⟩ ⟨trivial⟩).2
      (.inr ((weakEquivalence_iff _).mpr (inferInstanceAs (IsIso (𝟙 (yoneda.obj (0 : J)))))))).2⟩

-- Use an independently presented pushout to check the arbitrary-square API.
private noncomputable def liftedPushout :
    (diagramCoend T).PushoutObjObj freeSwap changeWeight := by
  let p := Functor.PushoutObjObj.ofHasPushout (diagramCoend T) freeSwap changeWeight
  let e : p.pt ≅ ULift.{0} p.pt := Equiv.ulift.symm.toIso
  exact
    { pt := ULift.{0} p.pt
      inl := p.inl ≫ e.hom
      inr := p.inr ≫ e.hom
      isPushout := p.isPushout.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
        (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
        (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
        (by simp only [Iso.refl_hom, Category.id_comp])
        (by simp only [Iso.refl_hom, Category.id_comp])
      ι := e.inv ≫ p.ι
      inl_ι := by rw [Category.assoc, Iso.hom_inv_id_assoc, p.inl_ι]
      inr_ι := by rw [Category.assoc, Iso.hom_inv_id_assoc, p.inr_ι] }

example : IsIso liftedPushout.ι ∧
    liftedPushout.inr ≫ liftedPushout.ι =
      ((diagramCoend T).map freeSwap).app (yoneda.obj (1 : J)) := by
  have : IsIso swapTwo :=
    (CategoryTheory.isIso_iff_bijective swapTwo).2 (Equiv.swap 0 1).bijective
  have h := (coendQuillen.2.2 freeSwap changeWeight liftedPushout ⟨trivial⟩ ⟨trivial⟩).2
    (.inl ((weakEquivalence_iff _).mpr (inferInstanceAs (IsIso freeSwap))))
  exact ⟨h.2, liftedPushout.inr_ι⟩

end CoendQuillenBifunctorExample
