module

public import HigherToposTheory.Chapter3.OrdinaryNerveAttachmentHomotopy
public import HigherToposTheory.Chapter1.HomotopyPushout
import all HigherToposTheory.Chapter1.HomotopyPushout

public section

open CategoryTheory Limits SSet HomotopicalAlgebra

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The nerve of the original pushout is a Joyal homotopy pushout
when the discrete enrichment of one attaching leg is a Bergner
cofibration. The other three augmentation maps are the original ones. -/
theorem ordinaryNerve_isHomotopyPushout_of_bergnerCofibration {A B C D : Cat.{u, u}}
    {f : A ⟶ B} {g : A ⟶ C} {r : B ⟶ D} {s : C ⟶ D} (h : IsPushout f g r s)
    (hg : weakSaturation.{u} JoyalBergner.bergnerGenerators (discreteSimplicialMap g)) :
    let := joyalModelCategory.{u}
    IsHomotopyPushout (nerveFunctor.{u, u}.map_commSq h.toCommSq) := by
  obtain ⟨M, hProper, hC, hW, _⟩ := JoyalBergner.exists_bergnerModelCategory_quillenEquivalence.{u}
  let := M
  let := joyalModelCategory.{u}
  let L := coherentRealization.{u}
  let := coherentRealizationAdjunction.{u}.isLeftAdjoint
  let E := discreteSimplicialEnrichment.{u}
  let N := nerveFunctor.{u, u}
  let R := N ⋙ L
  let a (X : Cat.{u, u}) : R.obj X ⟶ E.obj X := coherentRealizationOrdinaryAugmentation X
  have nat {X Y : Cat.{u, u}} (k : X ⟶ Y) : R.map k ≫ a Y = a X ≫ E.map k :=
    coherentRealizationOrdinaryAugmentation_naturality k.toFunctor
  have ha (X : Cat.{u, u}) : WeakEquivalence (a X) := by
    apply (weakEquivalence_iff _).2
    rw [hW]
    exact coherentRealizationOrdinaryAugmentation_weakEquivalence X
  have Lcof {X Y : SSet.{u}} (i : X ⟶ Y) [Cofibration i] : Cofibration (L.map i) := by
    apply (cofibration_iff _).2
    rw [← trivialFibrations_llp, JoyalBergner.trivialFibrations_eq_generating_rlp hC]
    have hi := mem_cofibrations i
    rw [joyalModelCategory_classes.{u}.1] at hi
    let : Mono i := hi
    exact JoyalBergner.realization_llp_of_mono i
  have Lwe {X Y : SSet.{u}} (i : X ⟶ Y) [WeakEquivalence i] : WeakEquivalence (L.map i) := by
    apply (weakEquivalence_iff _).2
    rw [hW]
    exact (JoyalBergner.realization_weakEquivalence_iff i).2 (mem_weakEquivalences i)
  change IsHomotopyPushout (N.map_commSq h.toCommSq)
  unfold IsHomotopyPushout
  intro S
  let T : CofibrantSpanResolution (E.map f) (E.map g) :=
    { apex := L.obj S.apex
      left := L.obj S.left
      right := L.obj S.right
      i := L.map S.i
      j := L.map S.j
      π := L.map S.π ≫ a A
      π₀ := L.map S.π₀ ≫ a B
      π₁ := L.map S.π₁ ≫ a C
      i_π₀ := by
        rw [← Category.assoc, ← L.map_comp, S.i_π₀, L.map_comp, Category.assoc]
        change L.map S.π ≫ R.map f ≫ a B = _
        rw [nat f, Category.assoc]
      j_π₁ := by
        rw [← Category.assoc, ← L.map_comp, S.j_π₁, L.map_comp, Category.assoc]
        change L.map S.π ≫ R.map g ≫ a C = _
        rw [nat g, Category.assoc]
      cofibrant_apex := by
        have := S.cofibrant_apex
        exact (isCofibrant_iff_of_isInitial (L.map (initial.to S.apex))
          (initialIsInitial.isInitialObj L)).2 (Lcof _)
      cofibration_i := by have := S.cofibration_i; exact Lcof _
      cofibration_j := by have := S.cofibration_j; exact Lcof _
      weakEquivalence_π := by
        have := S.weakEquivalence_π
        let := Lwe S.π
        let := ha A
        infer_instance
      weakEquivalence_π₀ := by
        have := S.weakEquivalence_π₀
        let := Lwe S.π₀
        let := ha B
        infer_instance
      weakEquivalence_π₁ := by
        have := S.weakEquivalence_π₁
        let := Lwe S.π₁
        let := ha C
        infer_instance }
  let dst := IsPushout.map E h
  let : Cofibration (E.map g) := (cofibration_iff _).2 (hC.symm ▸ hg)
  have ht : WeakEquivalence (T.comparison dst.toCommSq) := by
    have H := isHomotopyPushout_of_isPushout dst (Or.inr hProper)
    unfold IsHomotopyPushout at H
    exact H T
  let src := IsPushout.map L (IsPushout.of_hasPushout S.i S.j)
  let e := src.isoPushout
  let p := S.comparison (N.map_commSq h.toCommSq)
  let q := L.map p ≫ a D
  have hw : e.inv ≫ q = T.comparison dst.toCommSq := by
    apply pushout.hom_ext
    · change pushout.inl (L.map S.i) (L.map S.j) ≫ e.inv ≫ q =
        pushout.inl T.i T.j ≫ T.comparison dst.toCommSq
      rw [CofibrantSpanResolution.inl_comparison, ← Category.assoc, src.inl_isoPushout_inv]
      change L.map (pushout.inl S.i S.j) ≫ L.map p ≫ a D = _
      rw [← Category.assoc, ← L.map_comp, CofibrantSpanResolution.inl_comparison, L.map_comp, Category.assoc]
      change L.map S.π₀ ≫ R.map r ≫ a D = (L.map S.π₀ ≫ a B) ≫ E.map r
      rw [nat r, Category.assoc]
    · change pushout.inr (L.map S.i) (L.map S.j) ≫ e.inv ≫ q =
        pushout.inr T.i T.j ≫ T.comparison dst.toCommSq
      rw [CofibrantSpanResolution.inr_comparison, ← Category.assoc, src.inr_isoPushout_inv]
      change L.map (pushout.inr S.i S.j) ≫ L.map p ≫ a D = _
      rw [← Category.assoc, ← L.map_comp, CofibrantSpanResolution.inr_comparison, L.map_comp, Category.assoc]
      change L.map S.π₁ ≫ R.map s ≫ a D = (L.map S.π₁ ≫ a C) ≫ E.map s
      rw [nat s, Category.assoc]
  have hq : WeakEquivalence q := weakEquivalence_of_precomp_of_fac hw
  have := ha D
  have hw' : WeakEquivalence (L.map p) := weakEquivalence_of_postcomp_of_fac (rfl : L.map p ≫ a D = q)
  apply (weakEquivalence_iff _).2
  apply (JoyalBergner.realization_weakEquivalence_iff p).1
  exact hW ▸ (weakEquivalence_iff _).1 hw'

end

end HigherToposTheory
