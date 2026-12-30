module

public import HigherToposTheory.Chapter3.OrdinaryNerveAttachmentComparison
public import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
import all HigherToposTheory.Chapter1.HomotopyPushout

public section

open CategoryTheory Limits SSet HomotopicalAlgebra

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- If discrete enrichment sends the attaching leg to a Bergner
cofibration, the ordinary nerve compares the literal pushout with the
homotopy pushout. No strict ordinary augmentation is needed. -/
theorem ordinaryNerveAttachment_weakEquivalence_of_bergnerCofibration {A B C D : Cat.{u, u}}
    {f : A ⟶ B} {g : A ⟶ C} {r : B ⟶ D} {s : C ⟶ D} (h : IsPushout f g r s)
    [Mono (nerveFunctor.{u, u}.map f)]
    (hf : weakSaturation.{u} JoyalBergner.bergnerGenerators (discreteSimplicialMap f)) :
    let := joyalModelCategory.{u}
    weakEquivalences SSet.{u}
      (pushout.desc (f := nerveFunctor.{u, u}.map f) (g := nerveFunctor.{u, u}.map g)
        (nerveFunctor.{u, u}.map r) (nerveFunctor.{u, u}.map s)
        (by rw [← nerveFunctor.{u, u}.map_comp, ← nerveFunctor.{u, u}.map_comp, h.w])) := by
  obtain ⟨M, hProper, hC, hW, _⟩ := JoyalBergner.exists_bergnerModelCategory_quillenEquivalence.{u}
  let := M
  let := joyalModelCategory.{u}
  let := coherentRealizationAdjunction.{u}.isLeftAdjoint
  let E := discreteSimplicialEnrichment.{u}
  let N := nerveFunctor.{u, u}
  let R := N ⋙ coherentRealization.{u}
  let a (X : Cat.{u, u}) : R.obj X ⟶ E.obj X := coherentRealizationOrdinaryAugmentation X
  have nat {X Y : Cat.{u, u}} (k : X ⟶ Y) : R.map k ≫ a Y = a X ≫ E.map k :=
    coherentRealizationOrdinaryAugmentation_naturality k.toFunctor
  have ha (X : Cat.{u, u}) : WeakEquivalence (a X) := by
    apply (weakEquivalence_iff _).2
    rw [hW]
    exact coherentRealizationOrdinaryAugmentation_weakEquivalence X
  let t : pushout (N.map f) (N.map g) ⟶ N.obj D := pushout.desc (N.map r) (N.map s)
    (by rw [← N.map_comp, ← N.map_comp, h.w])
  change weakEquivalences SSet.{u} t
  let src := (IsPushout.map coherentRealization.{u} (IsPushout.of_hasPushout (N.map f) (N.map g))).flip
  let dst := (IsPushout.map E h).flip
  have hRf : Cofibration (coherentRealization.map (N.map f)) := by
    apply (cofibration_iff _).2
    rw [← trivialFibrations_llp, JoyalBergner.trivialFibrations_eq_generating_rlp hC]
    exact JoyalBergner.realization_llp_of_mono (N.map f)
  have hEf : Cofibration (E.map f) := by
    apply (cofibration_iff _).2
    rw [hC]
    exact hf
  let S := CofibrantSpanResolution.ofSpan (R.map g) (R.map f)
  let T : CofibrantSpanResolution (E.map g) (E.map f) :=
    { apex := S.apex
      left := S.left
      right := S.right
      i := S.i
      j := S.j
      π := S.π ≫ a A
      π₀ := S.π₀ ≫ a C
      π₁ := S.π₁ ≫ a B
      i_π₀ := by rw [← Category.assoc, S.i_π₀, Category.assoc, nat, Category.assoc]
      j_π₁ := by rw [← Category.assoc, S.j_π₁, Category.assoc, nat, Category.assoc]
      cofibrant_apex := S.cofibrant_apex
      cofibration_i := S.cofibration_i
      cofibration_j := S.cofibration_j
      weakEquivalence_π := by
        have := S.weakEquivalence_π
        have := ha A
        infer_instance
      weakEquivalence_π₀ := by
        have := S.weakEquivalence_π₀
        have := ha C
        infer_instance
      weakEquivalence_π₁ := by
        have := S.weakEquivalence_π₁
        have := ha B
        infer_instance }
  let q := coherentRealization.map t ≫ a D
  have hs : WeakEquivalence (S.comparison src.toCommSq) := by
    have H := isHomotopyPushout_of_isPushout src (Or.inr hProper)
    unfold IsHomotopyPushout at H
    exact H S
  have ht : WeakEquivalence (T.comparison dst.toCommSq) := by
    have H := isHomotopyPushout_of_isPushout dst (Or.inr hProper)
    unfold IsHomotopyPushout at H
    exact H T
  have hw : S.comparison src.toCommSq ≫ q = T.comparison dst.toCommSq := by
    apply pushout.hom_ext
    · rw [CofibrantSpanResolution.inl_comparison_assoc]
      change _ = pushout.inl T.i T.j ≫ T.comparison dst.toCommSq
      rw [CofibrantSpanResolution.inl_comparison]
      change S.π₀ ≫ coherentRealization.map (pushout.inr _ _) ≫ coherentRealization.map t ≫ a D =
        (S.π₀ ≫ a C) ≫ E.map s
      rw [← Category.assoc _ (coherentRealization.map t), ← coherentRealization.map_comp,
        pushout.inr_desc]
      change S.π₀ ≫ R.map s ≫ a D = (S.π₀ ≫ a C) ≫ E.map s
      rw [nat s, Category.assoc]
    · rw [CofibrantSpanResolution.inr_comparison_assoc]
      change _ = pushout.inr T.i T.j ≫ T.comparison dst.toCommSq
      rw [CofibrantSpanResolution.inr_comparison]
      change S.π₁ ≫ coherentRealization.map (pushout.inl _ _) ≫ coherentRealization.map t ≫ a D =
        (S.π₁ ≫ a B) ≫ E.map r
      rw [← Category.assoc _ (coherentRealization.map t), ← coherentRealization.map_comp,
        pushout.inl_desc]
      change S.π₁ ≫ R.map r ≫ a D = (S.π₁ ≫ a B) ≫ E.map r
      rw [nat r, Category.assoc]
  have hq : WeakEquivalence q := weakEquivalence_of_precomp_of_fac hw
  apply (JoyalBergner.realization_weakEquivalence_iff t).1
  exact JoyalBergner.bergnerWeakEquivalences.of_postcomp _ _
    (coherentRealizationOrdinaryAugmentation_weakEquivalence D) (by
      have hq' := (weakEquivalence_iff q).1 hq
      rwa [hW] at hq')

end

end HigherToposTheory
