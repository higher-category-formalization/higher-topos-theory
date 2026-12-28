module

public import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementLimits
public import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelExcellence
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-! # Products of cofibrations in a shared-core enlargement -/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel.SharedSmallCore

universe w v u u'

variable {C : Type u} {D : Type u'} [Category.{w} C] [Category.{max w v} D]
  [IsLocallyPresentable.{w} C] [HasColimitsOfSize.{max w v, max w v} D]
  {F : C ⥤ D} (h : SharedSmallCore F)
  [ModelCategory C] (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : h.rank ≤ κ)
  (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
  (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
  (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ)
  (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C)

set_option backward.isDefEq.respectTransparency false in
include h in
/-- Original-small products of original-image cofibrations are cofibrations
in the generated enlargement whenever the source class has those products. -/
theorem imageModelStructure_pi_map_cofibration {K : Type w}
    (hProd : (cofibrations C).IsStableUnderProductsOfShape K)
    {X Y : K → C} [HasProduct X] [HasProduct Y]
    [HasProduct (fun k ↦ F.obj (X k))] [HasProduct (fun k ↦ F.obj (Y k))]
    (f : ∀ k, X k ⟶ Y k) (hf : ∀ k, cofibrations C (f k)) :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    cofibrations D (Limits.Pi.map (fun k ↦ F.map (f k))) := by
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  let hFK : PreservesLimitsOfShape (Discrete K) F := h.preservesLimitsOfSize.preservesLimitsOfShape
  let : PreservesLimit (Discrete.functor X) F := hFK.preservesLimit
  let : PreservesLimit (Discrete.functor Y) F := hFK.preservesLimit
  let := hProd
  have hc : cofibrations C (Limits.Pi.map f) :=
    (cofibrations C).limMap (Discrete.natTrans (F := Discrete.functor X) (G := Discrete.functor Y)
      (fun k ↦ f k.as)) (fun k ↦ hf k.as)
  have hFc := ((h.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ
    (Limits.Pi.map f)).2.1).2 hc
  let e : CategoryTheory.Arrow.mk (F.map (Limits.Pi.map f)) ≅
      CategoryTheory.Arrow.mk (Limits.Pi.map (fun k ↦ F.map (f k))) :=
    CategoryTheory.Arrow.isoMk (PreservesProduct.iso F X) (PreservesProduct.iso F Y) (by
      apply Limits.Pi.hom_ext
      intro k
      change ((PreservesProduct.iso F X).hom ≫
          Limits.Pi.map (fun j ↦ F.map (f j))) ≫ Limits.Pi.π _ k =
        (F.map (Limits.Pi.map f) ≫ (PreservesProduct.iso F Y).hom) ≫ Limits.Pi.π _ k
      simp only [Category.assoc, PreservesProduct.iso_hom]
      rw [Limits.Pi.map_π, piComparison_comp_π_assoc, piComparison_comp_π,
        ← F.map_comp (Limits.Pi.π X k) (f k),
        ← F.map_comp (Limits.Pi.map f) (Limits.Pi.π Y k), Limits.Pi.map_π])
  exact ((cofibrations D).arrow_mk_iso_iff e).1 hFc

include h in
/-- If the generators are monic and target monomorphisms form a weakly
saturated class of cofibrations, the actual generated cofibrations are exactly
the monomorphisms. This criterion involves the enlarged weak saturation. -/
theorem imageModelStructure_cofibrations_eq_monomorphisms
    [IsWeaklySaturated.{max w v} (monomorphisms D)]
    (hGMono : G true ≤ monomorphisms C)
    (hMono :
      letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
      monomorphisms D ≤ cofibrations D) :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    cofibrations D = monomorphisms D := by
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  let : PreservesLimitsOfSize.{w, w} F := h.preservesLimitsOfSize
  let := preservesSmallestLimits_of_preservesLimits F
  have hImageMono : imageGenerators F (G true) ≤ monomorphisms D := by
    rintro _ _ _ ⟨a⟩
    let : Mono a.val.hom := hGMono _ a.prop
    exact F.map_mono _
  apply le_antisymm _ hMono
  rw [(h.imageModelStructure_generators κ hκ G hG hleft hright hI hJ).2.2.1]
  exact weakSaturation_le hImageMono

include h in
/-- In the monomorphism-cofibration case, the generated model has products
of cofibrations at the full enlarged universe, including for families whose
index cannot be shrunk to the original universe. -/
theorem imageModelStructure_cofibrations_isStableUnderProducts_of_monomorphisms
    [IsWeaklySaturated.{max w v} (monomorphisms D)]
    (hGMono : G true ≤ monomorphisms C)
    (hMono :
      letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
      monomorphisms D ≤ cofibrations D) (K : Type (max w v)) :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    (cofibrations D).IsStableUnderProductsOfShape K := by
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  rw [h.imageModelStructure_cofibrations_eq_monomorphisms κ hκ G hG hleft hright hI hJ
    hGMono hMono]
  apply IsStableUnderProductsOfShape.mk (monomorphisms D) K
  intro X Y _ _ f hf
  let (k : K) : Mono (f k) := hf k
  exact inferInstanceAs (Mono (Limits.Pi.map f))

set_option backward.isDefEq.respectTransparency false in
include h in
/-- If every source arrow is a cofibration, the same holds in the actual
generated enlargement. The old initial inclusions and folds test surjectivity
and injectivity on maps from the image strong generator. -/
theorem imageModelStructure_cofibrations_eq_top
    (hAll : cofibrations C = ⊤) :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    cofibrations D = ⊤ := by
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  let : HasColimitsOfSize.{w, w} C := inferInstance
  let hC0 : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink.{0, 0, w, w} C
  let : PreservesColimitsOfSize.{w, w} F := h.preservesColimits
  let hF0 := preservesSmallestColimits_of_preservesColimits F
  have himage {X Y : C} (f : X ⟶ Y) : cofibrations D (F.map f) :=
    (h.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ f).2.1.2
      (by rw [hAll]; trivial)
  have hIso : trivialFibrations D ≤ isomorphisms D := by
    intro A B p hp
    have hr : (cofibrations D).rlp p := by
      rw [cofibrations_rlp]
      exact hp
    have hbij (X : C) : Function.Bijective (fun f : F.obj X ⟶ A ↦ f ≫ p) := by
      constructor
      · intro f g hfg
        let : HasBinaryCoproduct X X := (hC0.has_colimits_of_shape _).has_colimit _
        let : PreservesColimit (pair X X) F := hF0.preservesColimitsOfShape.preservesColimit
        let fold : X ⨿ X ⟶ X := coprod.desc (𝟙 X) (𝟙 X)
        let hc := isColimitOfHasBinaryCoproductOfPreservesColimit F X X
        let z := BinaryCofan.IsColimit.desc hc f g
        have hf : F.map (coprod.inl : X ⟶ X ⨿ X) ≫ z = f :=
          BinaryCofan.IsColimit.inl_desc hc _ _
        have hg : F.map (coprod.inr : X ⟶ X ⨿ X) ≫ z = g :=
          BinaryCofan.IsColimit.inr_desc hc _ _
        have hi₁ : F.map (coprod.inl : X ⟶ X ⨿ X) ≫ F.map fold = 𝟙 _ := by
          rw [← F.map_comp]
          change F.map (coprod.inl ≫ coprod.desc (𝟙 X) (𝟙 X)) = 𝟙 _
          rw [coprod.inl_desc, F.map_id]
        have hi₂ : F.map (coprod.inr : X ⟶ X ⨿ X) ≫ F.map fold = 𝟙 _ := by
          rw [← F.map_comp]
          change F.map (coprod.inr ≫ coprod.desc (𝟙 X) (𝟙 X)) = 𝟙 _
          rw [coprod.inr_desc, F.map_id]
        have sq : CommSq z (F.map fold) p (f ≫ p) := ⟨by
          apply BinaryCofan.IsColimit.hom_ext hc
          · change F.map coprod.inl ≫ (z ≫ p) = F.map coprod.inl ≫ (F.map fold ≫ f ≫ p)
            rw [← Category.assoc, hf, reassoc_of% hi₁]
          · change F.map coprod.inr ≫ (z ≫ p) = F.map coprod.inr ≫ (F.map fold ≫ f ≫ p)
            rw [← Category.assoc, hg, reassoc_of% hi₂]
            exact hfg.symm⟩
        obtain ⟨l⟩ := ((hr (F.map fold) (himage fold)).sq_hasLift sq).exists_lift
        have hleft := congrArg (fun t ↦ F.map (coprod.inl : X ⟶ X ⨿ X) ≫ t) l.fac_left
        have hright := congrArg (fun t ↦ F.map (coprod.inr : X ⟶ X ⨿ X) ≫ t) l.fac_left
        simp only [reassoc_of% hi₁, hf] at hleft
        simp only [reassoc_of% hi₂, hg] at hright
        exact hleft.symm.trans hright
      · intro f
        let : HasInitial C := hC0.has_colimits_of_shape _
        let : PreservesColimit (Functor.empty.{0} C) F :=
          hF0.preservesColimitsOfShape.preservesColimit
        let a : ⊥_ C ⟶ X := initial.to X
        let hi := isColimitOfHasInitialOfPreservesColimit F
        have sq : CommSq (hi.to A) (F.map a) p f := ⟨hi.hom_ext _ _⟩
        obtain ⟨l⟩ := ((hr (F.map a) (himage a)).sq_hasLift sq).exists_lift
        exact ⟨l.l, l.fac_right⟩
    have hGen := h.imageGen_isStrongGenerator
    have : Mono p := (hGen.isSeparating.mono_iff p).2 (by
      rintro _ ⟨X⟩
      exact (hbij X.1).1)
    exact hGen.isIso_of_mono p (by
      rintro _ ⟨X⟩
      exact (hbij X.1).2)
  apply top_unique
  intro A B f _
  rw [← trivialFibrations_llp]
  intro X Y p hp
  let : IsIso p := hIso p hp
  infer_instance

include h in
/-- If every source arrow is a cofibration, the actual enlarged model has
products of cofibrations at the target size. -/
theorem imageModelStructure_cofibrations_isStableUnderProducts_of_all
    (hAll : cofibrations C = ⊤) (K : Type (max w v)) :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    (cofibrations D).IsStableUnderProductsOfShape K := by
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  rw [h.imageModelStructure_cofibrations_eq_top κ hκ G hG hleft hright hI hJ hAll]
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩

end HigherToposTheory.EnrichedModel.SharedSmallCore
