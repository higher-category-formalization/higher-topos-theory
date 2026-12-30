module

public import HigherToposTheory.Chapter3.EnrichedModel.LocalizedPoints
public import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelComparison
import all HigherToposTheory.Chapter3.EnrichedModel.ImageModelLocalization
import all HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementStability
import all HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelTests

/-! # A common old rank for localized points in the generated model -/

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory HomotopicalAlgebra MorphismProperty SmallObject

namespace HigherToposTheory.EnrichedModel

universe w v u u'

noncomputable section

section Cylinder

variable {M : Type u} [Category.{w} M] [ModelCategory M]

private def cylinderOfIso {X Y : M} (e : X ≅ Y) (P : Cylinder Y) : Cylinder X where
  I := P.I
  i₀ := e.hom ≫ P.i₀
  i₁ := e.hom ≫ P.i₁
  π := P.π ≫ e.inv
  i₀_π := by rw [Category.assoc, P.i₀_π_assoc, e.hom_inv_id]
  i₁_π := by rw [Category.assoc, P.i₁_π_assoc, e.hom_inv_id]
  weakEquivalence_π := by
    let := P.weakEquivalence_π
    infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem cylinderOfIso_isGood {X Y : M} (e : X ≅ Y) (P : Cylinder Y) [P.IsGood] :
    (cylinderOfIso e P).IsGood := by
  let k : X ⨿ X ≅ Y ⨿ Y :=
    { hom := coprod.map e.hom e.hom
      inv := coprod.map e.inv e.inv
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext <;> simp }
  have hk : (cylinderOfIso e P).i = k.hom ≫ P.i := by
    apply coprod.hom_ext
    · rw [Precylinder.inl_i]
      change e.hom ≫ P.i₀ = coprod.inl ≫ coprod.map e.hom e.hom ≫ P.i
      rw [coprod.inl_map_assoc, Precylinder.inl_i]
    · rw [Precylinder.inr_i]
      change e.hom ≫ P.i₁ = coprod.inr ≫ coprod.map e.hom e.hom ≫ P.i
      rw [coprod.inr_map_assoc, Precylinder.inr_i]
  refine ⟨(cofibration_iff _).2 ?_⟩
  rw [hk]
  exact (cofibrations M).comp_mem _ _ ((cofibrations M).of_isIso _) ((cofibration_iff _).1 inferInstance)

end Cylinder

section ModelRank

variable {S : Type u} {T : Type u'} [Category.{w} S] [Category.{max w v} T]
  [MonoidalCategory S] [MonoidalCategory T] [ModelCategory S]
  [IsLocallyPresentable.{w} S] [HasColimitsOfSize.{max w v, max w v} T]
  {J : S ⥤ T} [J.Monoidal] (h : SharedSmallCore J)
  (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : h.rank ≤ κ)
  (G : Bool → MorphismProperty S) (hG : ∀ b, Small.{w} (G b).toSet)
  (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
  (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ)
  (hI : (G true).rlp = trivialFibrations S) (hJ : (G false).rlp = fibrations S)

set_option maxHeartbeats 700000 in
/-- The actual generated target model admits a common lifted old rank for its
unit and the actual localized-unit-point functor. The fibrant replacement
comes from its original image generating family. The good target cylinder
comes from a source cylinder via the monoidal unit isomorphism. -/
theorem SharedSmallCore.exists_imageModelStructure_localizedPoints_rank
    [IsCofibrant (𝟙_ S)] :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    ∃ (μ : Cardinal.{w}) (_ : Fact μ.IsRegular), κ ≤ μ ∧
      letI : Fact (Cardinal.lift.{v, w} μ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      IsCardinalPresentable (𝟙_ T) (Cardinal.lift.{v, w} μ) ∧
        (localizedPoints (𝟙_ T)).IsCardinalAccessible (Cardinal.lift.{v, w} μ) := by
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  let κ' := Cardinal.lift.{v, w} κ
  let : Fact κ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let : PreservesColimitsOfSize.{w, w} J := h.preservesColimits
  let : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  have hC : cofibrations S ≤ (cofibrations T).inverseImage J := fun _ _ f hf ↦
    (h.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ f).2.1.2 hf
  let hW := h.imageModelStructure_preservesWeakEquivalences κ hκ G hG hleft hright hI hJ
  let e := Functor.Monoidal.εIso J
  let j := J.map (initial.to (𝟙_ S)) ≫ e.inv
  let : IsCofibrant (𝟙_ T) :=
    (isCofibrant_iff_of_isInitial j (initialIsInitial.isInitialObj J)).2
      ((cofibration_iff _).2 ((cofibrations T).comp_mem _ _
        (hC _ ((cofibration_iff _).1 inferInstance)) ((cofibrations T).of_isIso _)))
  let : HasBinaryCoproduct (𝟙_ S) (𝟙_ S) :=
    ((hasColimitsOfSizeShrink.{0, 0, w, w} S).has_colimits_of_shape _).has_colimit _
  let : HasBinaryCoproduct (J.obj (𝟙_ S)) (J.obj (𝟙_ S)) :=
    ((hasColimitsOfSizeShrink.{0, 0, max w v, max w v} T).has_colimits_of_shape _).has_colimit _
  let : HasBinaryCoproduct (𝟙_ T) (𝟙_ T) :=
    ((hasColimitsOfSizeShrink.{0, 0, max w v, max w v} T).has_colimits_of_shape _).has_colimit _
  obtain ⟨P, hP⟩ := Cylinder.exists_very_good (𝟙_ S)
  let : P.IsVeryGood := hP
  let P' := imageCylinder J hW P
  let : P'.IsGood := imageCylinder_isGood J hW hC P
  let targetCylinder := cylinderOfIso e P'
  let : targetCylinder.IsGood := cylinderOfIso_isGood e P'
  obtain ⟨κᵤ, _, hUnit⟩ := Functor.IsAccessible.exists_cardinal (coyoneda.obj (op (𝟙_ S)))
  obtain ⟨κₚ, _, hCylinder⟩ := Functor.IsAccessible.exists_cardinal (coyoneda.obj (op P.I))
  let μ := Order.succ (max κ (max κᵤ κₚ))
  let μ' := Cardinal.lift.{v, w} μ
  let : Fact μ.IsRegular :=
    ⟨Cardinal.isRegular_succ ((Fact.out : κ.IsRegular).aleph0_le.trans (le_max_left _ _))⟩
  let : Fact μ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have hκμ : κ ≤ μ := (le_max_left _ _).trans (Order.le_succ _)
  let : IsCardinalPresentable (𝟙_ S) κᵤ := hUnit
  let : IsCardinalPresentable P.I κₚ := hCylinder
  let : IsCardinalPresentable (𝟙_ S) μ :=
    isCardinalPresentable_of_le _ ((le_max_left _ _).trans ((le_max_right _ _).trans (Order.le_succ _)))
  let : IsCardinalPresentable P.I μ :=
    isCardinalPresentable_of_le _ ((le_max_right _ _).trans ((le_max_right _ _).trans (Order.le_succ _)))
  let : IsCardinalPresentable (J.obj (𝟙_ S)) μ' := h.isCardinalPresentable_obj μ (hκ.trans hκμ) _
  let : IsCardinalPresentable (𝟙_ T) μ' := isCardinalPresentable_of_iso e.symm μ'
  let : IsCardinalPresentable targetCylinder.I μ' := h.isCardinalPresentable_obj μ (hκ.trans hκμ) P.I
  let B := imageGenerators J (G false)
  let := cardinalIterationOrderBot κ'
  let := h.imageGenerators_isCardinalForSmallObjectArgument κ hκ (G false) (hG false) (hleft false)
  have hSmall : Small.{w} B.toSet := small_of_surjective (imageGenerator_surjective (F := J) (G false))
  let : IsSmall.{max w v} B := ⟨small_max_of_small.{w, v}⟩
  have hLeft : ∀ a : B.toSet, IsCardinalPresentable a.1.left κ' := by
    rintro ⟨⟨_, _, _⟩, ⟨a⟩⟩
    let := hleft false a
    exact h.isCardinalPresentable_obj κ hκ a.1.left
  have hRight : ∀ a : B.toSet, IsCardinalPresentable a.1.right κ' := by
    rintro ⟨⟨_, _, _⟩, ⟨a⟩⟩
    let := hright false a
    exact h.isCardinalPresentable_obj κ hκ a.1.right
  let d₀ := SmallObject.functorialFactorizationData B κ'
  have hFib : B.rlp = fibrations T := rfl
  let d : FunctorialFactorizationData (trivialCofibrations T) (fibrations T) :=
    d₀.ofLE (by rw [hFib, fibrations_llp]) hFib.le
  let : d.Z.IsCardinalAccessible κ' := isCardinalAccessible_smallObject_Z B κ' hLeft hRight
  let : d.Z.IsCardinalAccessible μ' := d.Z.isCardinalAccessible_of_le (Cardinal.lift_le.2 hκμ)
  exact ⟨μ, inferInstance, hκμ, inferInstance, localizedPoints_accessible d (𝟙_ T) targetCylinder⟩

end ModelRank

end

end HigherToposTheory.EnrichedModel
