module

public import HigherToposTheory.Chapter3.EnrichedModel.FilteredInvertibleClassifiers
public import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementStability
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGeneratorSizes

/-! # Strict invertible classifiers at image stages of an enlargement -/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

universe w v u u' a b

noncomputable section

attribute [local instance] enrichedCategory

section ImageStages

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal]
  [HasColimitsOfSize.{w, w} V]
  [∀ X : V, PreservesColimitsOfSize.{w, w} (tensorLeft X)]
  [∀ X : V, PreservesColimitsOfSize.{w, w} (tensorRight X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  {A : Type a} [Category.{b} A]

/-- A strict classifier with invertible localized class factors strictly through
an image stage, where its localized class is already invertible. The image
objects need only contain the presentable objects at the rank used by both tests. -/
theorem exists_image_factorization_of_invertibleClassifier (F : A ⥤ Enr (V := V))
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [HasCardinalFilteredGenerator (Enr (V := V)) κ]
    [IsCardinalPresentable (𝟙_ V) κ] [(localizedPoints (𝟙_ V)).IsCardinalAccessible κ]
    (hImage : isCardinalPresentable (Enr (V := V)) κ ≤ F.essImage)
    {C : Enr (V := V)} (f : walkingArrow (𝟙_ V) ⟶ C) [IsIso (localizedClassifiedEdge f)] :
    ∃ (Y : A) (g : walkingArrow (𝟙_ V) ⟶ F.obj Y) (q : F.obj Y ⟶ C),
      g ≫ q = f ∧ IsIso (localizedClassifiedEdge g) := by
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_generator (Enr (V := V)) κ
  obtain ⟨I, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape C
  let : IsCardinalPresentable (walkingArrow (𝟙_ V)) κ := walking_isCardinalPresentable κ (𝟙_ V)
  obtain ⟨j, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ p.isColimit f
  let : IsIso (localizedClassifiedEdge (g ≫ p.ι.app j)) := hg.symm ▸ inferInstance
  obtain ⟨k, u, hu⟩ := exists_invertibleClassifier_at_stage (κ := κ) p.isColimit j g
  obtain ⟨Y, ⟨e⟩⟩ := hImage _ (hP.le_isCardinalPresentable _ (p.prop_diag_obj k))
  refine ⟨Y, (g ≫ p.diag.map u) ≫ e.inv, e.hom ≫ p.ι.app k, ?_, ?_⟩
  · rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, p.cocone.w u, hg]
  · let : IsIso (localizedClassifiedEdge (g ≫ p.diag.map u)) := hu
    rw [localizedClassifiedEdge_comp]
    exact Functor.map_isIso (forgetHo e.inv) (localizedClassifiedEdge (g ≫ p.diag.map u))

end ImageStages

section SharedCore

variable {S : Type u} {T : Type u'} [Category.{w} S] [Category.{max w v} T]
  [MonoidalCategory S] [MonoidalCategory T] [ModelCategory T]
  [(weakEquivalences T).IsMonoidal]
  [HasInitial S] [IsLocallyPresentable.{w} S] [HasColimitsOfSize.{max w v, max w v} T]
  [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorLeft X)]
  [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorRight X)]
  [∀ X : T, PreservesColimitsOfSize.{max w v, max w v} (tensorLeft X)]
  [∀ X : T, PreservesColimitsOfSize.{max w v, max w v} (tensorRight X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorLeft X)]
  [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorRight X)]
  {J : S ⥤ T} [J.Monoidal] [PreservesColimit (Functor.empty.{0} S) J]
  [HasColimitsOfSize.{max w v, max w v} (Enr (V := T))]

set_option maxHeartbeats 500000 in
/-- At a common lifted rank, an invertible strict classifier in the enlarged
category factors through the image of a strict original classifier. Its target
localized class is invertible already at that image stage. -/
theorem SharedSmallCore.exists_strict_image_factorization_of_invertibleClassifier
    (h : SharedSmallCore J) (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : h.rank ≤ κ)
    [Fact (Cardinal.lift.{v, w} κ).IsRegular]
    [IsCardinalPresentable (𝟙_ T) (Cardinal.lift.{v, w} κ)]
    [(localizedPoints (𝟙_ T)).IsCardinalAccessible (Cardinal.lift.{v, w} κ)]
    {C : Enr (V := T)} (f : walkingArrow (𝟙_ T) ⟶ C) [IsIso (localizedClassifiedEdge f)] :
    let L := changeBaseLift.{w, v} J
    ∃ (Y : Enr (V := S)) (g : walkingArrow (𝟙_ S) ⟶ Y) (q : L.obj Y ⟶ C),
      ((walkingArrowUnitIso.{w, v} J).hom ≫ L.map g) ≫ q = f ∧
        IsIso (localizedClassifiedEdge ((walkingArrowUnitIso.{w, v} J).hom ≫ L.map g)) := by
  let L := changeBaseLift.{w, v} J
  let κ' := Cardinal.lift.{v, w} κ
  let : IsLocallyPresentable.{w} (Enr (V := S)) := EnrichedCocompleteness.locallyPresentable
  let hL : SharedSmallCore L := h.liftEnriched
  have hLκ : hL.rank ≤ κ := hκ
  let : Fact (Cardinal.lift.{v, w} hL.rank).IsRegular := ⟨Cardinal.IsRegular.lift hL.rank_regular.out⟩
  let : IsCardinalLocallyPresentable (Enr (V := T)) (Cardinal.lift.{v, w} hL.rank) :=
    hL.isCardinalLocallyPresentable_target
  let : IsCardinalLocallyPresentable (Enr (V := T)) κ' :=
    IsCardinalLocallyPresentable.of_le _ (Cardinal.lift_le.2 hLκ)
  obtain ⟨Y, g, q, hg, hgIso⟩ := exists_image_factorization_of_invertibleClassifier L κ'
    (fun Y hY ↦ by
      let : IsCardinalPresentable Y κ' := hY
      exact hL.mem_essImage_of_isCardinalPresentable κ hLκ Y) f
  let e := walkingArrowUnitIso.{w, v} J
  let g₀ := hL.fullyFaithful.preimage (e.inv ≫ g)
  have hactual : e.hom ≫ L.map g₀ = g := by
    rw [hL.fullyFaithful.map_preimage, Iso.hom_inv_id_assoc]
  exact ⟨Y, g₀, q, (congrArg (fun u ↦ u ≫ q) hactual).trans hg, hactual.symm ▸ hgIso⟩

end SharedCore

end

end HigherToposTheory.EnrichedModel
