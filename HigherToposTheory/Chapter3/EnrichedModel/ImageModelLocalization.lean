module

public import HigherToposTheory.Chapter3.EnrichedModel.LocalizedPoints
public import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelComparison
public import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-! # Localized Homs on literal image objects of a model comparison -/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

universe v w u u'

noncomputable section

variable {S : Type u} {T : Type u'} [Category.{w} S] [Category.{v} T]
  [ModelCategory S] [ModelCategory T] (F : S ⥤ T)

local notation "Qₛ" => MorphismProperty.Q (weakEquivalences S)
local notation "Qₜ" => MorphismProperty.Q (weakEquivalences T)

variable (hW : weakEquivalences S ≤ (weakEquivalences T).inverseImage F)

include hW in
theorem modelLocalizationComparison_inverts :
    (weakEquivalences S).IsInvertedBy (F ⋙ Qₜ) :=
  fun _ _ f hf ↦ Localization.inverts Qₜ _ (F.map f) (hW f hf)

/-- The functor on the actual model localizations induced by `F`. -/
def modelLocalizationComparison : (weakEquivalences S).Localization ⥤
    (weakEquivalences T).Localization :=
  Localization.lift (F ⋙ Qₜ) (modelLocalizationComparison_inverts F hW) Qₛ

/-- The induced comparison acts on the literal images of the original objects and maps. -/
def modelLocalizationComparisonIso : Qₛ ⋙ modelLocalizationComparison F hW ≅ F ⋙ Qₜ :=
  Localization.fac (F ⋙ Qₜ) (modelLocalizationComparison_inverts F hW) Qₛ

instance modelLocalizationComparisonLifting :
    Localization.Lifting Qₛ (weakEquivalences S) (F ⋙ Qₜ) (modelLocalizationComparison F hW) :=
  Localization.liftingLift _ _ _

variable (hC : cofibrations S ≤ (cofibrations T).inverseImage F)

private def imageCylinder {X : S} (P : Cylinder X) : Cylinder (F.obj X) where
  I := F.obj P.I
  i₀ := F.map P.i₀
  i₁ := F.map P.i₁
  π := F.map P.π
  i₀_π := by rw [← F.map_comp, P.i₀_π, F.map_id]
  i₁_π := by rw [← F.map_comp, P.i₁_π, F.map_id]
  weakEquivalence_π := (weakEquivalence_iff _).2 (hW _ ((weakEquivalence_iff _).1 P.weakEquivalence_π))

include hC in
private theorem imageCylinder_isGood [PreservesColimitsOfShape (Discrete WalkingPair) F]
    {X : S} (P : Cylinder X) [P.IsGood] : (imageCylinder F hW P).IsGood := by
  have hcomp : (imageCylinder F hW P).i = coprodComparison F X X ≫ F.map P.i := by
    apply coprod.hom_ext
    · rw [Precylinder.inl_i]
      change F.map P.i₀ = coprod.inl ≫ coprodComparison F X X ≫ F.map P.i
      rw [inl_coprodComparison_assoc, ← F.map_comp, Precylinder.inl_i]
    · rw [Precylinder.inr_i]
      change F.map P.i₁ = coprod.inr ≫ coprodComparison F X X ≫ F.map P.i
      rw [inr_coprodComparison_assoc, ← F.map_comp, Precylinder.inr_i]
  have : PreservesColimit (pair X X) F := inferInstance
  have : IsIso (coprodComparison F X X) := inferInstance
  refine ⟨(cofibration_iff _).2 ?_⟩
  rw [hcomp]
  exact (cofibrations T).comp_mem _ _ ((cofibrations T).of_isIso _)
    (hC _ ((cofibration_iff _).1 inferInstance))

variable (hF : fibrations S ≤ (fibrations T).inverseImage F)
  [PreservesColimit (Functor.empty.{0} S) F] [PreservesLimit (Functor.empty.{0} S) F]
  [PreservesColimitsOfShape (Discrete WalkingPair) F]

include hC hF in
private theorem modelLocalizationComparison_map_bijective_of_cofibrant_fibrant
    (ff : F.FullyFaithful) (X Y : S) [IsCofibrant X] [IsFibrant Y] :
    Function.Bijective (fun f : localizedHom X Y ↦ (modelLocalizationComparison F hW).map f) := by
  let L := modelLocalizationComparison F hW
  let e := modelLocalizationComparisonIso F hW
  let c := (e.app X).homCongr (e.app Y)
  have hmap (f : X ⟶ Y) : c (L.map ((Qₛ).map f)) = (Qₜ).map (F.map f) := by
    have hn := e.hom.naturality f
    change L.map ((Qₛ).map f) ≫ (e.app Y).hom = (e.app X).hom ≫ (Qₜ).map (F.map f) at hn
    change (e.app X).inv ≫ L.map ((Qₛ).map f) ≫ (e.app Y).hom = (Qₜ).map (F.map f)
    rw [hn, Iso.inv_hom_id_assoc]
  have : IsCofibrant (F.obj X) :=
    (isCofibrant_iff_of_isInitial (F.map (initial.to X)) (initialIsInitial.isInitialObj F)).2
      ((cofibration_iff _).2 (hC _ ((cofibration_iff _).1 inferInstance)))
  have : IsFibrant (F.obj Y) :=
    (isFibrant_iff_of_isTerminal (F.map (terminal.from Y)) (terminalIsTerminal.isTerminalObj F)).2
      ((fibration_iff _).2 (hF _ ((fibration_iff _).1 inferInstance)))
  constructor
  · intro a b eq
    obtain ⟨f, hf⟩ := map_surjective_of_isLocalization Qₛ X Y a
    obtain ⟨g, hg⟩ := map_surjective_of_isLocalization Qₛ X Y b
    have he : (Qₜ).map (F.map f) = (Qₜ).map (F.map g) := by
      rw [← hmap f, ← hmap g, hf, hg]
      exact congrArg c eq
    obtain ⟨P, hP⟩ := Cylinder.exists_very_good X
    let : P.IsVeryGood := hP
    let : (imageCylinder F hW P).IsGood := imageCylinder_isGood F hW hC P
    obtain ⟨H⟩ := exists_fixedCylinderHomotopy (imageCylinder F hW P) he
    let homotopy : F.obj P.I ⟶ F.obj Y := H.h
    let Hₛ : P.LeftHomotopy f g :=
      { h := ff.preimage homotopy
        h₀ := ff.map_injective (by rw [F.map_comp, ff.map_preimage]; exact H.h₀)
        h₁ := ff.map_injective (by rw [F.map_comp, ff.map_preimage]; exact H.h₁) }
    rw [← hf, ← hg]
    exact (LeftHomotopyRel.iff_map_eq Qₛ X Y).1 ⟨P, ⟨Hₛ⟩⟩
  · intro b
    obtain ⟨g, hg⟩ := map_surjective_of_isLocalization Qₜ (F.obj X) (F.obj Y) (c b)
    refine ⟨(Qₛ).map (ff.preimage g), c.injective ?_⟩
    change c (L.map ((Qₛ).map (ff.preimage g))) = c b
    rw [hmap, ff.map_preimage, hg]

include hC hF in
/-- The induced comparison is bijective on localized Homs between the literal images
of any two source objects. The source cofibrant and fibrant replacements map to
cofibrant and fibrant objects under the stated preservation hypotheses. -/
theorem modelLocalizationComparison_map_bijective (ff : F.FullyFaithful) (X Y : S) :
    Function.Bijective (fun f : localizedHom X Y ↦ (modelLocalizationComparison F hW).map f) := by
  let L := modelLocalizationComparison F hW
  let p := factorizationData (cofibrations S) (trivialFibrations S) (initial.to X)
  let i := factorizationData (trivialCofibrations S) (fibrations S) (terminal.from Y)
  let : IsCofibrant p.Z := (isCofibrant_iff_of_isInitial p.i initialIsInitial).2 ((cofibration_iff _).2 p.hi)
  let : IsFibrant i.Z := (isFibrant_iff_of_isTerminal i.p terminalIsTerminal).2 ((fibration_iff _).2 i.hp)
  have hp : IsIso ((Qₛ).map p.p) := Localization.inverts Qₛ _ p.p p.hp.2
  have hi : IsIso ((Qₛ).map i.i) := Localization.inverts Qₛ _ i.i i.hi.2
  let pIso := (asIso ((Qₛ).map p.p)).symm
  let iIso := asIso ((Qₛ).map i.i)
  let eₛ := pIso.homCongr iIso
  let eₜ := (L.mapIso pIso).homCongr (L.mapIso iIso)
  have hs (f : localizedHom X Y) : L.map (eₛ f) = eₜ (L.map f) := by
    change L.map (pIso.inv ≫ f ≫ iIso.hom) = L.map pIso.inv ≫ L.map f ≫ L.map iIso.hom
    simp only [L.map_comp]
  have h := modelLocalizationComparison_map_bijective_of_cofibrant_fibrant F hW hC hF ff p.Z i.Z
  constructor
  · intro a b eq
    apply eₛ.injective (h.1 ?_)
    change L.map (eₛ a) = L.map (eₛ b)
    rw [hs, hs]
    exact congrArg eₜ eq
  · intro b
    obtain ⟨a, ha⟩ := h.2 (eₜ b)
    refine ⟨eₛ.symm a, eₜ.injective ?_⟩
    change eₜ (L.map (eₛ.symm a)) = eₜ b
    rw [← hs, Equiv.apply_symm_apply]
    exact ha

include hC hF in
/-- The localized Hom comparison expressed on the literal image objects. -/
theorem modelLocalizationComparison_imageHom_bijective (ff : F.FullyFaithful) (X Y : S) :
    let L := modelLocalizationComparison F hW
    let e := modelLocalizationComparisonIso F hW
    Function.Bijective (fun f : localizedHom X Y ↦ (e.app X).homCongr (e.app Y) (L.map f)) :=
  let e := modelLocalizationComparisonIso F hW
  ((e.app X).homCongr (e.app Y)).bijective.comp
    (modelLocalizationComparison_map_bijective F hW hC hF ff X Y)

namespace SharedSmallCore

variable {C : Type u} {D : Type u'} [Category.{w} C] [Category.{max w v} D]
  [IsLocallyPresentable.{w} C] [HasColimitsOfSize.{max w v, max w v} D] [ModelCategory C]
  {J : C ⥤ D} (h : SharedSmallCore J)
  (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : h.rank ≤ κ)
  (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
  (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
  (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ)
  (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C)

/-- The original comparison preserves weak equivalences for the actual
model structure generated by the two image families. -/
theorem imageModelStructure_preservesWeakEquivalences :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    weakEquivalences C ≤ (weakEquivalences D).inverseImage J :=
  fun _ _ f hf ↦ (h.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ f).1.2 hf

include h in
/-- The localization of the original comparison is bijective on the Homs
between original image objects in the actual generated model. -/
theorem imageModelStructure_localization_map_bijective
    [PreservesLimit (Functor.empty.{0} C) J] (X Y : C) :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    let L := modelLocalizationComparison J
      (h.imageModelStructure_preservesWeakEquivalences κ hκ G hG hleft hright hI hJ)
    Function.Bijective (fun f : localizedHom X Y ↦ L.map f) := by
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  let : PreservesColimitsOfSize.{w, w} J := h.preservesColimits
  let : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  have hC : cofibrations C ≤ (cofibrations D).inverseImage J := fun _ _ f hf ↦
    (h.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ f).2.1.2 hf
  have hF : fibrations C ≤ (fibrations D).inverseImage J := fun _ _ f hf ↦
    (h.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ f).2.2.1.2 hf
  exact modelLocalizationComparison_map_bijective J _ hC hF h.fullyFaithful X Y

end SharedSmallCore

end

end HigherToposTheory.EnrichedModel
