module

public import HigherToposTheory.Chapter3.EnrichedModel.PresentableUniverseCore

import all HigherToposTheory.Chapter3.EnrichedModel.PresentableUniverseCore
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

/-!
# Subobjects in the ordinary universe enlargement

The restricted Yoneda comparison has essential image closed under subobjects.
The category of elements is already original-small when all of its Hom
sets from core objects are original-small.
-/

@[expose] public section

open CategoryTheory Limits

namespace HigherToposTheory.PresentableUniverseCore

universe w v u

noncomputable section

variable (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalLocallyPresentable C κ]

/-- A continuous presheaf is in the original essential image if its Hom sets
from the images of the original presentable core are original-small. -/
theorem mem_essImage_of_small_coreHom (X : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory)
    (hX : ∀ t : Core C κ,
      Small.{w} ((toContinuousPresheaves.{w, max (w + 1) v} C κ).obj ((inclusion C κ).obj t) ⟶ X)) :
    (toContinuousPresheaves.{w, max (w + 1) v} C κ).essImage X := by
  let F := toContinuousPresheaves.{w, max (w + 1) v} C κ
  let G := inclusion C κ ⋙ F
  let H := (isContinuous.{w, max (w + 1) v} C κ).ι
  let ff := Functor.FullyFaithful.ofFullyFaithful H
  have : (G ⋙ H).IsDense :=
    Functor.IsDense.of_iso (inclusionCompRestrictedULiftYonedaIso.{w, max (w + 1) v} C κ).symm
  have (t : Core C κ) : Small.{w} ((G ⋙ H).obj t ⟶ H.obj X) := by
    have : Small.{w} (G.obj t ⟶ X) := hX t
    exact small_of_injective ff.homEquiv.symm.injective
  let J := CostructuredArrow (G ⋙ H) (H.obj X)
  have : EssentiallySmall.{w} J := CostructuredArrow.essentiallySmall' _ _
  let e := equivSmallModel.{w} J
  let D := (e.inverse ⋙ CostructuredArrow.proj (G ⋙ H) (H.obj X)) ⋙ inclusion C κ
  let p := coreColimitOfDenseComp G H X
  have hD : IsColimit (F.mapCocone (colimit.cocone D)) := by
    letI := preservesColimitsOfSize_toContinuousPresheaves.{w, v} C κ
    exact isColimitOfPreserves F (colimit.isColimit D)
  have hp : IsColimit (p.cocone.whisker e.inverse) := p.isColimit.whiskerEquivalence e.symm
  exact ⟨colimit D, ⟨hD.coconePointUniqueUpToIso hp⟩⟩

/-- A subobject of an original image object belongs to the original essential
image of the continuous-presheaf comparison. -/
theorem mem_essImage_of_mono {X Y : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory}
    (m : X ⟶ Y) [Mono m] (hY : (toContinuousPresheaves.{w, max (w + 1) v} C κ).essImage Y) :
    (toContinuousPresheaves.{w, max (w + 1) v} C κ).essImage X := by
  obtain ⟨Y₀, ⟨e⟩⟩ := hY
  let ff := fullyFaithful_toContinuousPresheaves.{w, max (w + 1) v} C κ
  apply mem_essImage_of_small_coreHom
  intro t
  exact small_of_injective
    (f := fun f ↦ ff.preimage ((f ≫ m) ≫ e.inv))
    (fun f g h ↦ (cancel_mono m).1 ((cancel_mono e.inv).1 (ff.homEquiv.symm.injective h)))

/-- A monomorphism with original-image codomain is isomorphic as an arrow to
the image of an original monomorphism. -/
theorem exists_mono_arrowIso_of_mem_essImage {X Y : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory}
    (m : X ⟶ Y) [Mono m] (hY : (toContinuousPresheaves.{w, max (w + 1) v} C κ).essImage Y) :
    ∃ (X₀ Y₀ : C) (m₀ : X₀ ⟶ Y₀), Mono m₀ ∧
      Nonempty (Arrow.mk ((toContinuousPresheaves.{w, max (w + 1) v} C κ).map m₀) ≅ Arrow.mk m) := by
  obtain ⟨X₀, ⟨eX⟩⟩ := mem_essImage_of_mono C κ m hY
  obtain ⟨Y₀, ⟨eY⟩⟩ := hY
  let F := toContinuousPresheaves.{w, max (w + 1) v} C κ
  let ff := fullyFaithful_toContinuousPresheaves.{w, max (w + 1) v} C κ
  let m₀ := ff.preimage (eX.hom ≫ m ≫ eY.inv)
  have h : F.map m₀ = eX.hom ≫ m ≫ eY.inv := ff.map_preimage _
  have : Mono (F.map m₀) := by rw [h]; infer_instance
  let := ff.faithful
  refine ⟨X₀, Y₀, m₀, F.mono_of_mono_map inferInstance, ⟨Arrow.isoMk eX eY ?_⟩⟩
  change eX.hom ≫ m = F.map m₀ ≫ eY.hom
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end

end HigherToposTheory.PresentableUniverseCore
