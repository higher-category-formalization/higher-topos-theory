module

public import HigherToposTheory.Chapter7.PresheafInverseImageUnit
import HigherToposTheory.Chapter5.ExponentialAdjunctions
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Adjunction.Unique
import all HigherToposTheory.Chapter6.AdjunctionCounits

/-!
# The composite sheaf inverse-image unit

The unit of the sheaf adjunction, after inclusion into presheaves, is the
prescribed mixed presheaf unit followed by the actual sheafification unit.
The identification is compatible with the uniqueness isomorphism for the
chosen inverse image.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet TopCat TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.SpectralQuotientSheafDescent

noncomputable section

variable {X Y : TopCat.{u + 1}} [Small.{u} X] [Small.{u} Y] (p : X ⟶ Y)

private theorem ho_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    mapHomotopyCategory f ⋙ mapHomotopyCategory g = mapHomotopyCategory (f ≫ g) :=
  (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)).symm

/-- The inclusion of sheaves in presheaves on homotopy categories. -/
abbrev hoSheafInclusion (Z : TopCat.{u + 1}) :=
  mapHomotopyCategory (sheavesOfSpace Z spaces.{u}).ι

/-- Presheaf inverse image on homotopy categories. -/
abbrev hoPresheafInverseImage := mapHomotopyCategory (presheafInverseImage p)
/-- Precomposition with inverse images of opens on homotopy categories. -/
abbrev hoPreimage := mapHomotopyCategory (prePreimage p)

private theorem prescribedPresheafInverseImageAdjunction_exists :
    ∃ adj : hoPresheafInverseImage p ⊣ hoPreimage p,
      ∀ B : ((ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u}) _⦋0⦌,
        adj.unit.app (HomotopyCategory.mk B) =
          HomotopyCategory.homMk ((prescribedPresheafInverseImageUnit p).component B) := by
  let : ((ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  exact (prescribedPresheafInverseImageUnit_isUnit p).hasPointwiseCounit.exists_adjunction

/-- The ordinary presheaf adjunction with the prescribed mixed unit. -/
def prescribedPresheafInverseImageAdjunction :
    hoPresheafInverseImage p ⊣ hoPreimage p :=
  (prescribedPresheafInverseImageAdjunction_exists p).choose

/-- The presheaf adjunction carries the prescribed mixed unit on vertices. -/
theorem prescribedPresheafInverseImageAdjunction_unit
    (B : ((ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u}) _⦋0⦌) :
    (prescribedPresheafInverseImageAdjunction p).unit.app (HomotopyCategory.mk B) =
      HomotopyCategory.homMk ((prescribedPresheafInverseImageUnit p).component B) :=
  (prescribedPresheafInverseImageAdjunction_exists p).choose_spec B

/-- The inverse-image model given by composing presheaf inverse image with
source sheafification. -/
abbrev compositeSheafInverseImage :=
  (sheavesOfSpace Y spaces.{u}).ι ≫ presheafInverseImage p ≫ compactOpenSourceSheafification (X := X)

private abbrev compositePresheafAdjunction :=
  (prescribedPresheafInverseImageAdjunction p).comp (preimageSheafificationAdjunction (X := X))

/-- Compatibility of the composite inverse image with the source inclusion. -/
theorem compositeSheafInverseImage_left :
    hoSheafInclusion Y ⋙
      (hoPresheafInverseImage p ⋙ mapHomotopyCategory (compactOpenSourceSheafification (X := X))) =
        mapHomotopyCategory (compositeSheafInverseImage p) ⋙ 𝟭 _ := by
  simp only [Functor.comp_id, hoSheafInclusion, hoPresheafInverseImage, ho_comp]

omit [Small.{u} X] [Small.{u} Y] in
/-- The direct-image comparison with precomposition on presheaves. -/
theorem compositeSheafInverseImage_right :
    𝟭 _ ⋙ (hoSheafInclusion X ⋙ hoPreimage p) =
      mapHomotopyCategory (sheafDirectImage p.hom spaces.{u}) ⋙ hoSheafInclusion Y := by
  simp only [Functor.id_comp, hoSheafInclusion, hoPreimage, ho_comp]
  rw [sheafDirectImage_ι]

/-- Restrict the composite adjunction to the actual sheaf categories. -/
def compositeSheafInverseImageAdjunction :
    mapHomotopyCategory (compositeSheafInverseImage p) ⊣
      mapHomotopyCategory (sheafDirectImage p.hom spaces.{u}) :=
  (compositePresheafAdjunction p).restrictFullyFaithful
    (isFullyFaithful_fullSubcategory_ι (sheafObjects Y spaces.{u})).ordinary.some
    (Functor.FullyFaithful.id _)
    (eqToIso (compositeSheafInverseImage_left p))
    (eqToIso (compositeSheafInverseImage_right p))

/-- The ordinary sheaf unit is the composite of the prescribed presheaf unit
and sheafification, transported through the strict direct-image comparisons. -/
theorem map_compositeSheafInverseImageAdjunction_unit
    (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
    (hoSheafInclusion Y).map ((compositeSheafInverseImageAdjunction p).unit.app B) =
      (prescribedPresheafInverseImageAdjunction p).unit.app ((hoSheafInclusion Y).obj B) ≫
      (hoPreimage p).map ((preimageSheafificationAdjunction (X := X)).unit.app
        ((hoPresheafInverseImage p).obj ((hoSheafInclusion Y).obj B))) ≫
      (hoSheafInclusion X ⋙ hoPreimage p).map
        ((eqToIso (compositeSheafInverseImage_left p)).hom.app B) ≫
      (eqToIso (compositeSheafInverseImage_right p)).hom.app
        ((mapHomotopyCategory (compositeSheafInverseImage p)).obj B) := by
  rw [compositeSheafInverseImageAdjunction, Adjunction.map_restrictFullyFaithful_unit_app,
    Adjunction.comp_unit_app, Category.assoc]

/-- Uniqueness of left adjoints carries the composite unit to the unit of the
chosen sheaf pullback. The comparison uses the actual direct image throughout. -/
theorem compositeSheafInverseImage_unit_transport
    (adj : mapHomotopyCategory (sheafPullback p.hom) ⊣
      mapHomotopyCategory (sheafDirectImage p.hom spaces.{u}))
    (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
    (hoSheafInclusion Y).map (adj.unit.app B) =
      (hoSheafInclusion Y).map ((compositeSheafInverseImageAdjunction p).unit.app B) ≫
      (hoSheafInclusion Y).map
        ((mapHomotopyCategory (sheafDirectImage p.hom spaces.{u})).map
          (((compositeSheafInverseImageAdjunction p).leftAdjointUniq adj).hom.app B)) := by
  rw [← Functor.map_comp, Adjunction.unit_leftAdjointUniq_hom_app]

/-- If the chosen inverse image is fully faithful, the composite unit is
invertible before evaluation on a target neighborhood. -/
theorem isIso_compositeSheafInverseImageAdjunction_unit
    (hp : SimplicialMap.IsFullyFaithful (sheafPullback p.hom))
    (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
    IsIso ((compositeSheafInverseImageAdjunction p).unit.app B) := by
  obtain ⟨adj⟩ := (sheafPullback_isLeftAdjoint p.hom).nonempty_adjunction
  let hff := hp.ordinary.some
  let : (mapHomotopyCategory (sheafPullback p.hom)).Full := hff.full
  let : (mapHomotopyCategory (sheafPullback p.hom)).Faithful := hff.faithful
  have h : IsIso (adj.unit.app B) := inferInstance
  let u := (compositeSheafInverseImageAdjunction p).unit.app B
  let v := (mapHomotopyCategory (sheafDirectImage p.hom spaces.{u})).map
    (((compositeSheafInverseImageAdjunction p).leftAdjointUniq adj).hom.app B)
  have hv : IsIso v := Functor.map_isIso _ _
  have huv : IsIso (u ≫ v) := by
    change IsIso ((compositeSheafInverseImageAdjunction p).unit.app B ≫ _)
    rw [Adjunction.unit_leftAdjointUniq_hom_app (compositeSheafInverseImageAdjunction p) adj]
    exact h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ u v hv huv

/-- Before the two canonical equality transports, the composite of the
presheaf unit and the sheafification unit is invertible. -/
theorem isIso_compositePresheafInverseImage_unit
    (hp : SimplicialMap.IsFullyFaithful (sheafPullback p.hom))
    (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
    IsIso ((prescribedPresheafInverseImageAdjunction p).unit.app ((hoSheafInclusion Y).obj B) ≫
      (hoPreimage p).map ((preimageSheafificationAdjunction (X := X)).unit.app
        ((hoPresheafInverseImage p).obj ((hoSheafInclusion Y).obj B)))) := by
  have := isIso_compositeSheafInverseImageAdjunction_unit p hp B
  have h := Functor.map_isIso (hoSheafInclusion Y)
    ((compositeSheafInverseImageAdjunction p).unit.app B)
  rw [map_compositeSheafInverseImageAdjunction_unit, ← Category.assoc] at h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (by infer_instance) h

end

end HigherToposTheory.SpectralQuotientSheafDescent
