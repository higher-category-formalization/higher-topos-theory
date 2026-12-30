module

public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
public import HigherToposTheory.Chapter6.PresheafSliceUnits
public import HigherToposTheory.Chapter6.SphereConeSections
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter6.SpacesSliceMappingModel

/-!
# The split precomposition test for sphere legs

A section of a sphere evaluation supplies one inverse equation on the derived
mapping spaces for free. The other can be checked after postcomposing with
the maps of derived mapping spaces induced by evaluation, provided these maps
are jointly monic. No preservation of localization units is assumed.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)

universe u

namespace HigherToposTheory

open SpacesSliceMapping

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "pre" => eHomWhiskerRight H
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex

/-- A retraction onto a final object induces a split mono on derived Homs. -/
private theorem split_precompose {X : SSet.{u}} [X.Quasicategory] {a b : X _⦋0⦌}
    (hb : IsTruncatedObject (-2) b) (e : Edge a b) (r : Edge b a) (w : X _⦋0⦌) :
    pre (eEdge e) (eVertex X w) ≫ pre (eEdge r) (eVertex X w) = 𝟙 _ := by
  obtain ⟨t⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 hb).isTerminal_homotopyCategory
  have h : HomotopyCategory.homMk r ≫ HomotopyCategory.homMk e = 𝟙 _ := t.hom_ext _ _
  have h' : eEdge r ≫ eEdge e = 𝟙 _ := by
    rw [eEdge_eq, eEdge_eq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Functor.map_comp_assoc, h]
    rw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  rw [← eHomWhiskerRight_comp, h', eHomWhiskerRight_id]

namespace presheaves

variable {C : SSet.{u}} {a b : (presheaves C) _⦋0⦌} (f : Edge a b)

local notation "D" => simplicialOvercategory (SSet.const b : Δ[0] ⟶ presheaves C)

/-- The remaining inverse equation holds after applying each evaluation map
on the *original* derived mapping space, with the original test object `w`. -/
theorem relativeUnit_inverse_evaluation (x : C _⦋0⦌) {k : ℤ}
    (h : HasFinalRelativeTruncation k (f.map (evaluation x)))
    {t : D _⦋0⦌} (ht : IsTruncatedObject (-2) t)
    (e : Edge (overcategoryVertex f) t) (r : Edge t (overcategoryVertex f))
    {w : D _⦋0⦌} (hw : IsTruncatedObject k w) :
    let F := pointSliceMap (evaluation x) b
    let G := homotopyHomMap F (x := overcategoryVertex f) (y := w) rfl rfl
    (homotopyHomPrecompose (homotopyEnrichmentEdge r) (vtx D w) ≫
      homotopyHomPrecompose (homotopyEnrichmentEdge e) (vtx D w)) ≫ G = G := by
  intro F G
  let := quasicategory_simplicialOvercategory
    (SSet.const ((evaluation x).app (op ⦋0⦌) b) : Δ[0] ⟶ spaces.{u})
  have hu := (hasFinalRelativeTruncation_evaluation_iff f x k ht e).1 h
  have hiso := ((isLocalizationMorphism_iff_isIso_precompose_edge _ (e.map F)).1 hu).2 _
    (isTruncatedObject_pointSliceMap_evaluation b x hw)
  let w' := F.app (op ⦋0⦌) w
  let : IsIso (pre (eEdge (e.map F)) (eVertex _ w')) := hiso
  have hi : pre (eEdge (r.map F)) (eVertex _ w') ≫ pre (eEdge (e.map F)) (eVertex _ w') = 𝟙 _ := by
    apply (cancel_epi (pre (eEdge (e.map F)) (eVertex _ w'))).1
    rw [← Category.assoc, split_precompose (isTruncatedObject_pointSliceMap_evaluation b x ht),
      Category.id_comp, Category.comp_id]
  change (pre (eEdge r) (eVertex D w) ≫ pre (eEdge e) (eVertex D w)) ≫
    G = G
  unfold G
  erw [Category.assoc, preHom_map, ← Category.assoc, preHom_map, Category.assoc, hi, Category.comp_id]

end presheaves

end

end HigherToposTheory
