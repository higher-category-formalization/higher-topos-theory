module

import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter7.ToposShape.PowerShape
import HigherToposTheory.Chapter7.ToposShape.ShapeFunctorRTop

/-!
# The shape functor on `hRTop` separates `𝒮` from `𝒮 × 𝒮`

The functor `shapeFunctorRTop` needs no choice of geometric morphisms to `𝒮`. It sends the
∞-topos `𝒮` to the final pro-space, and the ∞-topos `𝒮 ^ Bool` of pairs of spaces to a pro-space
which is not final. So `𝒮` and `𝒮 ^ Bool` are not isomorphic in the homotopy category of `RTop`.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.ToposShape
open HigherToposTheory.ProperGeometricMorphisms SSet
open scoped Simplicial

namespace Examples.ShapeFunctorRTop

/-- Two factors. -/
abbrev Two : Type 1 := ULift.{1} Bool

/-- The final object of the ∞-category of pro-spaces. -/
noncomputable abbrev finalProSpace : proSpaces.{0}.HomotopyCategory :=
  HomotopyCategory.mk (proVertex (𝟙 spaces.{0}) isProSpace_id)

/-- The vertex of `RTop` given by the ∞-topos of spaces. -/
noncomputable abbrev spacesObj : (rTop.{0} : SSet.{2}).HomotopyCategory :=
  HomotopyCategory.mk (toposVertex (identityMorphism isInfinityTopos_spaces.{0}).sourceTopos)

/-- The vertex of `RTop` given by the ∞-topos `𝒮 × 𝒮`. -/
noncomputable abbrev powerObj : (rTop.{0} : SSet.{2}).HomotopyCategory :=
  HomotopyCategory.mk (toposVertex (powerMorphism Two).sourceTopos)

/-- The shape of `𝒮` is the final pro-space. -/
theorem nonempty_shapeFunctorRTop_spaces_iso :
    Nonempty (shapeFunctorRTop.obj spacesObj ≅ finalProSpace) := by
  have : spaces.{0}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
  let q := identityMorphism isInfinityTopos_spaces.{0}
  have h : SimplicialMap.IsFullyFaithful q.inverseImage := by
    refine q.adjunction.isFullyFaithful_iff_areHomotopic_id.2 ?_
    change AreHomotopic (𝟙 spaces.{0} ≫ 𝟙 spaces.{0}) (𝟙 spaces.{0})
    rw [Category.comp_id]
    exact .refl _
  exact ⟨(nonempty_shapeFunctorRTop_obj_iso q).some ≪≫
    ((nonempty_toposShape_iso_id_iff q).2 h).some⟩

/-- The shape of `𝒮 × 𝒮` is not the final pro-space. -/
theorem not_nonempty_shapeFunctorRTop_power_iso :
    ¬ Nonempty (shapeFunctorRTop.obj powerObj ≅ finalProSpace) := fun ⟨e⟩ ↦
  not_nonempty_toposShape_powerMorphism_iso_id Two
    ⟨(nonempty_shapeFunctorRTop_obj_iso (powerMorphism Two)).some.symm ≪≫ e⟩

/-- `𝒮` and `𝒮 × 𝒮` are not isomorphic in the homotopy category of `RTop`: the shape functor
separates them. -/
example : ¬ Nonempty (spacesObj ≅ powerObj) := fun ⟨e⟩ ↦
  not_nonempty_shapeFunctorRTop_power_iso
    ⟨(shapeFunctorRTop.mapIso e).symm ≪≫ nonempty_shapeFunctorRTop_spaces_iso.some⟩

/-- Every ∞-topos lies in `toposesOverSpaces`, so `shapeFunctorOverSpaces` is defined on all of
`rTop`. -/
example : toposesOverSpaces.{0} = ⊤ := toposesOverSpaces_eq_top

/-- Any two sections `RTop ⟶ RTop_{/𝒮}` are homotopic. -/
example {s : (rTop.{0} : SSet.{2}) ⟶ rTopOverSpaces.{0}}
    (hs : s ≫ rTopOverSpacesProjection = 𝟙 _) : AreHomotopic s rTopOverSpacesSection :=
  areHomotopic_of_sections_rTopOverSpaces hs rTopOverSpacesSection_projection

end Examples.ShapeFunctorRTop
