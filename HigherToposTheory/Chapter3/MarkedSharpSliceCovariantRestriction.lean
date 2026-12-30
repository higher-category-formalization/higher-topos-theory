module

public import HigherToposTheory.Chapter3.MarkedSharpSliceRestrictionPasting
public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpNaturality
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpNaturality

public section

open CategoryTheory Limits MonoidalCategory SSet

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {S T : SSet.{u}} {g : T ⟶ S}
  {X Y Y' : MarkedSSetOver S} {A B B' : MarkedSSetOver T}
  {a : A.left ⟶ X.left} {b : B.left ⟶ Y.left} {b' : B'.left ⟶ Y'.left}

/-- Restriction of a sharp mapping family commutes with postcomposition
through the actual commuting square of target projections. -/
theorem sharpMapOverRestriction_postcomp
    (ha : IsPullback a A.hom X.hom (sharp.map g))
    (hb : IsPullback b B.hom Y.hom (sharp.map g))
    (hb' : IsPullback b' B'.hom Y'.hom (sharp.map g))
    (s : Y ⟶ Y') (t : B ⟶ B') (h : t.left ≫ b' = b ≫ s.left) :
    sharpMapOverRestriction ha hb ≫ sharpMapOverPostcomp A t =
      sharpMapOverPostcomp X s ≫ sharpMapOverRestriction ha hb' := by
  let K := (sharpMapOver X Y : SSet.{u})
  let f : K ⟶ K := 𝟙 _
  let e := sharpMapOverEquiv K A B'
  let u := (sharpMapOverEquiv K X Y f).val
  have h₁ :
      (e ((f ≫ sharpMapOverRestriction ha hb) ≫ sharpMapOverPostcomp A t)).val ≫ b' =
        sharp.obj K ◁ a ≫ u ≫ s.left := by
    rw [sharpMapOverEquiv_postcomp, Category.assoc, h, ← Category.assoc, sharpMapOverRestriction_fst, Category.assoc]
  have h₂ :
      (e ((f ≫ sharpMapOverPostcomp X s) ≫ sharpMapOverRestriction ha hb')).val ≫ b' =
        sharp.obj K ◁ a ≫ u ≫ s.left := by
    rw [sharpMapOverRestriction_fst, sharpMapOverEquiv_postcomp]
  apply e.injective
  apply Subtype.ext
  apply hb'.hom_ext
  · calc
      _ = (e ((f ≫ sharpMapOverRestriction ha hb) ≫ sharpMapOverPostcomp A t)).val ≫ b' := by rw [Category.id_comp]
      _ = sharp.obj K ◁ a ≫ u ≫ s.left := h₁
      _ = (e ((f ≫ sharpMapOverPostcomp X s) ≫ sharpMapOverRestriction ha hb')).val ≫ b' := h₂.symm
      _ = _ := by rw [Category.id_comp]
  · exact (e _).property.trans (e _).property.symm

end
end HigherToposTheory.MarkedSSet
