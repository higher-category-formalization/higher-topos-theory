module

public import HigherToposTheory.Chapter3.MarkedSharpSliceCovariantRestriction
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpNaturality

public section

open CategoryTheory Limits MonoidalCategory SSet

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The two operations on a sharp family commute because they act
on its original source and target, respectively. -/
theorem sharpMapOverPrecomp_postcomp {S : SSet.{u}} {A A' Y Y' : MarkedSSetOver S}
    (s : A' ⟶ A) (t : Y ⟶ Y') :
    sharpMapOverPrecomp s Y ≫ sharpMapOverPostcomp A' t =
      sharpMapOverPostcomp A t ≫ sharpMapOverPrecomp s Y' := by
  let K := (sharpMapOver A Y : SSet.{u})
  let f : K ⟶ K := 𝟙 _
  let e := sharpMapOverEquiv K A' Y'
  have h₁ : (e ((f ≫ sharpMapOverPrecomp s Y) ≫ sharpMapOverPostcomp A' t)).val =
      (sharp.obj K ◁ s.left ≫ (sharpMapOverEquiv K A Y f).val) ≫ t.left := by
    rw [sharpMapOverEquiv_postcomp, sharpMapOverEquiv_precomp]
  have h₂ : (e ((f ≫ sharpMapOverPostcomp A t) ≫ sharpMapOverPrecomp s Y')).val =
      sharp.obj K ◁ s.left ≫ (sharpMapOverEquiv K A Y f).val ≫ t.left := by
    rw [sharpMapOverEquiv_precomp, sharpMapOverEquiv_postcomp]
  apply e.injective
  apply Subtype.ext
  have h := h₁.trans ((Category.assoc _ _ _).trans h₂.symm)
  rw [show f = 𝟙 K from rfl, Category.id_comp, Category.id_comp] at h
  exact h

variable {S T : SSet.{u}} {g : T ⟶ S}
  {X Y : MarkedSSetOver S} {A A' B B' : MarkedSSetOver T}
  {a : A.left ⟶ X.left} {b : B.left ⟶ Y.left} {b' : B'.left ⟶ Y.left}

/-- Changing the target choice of marked pullback and then restricting
the source gives the original sharp family with its new target. -/
theorem sharpMapOverRestriction_adjustedTarget
    (ha : IsPullback a A.hom X.hom (sharp.map g))
    (hb : IsPullback b B.hom Y.hom (sharp.map g))
    (hb' : IsPullback b' B'.hom Y.hom (sharp.map g))
    (s : A' ⟶ A) (t : B ⟶ B') (h : t.left ≫ b' = b) :
    sharpMapOverRestriction ha hb ≫ sharpMapOverPrecomp s B ≫ sharpMapOverPostcomp A' t =
      sharpMapOverRestriction ha hb' ≫ sharpMapOverPrecomp s B' := by
  rw [sharpMapOverPrecomp_postcomp, ← Category.assoc]
  have h' : t.left ≫ b' = b ≫ (𝟙 Y : Y ⟶ Y).left := h.trans (Category.comp_id _).symm
  have hn := sharpMapOverRestriction_postcomp ha hb hb' (𝟙 Y) t h'
  have hi : sharpMapOverPostcomp X (𝟙 Y) = 𝟙 (sharpMapOver X Y : SSet.{u}) := by
    let K := (sharpMapOver X Y : SSet.{u})
    let e := sharpMapOverEquiv K X Y
    apply e.injective
    apply Subtype.ext
    change (e (sharpMapOverPostcomp X (𝟙 Y))).val = (e (𝟙 K)).val
    have hc := sharpMapOverEquiv_postcomp X (𝟙 Y) (𝟙 K)
    change _ = (e (𝟙 K)).val ≫ 𝟙 _ at hc
    rw [Category.id_comp, Category.comp_id] at hc
    exact hc
  rw [hi, Category.id_comp] at hn
  rw [hn]

end
end HigherToposTheory.MarkedSSet
