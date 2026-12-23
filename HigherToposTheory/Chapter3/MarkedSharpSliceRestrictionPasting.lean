module

public import HigherToposTheory.Chapter3.SharpMappingBaseRestriction
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps

public section

open CategoryTheory Limits MonoidalCategory SSet

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {S T : SSet.{u}} {g : T ⟶ S}
  {X X' Y : MarkedSSetOver S} {A A' B : MarkedSSetOver T}
  {a : A.left ⟶ X.left} {a' : A'.left ⟶ X'.left} {b : B.left ⟶ Y.left}

/-- Restriction of a sharp mapping family commutes with precomposition
through any actual commuting square of source total spaces. -/
theorem sharpMapOverRestriction_precomp
    (ha : IsPullback a A.hom X.hom (sharp.map g))
    (ha' : IsPullback a' A'.hom X'.hom (sharp.map g))
    (hb : IsPullback b B.hom Y.hom (sharp.map g))
    (s : X' ⟶ X) (t : A' ⟶ A) (h : t.left ≫ a = a' ≫ s.left) :
    sharpMapOverRestriction ha hb ≫ sharpMapOverPrecomp t B =
      sharpMapOverPrecomp s Y ≫ sharpMapOverRestriction ha' hb := by
  let K := (sharpMapOver X Y : SSet.{u})
  let f : K ⟶ K := 𝟙 _
  let e := sharpMapOverEquiv K A' B
  let u := (sharpMapOverEquiv K X Y f).val
  have h₁ :
      (e ((f ≫ sharpMapOverRestriction ha hb) ≫ sharpMapOverPrecomp t B)).val ≫ b =
        sharp.obj K ◁ t.left ≫ sharp.obj K ◁ a ≫ u := by
    rw [sharpMapOverEquiv_precomp, Category.assoc, sharpMapOverRestriction_fst]
  have h₂ :
      (e ((f ≫ sharpMapOverPrecomp s Y) ≫ sharpMapOverRestriction ha' hb)).val ≫ b =
        sharp.obj K ◁ a' ≫ sharp.obj K ◁ s.left ≫ u := by
    rw [sharpMapOverRestriction_fst, sharpMapOverEquiv_precomp]
  apply e.injective
  apply Subtype.ext
  apply hb.hom_ext
  · change (e (_ ≫ _)).val ≫ b = (e (_ ≫ _)).val ≫ b
    rw [show sharpMapOverRestriction ha hb = f ≫ sharpMapOverRestriction ha hb from (Category.id_comp _).symm,
      show sharpMapOverPrecomp s Y = f ≫ sharpMapOverPrecomp s Y from (Category.id_comp _).symm,
      h₁, h₂, ← Category.assoc, ← Category.assoc (sharp.obj K ◁ a'), ← whiskerLeft_comp,
      ← whiskerLeft_comp, h]
  · exact (e _).property.trans (e _).property.symm

variable {U : SSet.{u}} {p : U ⟶ T}
  {C D : MarkedSSetOver U} {c : C.left ⟶ A.left} {d : D.left ⟶ B.left}

/-- Two genuine pullback restrictions of the actual sharp families
compose to the direct restriction along the composite marked projections. -/
theorem sharpMapOverRestriction_paste
    (ha : IsPullback a A.hom X.hom (sharp.map g))
    (hb : IsPullback b B.hom Y.hom (sharp.map g))
    (hc : IsPullback c C.hom A.hom (sharp.map p))
    (hd : IsPullback d D.hom B.hom (sharp.map p))
    (hac : IsPullback (c ≫ a) C.hom X.hom (sharp.map (p ≫ g)))
    (hbd : IsPullback (d ≫ b) D.hom Y.hom (sharp.map (p ≫ g))) :
    sharpMapOverRestriction ha hb ≫ sharpMapOverRestriction hc hd =
      sharpMapOverRestriction hac hbd := by
  let K := (sharpMapOver X Y : SSet.{u})
  let f : K ⟶ K := 𝟙 _
  let e := sharpMapOverEquiv K C D
  let u := (sharpMapOverEquiv K X Y f).val
  have h₁ :
      (e ((f ≫ sharpMapOverRestriction ha hb) ≫ sharpMapOverRestriction hc hd)).val ≫ (d ≫ b) =
        sharp.obj K ◁ c ≫ sharp.obj K ◁ a ≫ u := by
    rw [← Category.assoc, sharpMapOverRestriction_fst, Category.assoc, sharpMapOverRestriction_fst]
  have h₂ : (e (f ≫ sharpMapOverRestriction hac hbd)).val ≫ (d ≫ b) =
      sharp.obj K ◁ (c ≫ a) ≫ u := sharpMapOverRestriction_fst hac hbd f
  apply e.injective
  apply Subtype.ext
  apply hbd.hom_ext
  · rw [show sharpMapOverRestriction ha hb = f ≫ sharpMapOverRestriction ha hb from (Category.id_comp _).symm,
      show sharpMapOverRestriction hac hbd = f ≫ sharpMapOverRestriction hac hbd from (Category.id_comp _).symm,
      h₁, h₂, whiskerLeft_comp, Category.assoc]
  · exact (e _).property.trans (e _).property.symm

end
end HigherToposTheory.MarkedSSet
