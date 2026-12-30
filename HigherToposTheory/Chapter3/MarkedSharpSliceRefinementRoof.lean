module

public import HigherToposTheory.Chapter3.MarkedSharpSliceRestrictionPasting
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpNaturality

public section

open CategoryTheory Limits MonoidalCategory SSet

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {S T : SSet.{u}} {g : T ⟶ S}
  {X Q Y : MarkedSSetOver S} {A A' Q' B : MarkedSSetOver T}
  {a : A.left ⟶ X.left} {b : B.left ⟶ Y.left} {k : Q'.left ⟶ Q.left}

/-- The actual slice restriction commutes with the sharp refinement
roof when the specified connector commutes with total projections. -/
theorem sharpMapOverRestriction_refinementRoof
    (ha : IsPullback a A.hom X.hom (sharp.map g))
    (hk : IsPullback k Q'.hom Q.hom (sharp.map g))
    (hb : IsPullback b B.hom Y.hom (sharp.map g))
    (q : Q ⟶ X) (r : A' ⟶ A) (s : A' ⟶ Q')
    (h : r.left ≫ a = s.left ≫ k ≫ q.left) :
    sharpMapOverRestriction ha hb ≫ sharpMapOverPrecomp r B =
      sharpMapOverPrecomp q Y ≫ sharpMapOverRestriction hk hb ≫ sharpMapOverPrecomp s B := by
  let K := (sharpMapOver X Y : SSet.{u})
  let f : K ⟶ K := 𝟙 _
  let e := sharpMapOverEquiv K A' B
  let u := (sharpMapOverEquiv K X Y f).val
  have h₁ :
      (e ((f ≫ sharpMapOverRestriction ha hb) ≫ sharpMapOverPrecomp r B)).val ≫ b =
        sharp.obj K ◁ r.left ≫ sharp.obj K ◁ a ≫ u := by
    rw [sharpMapOverEquiv_precomp, Category.assoc, sharpMapOverRestriction_fst]
  have h₂ :
      (e (((f ≫ sharpMapOverPrecomp q Y) ≫ sharpMapOverRestriction hk hb) ≫ sharpMapOverPrecomp s B)).val ≫ b =
        sharp.obj K ◁ s.left ≫ sharp.obj K ◁ k ≫ sharp.obj K ◁ q.left ≫ u := by
    rw [sharpMapOverEquiv_precomp, Category.assoc, sharpMapOverRestriction_fst, sharpMapOverEquiv_precomp]
  apply e.injective
  apply Subtype.ext
  apply hb.hom_ext
  · have hh : sharp.obj K ◁ r.left ≫ sharp.obj K ◁ a ≫ u =
        sharp.obj K ◁ s.left ≫ sharp.obj K ◁ k ≫ sharp.obj K ◁ q.left ≫ u := by
      have hh := congrArg (fun d ↦ (sharp.obj K ◁ d) ≫ u) h
      simpa only [whiskerLeft_comp, Category.assoc] using hh
    calc
      _ = (e ((f ≫ sharpMapOverRestriction ha hb) ≫ sharpMapOverPrecomp r B)).val ≫ b := by rw [Category.id_comp]
      _ = sharp.obj K ◁ r.left ≫ sharp.obj K ◁ a ≫ u := h₁
      _ = sharp.obj K ◁ s.left ≫ sharp.obj K ◁ k ≫ sharp.obj K ◁ q.left ≫ u := hh
      _ = (e (((f ≫ sharpMapOverPrecomp q Y) ≫ sharpMapOverRestriction hk hb) ≫ sharpMapOverPrecomp s B)).val ≫ b := h₂.symm
      _ = _ := by rw [Category.id_comp, Category.assoc]
  · exact (e _).property.trans (e _).property.symm

end
end HigherToposTheory.MarkedSSet
