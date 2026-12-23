module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
public import HigherToposTheory.Chapter3.MarkedPresheafScalarColimits
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

open MarkedSSet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {B : SmallSimplicialCategory.{u}}

variable {J : Type v} [Category.{w} J]
  {F : J ⥤ MarkedSimplicialPresheafDiagram B} (Z : MarkedSimplicialPresheafDiagram B)

private def sharpEndConeFamilies (s : Cone (F.op ⋙ markedSharpEndSourceFunctor Z)) :
    Cocone (F ⋙ markedScalarFunctor (sharp.obj s.pt)) where
  pt := Z
  ι := {
    app j := markedSharpEndFamilies (F.obj j) Z s.pt (s.π.app (op j))
    naturality j k f := by
      let t : s.pt ⟶ markedSharpDiagramEnd (F.obj k) Z := s.π.app (op k)
      let r : s.pt ⟶ markedSharpDiagramEnd (F.obj j) Z := s.π.app (op j)
      have h : t ≫ markedSharpEndPrecomp (F.map f) Z = r := s.w f.op
      have h' := markedSharpEndFamilies_precomp (F.map f) Z t
      exact h'.symm.trans ((congrArg (markedSharpEndFamilies (F.obj j) Z s.pt) h).trans
        (Category.comp_id (markedSharpEndFamilies (F.obj j) Z s.pt r)).symm) }

/-- The actual sharp mapping end takes a colimit of source diagrams to
the corresponding limit in simplicial sets. -/
def isLimit_markedSharpEndSourceFunctor_of_isColimit [HasColimitsOfShape J MarkedSSet.{u}]
    {c : Cocone F} (hc : IsColimit c) :
    IsLimit ((markedSharpEndSourceFunctor Z).mapCone c.op) := by
  let G := markedSharpEndSourceFunctor Z
  let hCol (s : Cone (F.op ⋙ G)) := isColimit_markedScalarFunctor (sharp.obj s.pt) hc
  let desc (s : Cone (F.op ⋙ G)) := (hCol s).desc (sharpEndConeFamilies Z s)
  let lift (s : Cone (F.op ⋙ G)) :=
    (markedSharpEndFamilies c.pt Z s.pt).symm (desc s)
  have hLift (s : Cone (F.op ⋙ G)) : markedSharpEndFamilies c.pt Z s.pt (lift s) = desc s :=
    Equiv.apply_symm_apply _ _
  have hLeg (s : Cone (F.op ⋙ G)) (j : J) :
      markedScalarMap (sharp.obj s.pt) (c.ι.app j) ≫ desc s =
        markedSharpEndFamilies (F.obj j) Z s.pt (s.π.app (op j)) :=
    (hCol s).fac (sharpEndConeFamilies Z s) j
  refine { lift := lift, fac := ?_, uniq := ?_ }
  · intro s j
    apply (markedSharpEndFamilies (F.obj j.unop) Z s.pt).injective
    change markedSharpEndFamilies (F.obj j.unop) Z s.pt
      (lift s ≫ markedSharpEndPrecomp (c.ι.app j.unop) Z) =
      markedSharpEndFamilies (F.obj j.unop) Z s.pt (s.π.app j)
    rw [markedSharpEndFamilies_precomp, hLift]
    exact hLeg s j.unop
  · intro s f hf
    apply (markedSharpEndFamilies c.pt Z s.pt).injective
    rw [hLift]
    apply (hCol s).hom_ext
    intro j
    have h : f ≫ markedSharpEndPrecomp (c.ι.app j) Z = s.π.app (op j) := hf (op j)
    change markedScalarMap (sharp.obj s.pt) (c.ι.app j) ≫
      markedSharpEndFamilies c.pt Z s.pt f =
      markedScalarMap (sharp.obj s.pt) (c.ι.app j) ≫ desc s
    exact (markedSharpEndFamilies_precomp (c.ι.app j) Z f).symm.trans
      ((congrArg (markedSharpEndFamilies (F.obj j) Z s.pt) h).trans (hLeg s j).symm)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
