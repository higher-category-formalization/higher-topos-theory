module

public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalScalarRestriction
public import HigherToposTheory.Chapter3.MarkedPresheafStrictSharpRestriction
public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpEnd
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalScalarRestriction
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarNaturality
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarFamilyBaseChange
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarMate
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpEnd
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {T S : SSet.{u}} (p : T ⟶ S)
  (F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S))

private theorem originalSharpEnd_scalarFamily {K : SSet.{u}} (t : K ⟶ markedSharpDiagramEnd F G) :
    (sharpMapOverEquiv K (unstraightenedGlobal F) (unstraightenedGlobal G)
      (t ≫ coherentMarkedUnstraighteningOriginalSharpEnd F G)).val =
    (unstraighteningScalarFamily (sharp.obj K) (markedSharpEndFamilies F G K t)).left := by
  let X := unstraightenedGlobal F
  let Y := (stId S).obj X
  let u := markedSharpEndPrecomp ((markedAdj (S := S)).counit.app F) G
  change (sharpMapOverEquiv K X _ (t ≫ u ≫ markedOriginalSharpAdjunctionMap X G)).val = _
  rw [← Category.assoc, markedOriginalSharpAdjunctionMap_parameter,
    originalSharpAdjunctionParameter_underlying, markedSharpEndFamilies_precomp]
  exact congrArg Over.Hom.left (originalAdjunctionFamily_eq_scalar X G _)

private theorem originalProjection_mate (X : MarkedSSetOver T)
    (f : (basePush p).obj X ⟶ unstraightenedGlobal G) :
    (((Over.mapPullbackAdj (sharp.map p)).homEquiv X (unstraightenedGlobal G)) f ≫
      (unstraighteningRestriction p).hom.app G).left ≫
      (originalUnstraighteningProjection p G).left = f.left := by
  let P := Over.mapPullbackAdj (sharp.map p)
  let Y := unstraightenedGlobal G
  let a := P.homEquiv X Y
  let e := (unstraighteningRestriction p).app G
  let v := pullback.fst Y.hom (sharp.map p)
  have hf : (a f).left ≫ v = f.left :=
    congrArg Over.Hom.left (a.symm_apply_apply f)
  have he : e.hom.left ≫ e.inv.left = 𝟙 _ :=
    congrArg Over.Hom.left e.hom_inv_id
  change ((a f).left ≫ e.hom.left) ≫ e.inv.left ≫ v = f.left
  rw [Category.assoc, ← Category.assoc e.hom.left, he, Category.id_comp, hf]

private theorem unstraighteningScalarFamily_restrict_fst (A : MarkedSSet.{u})
    (a : markedScalarDiagram A F ⟶ G) :
    (unstraighteningScalarFamily A (scalarLabelRestriction p A a)).left ≫
        (originalUnstraighteningProjection p G).left =
      A ◁ (originalUnstraighteningProjection p F).left ≫ (unstraighteningScalarFamily A a).left := by
  let X := (markedAttachmentProduct A).obj (unstraightenedLocal p F)
  let q := originalUnstraighteningProjection p F
  let b := unstraighteningScalarFamily A a
  let f := (pushProductIso p A (unstraightenedLocal p F)).hom ≫ (markedAttachmentProduct A).map q ≫ b
  have hf : f.left = A ◁ q.left ≫ b.left := Category.id_comp _
  have he := unstraighteningScalarFamily_restrict p A a
  have h := congrArg (fun a ↦ a.left ≫ (originalUnstraighteningProjection p G).left) he
  exact h.symm.trans ((originalProjection_mate p G X f).trans hf)

/-- The original marked unstraightening map on strict sharp mapping spaces
commutes with restriction along every marked base change. -/
private theorem originalSharpEnd_restriction :
    coherentMarkedUnstraighteningOriginalSharpEnd F G ≫
      sharpMapOverRestriction (isPullback_originalUnstraighteningProjection p F)
        (isPullback_originalUnstraighteningProjection p G) =
    markedSharpDiagramEndRestriction (coherentRealization.map p) F G ≫
      coherentMarkedUnstraighteningOriginalSharpEnd ((restrict (coherentRealization.map p)).obj F)
        ((restrict (coherentRealization.map p)).obj G) := by
  let i := coherentRealization.map p
  let R := restrict i
  let X := unstraightenedLocal p F
  let Y := unstraightenedLocal p G
  let K := markedSharpDiagramEnd F G
  let A := sharp.obj K
  let a := markedSharpEndFamilies F G K (𝟙 K)
  let f := coherentMarkedUnstraighteningOriginalSharpEnd F G
  let s := markedSharpDiagramEndRestriction i F G
  let g := coherentMarkedUnstraighteningOriginalSharpEnd (R.obj F) (R.obj G)
  let ha := isPullback_originalUnstraighteningProjection p F
  let hb := isPullback_originalUnstraighteningProjection p G
  let e := sharpMapOverEquiv K X Y
  change f ≫ sharpMapOverRestriction ha hb = s ≫ g
  apply e.injective
  apply Subtype.ext
  apply hb.hom_ext
  · have h₁ : (e (f ≫ sharpMapOverRestriction ha hb)).val ≫ (originalUnstraighteningProjection p G).left =
        A ◁ (originalUnstraighteningProjection p F).left ≫
          (sharpMapOverEquiv K (unstraightenedGlobal F) (unstraightenedGlobal G) f).val :=
      sharpMapOverRestriction_fst ha hb f
    have h₂ : (sharpMapOverEquiv K (unstraightenedGlobal F) (unstraightenedGlobal G) f).val =
        (unstraighteningScalarFamily A a).left :=
      (congrArg (fun t ↦ (sharpMapOverEquiv K (unstraightenedGlobal F) (unstraightenedGlobal G) t).val)
        (Category.id_comp f)).symm.trans (originalSharpEnd_scalarFamily F G (𝟙 K))
    have h₃ : markedSharpEndFamilies (R.obj F) (R.obj G) K s = scalarLabelRestriction p A a :=
      (congrArg (markedSharpEndFamilies (R.obj F) (R.obj G) K) (Category.id_comp s)).symm.trans
        (markedStrictSharpRestriction_family i F G (𝟙 K))
    have h₄ : (e (s ≫ g)).val = (unstraighteningScalarFamily A (scalarLabelRestriction p A a)).left :=
      (originalSharpEnd_scalarFamily (R.obj F) (R.obj G) s).trans
        (congrArg (fun a' ↦ (unstraighteningScalarFamily A a').left) h₃)
    exact h₁.trans ((congrArg (A ◁ (originalUnstraighteningProjection p F).left ≫ ·) h₂).trans
      ((unstraighteningScalarFamily_restrict_fst p F G A a).symm.trans
        (congrArg (· ≫ (originalUnstraighteningProjection p G).left) h₄).symm))
  · exact (e _).property.trans (e _).property.symm

end
end HigherToposTheory
