module

public import HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeFirst
public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeFirst
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtensionProjections
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpScalarComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningTensorComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct

public import HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeMateTerms
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeMateTerms

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {T S : SSet.{u}} (p : T ⟶ S)

local instance (S : SSet.{u}) :
    HasLimitsOfShape (Discrete WalkingPair) (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) :=
  hasLimitsOfShape_of_markedValues

private theorem pastedMate_iff {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) {X Z : C} {Y U W : D}
    (e : Y ≅ U) (v : U ≅ L.obj X) (f : X ⟶ Z) (c : L.obj Z ⟶ W) (g : Y ⟶ W) :
    (e.hom ≫ v.hom) ≫ L.map f ≫ c = g ↔
      f ≫ a.homEquiv _ _ c = a.homEquiv _ _ v.inv ≫ R.map (e.inv ≫ g) := by
  let h := e ≪≫ v
  change h.hom ≫ L.map f ≫ c = g ↔ _
  rw [← h.eq_inv_comp]
  have hp : a.homEquiv _ _ (h.inv ≫ g) =
      a.homEquiv _ _ v.inv ≫ R.map (e.inv ≫ g) := by
    change a.homEquiv _ _ ((v.inv ≫ e.inv) ≫ g) = _
    rw [Category.assoc, a.homEquiv_naturality_right]
  rw [← hp, ← a.homEquiv_naturality_left]
  exact (a.homEquiv _ _).injective.eq_iff.symm

/-- The remaining first projection of the actual scalar base-change
square is the specific equality of its original restriction mates. -/
private theorem markedScalarChange_iff_firstMate (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    markedScalarChangeViaLocal p A X = markedScalarChangeViaGlobal p A X ↔
      normalizedPointProjection A X ≫ markedConstantRestriction (coherentRealization.map p) A =
        actualTensorBaseChangeUnit p A X ≫ (restrict (coherentRealization.map p)).map
          (markedPushforwardPointProjection p A X) := by
  let i := coherentRealization.map p
  let L := extend i
  let a := extendAdjunction i
  let t := (markedAttachmentProductPushforwardIso p A).app X
  let u := (realizedMarkedStraighteningLeftChange p).app ((markedAttachmentProduct A).obj X)
  let e := (stId S).mapIso t.symm
  let f := normalizedPointProjection A X
  let g := normalizedPointProjection A ((basePush p).obj X)
  let c := markedConstantExtendMap i A
  have h₁ : e.hom = (stId S).map t.inv := rfl
  have h₂ : e.inv ≫ g = markedPushforwardPointProjection p A X := rfl
  have h₃ : a.homEquiv _ _ c = markedConstantRestriction i A :=
    (a.homEquiv _ _).apply_symm_apply _
  have h₄ : a.homEquiv _ _ u.inv = actualTensorBaseChangeUnit p A X := rfl
  rw [markedScalarChange_iff_pointParameter]
  change (stId S).map t.inv ≫ u.hom ≫ L.map f ≫ c = g ↔ _
  rw [← h₁, ← Category.assoc e.hom u.hom (L.map f ≫ c), ← h₂, ← h₃, ← h₄]
  exact pastedMate_iff a e u f c g

end
end HigherToposTheory
