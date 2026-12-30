module

public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarFamilyBaseChange
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarFamilyBaseChange
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalPullbackMate

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {T S : SSet.{u}} (p : T ⟶ S)
variable (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj S))

private abbrev unstraightenedGlobal := (markedUn (S := S)).obj F

private abbrev unstraightenedLocal :=
  (markedUn (S := T)).obj ((restrict (coherentRealization.map p)).obj F)

private def originalUnstraighteningProjection :
    (basePush p).obj (unstraightenedLocal p F) ⟶ unstraightenedGlobal F :=
  ((Over.mapPullbackAdj (sharp.map p)).homEquiv _ _).symm
    ((unstraighteningRestriction p).inv.app F)

private theorem isPullback_originalUnstraighteningProjection :
    IsPullback (originalUnstraighteningProjection p F).left (unstraightenedLocal p F).hom
      (unstraightenedGlobal F).hom (sharp.map p) := by
  let X := unstraightenedLocal p F
  let Y := unstraightenedGlobal F
  let g := sharp.map p
  let a := Over.mapPullbackAdj g
  let e := ((unstraighteningRestriction p).app F).symm
  let f := originalUnstraighteningProjection p F
  let e' := (Over.forget (sharp.obj T)).mapIso e
  have hf : f.left ≫ Y.hom = X.hom ≫ g := Over.w f
  have h₁ : e'.hom ≫ pullback.fst Y.hom g = f.left := rfl
  have h₂ : e'.hom ≫ pullback.snd Y.hom g = X.hom := Over.w e.hom
  exact IsPullback.of_iso_pullback ⟨hf⟩ e' h₁ h₂

/-- The exact smaller-base marked counit is restriction of the larger-base
counit after the two original comparison maps of straightening. -/
private theorem originalUnstraighteningCounit_restriction :
    (markedAdj (S := T)).counit.app ((restrict (coherentRealization.map p)).obj F) =
      markedBaseChangeUnit p (coherentRealization.map p) (𝟙 _) (𝟙 _) (realizedBoundaryEq p)
        (unstraightenedLocal p F) ≫
      (restrict (coherentRealization.map p)).map
        ((stId S).map (originalUnstraighteningProjection p F) ≫ (markedAdj (S := S)).counit.app F) := by
  let i := coherentRealization.map p
  let R := restrict i
  let P := Over.mapPullbackAdj (sharp.map p)
  let A := markedAdj (S := S)
  let B := markedAdj (S := T)
  let J := extendAdjunction i
  let X := unstraightenedLocal p F
  let Y := unstraightenedGlobal F
  let f := originalUnstraighteningProjection p F
  let e := (unstraighteningRestriction p).app F
  let g := (stId S).map f ≫ A.counit.app F
  let v := (realizedMarkedStraighteningLeftChange p).inv.app X
  let E := A.homEquiv ((basePush p).obj X) F
  have hg₀ : E.symm f = g := A.homEquiv_counit _ _ f
  have hg : E g = f := (congrArg E hg₀).symm.trans (E.apply_symm_apply _)
  have hf : P.homEquiv _ Y f = e.inv :=
    (P.homEquiv _ _).apply_symm_apply _
  have he : P.homEquiv X Y (E g) ≫ e.hom =
      B.homEquiv X (R.obj F) (J.homEquiv _ _ (v ≫ g)) :=
    coherentMarkedUnstraighteningPullbackIso_homEquiv p i (𝟙 _) (𝟙 _) (realizedBoundaryEq p) X F g
  have he₀ : 𝟙 X = B.homEquiv X (R.obj F) (J.homEquiv _ _ (v ≫ g)) :=
    e.inv_hom_id.symm.trans (((congrArg (fun a ↦ P.homEquiv X Y a ≫ e.hom) hg).trans
      (congrArg (· ≫ e.hom) hf)).symm.trans he)
  have hv : J.homEquiv _ _ v = markedBaseChangeUnit p i (𝟙 _) (𝟙 _) (realizedBoundaryEq p) X := rfl
  have hc : B.homEquiv X (R.obj F) (B.counit.app (R.obj F)) = 𝟙 X := by
    apply (B.homEquiv X (R.obj F)).symm.injective
    rw [Equiv.symm_apply_apply, B.homEquiv_counit]
    exact ((congrArg (· ≫ B.counit.app (R.obj F)) ((stId T).map_id X)).trans
      (Category.id_comp (B.counit.app (R.obj F)))).symm
  apply (B.homEquiv X (R.obj F)).injective
  change B.homEquiv X (R.obj F) (B.counit.app (R.obj F)) = B.homEquiv X (R.obj F)
    (markedBaseChangeUnit p i (𝟙 _) (𝟙 _) (realizedBoundaryEq p) X ≫ R.map g)
  have hj : J.homEquiv _ _ (v ≫ g) = markedBaseChangeUnit p i (𝟙 _) (𝟙 _) (realizedBoundaryEq p) X ≫
      R.map g := (J.homEquiv_naturality_right v g).trans (congrArg (· ≫ R.map g) hv)
  exact hc.trans (he₀.trans (congrArg (B.homEquiv X (R.obj F)) hj))

end
end HigherToposTheory
