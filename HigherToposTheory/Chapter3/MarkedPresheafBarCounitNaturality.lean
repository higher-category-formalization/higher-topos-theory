module

public import HigherToposTheory.Chapter3.MarkedPresheafBarDiagonalDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)
  {d e : SimplexCategoryᵒᵖ}

/-- The forget-and-insert functor on the original evaluated factorization category. -/
def markedBarEvaluationContract (d : SimplexCategoryᵒᵖ) :
    MarkedBarEvaluationCategory F x d ⥤ MarkedBarEvaluationCategory F x d :=
  markedBarEvaluationAugmentation F x d ⋙ markedBarEvaluationIdentity F x d

/-- The original counit exhibits contraction of each factorization to
the identity at its evaluated simplex. -/
def markedBarEvaluationCounit (d : SimplexCategoryᵒᵖ) :
    markedBarEvaluationContract F x d ⟶ 𝟭 (MarkedBarEvaluationCategory F x d) :=
  (markedBarEvaluationIdentityAdjunction F x d).counit

/-- The contract endofunctor commutes with the original simplex operators. -/
theorem markedBarEvaluationContract_naturality (k : d ⟶ e) :
    markedBarEvaluationContract F x d ⋙ markedBarEvaluationDegreeMap F x k =
      markedBarEvaluationDegreeMap F x k ⋙ markedBarEvaluationContract F x e := by
  let Z := F.diagram.presheaf.value x
  let T := markedBarEvaluationDegreeMap F x k
  let U := (typeToCat.map (Z.map k)).toFunctor
  let P := markedBarEvaluationAugmentation F x d
  let P' := markedBarEvaluationAugmentation F x e
  let I := markedBarEvaluationIdentity F x d
  let I' := markedBarEvaluationIdentity F x e
  have hp : T ⋙ P' = P ⋙ U :=
    congrArg Cat.Hom.toFunctor ((markedBarEvaluationCategoryAugmentation F x).naturality k)
  have hi : U ⋙ I' = I ⋙ T :=
    congrArg Cat.Hom.toFunctor ((markedBarEvaluationCategoryIdentity F x).naturality k)
  calc
    _ = P ⋙ (I ⋙ T) := rfl
    _ = P ⋙ U ⋙ I' := congrArg (P ⋙ ·) hi.symm
    _ = T ⋙ P' ⋙ I' := congrArg (· ⋙ I') hp.symm
    _ = _ := rfl

/-- The degreewise counit is preserved by a simplex operator. The source
comparison comes from the actual augmentation and identity insertion. -/
theorem markedBarEvaluationCounit_naturality_app (k : d ⟶ e) (a : MarkedBarEvaluationCategory F x d) :
    (markedBarEvaluationDegreeMap F x k).map ((markedBarEvaluationCounit F x d).app a) =
      eqToHom (CategoryTheory.Functor.congr_obj (markedBarEvaluationContract_naturality F x k) a) ≫
        (markedBarEvaluationCounit F x e).app ((markedBarEvaluationDegreeMap F x k).obj a) := by
  let T := markedBarEvaluationDegreeMap F x k
  let L := markedBarEvaluationContract F x d ⋙ T
  let R := T ⋙ markedBarEvaluationContract F x e
  let E := barEvaluationLabels F x e
  have h : L.obj a = R.obj a :=
    CategoryTheory.Functor.congr_obj (markedBarEvaluationContract_naturality F x k) a
  let := homCategoryAtDegree B e
  apply E.map_injective
  change E.map (T.map ((markedBarEvaluationCounit F x d).app a)) =
    E.map (eqToHom h ≫ (markedBarEvaluationCounit F x e).app (T.obj a))
  rw [E.map_comp, eqToHom_map]
  change E.map (T.map ((markedBarEvaluationCounit F x d).app a)) =
    𝟙 x ≫ E.map ((markedBarEvaluationCounit F x e).app (T.obj a))
  have q : E.map (T.map ((markedBarEvaluationCounit F x d).app a)) =
      E.map ((markedBarEvaluationCounit F x e).app (T.obj a)) := rfl
  exact q.trans (Category.id_comp _).symm

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
