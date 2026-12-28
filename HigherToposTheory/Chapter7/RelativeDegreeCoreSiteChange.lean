module

public import HigherToposTheory.Chapter7.CoherentCovariantDiagramClassifier
public import HigherToposTheory.Chapter7.RelativeDiagramCoreBaseChange
public import HigherToposTheory.Chapter7.RelativeDegreeCoreRightFibrationClassifier
import HigherToposTheory.Chapter7.ParameterizedPresheafDiagonalRelativeCores
import all HigherToposTheory.Chapter2.ProductSimplexTests

/-! The actual simplex-degree core diagram commutes with site pullback. The
comparison is a single natural isomorphism over the original opposite site. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {E E' S S' : SSet.{u}} {f : E' ⟶ E} {q : E ⟶ S} {q' : E' ⟶ S'} {b : S' ⟶ S}

private theorem isPullback_relativeDiagramCoreBaseChangeMap_op (h : IsPullback f q' q b)
    (hq : IsCartesianFibration q) (K : SSet.{u}) :
    IsPullback (opFunctor.map (relativeDiagramCoreBaseChangeMap h hq K))
      (opFunctor.map (relativeDiagramCoreBase q' K))
      (opFunctor.map (relativeDiagramCoreBase q K)) (opFunctor.map b) := by
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  exact (isPullback_relativeDiagramCoreBaseChangeMap h hq K).map opFunctor

set_option backward.isDefEq.respectTransparency false in
/-- The actual opposite degree-core diagram of the pulled-back Cartesian
fibration is isomorphic to the pointwise site pullback of the original diagram. -/
def relativeDiagramDegreeCoresOverOppositeBaseChangeIso (h : IsPullback f q' q b)
    (hq : IsCartesianFibration q) :
    relativeDiagramDegreeCoresOverOpposite (isCartesianFibration_of_isPullback h hq) ≅
      relativeDiagramDegreeCoresOverOpposite hq ⋙ Over.pullback (opFunctor.map b) := by
  let F := relativeDiagramDegreeCoresOverOpposite hq
  let G := relativeDiagramDegreeCoresOverOpposite (isCartesianFibration_of_isPullback h hq)
  let O := opFunctor.{u}
  let v := O.map b
  let K : (AsSmall.{u} SimplexCategory)ᵒᵖ → SSet.{u} :=
    fun d ↦ stdSimplex.obj (AsSmall.down.obj d.unop)
  have hP (d : (AsSmall.{u} SimplexCategory)ᵒᵖ) :
      IsPullback (O.map (relativeDiagramCoreBaseChangeMap h hq (K d)))
        (G.obj d).hom (F.obj d).hom v :=
    isPullback_relativeDiagramCoreBaseChangeMap_op h hq (K d)
  let I (d : (AsSmall.{u} SimplexCategory)ᵒᵖ) : G.obj d ≅ (F ⋙ Over.pullback v).obj d :=
    Over.isoMk (hP d).isoPullback (hP d).isoPullback_hom_snd
  refine NatIso.ofComponents I ?_
  intro i j a
  apply Over.OverMorphism.ext
  change (G.map a).left ≫ (hP j).isoPullback.hom =
    (hP i).isoPullback.hom ≫ ((Over.pullback v).map (F.map a)).left
  apply pullback.hom_ext
  · have hp : ((Over.pullback v).map (F.map a)).left ≫ pullback.fst (F.obj j).hom v =
        pullback.fst (F.obj i).hom v ≫ (F.map a).left := pullback.lift_fst _ _ _
    rw [Category.assoc, Category.assoc, (hP j).isoPullback_hom_fst, hp,
      ← Category.assoc, (hP i).isoPullback_hom_fst]
    let c : K j ⟶ K i := stdSimplex.map (AsSmall.down.map a.unop)
    change O.map (relativeDiagramCoreRestrict (isCartesianFibration_of_isPullback h hq) c) ≫
        O.map (relativeDiagramCoreBaseChangeMap h hq (K j)) =
      O.map (relativeDiagramCoreBaseChangeMap h hq (K i)) ≫ O.map (relativeDiagramCoreRestrict hq c)
    rw [← O.map_comp, ← O.map_comp]
    exact congrArg O.map (relativeDiagramCoreBaseChangeMap_restrict h hq c).symm
  · have hp : ((Over.pullback v).map (F.map a)).left ≫ pullback.snd (F.obj j).hom v =
        pullback.snd (F.obj i).hom v := pullback.lift_snd _ _ _
    rw [Category.assoc, Category.assoc, (hP j).isoPullback_hom_snd, hp,
      (hP i).isoPullback_hom_snd]
    exact (G.map a).w

set_option backward.isDefEq.respectTransparency false in
/-- The unpointed degree-core diagram on the product site is the pointwise
pullback of the fixed original degree-core diagram along the parameter projection. -/
def parameterizedPresheafIndexDegreeCoresIso {S J X : SSet.{u + 1}} {q : J ⟶ S}
    (hq : IsCocartesianFibration q) :
    relativeDiagramDegreeCoresOverOpposite
        (show IsCartesianFibration (opFunctor.map (q ▷ X)) from
          isCocartesianFibration_parameterizedPresheafIndex q hq X) ≅
      relativeDiagramDegreeCoresOverOpposite (show IsCartesianFibration (opFunctor.map q) from hq) ⋙
        Over.pullback (opFunctor.map (opFunctor.map (fst S X))) := by
  let : opFunctor.{u + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
  exact relativeDiagramDegreeCoresOverOppositeBaseChangeIso
    (((isPullback_whiskerRight_fst (T := X) q).flip).map opFunctor) (show IsCartesianFibration (opFunctor.map q) from hq)

/-- The full simplex-degree index at the unpointed endpoint. -/
def unpointedDegreeCoreIndex :
    (AsSmall.{u} SimplexCategory)ᵒᵖ ⥤ (AsSmall.{u} SimplexCategory)ᵒᵖ × Fin 2 :=
  (𝟭 _).prod' ((Functor.const _).obj (1 : Fin 2))

set_option backward.isDefEq.respectTransparency false in
/-- The unpointed endpoint of the actual degree-core arrow is its literal index diagram. -/
theorem unpointedDegreeCoreIndex_comp_arrow
    {T E B : SSet.{u}} {g : T ⟶ E} {q : E ⟶ B}
    (hg : rightFibrations g) (hq : IsCartesianFibration q) (hT : IsCartesianFibration (g ≫ q)) :
    unpointedDegreeCoreIndex ⋙ relativeDiagramDegreeCoresRightFibrationArrow hg hq hT =
      relativeDiagramDegreeCoresOverOpposite hq := by
  refine CategoryTheory.Functor.ext (h_obj := fun _ ↦ rfl) ?_
  intro i j a
  change (relativeDiagramDegreeCoresOverOpposite hq).map a ≫ 𝟙 _ =
    𝟙 _ ≫ (relativeDiagramDegreeCoresOverOpposite hq).map a ≫ 𝟙 _
  simp

end
end HigherToposTheory
