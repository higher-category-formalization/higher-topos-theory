module

public import HigherToposTheory.Chapter6.YonedaColimitClosure
public import HigherToposTheory.Chapter6.CoequalizerSelfPullback
import all HigherToposTheory.Chapter6.CoequalizerSelfPullback
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter1.AugmentedOrdinalCuts
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Coequalizer closure in HTT 6.1.5.2

Both legs of the original coequalizer cone factor through its degree-zero
augmentation. This identifies the cospan of the pullback that is preserved
by Proposition 6.1.4.2.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

namespace AugmentedParallelPair

private noncomputable abbrev pairVertex (x : WalkingParallelPair) : PositiveIndex.{u} :=
  WalkingParallelPair.rec (motive := fun _ ↦ PositiveIndex.{u})
    ⟨op ⟨.degreeOne⟩, by intro h; cases h⟩
    ⟨op ⟨.degreeZero⟩, by intro h; cases h⟩ x

private noncomputable def pairFace (i : Fin 2) : pairVertex.{u} .zero ⟶ pairVertex.{u} .one :=
  ⟨(AsSmall.up.map ((augmentationHomEquiv 0 .degreeOne).symm
    (show (⦋0⦌ ⟶ ⦋1⦌) from SimplexCategory.δ i))).op⟩

private noncomputable def pairFunctor : WalkingParallelPair ⥤ PositiveIndex.{u} :=
  parallelPair (pairFace 0) (pairFace 1)

private theorem pairVertex_bijective : Function.Bijective pairVertex.{u} := by
  constructor
  · intro a b h
    cases a <;> cases b <;> first | rfl | cases h
  · rintro ⟨⟨⟨_ | _ | _⟩⟩, h⟩
    · exact (h rfl).elim
    · exact ⟨.one, rfl⟩
    · exact ⟨.zero, rfl⟩

private theorem pairFace_injective : Function.Injective pairFace.{u} := by
  intro i j h
  apply SimplexCategory.δ_injective
  exact (augmentationHomEquiv 0 .degreeOne).symm.injective
    (congrArg (fun f : pairVertex .zero ⟶ pairVertex .one ↦ f.hom.unop.down) h)

set_option backward.isDefEq.respectTransparency false in
private theorem pairFace_surjective : Function.Surjective pairFace.{u} := by
  intro f
  let E := augmentedOrdinalMapEquiv (WithInitial.of ⦋0⦌) (WithInitial.of ⦋1⦌)
  let g : Fin 1 →o Fin 2 := E f.hom.unop.down.val
  let i : Fin 2 := g 0
  have hg : f.hom.unop.down = (augmentationHomEquiv 0 .degreeOne).symm
      (show (⦋0⦌ ⟶ ⦋1⦌) from SimplexCategory.δ i.rev) := by
    apply Subtype.ext
    apply E.injective
    change g = E (show (⦋0⦌ ⟶ ⦋1⦌) from SimplexCategory.δ i.rev)
    ext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have hi (k : Fin 2) : k = (E (show (⦋0⦌ ⟶ ⦋1⦌) from SimplexCategory.δ k.rev)) (0 : Fin 1) := by
      fin_cases k <;> rfl
    exact congrArg Fin.val (hi i)
  exact ⟨i.rev, congrArg (fun m : degreeZero ⟶ degreeOne ↦
    (⟨(AsSmall.up.map m).op⟩ : pairVertex.{u} .zero ⟶ pairVertex.{u} .one)) hg.symm⟩

set_option backward.isDefEq.respectTransparency false in
private theorem pairVertex_endo (x : WalkingParallelPair) (f : pairVertex.{u} x ⟶ pairVertex.{u} x) :
    f = 𝟙 _ := by
  cases x
  · let E := augmentedOrdinalMapEquiv (WithInitial.of ⦋1⦌) (WithInitial.of ⦋1⦌)
    let g : Fin 2 →o Fin 2 := E f.hom.unop.down.val
    have hinj : Function.Injective g := f.hom.unop.down.property
    have hl : g 0 < g 1 :=
      lt_of_le_of_ne (g.monotone (by decide)) (fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (hinj h))
    have h : f.hom.unop.down = 𝟙 degreeOne := by
      apply Subtype.ext
      apply E.injective
      change g = OrderHom.id
      ext j
      fin_cases j
      · change (g 0).val = 0
        omega
      · change (g 1).val = 1
        omega
    exact congrArg (fun m : degreeOne ⟶ degreeOne ↦
      (⟨(AsSmall.up.map m).op⟩ : pairVertex.{u} .zero ⟶ pairVertex.{u} .zero)) h
  · let E := augmentedOrdinalMapEquiv (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌)
    have h : f.hom.unop.down = 𝟙 degreeZero := by
      apply Subtype.ext
      apply E.injective
      ext j
      exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    exact congrArg (fun m : degreeZero ⟶ degreeZero ↦
      (⟨(AsSmall.up.map m).op⟩ : pairVertex.{u} .one ⟶ pairVertex.{u} .one)) h

set_option backward.isDefEq.respectTransparency false in
private theorem pairFunctor_map_bijective (x y : WalkingParallelPair) :
    Function.Bijective (pairFunctor.{u}.map : (x ⟶ y) → _) := by
  constructor
  · intro f g h
    change WalkingParallelPairHom x y at f g
    cases f <;> cases g <;> first
      | rfl
      | exact (by cases (pairFace_injective h))
  · cases x <;> cases y
    · intro f
      exact ⟨𝟙 _, (pairFunctor.map_id _).trans (pairVertex_endo .zero f).symm⟩
    · intro f
      obtain ⟨i, hi⟩ := pairFace_surjective f
      fin_cases i
      · exact ⟨WalkingParallelPairHom.left, hi⟩
      · exact ⟨WalkingParallelPairHom.right, hi⟩
    · intro f
      let E := augmentedOrdinalMapEquiv (WithInitial.of ⦋1⦌) (WithInitial.of ⦋0⦌)
      let g : Fin 2 →o Fin 1 := E f.hom.unop.down.val
      have h : Function.Injective g := f.hom.unop.down.property
      exact ((by decide : (0 : Fin 2) ≠ 1) (h (Subsingleton.elim (α := Fin 1) _ _))).elim
    · intro f
      exact ⟨𝟙 _, (pairFunctor.map_id _).trans (pairVertex_endo .one f).symm⟩

set_option backward.isDefEq.respectTransparency false in
private theorem nerveMap_isIso_of_bijective {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) (hObj : Function.Bijective F.obj)
    (hHom : ∀ (a b : A), Function.Bijective (F.map : (a ⟶ b) → _)) :
    IsIso (nerveMap F) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  rintro ⟨⟨n⟩⟩
  apply (CategoryTheory.isIso_iff_bijective _).2
  change Function.Bijective (fun f : ComposableArrows A n ↦ f ⋙ F)
  constructor
  · intro f g h
    have ho : ∀ i, f.obj i = g.obj i := fun i ↦ hObj.1 (congrArg (·.obj i) h)
    refine ComposableArrows.ext ho ?_
    intro i hi
    apply (hHom _ _).1
    have hm (r s : ComposableArrows B n) (hr : r = s) :
        r.map' i (i+1) = eqToHom (congrArg (fun t : ComposableArrows B n ↦ t.obj ⟨i, by omega⟩) hr) ≫
          s.map' i (i+1) ≫ eqToHom (congrArg (fun t : ComposableArrows B n ↦ t.obj ⟨i+1, by omega⟩) hr).symm := by
      subst s
      simp
    simpa only [Functor.comp_map, F.map_comp, eqToHom_map] using hm (f ⋙ F) (g ⋙ F) h
  · intro g
    let e := Equiv.ofBijective F.obj hObj
    let obj (i : Fin (n + 1)) := e.symm (g.obj i)
    have hE (i : Fin (n + 1)) : F.obj (obj i) = g.obj i := e.apply_symm_apply _
    let m (i : Fin n) : obj i.castSucc ⟶ obj i.succ :=
      (Equiv.ofBijective F.map (hHom _ _)).symm
        (eqToHom (hE _) ≫ ComposableArrows.map' g i (i + 1) ≫ eqToHom (hE _).symm)
    let f := ComposableArrows.mkOfObjOfMapSucc obj m
    refine ⟨f, ComposableArrows.ext hE ?_⟩
    intro i hi
    change F.map (f.map' i (i + 1)) = _
    rw [ComposableArrows.mkOfObjOfMapSucc_map_succ obj m i hi]
    exact (Equiv.ofBijective F.map (hHom (obj (⟨i, hi⟩ : Fin n).castSucc)
      (obj (⟨i, hi⟩ : Fin n).succ))).apply_symm_apply _

/-- The usual walking parallel pair enumerates the positive part of the
original augmented index. -/
noncomputable def coequalizerShapeIso : CoequalizerShape.{u} ≅ nerve PositiveIndex.{u} := by
  let F : AsSmall.{u} WalkingParallelPair ⥤ PositiveIndex.{u} := AsSmall.down ⋙ pairFunctor
  have hObj : Function.Bijective F.obj := by
    have he : F.obj = (fun a : AsSmall.{u} WalkingParallelPair ↦
        pairVertex.{u} ((AsSmall.down : AsSmall.{u} WalkingParallelPair ⥤ _).obj a)) := by
      funext a
      obtain ⟨a⟩ := a
      cases a <;> rfl
    rw [he]
    exact pairVertex_bijective.{u}.comp (Equiv.ulift.{u,0}).bijective
  have h : IsIso (nerveMap F) :=
    nerveMap_isIso_of_bijective F hObj
      (fun a b ↦ (pairFunctor_map_bijective ((AsSmall.down : AsSmall.{u} WalkingParallelPair ⥤ _).obj a) ((AsSmall.down : AsSmall.{u} WalkingParallelPair ⥤ _).obj b)).comp Equiv.ulift.bijective)
  exact @asIso _ _ _ _ (nerveMap F) h


open NerveSimplices

private abbrev Pair := (AsSmall.{u} AugmentedParallelPair)ᵒᵖ

private abbrev degreeZeroObject : Pair.{u} := op ⟨.degreeZero⟩

private noncomputable def toDegreeZero (a : PositiveIndex.{u}) : a.obj ⟶ degreeZeroObject.{u} :=
  (AsSmall.up.map ((augmentationHomEquiv 0 (AsSmall.down.obj a.obj.unop)).symm (by
    obtain ⟨⟨⟨_ | _ | _⟩⟩, ha⟩ := a
    · exact (ha rfl).elim
    · exact 𝟙 _
    · exact (show (⦋0⦌ ⟶ ⦋1⦌) from SimplexCategory.δ (0 : Fin 2))))).op

private noncomputable def degreeZeroAugmentation : degreeZeroObject.{u} ⟶ (op ⟨.minusOne⟩ : Pair.{u}) :=
  (AsSmall.up.map ((augmentationHomEquiv 1 .degreeZero).symm (WithInitial.homTo ⦋0⦌))).op

private theorem toDegreeZero_comp_augmentation (a : PositiveIndex.{u}) :
    toDegreeZero a ≫ degreeZeroAugmentation = coequalizerCocone.ι.app a := by
  apply Quiver.Hom.unop_inj
  change AsSmall.up.map (_ ≫ _) = AsSmall.up.map _
  apply congrArg AsSmall.up.map
  apply Subtype.ext
  exact WithInitial.starInitial.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
private theorem coneLegMap_coequalizerConeIndex (a : PositiveIndex.{u}) :
    coneLegMap (K := nerve PositiveIndex.{u}) (nerveEquiv.symm a) ≫ coequalizerConeIndex =
      edge (coequalizerCocone.ι.app a) := by
  obtain ⟨x, y, f, hf⟩ := edge_exists (coneLegMap (K := nerve PositiveIndex.{u}) (nerveEquiv.symm a) ≫ coequalizerConeIndex)
  have hx : x = a.obj := by
    apply NerveSimplices.point_injective (C := Pair.{u})
    rw [← edge_source f, hf, ← Category.assoc, coneLegMap_src, Category.assoc]
    change SSet.const (nerveEquiv.symm a) ≫
      (simplicialJoinInl _ _ ≫ nerveCoconeDiagram coequalizerCocone) = _
    rw [nerveCoconeDiagram_inl, ← show NerveSimplices.point a = SSet.const (nerveEquiv.symm a) from
      SSet.yonedaEquiv_symm_zero _]
    exact point_map positiveInclusion a
  have hy : y = coequalizerCocone.pt := by
    apply NerveSimplices.point_injective (C := Pair.{u})
    rw [← NerveSimplices.edge_target f, hf, ← Category.assoc, coneLegMap_tgt]
    change simplicialJoinInr _ _ ≫ nerveCoconeDiagram coequalizerCocone = _
    rw [nerveCoconeDiagram_inr]
    rfl
  subst x
  subst y
  have he : f = coequalizerCocone.ι.app a := by
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply Subtype.ext
    exact WithInitial.starInitial.hom_ext _ _
  exact hf.symm.trans (congrArg edge he)

set_option backward.isDefEq.respectTransparency false in
/-- Each leg of the original coequalizer cone factors through the original
augmentation, with degree zero as the middle vertex. -/
theorem exists_coequalizerCone_augmentation_triangle {C : SSet.{u}} (U : index.{u} ⟶ C)
    (k : (nerve PositiveIndex.{u}) _⦋0⦌) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ C,
      stdSimplex.δ 1 ≫ t = (simplicialJoinStdIso 0 0).inv ≫
        simplicialRightConeFunctor.map (SSet.const k) ≫ (coequalizerConeIndex ≫ U) ∧
      stdSimplex.δ 0 ≫ t = augmentationIndex ≫ U ∧
      SSet.yonedaEquiv (stdSimplex.δ 1 ≫ stdSimplex.δ 0 ≫ t) =
        U.app (op ⦋0⦌) (augmentationEndpoint 0) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
  refine ⟨triangle (toDegreeZero a) degreeZeroAugmentation ≫ U, ?_, ?_, ?_⟩
  · rw [← Category.assoc, triangle_face02, toDegreeZero_comp_augmentation,
      ← coneLegMap_coequalizerConeIndex, Category.assoc]
    exact Category.assoc _ _ _
  · rw [← Category.assoc, triangle_face12]
    rfl
  · rw [← Category.assoc (stdSimplex.δ 0), triangle_face12, ← Category.assoc, edge_source,
      SSet.yonedaEquiv_comp]
    change U.app (op ⦋0⦌) (SSet.yonedaEquiv (NerveSimplices.point degreeZeroObject)) = _
    change U.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (nerveEquiv.symm degreeZeroObject))) = _
    rw [Equiv.apply_symm_apply]
    rfl

end AugmentedParallelPair

open SimplicialObjectRestriction DisjointCoproductPullback GroupoidResolution

set_option backward.isDefEq.respectTransparency false in
/-- The coequalizer self-pullback theorem applies to the supplied arrow-category
square with the original augmentation on both cospan legs. -/
theorem isLimitDiagram_arrowCoherentSquare_coequalizer_selfPullback
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{0,u} C)
    (hLimits : HasZeroTruncationLimits C)
    (hF : PresheafAmbient.PreservesSmallColimits.{0,u} F)
    (hC : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U)
    (hD : ∀ U : SimplicialObjectIn D, IsGroupoidObject U → IsEffectiveGroupoid U)
    {U : AugmentedParallelPair.index.{u} ⟶ C} (hU : AugmentedParallelPair.IsCoequalizerDiagram U)
    (hExact : IsLeftExactAt F (U.app _ (AugmentedParallelPair.augmentationEndpoint 0)))
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (he : IsCartesianEdge (arrowEndpoint C 1) e)
    (h₀ : e ≫ arrowEndpoint C 1 = AugmentedParallelPair.augmentationIndex ≫ U)
    (h₁ : arrowTranspose e ≫ arrowEndpoint C 1 = AugmentedParallelPair.augmentationIndex ≫ U) :
    IsLimitDiagram (arrowCoherentSquare e ≫ F) := by
  let a := nerveFaceCospanIsoHorn.{u}
  let q := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ a.hom) ≫ arrowCoherentSquare e
  have hlim := (isCartesianEdge_arrowTarget_iff_isLimitDiagram e).1 he
  have hq : IsLimitDiagram q := (isLimitDiagram_iff_of_iso a (arrowCoherentSquare e)).1 hlim
  have hPB : a.hom ≫ productSquareCospan ≫ asCylinder e =
      selfPullbackCospanIndex ≫ AugmentedParallelPair.augmentationIndex ≫ U := by
    apply (cancel_epi a.inv).1
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    apply horn₂₂.isPushout.hom_ext
    · have hidx : horn₂₂.ι₀₂ ≫ a.inv ≫ selfPullbackCospanIndex.{u} = 𝟙 _ := by
        apply SSet.yonedaEquiv.injective
        apply SSet.stdSimplex.objEquiv.injective
        ext k
        fin_cases k <;> rfl
      simp only [Category.assoc]
      rw [← Category.assoc horn₂₂.ι₀₂, productSquareCospan_first]
      change bottomSide ≫ asCylinder e = _
      rw [cylinder_horizontal 1, h₀, reassoc_of% hidx]
    · have hidx : horn₂₂.ι₁₂ ≫ a.inv ≫ selfPullbackCospanIndex.{u} = 𝟙 _ := by
        apply SSet.yonedaEquiv.injective
        apply SSet.stdSimplex.objEquiv.injective
        ext k
        fin_cases k <;> rfl
      simp only [Category.assoc]
      rw [← Category.assoc horn₂₂.ι₁₂, productSquareCospan_second, cylinder_vertical 1,
        show (1 : Fin 2).rev = 0 from by decide, ← arrowTranspose_comp_arrowEndpoint_one, h₁]
      rw [reassoc_of% hidx]
  have hBase : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫ q =
      selfPullbackCospanIndex ≫ (AugmentedParallelPair.augmentationIndex ≫ U) := by
    dsimp only [q]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, arrowCoherentSquare,
      ← Category.assoc (simplicialJoinInr _ _)]
    change a.hom ≫
      (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u})
        (Λ[2, 2] : SSet.{u}) ≫ cospanConeProductIso.hom) ≫ asCylinder e = _
    rw [productSquareCospan_eq]
    exact hPB
  have hf := isLimitDiagram_coequalizer_selfPullback F hColim hLimits hF hC hD hU hExact hq hBase
  apply (isLimitDiagram_iff_of_iso a (arrowCoherentSquare e ≫ F)).2
  simpa only [q, Category.assoc] using hf

set_option backward.isDefEq.respectTransparency false in
/-- Coequalizer closure after both colimit legs have been factored through the
same original augmentation. -/
theorem isLeftExactAt_coequalizer_of_smallDensityCones
    {B C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (j : B ⟶ C) (hJ : HasSmallDensityCones.{u,v} j)
    (hColC : PresheafAmbient.AdmitsSmallColimits.{u,v} C)
    (hCompact : ∀ a : B _⦋0⦌, IsCompletelyCompact.{u,v} (j.app (op ⦋0⦌) a))
    (F : C ⟶ D) (hF : PresheafAmbient.PreservesSmallColimits.{u,v} F)
    (hUnivC : HasSmallUniversalColimits.{v,u} (C))
    (hUnivD : HasSmallUniversalColimits.{v,u} D)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{0,v} (C))
    (hLimits : HasZeroTruncationLimits (C))
    (hF₀ : PresheafAmbient.PreservesSmallColimits.{0,v} F)
    (hC : ∀ U : SimplicialObjectIn (C), IsGroupoidObject U → IsEffectiveGroupoid U)
    (hD : ∀ U : SimplicialObjectIn D, IsGroupoidObject U → IsEffectiveGroupoid U)
    {U : AugmentedParallelPair.index.{v} ⟶ C}
    (hU : AugmentedParallelPair.IsCoequalizerDiagram U)
    (hExact : IsLeftExactAt F (U.app _ (AugmentedParallelPair.augmentationEndpoint 0)))
    [hSmall : FunctorToTypes.Small.{u} (nerve AugmentedParallelPair.PositiveIndex.{v})]
    (z : (C) _⦋0⦌)
    (hz : simplicialRightConePoint.app _ ≫ (AugmentedParallelPair.coequalizerConeIndex ≫ U) =
      SSet.const z)
    (hGood : ∀ k : (nerve AugmentedParallelPair.PositiveIndex.{v}) _⦋0⦌,
      IsLeftExactAt F ((simplicialRightConeDiagram.app _ ≫
        (AugmentedParallelPair.coequalizerConeIndex ≫ U)).app _ k)) : IsLeftExactAt F z := by
  let q := AugmentedParallelPair.coequalizerConeIndex ≫ U
  let p := arrowEndpoint C 1
  have hPC := (hUnivC (Δ[0] : SSet.{v})).1
  have hPD := (hUnivD (Δ[0] : SSet.{v})).1
  have hq : IsColimitDiagram q :=
    (AugmentedParallelPair.isCoequalizerDiagram_iff_isColimitDiagram U).1 hU
  refine @isLeftExactAt_colimit_of_legPairs_of_smallDensityCones B C D
    (nerve AugmentedParallelPair.PositiveIndex.{v}) _ _ j hJ hColC hCompact hSmall F hF hUnivC hUnivD q hq z hz hGood ?_
  intro i j e hi hj he
  obtain ⟨s, hs₁, hs₀, hs⟩ := AugmentedParallelPair.exists_coequalizerCone_augmentation_triangle U i
  obtain ⟨t, ht₁, ht₀, ht⟩ := AugmentedParallelPair.exists_coequalizerCone_augmentation_triangle U j
  obtain ⟨b, hb, hbOther, hbCart, hbPres⟩ := exists_pullbackAlong_last_of_leftExactAt hPC hPD F s
    (hs.symm ▸ hExact) e (hi.trans hs₁.symm) he
  have hbCart' : IsCartesianEdge p (arrowTranspose b) := (isCartesianEdge_arrowTranspose_iff b).2 hbCart
  obtain ⟨c, hc, hcOther, hcCart, hcPres⟩ := exists_pullbackAlong_last_of_leftExactAt hPC hPD F t
    (ht.symm ▸ hExact) (arrowTranspose b) (hbOther.trans (hj.trans ht₁.symm)) hbCart'
  rw [arrowTranspose_involutive] at hcOther
  have hLast := isLimitDiagram_arrowCoherentSquare_coequalizer_selfPullback F hColim hLimits hF₀
    hC hD hU hExact c hcCart (hc.trans ht₀) (hcOther.trans (hb.trans hs₀))
  exact hbPres ((pullbackImage_transpose F b).1 (hcPres hLast))

set_option backward.isDefEq.respectTransparency false in
/-- Coequalizer closure after both colimit legs have been factored through the
same original augmentation. -/
theorem isLeftExactAt_coequalizer
    {A : SSet.{u}} {D : SSet.{u+1}} [D.Quasicategory]
    (F : printedPresheaves A ⟶ D) (hF : PresheafAmbient.PreservesSmallColimits.{u,u+1} F)
    (hUnivC : HasSmallUniversalColimits.{u+1,u} (printedPresheaves A))
    (hUnivD : HasSmallUniversalColimits.{u+1,u} D)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{0,u+1} (printedPresheaves A))
    (hLimits : HasZeroTruncationLimits (printedPresheaves A))
    (hF₀ : PresheafAmbient.PreservesSmallColimits.{0,u+1} F)
    (hC : ∀ U : SimplicialObjectIn (printedPresheaves A), IsGroupoidObject U → IsEffectiveGroupoid U)
    (hD : ∀ U : SimplicialObjectIn D, IsGroupoidObject U → IsEffectiveGroupoid U)
    {U : AugmentedParallelPair.index.{u+1} ⟶ printedPresheaves A}
    (hU : AugmentedParallelPair.IsCoequalizerDiagram U)
    (hExact : IsLeftExactAt F (U.app _ (AugmentedParallelPair.augmentationEndpoint 0)))
    [hSmall : FunctorToTypes.Small.{u} (nerve AugmentedParallelPair.PositiveIndex.{u+1})]
    (z : (printedPresheaves A) _⦋0⦌)
    (hz : simplicialRightConePoint.app _ ≫ (AugmentedParallelPair.coequalizerConeIndex ≫ U) =
      SSet.const z)
    (hGood : ∀ k : (nerve AugmentedParallelPair.PositiveIndex.{u+1}) _⦋0⦌,
      IsLeftExactAt F ((simplicialRightConeDiagram.app _ ≫
        (AugmentedParallelPair.coequalizerConeIndex ≫ U)).app _ k)) : IsLeftExactAt F z :=
  @isLeftExactAt_coequalizer_of_smallDensityCones _ _ _ _ _
    (printedYonedaEmbedding A) (hasSmallDensityCones_printedYoneda A)
    (fun d ↦ exists_colimitDiagram_functorSpaces d) (fun a ↦ isCompletelyCompact_printedYonedaVertex a.down)
    F hF hUnivC hUnivD hColim hLimits hF₀ hC hD U hU hExact hSmall z hz hGood

open GroupoidResolution DisjointCoproductPullback

set_option backward.isDefEq.respectTransparency false in
/-- Prove closure using the supplied colimit cone and its specified apex. -/
theorem stableUnderColimitsOfShape_of_cones {B C : SSet.{v}}
    (P : ObjectProperty C.HomotopyCategory)
    (h : ∀ (q : simplicialRightCone B ⟶ C) (z : C _⦋0⦌),
      IsColimitDiagram q → simplicialRightConePoint.app B ≫ q = SSet.const z →
      (∀ k : B _⦋0⦌, P (HomotopyCategory.mk ((simplicialRightConeDiagram.app B ≫ q).app (op ⦋0⦌) k))) →
      P (HomotopyCategory.mk z)) :
    StableUnderColimitsOfShape P B := by
  intro d hd c hc
  let q : simplicialRightCone B ⟶ C := (simplicialUndercategoryVertexEquiv d c).val
  let z := (simplicialUndercategoryProjection d).app (op ⦋0⦌) c
  refine h q z ((isInfinityColimit_iff_isColimitDiagram _ _).1 hc) ?_ ?_
  · rw [← SSet.yonedaEquiv_symm_zero]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change SSet.yonedaEquiv (simplicialRightConePoint.app B ≫ q) = z
    dsimp only [q, z]
    rw [simplicialUndercategoryVertexEquiv_apply_val]
    change SSet.yonedaEquiv (simplicialJoinInr B (Δ[0] : SSet.{v}) ≫
      (simplicialUndercategoryHomEquiv d Δ[0] (SSet.yonedaEquiv.symm c)).val) = _
    rw [← simplicialUndercategoryProjection_homEquiv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · intro k
    have hBase : simplicialRightConeDiagram.app B ≫ q = d :=
      (simplicialUndercategoryVertexEquiv d c).property
    rw [hBase]
    exact (mem_fullSubcategory_obj_zero P _).1 (hd _ ⟨k, rfl⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The left-exact-at vertices are closed under the Book's walking
parallel-pair colimits. The comparison passes the supplied cone to its
original augmented presentation. -/
theorem stableUnderCoequalizers_of_smallDensityCones
    {B C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (j : B ⟶ C) (hJ : HasSmallDensityCones.{u,v} j)
    (hColC : PresheafAmbient.AdmitsSmallColimits.{u,v} C)
    (hCompact : ∀ a : B _⦋0⦌, IsCompletelyCompact.{u,v} (j.app (op ⦋0⦌) a))
    (F : C ⟶ D) (hF : PresheafAmbient.PreservesSmallColimits.{u,v} F)
    (hUnivC : HasSmallUniversalColimits.{v,u} C) (hUnivD : HasSmallUniversalColimits.{v,u} D)
    (hLimits : HasZeroTruncationLimits C)
    (hC : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U)
    (hD : ∀ U : SimplicialObjectIn D, IsGroupoidObject U → IsEffectiveGroupoid U) :
    StableUnderColimitsOfShape
      (fun x ↦ IsLeftExactAt F (HomotopyCategory.objEquiv x)) CoequalizerShape := by
  apply stableUnderColimitsOfShape_of_cones
  intro q z hq hz hGood
  let shape := AugmentedParallelPair.coequalizerShapeIso.{v}
  let r := simplicialRightConeFunctor.map shape.inv ≫ q
  let e := AugmentedParallelPair.coequalizerConeIndexIso.{v}
  let U := e.inv ≫ r
  have hUeq : AugmentedParallelPair.coequalizerConeIndex ≫ U = r := by
    rw [← AugmentedParallelPair.coequalizerConeIndexIso_hom]
    exact e.hom_inv_id_assoc r
  have hU : AugmentedParallelPair.IsCoequalizerDiagram U :=
    (AugmentedParallelPair.isCoequalizerDiagram_iff_isColimitDiagram U).2
      (hUeq.symm ▸ (isColimitDiagram_restrict_iff (isCofinal_of_isIso shape.inv) q).1 hq)
  have hz' : simplicialRightConePoint.app _ ≫ (AugmentedParallelPair.coequalizerConeIndex ≫ U) =
      SSet.const z := by
    rw [hUeq]
    change simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map shape.inv ≫ q = _
    rw [← Category.assoc, ← simplicialRightConePoint.naturality]
    exact congrArg (· ≫ q) (Category.id_comp _) |>.trans hz
  have hGood' (k : (nerve AugmentedParallelPair.PositiveIndex.{v}) _⦋0⦌) :
      IsLeftExactAt F ((simplicialRightConeDiagram.app _ ≫
        (AugmentedParallelPair.coequalizerConeIndex ≫ U)).app (op ⦋0⦌) k) := by
    rw [hUeq]
    change IsLeftExactAt F ((simplicialRightConeDiagram.app _ ≫
      simplicialRightConeFunctor.map shape.inv ≫ q).app (op ⦋0⦌) k)
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, Functor.id_map]
    exact hGood _
  have he : IsLeftExactAt F (U.app (op ⦋0⦌) (AugmentedParallelPair.augmentationEndpoint 0)) := by
    let a : AugmentedParallelPair.PositiveIndex.{v} := ⟨op ⟨.degreeZero⟩, by intro h; cases h⟩
    have h := hGood' (nerveEquiv.symm a)
    have hb : simplicialRightConeDiagram.app (nerve AugmentedParallelPair.PositiveIndex.{v}) ≫
        (AugmentedParallelPair.coequalizerConeIndex ≫ U) =
        nerveMap AugmentedParallelPair.positiveInclusion ≫ U := by
      rw [← Category.assoc]
      exact congrArg (· ≫ U) (nerveCoconeDiagram_inl AugmentedParallelPair.coequalizerCocone)
    have hVertex := ConcreteCategory.congr_hom (congr_app hb (op ⦋0⦌)) (nerveEquiv.symm a)
    exact hVertex ▸ h
  let hCol0 : PresheafAmbient.AdmitsSmallColimits.{0,v} C := by
    intro K hK d
    let : FunctorToTypes.Small.{u} K := fun n ↦ _root_.small_lift.{_,u,0} (K.obj n)
    exact hColC d
  let hF0 : PresheafAmbient.PreservesSmallColimits.{0,v} F := by
    intro K hK c hc
    let : FunctorToTypes.Small.{u} K := fun n ↦ _root_.small_lift.{_,u,0} (K.obj n)
    exact hF c hc
  let hS : FunctorToTypes.Small.{u} (nerve AugmentedParallelPair.PositiveIndex.{v}) := by
    let a := simplicialRightConeDiagram.app (nerve AugmentedParallelPair.PositiveIndex.{v})
    let : Mono a := LeanFormalizations.Quasicategories.mono_inl _ _
    let : Mono (a ≫ e.hom) := mono_comp _ _
    have hSmall : FunctorToTypes.Small.{0} (nerve AugmentedParallelPair.PositiveIndex.{v}) :=
      degreewiseSmall_of_countablySmall
      (AugmentedParallelPair.countablySmall_index.{v}.of_mono (a ≫ e.hom))
    intro n
    let : Small.{0} ((nerve AugmentedParallelPair.PositiveIndex.{v}).obj n) := hSmall n
    exact _root_.small_lift.{_,u,0} _
  exact @isLeftExactAt_coequalizer_of_smallDensityCones B C D _ _ j hJ hColC hCompact
    F hF hUnivC hUnivD hCol0 hLimits hF0 hC hD U hU he hS z hz' hGood'


end HigherToposTheory
