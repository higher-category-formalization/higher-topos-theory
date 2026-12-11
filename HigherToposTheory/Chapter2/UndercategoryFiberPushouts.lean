module

public import HigherToposTheory.Chapter2.UndercategoryFibers
public import LeanFormalizations.Quasicategories.CoconeFibersPushouts

/-!
# Strict undercategory fibers over diagram pushouts

This is the successor-step pullback calculation of HTT Lemma 2.4.5.1
(April 9, 2017, printed p. 135, PDF p. 153). The Book and shared undercategories
agree over the ambient simplicial set. The comparison respects the two strict
pullback legs and commutes with same-ambient diagram restriction.

We transport [the shared pullback theorem](https://github.com/higher-category-formalization/lean-formalizations/blob/ba4c83f032682e94d5f26aae3cd195a5cb1fcdc8/LeanFormalizations/Quasicategories/CoconeFibersPushouts.lean)
by Keima Akasaka at the existing compatible pin. The homotopy-equivalence
conclusion for fully faithful ambient change remains separate.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped CategoryTheory.Prod Simplicial
open LeanFormalizations.Quasicategories (joinExtensionsProjection joinExtensionsRestrictTo
  coconeFiberRestrictTo coconeFiberRestrictTo_fst coconeFiberRestrictTo_snd
  isPullback_coconeFiberRestrictTo_of_isPushout)

universe u

namespace HigherToposTheory

noncomputable section

private def simplicialJoinUnderLeftIsoShared (K : SSet.{u}) :
    simplicialJoinUnderLeft K ≅ LeanFormalizations.Quasicategories.simplicialJoinUnderLeft K :=
  NatIso.ofComponents
    (fun T => Under.isoMk (simplicialJoinBifunctorComparison.app (K, T))
      (simplicialJoinComparison_inl K T))
    (by
      intro T U f
      apply Under.UnderMorphism.ext
      exact simplicialJoinBifunctorComparison.hom.naturality (𝟙 K ×ₘ f))

/-- The Book and shared undercategories agree via the join comparison on each simplex. -/
def simplicialUndercategoryIsoShared {K C : SSet.{u}} (p : K ⟶ C) :
    simplicialUndercategory p ≅ LeanFormalizations.Quasicategories.joinExtensions p :=
  Functor.isoWhiskerRight (NatIso.op (Functor.isoWhiskerLeft SSet.stdSimplex
    (simplicialJoinUnderLeftIsoShared K)).symm) (CategoryTheory.yoneda.obj (Under.mk p))

private theorem simplicialUndercategoryIsoShared_app_right {K C : SSet.{u}} (p : K ⟶ C)
    (d : SimplexCategoryᵒᵖ) (f : (simplicialUndercategory p).obj d) :
    ((simplicialUndercategoryIsoShared p).hom.app d f).right =
      (simplicialJoinBifunctorComparison.app (K, SSet.stdSimplex.obj d.unop)).inv ≫ f.right := rfl

/-- The comparison commutes with the target projection to the ambient simplicial set. -/
theorem simplicialUndercategoryIsoShared_projection
    {K C : SSet.{u}} (p : K ⟶ C) :
    (simplicialUndercategoryIsoShared p).hom ≫
      LeanFormalizations.Quasicategories.joinExtensionsProjection p =
      simplicialUndercategoryProjection p := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro f
  let T := SSet.stdSimplex.obj d.unop
  let x : T ⟶ simplicialUndercategory p := SSet.yonedaEquiv.symm f
  have hx := congrArg SSet.yonedaEquiv (simplicialUndercategoryProjection_homEquiv p x)
  rw [SSet.yonedaEquiv_comp, simplicialUndercategoryHomEquiv_stdSimplex_right] at hx
  have he : SSet.yonedaEquiv x = f := Equiv.apply_symm_apply _ _
  rw [he] at hx
  change SSet.yonedaEquiv
    (LeanFormalizations.Quasicategories.simplicialJoinInr K T ≫
      ((simplicialUndercategoryIsoShared p).hom.app d f).right) =
      (simplicialUndercategoryProjection p).app d f
  rw [simplicialUndercategoryIsoShared_app_right, ← simplicialJoinComparison_inr K T]
  let e := simplicialJoinBifunctorComparison.app (K, T)
  let a : simplicialJoin K T ⟶ C := f.right
  have h : (simplicialJoinInr K T ≫ e.hom) ≫ e.inv ≫ a = simplicialJoinInr K T ≫ a := by
    rw [Category.assoc, e.hom_inv_id_assoc]
  exact (congrArg SSet.yonedaEquiv h).trans hx.symm

private theorem simplicialUndercategoryIsoShared_restrict
    {A K C : SSet.{u}} (p : K ⟶ C) {r : A ⟶ C} (k : A ⟶ K) (h : k ≫ p = r) :
    simplicialUndercategoryChange p k (𝟙 C) (by rw [Category.comp_id, h]) ≫
      (simplicialUndercategoryIsoShared r).hom =
    (simplicialUndercategoryIsoShared p).hom ≫
      LeanFormalizations.Quasicategories.joinExtensionsRestrictTo k h := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro f
  apply Under.UnderMorphism.ext
  let T := SSet.stdSimplex.obj d.unop
  let x : T ⟶ simplicialUndercategory p := SSet.yonedaEquiv.symm f
  let changeMap := simplicialUndercategoryChange (r := r) p k (𝟙 C)
    (by rw [Category.comp_id, h])
  have ht := (simplicialUndercategoryHomEquiv_change p k (𝟙 C) (r := r)
    (by rw [Category.comp_id, h]) x).trans
      (congrArg (simplicialJoinBifunctor.map (k ×ₘ 𝟙 T) ≫ ·) (Category.comp_id _))
  rw [simplicialUndercategoryHomEquiv_stdSimplex_right, simplicialUndercategoryHomEquiv_stdSimplex_right,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at ht
  change ((simplicialUndercategoryIsoShared r).hom.app d (changeMap.app d f)).right =
    ((LeanFormalizations.Quasicategories.joinExtensionsRestrictTo k h).app d
      ((simplicialUndercategoryIsoShared p).hom.app d f)).right
  rw [simplicialUndercategoryIsoShared_app_right,
    LeanFormalizations.Quasicategories.joinExtensionsRestrictTo_app_right,
    simplicialUndercategoryIsoShared_app_right, ht]
  let e := simplicialJoinBifunctorComparison
  let a : simplicialJoin K T ⟶ C := f.right
  exact (Category.assoc _ _ a).symm.trans
    ((congrArg (· ≫ a) (e.inv.naturality (k ×ₘ 𝟙 T)).symm).trans (Category.assoc _ _ a))

private theorem isPullback_simplicialUndercategoryFiberShared {K C : SSet.{u}} (p : K ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    IsPullback (pullback.fst (simplicialUndercategoryProjection p) x ≫
      (simplicialUndercategoryIsoShared p).hom) (pullback.snd (simplicialUndercategoryProjection p) x)
      (joinExtensionsProjection p) x := by
  refine (IsPullback.of_hasPullback (simplicialUndercategoryProjection p) x).of_iso
    (Iso.refl (simplicialUndercategoryFiber p x)) (simplicialUndercategoryIsoShared p)
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (simplicialUndercategoryIsoShared_projection p).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparison on actual strict fibers over the same chosen vertex. -/
def simplicialUndercategoryFiberIsoShared {K C : SSet.{u}} (p : K ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategoryFiber p x ≅ pullback (joinExtensionsProjection p) x :=
  (isPullback_simplicialUndercategoryFiberShared p x).isoPullback

/-- The strict-fiber comparison is induced by the undercategory comparison on the first leg. -/
@[reassoc]
theorem simplicialUndercategoryFiberIsoShared_fst {K C : SSet.{u}} (p : K ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (simplicialUndercategoryFiberIsoShared p x).hom ≫ pullback.fst (joinExtensionsProjection p) x =
      pullback.fst (simplicialUndercategoryProjection p) x ≫ (simplicialUndercategoryIsoShared p).hom :=
  (isPullback_simplicialUndercategoryFiberShared p x).isoPullback_hom_fst

/-- The strict-fiber comparison preserves the selected point leg. -/
theorem simplicialUndercategoryFiberIsoShared_snd {K C : SSet.{u}} (p : K ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (simplicialUndercategoryFiberIsoShared p x).hom ≫ pullback.snd (joinExtensionsProjection p) x =
      pullback.snd (simplicialUndercategoryProjection p) x :=
  (isPullback_simplicialUndercategoryFiberShared p x).isoPullback_hom_snd

/-- The actual same-ambient restriction with an explicit identification of the target diagram. -/
abbrev simplicialUndercategoryFiberRestrictTo {A K C : SSet.{u}} (p : K ⟶ C) {r : A ⟶ C}
    (k : A ⟶ K) (h : k ≫ p = r) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategoryFiber p x ⟶ simplicialUndercategoryFiber r x :=
  simplicialUndercategoryFiberChange p k (𝟙 C) (by rw [Category.comp_id, h]) x (Category.comp_id x)

/-- Comparing the actual strict fibers commutes with their restrictions. -/
theorem simplicialUndercategoryFiberIsoShared_restrict {A K C : SSet.{u}} (p : K ⟶ C)
    {r : A ⟶ C} (k : A ⟶ K) (h : k ≫ p = r) (x : C _⦋0⦌) :
    (simplicialUndercategoryFiberIsoShared p (SSet.const x)).hom ≫ coconeFiberRestrictTo k h x =
      simplicialUndercategoryFiberRestrictTo p k h (SSet.const x) ≫
        (simplicialUndercategoryFiberIsoShared r (SSet.const x)).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, coconeFiberRestrictTo_fst, simplicialUndercategoryFiberIsoShared_fst,
      simplicialUndercategoryFiberIsoShared_fst_assoc, simplicialUndercategoryFiberRestrictTo,
      simplicialUndercategoryFiberChange_fst_assoc, simplicialUndercategoryIsoShared_restrict p k h]
  · simp only [Category.assoc, coconeFiberRestrictTo_snd, simplicialUndercategoryFiberIsoShared_snd,
      simplicialUndercategoryFiberRestrictTo, simplicialUndercategoryFiberChange_snd]

/-- Strict vertex fibers send any pushout of diagram shapes to a pullback
under the actual same-ambient restriction maps. -/
theorem isPullback_simplicialUndercategoryFiberRestrictTo_of_isPushout
    {A K L P C : SSet.{u}} {i : A ⟶ K} {j : A ⟶ L} {a : K ⟶ P} {b : L ⟶ P} (h : IsPushout i j a b)
    {p : P ⟶ C} {pK : K ⟶ C} {pL : L ⟶ C} {pA : A ⟶ C}
    (ha : a ≫ p = pK) (hb : b ≫ p = pL) (hi : i ≫ pK = pA) (hj : j ≫ pL = pA)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    IsPullback (simplicialUndercategoryFiberRestrictTo p a ha x) (simplicialUndercategoryFiberRestrictTo p b hb x)
      (simplicialUndercategoryFiberRestrictTo pK i hi x) (simplicialUndercategoryFiberRestrictTo pL j hj x) := by
  obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
  rw [SSet.yonedaEquiv_symm_zero]
  let e := fun {U : SSet.{u}} (q : U ⟶ C) => simplicialUndercategoryFiberIsoShared q (SSet.const y)
  exact (isPullback_coconeFiberRestrictTo_of_isPushout h ha hb hi hj y).of_iso'
    (e p) (e pK) (e pL) (e pA)
    (simplicialUndercategoryFiberIsoShared_restrict p a ha y)
    (simplicialUndercategoryFiberIsoShared_restrict p b hb y)
    (simplicialUndercategoryFiberIsoShared_restrict pK i hi y)
    (simplicialUndercategoryFiberIsoShared_restrict pL j hj y)

end

end HigherToposTheory
