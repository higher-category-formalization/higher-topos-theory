module

public import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import LeanFormalizations.Quasicategories.DiscreteDiagrams
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Overcategories of coproduct diagrams

The Book overcategory of a diagram on a coproduct is the product of the
component overcategories over the ambient simplicial set. Joining a probe
on the left preserves the coproduct under the probe. The product lift glues
the component extensions under their shared source map.

For a discrete shape the components are the point slices. This identifies
the cones to compare with the slice at a proposed product object in
[HTT Proposition 5.3.3.3(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412),
using the join characterization of [HTT Proposition 1.2.9.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=60).
-/

public section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {I : Type u} {K : I → SSet.{u}} {P C : SSet.{u}}

/-- The actual diagram restrictions, regarded as arrows over the ambient simplicial set. -/
@[expose]
def simplicialOvercategoryRestrictionFan (a : ∀ i, K i ⟶ P) (p : P ⟶ C)
    (q : ∀ i, K i ⟶ C) (h : ∀ i, a i ≫ p = q i) :
    Fan (fun i ↦ Over.mk (simplicialOvercategoryProjection (q i))) :=
  Fan.mk (Over.mk (simplicialOvercategoryProjection p)) fun i ↦
    Over.homMk (simplicialOvercategoryRestrict (a i) (h i))
      (simplicialOvercategoryRestrict_projection (a i) (h i))

private def overcategoryProbe {K : SSet.{u}} (q : K ⟶ C) {Y : Over C}
    (f : Y ⟶ Over.mk (simplicialOvercategoryProjection q)) :
    (simplicialJoinUnderLeft Y.left).obj K ⟶ Under.mk Y.hom :=
  Under.homMk (simplicialOvercategoryHomEquiv q Y.left f.left).val
    ((simplicialOvercategoryProjection_homEquiv q f.left).symm.trans (Over.w f))

/-- Actual restrictions out of the overcategory of a coproduct exhibit it as a
product in the ordinary category of simplicial sets over the ambient simplicial set. -/
def isLimit_simplicialOvercategoryRestrictionFan (a : ∀ i, K i ⟶ P)
    (ha : IsColimit (Cofan.mk P a)) (p : P ⟶ C) (q : ∀ i, K i ⟶ C)
    (h : ∀ i, a i ≫ p = q i) :
    IsLimit (simplicialOvercategoryRestrictionFan a p q h) := by
  let t := simplicialOvercategoryRestrictionFan a p q h
  have liftExists (s : Fan (fun i ↦ Over.mk (simplicialOvercategoryProjection (q i)))) :
      ∃ m : s.pt ⟶ t.pt, ∀ i, m ≫ t.proj i = s.proj i := by
    let Y := s.pt
    let J := simplicialJoinUnderLeft Y.left
    let := simplicialJoinUnderLeft_preservesColimitsOfShape (Discrete I) Y.left
    let H := isColimitCofanMkObjOfIsColimit J K a ha
    let z (i : I) := overcategoryProbe (q i) (s.proj i)
    let l := Cofan.IsColimit.desc H z
    let g : simplicialJoin Y.left P ⟶ C := l.right
    have hg (i : I) : simplicialJoinBifunctor.map (𝟙 Y.left ×ₘ a i) ≫ g = (z i).right :=
      congrArg (fun f ↦ f.right) (Cofan.IsColimit.fac H z i)
    have hr : simplicialJoinInr Y.left P ≫ g = p := by
      apply Cofan.IsColimit.hom_ext ha
      intro i
      change a i ≫ (simplicialJoinInr Y.left P ≫ g) = a i ≫ p
      rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 Y.left) (a i), Category.assoc, hg]
      exact (simplicialOvercategoryHomEquiv (q i) Y.left (s.proj i).left).property.trans (h i).symm
    let f := (simplicialOvercategoryHomEquiv p Y.left).symm ⟨g, hr⟩
    have hf : (simplicialOvercategoryHomEquiv p Y.left f).val = g :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hw : f ≫ simplicialOvercategoryProjection p = Y.hom := by
      rw [simplicialOvercategoryProjection_homEquiv, hf]
      exact Under.w l
    refine ⟨Over.homMk f hw, fun i ↦ ?_⟩
    apply Over.OverMorphism.ext
    change f ≫ simplicialOvercategoryRestrict (a i) (h i) = (s.proj i).left
    apply (simplicialOvercategoryHomEquiv (q i) Y.left).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict, hf]
    exact hg i
  refine Fan.IsLimit.mk t (fun s ↦ (liftExists s).choose) (fun s ↦ (liftExists s).choose_spec) ?_
  intro s m hm
  let Y := s.pt
  let J := simplicialJoinUnderLeft Y.left
  let := simplicialJoinUnderLeft_preservesColimitsOfShape (Discrete I) Y.left
  let H := isColimitCofanMkObjOfIsColimit J K a ha
  let n := (liftExists s).choose
  let f : Y.left ⟶ simplicialOvercategory p := m.left
  let g : Y.left ⟶ simplicialOvercategory p := n.left
  have hr (i : I) : f ≫ simplicialOvercategoryRestrict (a i) (h i) =
      g ≫ simplicialOvercategoryRestrict (a i) (h i) :=
    congrArg (fun f ↦ f.left) ((hm i).trans ((liftExists s).choose_spec i).symm)
  have he : overcategoryProbe p m = overcategoryProbe p n := by
    apply Cofan.IsColimit.hom_ext H
    intro i
    apply Under.UnderMorphism.ext
    change simplicialJoinBifunctor.map (𝟙 Y.left ×ₘ a i) ≫
        (simplicialOvercategoryHomEquiv p Y.left f).val =
      simplicialJoinBifunctor.map (𝟙 Y.left ×ₘ a i) ≫
        (simplicialOvercategoryHomEquiv p Y.left g).val
    rw [← simplicialOvercategoryHomEquiv_restrict _ (h i),
      ← simplicialOvercategoryHomEquiv_restrict _ (h i), hr]
  apply Over.OverMorphism.ext
  change f = g
  apply (simplicialOvercategoryHomEquiv p Y.left).injective
  apply Subtype.ext
  exact congrArg (fun f ↦ f.right) he

/-- The same product on strict fibers over a specified source vertex. The legs
are the actual fiber restrictions. -/
def isLimit_simplicialOvercategoryFiberRestrictionFan (a : ∀ i, K i ⟶ P)
    (ha : IsColimit (Cofan.mk P a)) (p : P ⟶ C) (q : ∀ i, K i ⟶ C)
    (h : ∀ i, a i ≫ p = q i) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    IsLimit (Fan.mk (simplicialOvercategoryFiber p x)
      (fun i ↦ simplicialOvercategoryFiberRestrict (a i) (h i) x)) := by
  let t := simplicialOvercategoryRestrictionFan a p q h
  let e : Over (Δ[0] : SSet.{u}) ≌ SSet.{u} :=
    Over.equivalenceOfIsTerminal SSet.stdSimplex.isTerminalObj₀
  let F := Over.pullback x ⋙ Over.forget _
  let : PreservesLimits (Over.forget (Δ[0] : SSet.{u})) :=
    inferInstanceAs (PreservesLimits e.functor)
  have hmap (i : I) : F.map (t.proj i) = simplicialOvercategoryFiberRestrict (a i) (h i) x := by
    apply pullback.hom_ext
    · simp only [F, Functor.comp_map, Over.forget_map, Over.pullback_map_left, pullback.lift_fst]
      change pullback.fst (simplicialOvercategoryProjection p) x ≫
          simplicialOvercategoryRestrict (a i) (h i) =
        simplicialOvercategoryFiberRestrict (a i) (h i) x ≫ _
      exact (simplicialOvercategoryFiberRestrict_fst (a i) (h i) x).symm
    · simp only [F, Functor.comp_map, Over.forget_map, Over.pullback_map_left, pullback.lift_snd]
      exact (simplicialOvercategoryFiberRestrict_snd (a i) (h i) x).symm
  have hc := isLimitFanMkObjOfIsLimit F (fun i ↦ Over.mk (simplicialOvercategoryProjection (q i)))
    t.proj (isLimit_simplicialOvercategoryRestrictionFan a ha p q h)
  change IsLimit (Fan.mk (F.obj t.pt) (fun i ↦ simplicialOvercategoryFiberRestrict (a i) (h i) x))
  simpa only [hmap] using hc

/-- The inclusion of one point in the discrete simplicial set on `I`. -/
@[expose]
def discreteSimplicialPoint (i : I) : (Δ[0] : SSet.{u}) ⟶ (SimplicialObject.const (Type u)).obj I :=
  SSet.yonedaEquiv.symm i

/-- The discrete shape is the coproduct of its points, including for an empty index type. -/
def isColimit_discreteSimplicialPoints :
    IsColimit (Cofan.mk ((SimplicialObject.const (Type u)).obj I) (discreteSimplicialPoint (I := I))) := by
  refine Cofan.IsColimit.mk _ (fun s ↦
    (LeanFormalizations.Quasicategories.constHomEquiv I s.pt).symm
      (fun i ↦ SSet.yonedaEquiv (s.inj i))) ?_ ?_
  · intro s i
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (discreteSimplicialPoint i ≫ _) = _
    rw [discreteSimplicialPoint, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    change (LeanFormalizations.Quasicategories.constHomEquiv I s.pt)
      ((LeanFormalizations.Quasicategories.constHomEquiv I s.pt).symm
        (fun j ↦ SSet.yonedaEquiv (s.inj j))) i = _
    rw [Equiv.apply_symm_apply]
  · intro s f hf
    apply (LeanFormalizations.Quasicategories.constHomEquiv I s.pt).injective
    rw [Equiv.apply_symm_apply]
    funext i
    have hi := congrArg SSet.yonedaEquiv (hf i)
    change SSet.yonedaEquiv (discreteSimplicialPoint i ≫ f) = _ at hi
    rwa [discreteSimplicialPoint, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply] at hi

/-- The overcategory of a discrete diagram is the product over its ambient simplicial
set of the slices at its vertex maps. The legs restrict to the corresponding points. -/
def isLimit_simplicialOvercategoryDiscrete (p : (SimplicialObject.const (Type u)).obj I ⟶ C) :
    IsLimit (simplicialOvercategoryRestrictionFan discreteSimplicialPoint p
      (fun i ↦ discreteSimplicialPoint i ≫ p) (fun _ ↦ rfl)) :=
  isLimit_simplicialOvercategoryRestrictionFan discreteSimplicialPoint
    isColimit_discreteSimplicialPoints p _ (fun _ ↦ rfl)

end

end HigherToposTheory
