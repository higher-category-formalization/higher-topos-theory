module

public import HigherToposTheory.Chapter6.RealizationFreeColimit
public import Mathlib.CategoryTheory.ShrinkYoneda
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# A strict simplicial arrow from the original prism

For [HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697),
use the same cylinder as `pointedPrismTransport`: the source total maps into
the total over the entire prism. Both are over the ordinary index by forgetting
the time coordinate. The relative-nerve left adjoint makes this a strict
arrow whose two colimits are those very totals. No rectification of the
endpoints in isolation, or choice of a map of their replacements, is needed.

This construction is uniform in the classifier `P`; for spaces take
`pointedSpacesProjection`. The input `e` changes only the presentation of
the index (for simplicial objects use the lifted nerve of `AsSmall Δᵒᵖ`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst)
open scoped Simplicial

universe u

namespace HigherToposTheory.RealizationConnectivity.PrismSupply

open RelativeNerve

abbrev Index := AsSmall.{u} SimplexCategoryᵒᵖ
abbrev Base := (SSet.uliftFunctor.{u+1,u}).obj (nerve Index.{u})

variable {K E S : SSet.{u+1}} (P : E ⟶ S) (e : K ≅ Base.{u})
  (b : K ⟶ (ihom (Δ[1] : SSet.{u+1})).obj S)

/-- The *original* transformation, with the time coordinate on the right. -/
abbrev prism := (β_ K (Δ[1] : SSet.{u+1})).hom ≫ uncurry b

abbrev source := SSet.ι₀ ≫ prism b

/-- The actual first inclusion used for transport of pointed totals. -/
@[expose] def inclusion : pullback P (source b) ⟶ pullback P (prism b) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ SSet.ι₀)
    (by rw [Category.assoc]; exact pullback.condition)

/-- Forget time on the index, not on the total. -/
@[expose] def projection : pullback P (prism b) ⟶ Base.{u} :=
  pullback.snd _ _ ≫ fst _ _ ≫ e.hom

@[reassoc] theorem inclusion_projection :
    inclusion P b ≫ projection P e b = pullback.snd _ _ ≫ e.hom := by
  rw [inclusion, projection, pullback.lift_snd_assoc, Category.assoc, SSet.ι₀_fst_assoc]

theorem inclusion_mono : Mono (inclusion P b) where
  right_cancellation := by
    intro A f g h
    apply pullback.hom_ext
    · simpa [inclusion] using congrArg (· ≫ pullback.fst P (prism b)) h
    · simpa [inclusion] using congrArg (· ≫ pullback.snd P (prism b) ≫ fst _ _) h

/-- Descend an actual projection to the small index. -/
@[expose] def smallOver {T : SSet.{u+1}} [FunctorToTypes.Small.{u} T] (p : T ⟶ Base.{u}) :
    Over (nerve Index.{u}) :=
  Over.mk (X := nerve Index.{u}) (Y := FunctorToTypes.shrink.{u} T)
    { app := fun d ↦ ↾fun x ↦ (p.app d ((equivShrink (T.obj d)).symm x)).down
      naturality := by
        intro d r f
        apply ConcreteCategory.hom_ext
        intro x
        change (p.app r ((equivShrink (T.obj r)).symm (equivShrink (T.obj r)
          (T.map f ((equivShrink (T.obj d)).symm x))))).down = _
        rw [Equiv.symm_apply_apply, p.naturality_apply]
        rfl }

variable [FunctorToTypes.Small.{u} (pullback P (source b))]
         [FunctorToTypes.Small.{u} (pullback P (prism b))]

abbrev start := smallOver (pullback.snd P (source b) ≫ e.hom)
abbrev total := smallOver (projection P e b)

/-- The inclusion lives over the *same* nerve, even after shrinking. -/
@[expose] def overMap : start P e b ⟶ total P e b :=
  Over.homMk (FunctorToTypes.shrinkMap.{u} (inclusion P b)) (by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    let y := (equivShrink ((pullback P (source b)).obj d)).symm x
    change ((projection P e b).app d ((equivShrink _).symm
      (equivShrink _ ((inclusion P b).app d y)))).down = _
    rw [Equiv.symm_apply_apply, ← NatTrans.comp_app_apply, inclusion_projection]
    rfl)

/-- A monomorphism on the slice, as required by the projective cofibration
lemma for the relative-nerve adjunction. -/
theorem overMap_mono : Mono (overMap P e b).left := by
  change Mono (FunctorToTypes.shrinkMap.{u} (inclusion P b))
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  have h := (NatTrans.mono_iff_mono_app _).1 (inclusion_mono P b) d
  apply (mono_iff_injective _).2
  intro x y hxy
  apply (equivShrink ((pullback P (source b)).obj d)).symm.injective
  apply (mono_iff_injective _).1 h
  apply (equivShrink ((pullback P (prism b)).obj d)).injective
  exact hxy

/-- Strict diagram on the original simplex category, not its raised copy. -/
abbrev diagram (X : Over (nerve Index.{u})) :=
  (AsSmall.up : SimplexCategoryᵒᵖ ⥤ Index.{u}) ⋙ leftAdjointFunctor.obj X

@[expose] def legs (X : Over (nerve Index.{u})) : Cocone (diagram X) :=
  (freeCocone X).whisker AsSmall.up

def legsIsColimit (X : Over (nerve Index.{u})) : IsColimit (legs X) :=
  (freeCoconeIsColimit X).whiskerEquivalence AsSmall.equiv

/-- A single strict natural transformation attached to `b`. -/
@[expose] def arrow : diagram (start P e b) ⟶ diagram (total P e b) :=
  Functor.whiskerLeft AsSmall.up (leftAdjointFunctor.map (overMap P e b))

theorem arrow_legs (k : SimplexCategoryᵒᵖ) :
    (legs (start P e b)).ι.app k ≫ FunctorToTypes.shrinkMap.{u} (inclusion P b) =
      (arrow P e b).app k ≫ (legs (total P e b)).ι.app k :=
  freeCocone_naturality (overMap P e b) (AsSmall.up.obj k)

/-- The two canonical comparison isomorphisms on ordinary colimits. -/
def colimitIso (X : Over (nerve Index.{u})) : colimit (diagram X) ≅ X.left :=
  (colimit.isColimit _).coconePointUniqueUpToIso (legsIsColimit X)

@[reassoc] theorem ι_colimitIso (X : Over (nerve Index.{u})) (k : SimplexCategoryᵒᵖ) :
    colimit.ι (diagram X) k ≫ (colimitIso X).hom = (legs X).ι.app k :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (legsIsColimit X) k

/-- The *map*, not just the source and target, is the inclusion of totals. -/
theorem colimMap_arrow :
    colimMap (arrow P e b) ≫ (colimitIso (total P e b)).hom =
      (colimitIso (start P e b)).hom ≫ FunctorToTypes.shrinkMap.{u} (inclusion P b) := by
  apply colimit.hom_ext
  intro k
  rw [← Category.assoc, show colimit.ι _ k ≫ colimMap (arrow P e b) =
    (arrow P e b).app k ≫ colimit.ι _ k from colimit.ι_map _ k,
    Category.assoc, ι_colimitIso]
  exact (arrow_legs P e b k).symm.trans
    (ι_colimitIso_assoc (start P e b) k (FunctorToTypes.shrinkMap.{u} (inclusion P b))).symm

end HigherToposTheory.RealizationConnectivity.PrismSupply
