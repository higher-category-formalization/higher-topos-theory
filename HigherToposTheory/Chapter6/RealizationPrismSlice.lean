module

public import HigherToposTheory.Chapter6.RealizationPrismWeighted
public import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
import all HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
import all HigherToposTheory.Chapter2.ProductSimplexTests
import all HigherToposTheory.Chapter6.PointedRealizationTransport
import HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Evaluating the strict arrow on the slice

For [HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697),
each strict component is the initial inclusion on pointed totals for the
prism restricted to the ordinary slice. The target uses the *whole* prism,
so the pullback along the slice projection must also retain its time coordinate.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RealizationConnectivity.PrismSupply

open RelativeNerve

local notation "P" => pointedSpacesProjection

variable {K A : SSet.{u+1}}

private theorem totalMap_pullback (q : K ⟶ spaces.{u}) (i : A ⟶ K)
    (r : A ⟶ spaces.{u}) (h : i ≫ q = r) :
    IsPullback (pointedTotalMap r q i h) (pullback.snd P r) (pullback.snd P q) i := by
  subst r
  apply IsPullback.of_right _ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback P q)
  rw [pullback.lift_fst]
  exact IsPullback.of_hasPullback _ _

variable (e : K ≅ Base.{u}) (c : Index.{u})

/-- The ordinary slice projection in the original universe and presentation. -/
abbrev sliceMap := (SSet.uliftFunctor.{u+1,u}).map (nerveMap (Over.forget c)) ≫ e.inv

private theorem lifted_pullback {T : SSet.{u+1}} [FunctorToTypes.Small.{u} T] (p : T ⟶ Base.{u}) :
    IsPullback ((SSet.uliftFunctor.{u+1,u}).map (leftAdjointValueToInput (smallOver p) c) ≫
        (simplicialShrinkLiftIsoMax.{u,u+1} T).hom)
      ((SSet.uliftFunctor.{u+1,u}).map (leftAdjointValueToOverNerve (smallOver p) c)) (p ≫ e.inv) (sliceMap e c) := by
  let : PreservesLimitsOfShape WalkingCospan (SSet.uliftFunctor.{u+1,u}) := by unfold SSet.uliftFunctor; infer_instance
  apply ((isPullback_leftAdjointValue (smallOver p) c).map (SSet.uliftFunctor.{u+1,u})).of_iso
    (Iso.refl _) (simplicialShrinkLiftIsoMax.{u,u+1} T) (Iso.refl _) e.symm
  · rw [Iso.refl_hom, Category.id_comp]
  · simp
  · rw [← Category.assoc]
    congr 1
  · rw [Iso.refl_hom, Category.id_comp]; rfl

variable (b : K ⟶ (ihom Δ[1]).obj spaces.{u})

attribute [local instance] smallTotal smallCylinder

theorem restriction_zero (i : A ⟶ K) :
    SSet.ι₀ ≫ (i ▷ Δ[1]) ≫ prism b = i ≫ source b := SSet.ι₀_comp_assoc i _

/-- The initial inclusion for an arbitrary restriction of the prism. -/
@[expose] def restrictedInclusion (i : A ⟶ K) :=
  pointedTotalMap (i ≫ source b) ((i ▷ Δ[1]) ≫ prism b) SSet.ι₀ (restriction_zero b i)

private theorem restricted_square (i : A ⟶ K) :
    pointedTotalMap (i ≫ source b) (source b) i rfl ≫ inclusion P b =
      restrictedInclusion b i ≫ pointedTotalMap ((i ▷ Δ[1]) ≫ prism b) (prism b) (i ▷ Δ[1]) rfl := by
  apply pullback.hom_ext <;> simp [restrictedInclusion, pointedTotalMap, inclusion]

variable [FunctorToTypes.Small.{u} K]

/-- Both vertical comparisons are the canonical isomorphisms of pullbacks.
Their square is checked on the original total and on the slice separately. -/
def componentIso :
    Arrow.mk ((SSet.uliftFunctor.{u+1,u}).map ((leftAdjointFunctor.map (overMap P e b)).app c)) ≅
      Arrow.mk (restrictedInclusion b (sliceMap e c)) := by
  let i := sliceMap e c
  let j := i ▷ (Δ[1] : SSet.{u+1})
  have h := lifted_pullback e c (pullback.snd P (source b) ≫ e.hom)
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  have k := lifted_pullback e c (projection P e b)
  rw [projection, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id] at k
  have h' := totalMap_pullback (source b) i _ rfl
  have k' := (totalMap_pullback (prism b) j _ rfl).paste_vert (isPullback_whiskerRight_fst i)
  refine Arrow.isoMk (IsPullback.isoIsPullback _ _ h h') (IsPullback.isoIsPullback _ _ k k') ?_
  simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]
  apply k'.hom_ext
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    erw [IsPullback.isoIsPullback_hom_fst _ _ k k', ← restricted_square b i,
      ← Category.assoc, IsPullback.isoIsPullback_hom_fst _ _ h h', Category.assoc,
      ← simplicialShrinkLiftIsoMax_naturality.{u,u+1} (inclusion P b),
      ← Category.assoc, ← Functor.map_comp]
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    erw [IsPullback.isoIsPullback_hom_snd _ _ k k']
    have hs : restrictedInclusion b i ≫ pullback.snd P (j ≫ prism b) ≫ fst _ _ =
        pullback.snd P (i ≫ source b) := by
      rw [restrictedInclusion, pointedTotalMap, pullback.lift_snd_assoc, Category.assoc (pullback.snd _ _),
        SSet.ι₀_fst, Category.comp_id]
    erw [hs, IsPullback.isoIsPullback_hom_snd, ← Functor.map_comp]
    rfl

end HigherToposTheory.RealizationConnectivity.PrismSupply
