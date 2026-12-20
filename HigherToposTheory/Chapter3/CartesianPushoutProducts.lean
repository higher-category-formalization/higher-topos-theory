module

public import HigherToposTheory.Chapter3.CartesianEquivalenceExteriorProduct
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import HigherToposTheory.Chapter3.CartesianEquivalenceBaseIso
import HigherToposTheory.Chapter3.MarkedMappingPushouts
import HigherToposTheory.Chapter3.SharpMappingFibration
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Cartesian equivalences of exterior pushout-products

[HTT Corollary 3.1.4.3, printed p. 161](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=179),
with the correction recorded in [Hub #2625](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2625).
For maps `f : A ⟶ B` over `S` and `g : A' ⟶ B'` over `T`, the common corner is
`A × A'` and the target is `B × B'`, all over `S × T`. Triviality applies if
either input is a Cartesian equivalence.

Restriction into a naturally marked Cartesian fibration sends the pushout square
to a pullback of sharp mapping spaces. A Cartesian-equivalent cofibration
induces a trivial Kan fibration on these spaces, and its pullback is again trivial.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open HomotopicalAlgebra LeanFormalizations.Quasicategories MorphismProperty
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.MarkedSSet

variable {S T : SSet.{u}}

/-- The map on exterior products with the first factor fixed. -/
noncomputable def exteriorProductSecond (X : MarkedSSetOver S)
    {Y Z : MarkedSSetOver T} (g : Y ⟶ Z) :
    (exteriorProduct Y).obj X ⟶ (exteriorProduct Z).obj X :=
  Over.homMk (X.left ◁ g.left) (by
    apply MarkedSSet.hom_ext
    change (X.left ◁ g.left).hom ≫ (X.hom.hom ⊗ₘ Z.hom.hom) = X.hom.hom ⊗ₘ Y.hom.hom
    rw [whiskerLeft_hom]
    exact (whiskerLeft_comp_tensorHom X.hom.hom g.left.hom Z.hom.hom).trans
      (congrArg (fun k : Y.left.obj ⟶ T ↦ X.hom.hom ⊗ₘ k) (congrArg Hom.hom (Over.w g))))

/-- Exterior product over two bases as a curried bifunctor. Fixing the second
factor recovers `exteriorProduct`. -/
noncomputable def exteriorProductBifunctor (S T : SSet.{u}) :
    MarkedSSetOver S ⥤ MarkedSSetOver T ⥤ MarkedSSetOver (S ⊗ T) :=
  (show MarkedSSetOver T ⥤ MarkedSSetOver S ⥤ MarkedSSetOver (S ⊗ T) from
    { obj := exteriorProduct
      map := fun g ↦
        { app := fun X ↦ exteriorProductSecond X g
          naturality := by
            intro X X' f
            apply Over.OverMorphism.ext
            exact (whisker_exchange f.left g.left).symm }
      map_id := by
        intro Y
        ext : 1
        funext X
        apply Over.OverMorphism.ext
        exact whiskerLeft_id X.left Y.left
      map_comp := by
        intro Y Z W g h
        ext : 1
        funext X
        apply Over.OverMorphism.ext
        exact whiskerLeft_comp X.left g.left h.left }).flip

variable {A B : MarkedSSetOver S} {A' B' : MarkedSSetOver T}

/-- The exterior pushout-product square in the marked slice over `S × T`. -/
noncomputable def exteriorPushoutProduct (f : A ⟶ B) (g : A' ⟶ B') :
    (exteriorProductBifunctor S T).PushoutObjObj f g :=
  Functor.PushoutObjObj.ofHasPushout _ f g

/-- Forgetting the base exhibits the same pushout-product on the original
marked maps, with the actual coprojections and comparison arrow. -/
noncomputable def exteriorPushoutProductForget (f : A ⟶ B) (g : A' ⟶ B') :
    (curriedTensor MarkedSSet.{u}).PushoutObjObj f.left g.left where
  pt := (exteriorPushoutProduct f g).pt.left
  inl := (exteriorPushoutProduct f g).inl.left
  inr := (exteriorPushoutProduct f g).inr.left
  isPushout := (exteriorPushoutProduct f g).isPushout.map (Over.forget _)
  ι := (exteriorPushoutProduct f g).ι.left
  inl_ι := congrArg Over.Hom.left (exteriorPushoutProduct f g).inl_ι
  inr_ι := congrArg Over.Hom.left (exteriorPushoutProduct f g).inr_ι

private noncomputable def underlyingExteriorPushoutProduct (f : A ⟶ B) (g : A' ⟶ B') :
    (curriedTensor SSet.{u}).PushoutObjObj f.left.hom g.left.hom where
  pt := (exteriorPushoutProductForget f g).pt.obj
  inl := (exteriorPushoutProductForget f g).inl.hom
  inr := (exteriorPushoutProductForget f g).inr.hom
  isPushout := by
    let sq := exteriorPushoutProductForget f g
    have h := sq.isPushout.map forget
    change IsPushout (f.left ▷ A'.left).hom (A.left ◁ g.left).hom sq.inl.hom sq.inr.hom at h
    simpa only [curriedTensor_map_app, curriedTensor_obj_map, whiskerLeft_hom,
      whiskerRight_hom] using! h
  ι := (exteriorPushoutProductForget f g).ι.hom
  inl_ι := by
    simpa only [curriedTensor_obj_obj, curriedTensor_obj_map, comp_hom, tensorObj_obj, whiskerLeft_hom] using
      congrArg Hom.hom (exteriorPushoutProductForget f g).inl_ι
  inr_ι := by
    simpa only [curriedTensor_obj_obj, curriedTensor_map_app, comp_hom, tensorObj_obj, whiskerRight_hom] using
      congrArg Hom.hom (exteriorPushoutProductForget f g).inr_ι

private theorem mono_tensorHom {X X' Y Y' : SSet.{u}} (a : X ⟶ X') (b : Y ⟶ Y')
    [Mono a] [Mono b] : Mono (a ⊗ₘ b) := by
  constructor
  intro P l r h
  apply CartesianMonoidalCategory.hom_ext
  · apply (cancel_mono a).1
    simpa only [Category.assoc, tensorHom_fst] using congrArg (· ≫ fst X' Y') h
  · apply (cancel_mono b).1
    simpa only [Category.assoc, tensorHom_snd] using congrArg (· ≫ snd X' Y') h

private theorem cofibrations_exteriorProduct (Z : MarkedSSetOver T) (f : A ⟶ B)
    (hf : cofibrations f.left) : cofibrations ((exteriorProduct Z).map f).left := by
  let : Mono f.left.hom := (cofibrations_iff _).1 hf
  change Mono (f.left ▷ Z.left).hom
  rw [whiskerRight_hom, ← tensorHom_id]
  exact mono_tensorHom _ _

private theorem cofibrations_exteriorProductSecond (X : MarkedSSetOver S) (g : A' ⟶ B')
    (hg : cofibrations g.left) : cofibrations (exteriorProductSecond X g).left := by
  let : Mono g.left.hom := (cofibrations_iff _).1 hg
  change Mono (X.left ◁ g.left).hom
  rw [whiskerLeft_hom, ← id_tensorHom]
  exact mono_tensorHom _ _

private noncomputable def exteriorProductBraiding (X : MarkedSSetOver S) (Y : MarkedSSetOver T) :
    (exteriorProduct Y).obj X ≅
      (Over.map (sharp.map (β_ T S).hom)).obj ((exteriorProduct X).obj Y) :=
  Over.isoMk (β_ X.left Y.left) (by
    apply MarkedSSet.hom_ext
    have h (U V : MarkedSSet.{u}) : (β_ U V).hom.hom = (β_ U.obj V.obj).hom := by
      apply CartesianMonoidalCategory.hom_ext
      · have h := congrArg Hom.hom (braiding_hom_fst U V)
        simp only [comp_hom, fst_hom, snd_hom] at h
        exact h.trans (braiding_hom_fst U.obj V.obj).symm
      · have h := congrArg Hom.hom (braiding_hom_snd U V)
        simp only [comp_hom, fst_hom, snd_hom] at h
        exact h.trans (braiding_hom_snd U.obj V.obj).symm
    change (β_ X.left Y.left).hom.hom ≫
      ((Y.hom.hom ⊗ₘ X.hom.hom) ≫ (β_ T S).hom) = X.hom.hom ⊗ₘ Y.hom.hom
    rw [h]
    change (β_ X.left.obj Y.left.obj).hom ≫
      ((Y.hom.hom ⊗ₘ X.hom.hom) ≫ (β_ T S).hom) = X.hom.hom ⊗ₘ Y.hom.hom
    rw [BraidedCategory.braiding_naturality, ← Category.assoc]
    simp)

private theorem isCartesianEquivalence_exteriorProductSecond (X : MarkedSSetOver S)
    (g : A' ⟶ B') (hg : IsCartesianEquivalence g) :
    IsCartesianEquivalence (exteriorProductSecond X g) := by
  have h := (isCartesianEquivalence_map_baseIso_iff (β_ T S) ((exteriorProduct X).map g)).2
    (isCartesianEquivalence_exteriorProduct X hg)
  have sq : CommSq (exteriorProductSecond X g) (exteriorProductBraiding X A').hom
      (exteriorProductBraiding X B').hom
      ((Over.map (sharp.map (β_ T S).hom)).map ((exteriorProduct X).map g)) := by
    constructor
    apply Over.OverMorphism.ext
    exact BraidedCategory.braiding_naturality_right X.left g.left
  exact (cartesianEquivalences (S ⊗ T)).of_postcomp _ _
    (isCartesianEquivalence_of_isIso (exteriorProductBraiding X B').hom)
    (sq.w.symm ▸ (cartesianEquivalences (S ⊗ T)).comp_mem _ _
      (isCartesianEquivalence_of_isIso (exteriorProductBraiding X A').hom) h)

private theorem isCartesianEquivalence_pushoutCoprojection {P X Y Q : MarkedSSetOver S}
    {i : P ⟶ X} {j : P ⟶ Y} {k : X ⟶ Q} {l : Y ⟶ Q}
    (sq : IsPushout i j k l) (hi : cofibrations i.left) (hei : IsCartesianEquivalence i) :
    IsCartesianEquivalence l := by
  apply (isCartesianEquivalence_iff_sharpMapOverPrecomp l).2
  intro Z p hp
  let E := MarkedSSetOver.mk (natural p hp) p
  let : Fibration (sharpMapOverPrecomp i E) := fibration_sharpMapOverPrecomp_natural i hi hp
  let : (sharpMapOver X E : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver X (rlp_markedAnodyne_naturalHom hp)).1
  obtain ⟨r, ⟨H⟩, ⟨K⟩⟩ := (isCartesianEquivalence_iff_sharpMapOverPrecomp i).1 hei p hp
  have h := rlp_monomorphisms_of_fibration_of_homotopyInverse
    (sharpMapOverPrecomp i E) r H K
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    ((monomorphisms SSet.{u}).rlp.of_isPullback
      (isPullback_sharpMapOverPrecomp_of_isPushout sq E) h)

/-- **HTT Corollary 3.1.4.3.** The exterior pushout-product of two marked
cofibrations is a cofibration and is a Cartesian equivalence whenever either
input is a Cartesian equivalence. -/
theorem cartesian_pushoutProduct (f : A ⟶ B) (g : A' ⟶ B')
    (hf : cofibrations f.left) (hg : cofibrations g.left) :
    cofibrations (exteriorPushoutProduct f g).ι.left ∧
      (IsCartesianEquivalence f ∨ IsCartesianEquivalence g →
        IsCartesianEquivalence (exteriorPushoutProduct f g).ι) := by
  let : Mono f.left.hom := (cofibrations_iff _).1 hf
  let : Mono g.left.hom := (cofibrations_iff _).1 hg
  let sq := exteriorPushoutProduct f g
  let W := cartesianEquivalences (S ⊗ T)
  refine ⟨(cofibrations_iff _).2 (SSet.mono_pushoutProduct (underlyingExteriorPushoutProduct f g)),
    ?_⟩
  rintro (he | he)
  · have h := isCartesianEquivalence_pushoutCoprojection sq.isPushout
      (cofibrations_exteriorProduct A' f hf) (isCartesianEquivalence_exteriorProduct A' he)
    apply W.of_precomp sq.inr sq.ι h
    rw [sq.inr_ι]
    exact isCartesianEquivalence_exteriorProduct B' he
  · have h := isCartesianEquivalence_pushoutCoprojection sq.isPushout.flip
      (cofibrations_exteriorProductSecond A g hg) (isCartesianEquivalence_exteriorProductSecond A g he)
    apply W.of_precomp sq.inl sq.ι h
    rw [sq.inl_ι]
    exact isCartesianEquivalence_exteriorProductSecond B g he

end HigherToposTheory.MarkedSSet
