module

public import HigherToposTheory.Chapter6.ClassifyingObjectCharacterization
public import HigherToposTheory.Chapter6.OriginalArrowClassColimitDescent
public import HigherToposTheory.Chapter4.ClassifiedRightFibrationColimits
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.ClassifiedRightFibrationColimits
import all HigherToposTheory.Chapter5.FactorizationSystems

/-!
# Locality and limits of the canonical classifying presheaf (HTT Lemma 6.1.3.7, (2) ⇔ (3))

[HTT Lemma 6.1.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=565)
(April 9, 2017, printed pp. 547–548). Let `X` be a presentable ∞-category in which colimits are
universal and `S` a class of morphisms stable under pullback. Clause (2) asks that the functor
`Xᵒᵖ ⟶ Ŝ` classifying the right fibration `O_X^(S) ⟶ X` preserve small limits, and clause (3)
that `S` be local.

Here the classifier is the canonical classifying presheaf `arrowClassPresheaf S` of
HTT Proposition 6.1.6.3 (`ClassifyingObjectCharacterization`), and locality is
`LocalMorphismClasses.IsLocalMorphismClass` (HTT Definition 6.1.3.8). The result
`arrowClassLocalityPreservesLimits` proves the checked hypothesis
`ArrowClassLocalityPreservesLimits S` for every pullback-stable `S` in a quasicategory
`X : SSet.{u + 1}` with small colimits and universal small colimits. Presentability is not used.

This discharges the only hypothesis of HTT Proposition 6.1.6.3 in
`ClassifyingObjectCharacterization`
(`exists_classifyingObject_iff_local_and_essentiallySmall_of_universal`).

## Proof

* `arrowClassRightClassifier S`, the opposite of `arrowClassPresheaf S` on the lifted base, is a
  classifier into opposite spaces of the lifted right fibration `O_X^(S) ⟶ X`
  (`arrowClassRightClassifier_classifies`).
* `preservesSmallLimits_arrowClassPresheaf_iff`: `arrowClassPresheaf S` preserves small limits if
  and only if `arrowClassRightClassifier S` takes the lift of every small colimit cone of `X`
  to a colimit diagram. The indexing shape is transported by a degreewise shrink.
* On each small colimit cone, the latter is descent of `S` along the cone by HTT Lemma 6.1.3.5,
  (2) ⇔ (3) (`ArrowClassColimitDescent.isColimitDiagram_rightClassifier_iff_descends`).
* Descent along every small colimit cone is the colimit-descent clause of locality
  (`ArrowClassColimitDescent.isCartesianColimitStableArrowClass_iff_forall_descends`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

open ArrowClassColimitDescent

noncomputable section

/-- The canonical classifying presheaf `arrowClassPresheaf S` in the variance of a classifier
into opposite spaces on the lifted base. -/
def arrowClassRightClassifier {C : SSet.{v}} (S : Set ((Δ[1] : SSet.{v}) ⟶ C)) :
    (SSet.uliftFunctor.{v + 1, v}).obj C ⟶ spaces.{v}.op :=
  (SSet.opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{v + 1, v}).obj C)).inv ≫
    SSet.opFunctor.map (arrowClassPresheaf S)

theorem oppositeSpacesClassifier_arrowClassRightClassifier {C : SSet.{v}}
    (S : Set ((Δ[1] : SSet.{v}) ⟶ C)) :
    oppositeSpacesClassifier (arrowClassRightClassifier S) = arrowClassPresheaf S := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let V : (L.obj C).op ⟶ spaces.{v} := arrowClassPresheaf S
  change SSet.opFunctor.map ((SSet.opFunctorCompOpFunctorIso.app (L.obj C)).inv ≫
    SSet.opFunctor.map V) ≫ (SSet.opFunctorCompOpFunctorIso.app spaces.{v}).hom = V
  have hn : SSet.opFunctor.map (SSet.opFunctor.map V) ≫
      (SSet.opFunctorCompOpFunctorIso.app spaces.{v}).hom =
    (SSet.opFunctorCompOpFunctorIso.app (L.obj C).op).hom ≫ V :=
    SSet.opFunctorCompOpFunctorIso.hom.naturality V
  rw [Functor.map_comp, Category.assoc, hn, ← Category.assoc]
  have hi : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app (L.obj C)).inv =
      (SSet.opFunctorCompOpFunctorIso.app (L.obj C).op).inv := rfl
  rw [hi, Iso.inv_hom_id, Category.id_comp]

/-- `arrowClassRightClassifier S` classifies the lift of the right fibration
`arrowClassPullbackTarget S : O_C^(S) ⟶ C`. -/
theorem arrowClassRightClassifier_classifies {C : SSet.{v}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{v}) ⟶ C)} (hS : IsPullbackStableArrowClass S)
    (hp : IsCartesianFibration (arrowEndpoint C 1)) :
    RightFibrationClassifiedBy
      ((SSet.uliftFunctor.{v + 1, v}).map (arrowClassPullbackTarget S))
      (arrowClassRightClassifier S) := by
  change LeftFibrationCovariantZigzag
    (Over.mk ((SSet.uliftFunctor.{v + 1, v}).map
      (SSet.opFunctor.map (arrowClassPullbackTarget S))))
    (Over.mk (pullback.snd pointedSpacesProjection
      (oppositeSpacesClassifier (arrowClassRightClassifier S))))
  rw [oppositeSpacesClassifier_arrowClassRightClassifier]
  exact arrowClassPresheaf_classifies hS hp

/-- A cocone composed with `arrowClassRightClassifier S` is a colimit diagram exactly when the
opposite cone composed with `arrowClassPresheaf S` is a limit diagram. -/
theorem isColimitDiagram_arrowClassRightClassifier_iff {C : SSet.{v}} {K : SSet.{v + 1}}
    (S : Set ((Δ[1] : SSet.{v}) ⟶ C))
    (r : simplicialRightCone K ⟶ (SSet.uliftFunctor.{v + 1, v}).obj C) :
    IsColimitDiagram (r ≫ arrowClassRightClassifier S) ↔
      IsLimitDiagram (oppositeCoconeDiagram r ≫ arrowClassPresheaf S) := by
  let f := arrowClassRightClassifier S
  have he := oppositeCoconeDiagram_spacesClassifier r f
  rw [oppositeSpacesClassifier_arrowClassRightClassifier] at he
  rw [← he, ← isLimitDiagram_iff_postcomp_iso]
  exact isColimitDiagram_iff_isLimitDiagram_opposite (r ≫ f)

set_option backward.isDefEq.respectTransparency false in
/-- A functor `f : B ⟶ Cᵒᵖ` preserves `u`-small colimits if and only if its opposite
`Bᵒᵖ ⟶ C` preserves `u`-small limits. -/
theorem preservesSmallColimits_iff_preservesSmallLimits_opposite {B C : SSet.{w}}
    (f : B ⟶ C.op) :
    PresheafAmbient.PreservesSmallColimits.{u, w} f ↔
      PreservesSmallLimits.{u, w}
        (SSet.opFunctor.map f ≫ (SSet.opFunctorCompOpFunctorIso.app C).hom) := by
  let F : B.op ⟶ C := SSet.opFunctor.map f ≫ (SSet.opFunctorCompOpFunctorIso.app C).hom
  let eB := SSet.opFunctorCompOpFunctorIso.app B
  let eC := SSet.opFunctorCompOpFunctorIso.app C
  constructor
  · intro hf K hK q hq
    let hOp : FunctorToTypes.Small.{u} K.op := fun d ↦ hK (SimplexCategory.rev.op.obj d)
    let c : simplicialRightCone K.op ⟶ B := oppositeLimitConeDiagram q ≫ eB.hom
    have hc : IsColimitDiagram c :=
      (isColimitDiagram_iff_of_iso_right eB _).2 ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq)
    have hcf : IsColimitDiagram (c ≫ f) := @hf K.op hOp c hc
    apply (isLimitDiagram_iff_isColimitDiagram_opposite (q ≫ F)).2
    have hcomp : c ≫ f = oppositeLimitConeDiagram (q ≫ F) := by
      have hfEq : eB.hom ≫ f = SSet.opFunctor.map F := by
        dsimp only [F]
        rw [Functor.map_comp]
        have hi : SSet.opFunctor.map eC.hom =
            (SSet.opFunctorCompOpFunctorIso.app C.op).hom := rfl
        rw [hi]
        exact (SSet.opFunctorCompOpFunctorIso.hom.naturality f).symm
      change (oppositeLimitConeDiagram q ≫ eB.hom) ≫ f =
        (simplicialLeftConeOpIso K).inv ≫ SSet.opFunctor.map (q ≫ F)
      rw [Category.assoc, Functor.map_comp, ← Category.assoc]
      exact congrArg (oppositeLimitConeDiagram q ≫ ·) hfEq
    exact hcomp ▸ hcf
  · intro hF K hK r hr
    let hOp : FunctorToTypes.Small.{u} K.op := fun d ↦ hK (SimplexCategory.rev.op.obj d)
    have hrLim : IsLimitDiagram (oppositeCoconeDiagram r) :=
      (isColimitDiagram_iff_isLimitDiagram_opposite r).1 hr
    have hFLim : IsLimitDiagram (oppositeCoconeDiagram r ≫ F) := @hF K.op hOp _ hrLim
    have hcomp : oppositeCoconeDiagram (r ≫ f) ≫ eC.hom = oppositeCoconeDiagram r ≫ F := by
      rw [oppositeCoconeDiagram_postcomp, Category.assoc]
    rw [← hcomp] at hFLim
    exact (isColimitDiagram_iff_isLimitDiagram_opposite (r ≫ f)).2
      ((isLimitDiagram_iff_postcomp_iso (oppositeCoconeDiagram (r ≫ f)) eC).2 hFLim)

set_option backward.isDefEq.respectTransparency false in
/-- A functor out of `U(X)` preserves `u`-small colimits if and only if it takes the lift of every
`u`-small colimit cone of `X` to a colimit diagram. -/
theorem preservesSmallColimits_uliftDomain_iff {X : SSet.{max u v}} {C : SSet.{max u v + 1}}
    (f : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶ C) :
    PresheafAmbient.PreservesSmallColimits.{u, max u v + 1} f ↔
      ∀ (K : SSet.{max u v}) [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ X),
        IsColimitDiagram q →
        IsColimitDiagram (uliftRightConeDiagram.{max u v, max u v + 1} q ≫ f) := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  constructor
  · intro hf K hK q hq
    let hLift : FunctorToTypes.Small.{u} (L.obj K) :=
      IndAmbient.small_lift.{max u v, max u v + 1, u} K
    exact @hf (L.obj K) hLift (uliftRightConeDiagram.{max u v, max u v + 1} q)
      ((IndAmbient.isColimitDiagram_liftCone_iff q).2 hq)
  · intro h K hK c hc
    let : FunctorToTypes.Small.{max u v} K := fun d ↦
      let : Small.{u} (K.obj d) := hK d
      _root_.small_lift.{max u v + 1, max u v, u} (K.obj d)
    let J : SSet.{max u v} := FunctorToTypes.shrink.{max u v} K
    let j : L.obj J ≅ K := IndAmbient.shrinkLiftIso.{max u v, max u v + 1} K
    let : FunctorToTypes.Small.{u} J := fun d ↦
      let : Small.{u} (K.obj d) := hK d
      small_of_injective ((j.app d).toEquiv.injective.comp ULift.up_injective)
    let t := simplicialRightConeFunctor.map j.hom
    let r := IndAmbient.descendCone.{max u v, max u v + 1} (t ≫ c)
    have hr : uliftRightConeDiagram.{max u v, max u v + 1} r = t ≫ c :=
      IndAmbient.liftCone_descendCone.{max u v, max u v + 1} (t ≫ c)
    have hCol : IsColimitDiagram r := by
      apply (IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1} r).1
      change IsColimitDiagram (uliftRightConeDiagram.{max u v, max u v + 1} r)
      rw [hr]
      exact (isColimitDiagram_iff_of_iso j c).1 hc
    apply (isColimitDiagram_iff_of_iso j (c ≫ f)).2
    change IsColimitDiagram (t ≫ c ≫ f)
    rw [← Category.assoc, ← hr]
    exact h J r hCol

set_option backward.isDefEq.respectTransparency false in
/-- `arrowClassPresheaf S` preserves `u`-small limits if and only if
`arrowClassRightClassifier S` takes the lift of every `u`-small colimit cone of `C` to a colimit
diagram. -/
theorem preservesSmallLimits_arrowClassPresheaf_iff {C : SSet.{u + 1}} [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)) :
    PreservesSmallLimits.{u, u + 2} (arrowClassPresheaf S) ↔
      ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ C),
        IsColimitDiagram q →
        IsColimitDiagram
          (uliftRightConeDiagram.{u + 1, u + 2} q ≫ arrowClassRightClassifier S) := by
  have hOp := preservesSmallColimits_iff_preservesSmallLimits_opposite.{u, u + 2}
    (arrowClassRightClassifier S)
  change PresheafAmbient.PreservesSmallColimits.{u, u + 2} (arrowClassRightClassifier S) ↔
    PreservesSmallLimits.{u, u + 2} (oppositeSpacesClassifier (arrowClassRightClassifier S)) at hOp
  rw [oppositeSpacesClassifier_arrowClassRightClassifier] at hOp
  exact hOp.symm.trans (preservesSmallColimits_uliftDomain_iff.{u, u + 1}
    (arrowClassRightClassifier S))

/-- **HTT Lemma 6.1.3.7, (2) ⇔ (3)**, for the canonical classifying presheaf. Let
`X : SSet.{u + 1}` be a quasicategory with `u`-small colimits in which `u`-small colimits are
universal, and let `S` be a pullback-stable class of morphisms in `X`. Then `S` is local if and
only if `arrowClassPresheaf S`, the presheaf classifying the right fibration `O_X^(S) ⟶ X`,
preserves `u`-small limits. -/
theorem arrowClassLocalityPreservesLimits {X : SSet.{u + 1}} [X.Quasicategory]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)} (hS : IsPullbackStableArrowClass S) :
    ArrowClassLocalityPreservesLimits S := by
  have hp : IsCartesianFibration (arrowEndpoint X 1) :=
    arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits hUniv
  have hPull := isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp
  have hK (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X) :
      ∃ c, IsInfinityColimit d c := by
    obtain ⟨q, hq, hc⟩ := hColim d
    exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 (by
        rw [Equiv.apply_symm_apply]
        exact hc)⟩
  have hDesc : LocalMorphismClasses.IsColimitDescentArrowClass.{u + 1, u} S ↔
      ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ X),
        IsColimitDiagram q → Descends S q :=
    (LocalMorphismClasses.isCartesianColimitStableArrowClass_iff_isColimitDescentArrowClass
      S).symm.trans isCartesianColimitStableArrowClass_iff_forall_descends
  unfold ArrowClassLocalityPreservesLimits
  rw [preservesSmallLimits_arrowClassPresheaf_iff]
  refine ⟨fun h K _ q hq ↦ ?_, fun h ↦ ⟨hS, hDesc.2 fun K _ q hq ↦ ?_⟩⟩
  · exact (isColimitDiagram_rightClassifier_iff_descends.{u + 1, u + 1} q hq hS hPull
      (hK K) (hUniv K) (arrowClassRightClassifier S)
      (arrowClassRightClassifier_classifies hS hp)).2 (hDesc.1 h.2 K q hq)
  · exact (isColimitDiagram_rightClassifier_iff_descends.{u + 1, u + 1} q hq hS hPull
      (hK K) (hUniv K) (arrowClassRightClassifier S)
      (arrowClassRightClassifier_classifies hS hp)).1 (h K q hq)

/-- **HTT Proposition 6.1.6.3.** Let `X` be a presentable ∞-category in which colimits are
universal and let `S` be a pullback-stable class of morphisms in `X`. There exists a classifying
object for `S` if and only if:
1. `S` is local (`LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S`), and
2. for every object `z` of `X`, the full subcategory `arrowClassSlice S z` of `X_{/z}` spanned by
   `S` is essentially small.

This is `exists_classifyingObject_iff_local_and_essentiallySmall` with its hypothesis
`ArrowClassLocalityPreservesLimits S` discharged by `arrowClassLocalityPreservesLimits`. -/
theorem exists_classifyingObject_iff_local_and_essentiallySmall_of_universal
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (hU : HasSmallUniversalColimits.{u + 1, u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)} (hS : IsPullbackStableArrowClass S) :
    (∃ z, IsClassifyingObject S z) ↔
      LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S ∧
        ∀ z : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u} (arrowClassSlice S z : SSet.{u + 1}) :=
  exists_classifyingObject_iff_local_and_essentiallySmall hX hU hS
    (arrowClassLocalityPreservesLimits hX.2 hU hS)

/-- HTT Proposition 6.1.6.3 with locality expressed by the root interface
`HigherToposTheory.IsLocalMorphismClass.{u + 1, u} S`. -/
theorem exists_classifyingObject_iff_rootLocal_and_essentiallySmall_of_universal
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (hU : HasSmallUniversalColimits.{u + 1, u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)} (hS : IsPullbackStableArrowClass S) :
    (∃ z, IsClassifyingObject S z) ↔
      HigherToposTheory.IsLocalMorphismClass.{u + 1, u} S ∧
        ∀ z : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u} (arrowClassSlice S z : SSet.{u + 1}) :=
  exists_classifyingObject_iff_rootLocal_and_essentiallySmall hX hU hS
    (arrowClassLocalityPreservesLimits hX.2 hU hS)

end

end HigherToposTheory
