module

public import HigherToposTheory.Chapter6.ArrowClassLocalityLimits
public import HigherToposTheory.Chapter6.LocalMorphismClasses
public import HigherToposTheory.Chapter3.BicartesianDualClassification
public import HigherToposTheory.Chapter6.UniversalColimitsUnconditional
import HigherToposTheory.Chapter3.CartesianClassifierLimitSections
import HigherToposTheory.Chapter3.CartesianStrongInverse
import HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.ClassifiedRightFibrationColimits
import Mathlib.Tactic.TFAE

/-!
# HTT Lemma 6.1.3.7: The `Cat_∞` classifier and the three-way equivalence

Formalization of [HTT Lemma 6.1.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=565)
(April 9, 2017, printed pp. 547–548), completing clause (1) and the full three-way equivalence
`(1) ⇔ (2) ⇔ (3)` on top of the `(2) ⇔ (3)` proof in `ArrowClassLocalityLimits`.

Let `X` be an ∞-category with `u`-small colimits in which `u`-small colimits are universal (in
particular, any presentable ∞-category with universal colimits), and let `S` be a pullback-stable
class of morphisms in `X`. The following three conditions are equivalent:

1. The Cartesian fibration `O_X^S ⟶ X` (`arrowClassTarget S`) is classified by a
   `u`-small-colimit-preserving functor `X ⟶ Cat_∞ᵒᵖ` (equivalently, a `u`-small-limit-preserving
   functor `Xᵒᵖ ⟶ Cat_∞`).
2. The right fibration `O_X^(S) ⟶ X` (`arrowClassPullbackTarget S`) is classified by a
   `u`-small-colimit-preserving functor `X ⟶ Ŝᵒᵖ` (equivalently, the canonical classifying
   presheaf `arrowClassPresheaf S : Xᵒᵖ ⟶ Ŝ` preserves `u`-small limits).
3. `S` is stable under `u`-small coproducts and satisfies Cartesian pushout descent in `Fun(Δ¹, X)`
   (`LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass`), equivalently `S` is local
   (`LocalMorphismClasses.IsLocalMorphismClass` / `HigherToposTheory.IsLocalMorphismClass`).

## Proof overview

* `classifiesAsCartesian_iff_cartesianFibrationClassifiedBy`: bridges HTT Definition 3.3.2.2
  (`BicartesianDualClassification.ClassifiesAsCartesian`, via `ClassifiesCartesianFibration`) and
  the marked-equivalence zigzag predicate `CartesianFibrationClassifiedBy` used in HTT Lemma
  6.1.3.5 (`OriginalArrowClassColimitDescent`).
* `exists_classifiesAsCartesian`: supplies a `catInfinity.op`-valued classifying functor for any
  Cartesian fibration via `exists_classifiesCartesianFibration` (HTT Theorem 3.2.0.1).
* `preservesSmallColimits_iff_preservesSmallLimits_opposite`: identifies preservation of small
  colimits by `f : B ⟶ Cᵒᵖ` with preservation of small limits by its opposite `Bᵒᵖ ⟶ C`.
* `preservesSmallColimits_uliftDomain_iff`: reduces small-colimit preservation of a functor out of
  `U(X)` to lifted small colimit cones of `X` by degreewise shrinking.
* Cone by cone, `ArrowClassColimitDescent.tfae_of_original_classifiers` (HTT Lemma 6.1.3.5)
  identifies colimit preservation on each small colimit cone for both classifiers with descent of
  `S` along that cone, and `LocalMorphismClasses.isLocalMorphismClass_iff_coproductAndPushoutDescent`
  identifies small colimit descent with clause (3).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

open ArrowClassColimitDescent
open BicartesianDualClassification

noncomputable section

/-! ### Section 1: Bridge between `ClassifiesAsCartesian` and `CartesianFibrationClassifiedBy` -/

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_comp_iso {K X Y : SSet.{w}} (e : X ≅ Y)
    (f : simplicialRightCone K ⟶ X) : IsColimitDiagram (f ≫ e.hom) ↔ IsColimitDiagram f := by
  refine (isColimitDiagram_iff_isLimitDiagram_opposite (K := K) _).trans
    (Iff.trans ?_ (isColimitDiagram_iff_isLimitDiagram_opposite (K := K) f).symm)
  have h : oppositeCoconeDiagram (K := K) (f ≫ e.hom) =
      oppositeCoconeDiagram (K := K) f ≫ (SSet.opFunctor.mapIso e).hom :=
    oppositeCoconeDiagram_postcomp (K := K) f e.hom
  rw [h]
  exact isLimitDiagram_comp_iso_iff _ _

set_option backward.isDefEq.respectTransparency false in
private def naturalOverIsoOfEq {B : SSet.{w}} (Z : MarkedSSetOver B)
    (h : IsCartesianFibration Z.hom.hom) (hm : Z.left = MarkedSSet.natural Z.hom.hom h) :
    Z ≅ MarkedSSetOver.mk (MarkedSSet.natural Z.hom.hom h) Z.hom.hom :=
  Over.isoMk (eqToIso hm) (by
    apply MarkedSSet.hom_ext
    have he : (eqToHom hm).hom = 𝟙 Z.left.obj := by
      change MarkedSSet.forget.map (eqToHom hm) = _
      rw [eqToHom_map]
      rfl
    change (eqToHom hm).hom ≫ Z.hom.hom = Z.hom.hom
    rw [he, Category.id_comp])

/-- `ClassifiesAsCartesian p f` (HTT Definition 3.3.2.2) is equivalent to
`CartesianFibrationClassifiedBy` for the naturally marked universe lift of `p`. -/
theorem classifiesAsCartesian_iff_cartesianFibrationClassifiedBy {E S : SSet.{v}} {p : E ⟶ S}
    (hp : IsCartesianFibration p)
    (f : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}.op) :
    ClassifiesAsCartesian p f ↔
      CartesianFibrationClassifiedBy
        (MarkedSSetOver.mk (MarkedSSet.natural _ (isCartesianFibration_ulift hp))
          ((SSet.uliftFunctor.{v + 1, v}).map p)) f := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let hpL : IsCartesianFibration (L.map p) := isCartesianFibration_ulift hp
  let Z : MarkedSSetOver (L.obj S) := MarkedSSetOver.mk (MarkedSSet.natural _ hpL) (L.map p)
  constructor
  · intro hf
    obtain ⟨_, hpL', e, he⟩ := (classifiesCartesianFibration_iff_isCartesianClassifiedBy).1 hf
    exact cartesianFibrationClassifiedBy_of_isCartesianEquivalence e he
  · intro hf
    have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := MarkedSSet.rlp_markedAnodyne_naturalHom hpL
    let W := cartesianClassifierPullback f
    have hW : MarkedSSet.markedAnodyne.rlp W.hom := cartesianClassifierPullback_rlp f
    let m : W ⟶ Z := cartesianClassifierTransport f Z hZ hf
    have hm : MarkedSSet.IsCartesianEquivalence m :=
      isCartesianEquivalence_cartesianClassifierTransport f Z hZ hf
    obtain ⟨hw, hWm⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural W.left W.hom.hom).1 hW
    let eW := naturalOverIsoOfEq W hw hWm
    let m' : MarkedSSetOver.mk (MarkedSSet.natural W.hom.hom hw) W.hom.hom ⟶ Z := eW.inv ≫ m
    have hm' : MarkedSSet.IsCartesianEquivalence m' :=
      (MarkedSSet.cartesianEquivalences (L.obj S)).comp_mem _ _
        (MarkedSSet.isCartesianEquivalence_of_isIso eW.inv) hm
    obtain ⟨r, hr1, hr2⟩ := MarkedSSet.exists_strongInverse_of_isCartesianEquivalence hw hpL hm'
    have hr : MarkedSSet.IsCartesianEquivalence r :=
      MarkedSSet.isCartesianEquivalence_of_strongInverse r m' hr2 hr1
    have hEq : MarkedSSet.IsCartesianEquivalence (r ≫ eW.inv) :=
      (MarkedSSet.cartesianEquivalences (L.obj S)).comp_mem _ _ hr
        (MarkedSSet.isCartesianEquivalence_of_isIso eW.inv)
    have hClass : IsCartesianClassifiedBy (L.map p) (f ≫ catInfinity.oppositeIso.hom) :=
      ⟨hpL, r ≫ eW.inv, hEq⟩
    exact (classifiesCartesianFibration_iff_isCartesianClassifiedBy
      (p := p) (χ := f ≫ catInfinity.oppositeIso.hom)).2 ⟨hp, hClass⟩

/-- Every Cartesian fibration `p : E ⟶ S` admits a classifying functor
`f : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}.op` in the sense of
`ClassifiesAsCartesian`. -/
theorem exists_classifiesAsCartesian {E S : SSet.{v}} {p : E ⟶ S}
    (hp : IsCartesianFibration p) :
    ∃ f : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}.op,
      ClassifiesAsCartesian p f := by
  obtain ⟨χ, hχ⟩ := exists_classifiesCartesianFibration hp
  refine ⟨χ ≫ catInfinity.oppositeIso.inv, ?_⟩
  unfold ClassifiesAsCartesian
  rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-! ### Section 2: Contravariant vs. opposite `Cat_∞` classifiers and limit-colimit duality -/

/-- The contravariant form `Xᵒᵖ ⟶ catInfinity.{v}` of a classifier `f : X ⟶ catInfinity.{v}.op`. -/
def oppositeCatClassifier {X : SSet.{v + 1}} (f : X ⟶ catInfinity.{v}.op) :
    X.op ⟶ catInfinity.{v} :=
  SSet.opFunctor.map f ≫ (SSet.opFunctorCompOpFunctorIso.app catInfinity.{v}).hom

/-- The covariant-into-opposite form `X ⟶ catInfinity.{v}.op` of a contravariant functor
`F : Xᵒᵖ ⟶ catInfinity.{v}`. -/
def catClassifierOfOpposite {X : SSet.{v + 1}} (F : X.op ⟶ catInfinity.{v}) :
    X ⟶ catInfinity.{v}.op :=
  (SSet.opFunctorCompOpFunctorIso.app X).inv ≫ SSet.opFunctor.map F

theorem oppositeCatClassifier_catClassifierOfOpposite {X : SSet.{v + 1}}
    (F : X.op ⟶ catInfinity.{v}) :
    oppositeCatClassifier (catClassifierOfOpposite F) = F := by
  change SSet.opFunctor.map ((SSet.opFunctorCompOpFunctorIso.app X).inv ≫ SSet.opFunctor.map F) ≫
    (SSet.opFunctorCompOpFunctorIso.app catInfinity.{v}).hom = F
  have hn : SSet.opFunctor.map (SSet.opFunctor.map F) ≫
      (SSet.opFunctorCompOpFunctorIso.app catInfinity.{v}).hom =
    (SSet.opFunctorCompOpFunctorIso.app X.op).hom ≫ F :=
    SSet.opFunctorCompOpFunctorIso.hom.naturality F
  rw [Functor.map_comp, Category.assoc, hn, ← Category.assoc]
  have hi : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app X).inv =
      (SSet.opFunctorCompOpFunctorIso.app X.op).inv := rfl
  rw [hi, Iso.inv_hom_id, Category.id_comp]

theorem catClassifierOfOpposite_oppositeCatClassifier {X : SSet.{v + 1}}
    (f : X ⟶ catInfinity.{v}.op) :
    catClassifierOfOpposite (oppositeCatClassifier f) = f := by
  change (SSet.opFunctorCompOpFunctorIso.app X).inv ≫
    SSet.opFunctor.map (SSet.opFunctor.map f ≫
      (SSet.opFunctorCompOpFunctorIso.app catInfinity.{v}).hom) = f
  rw [Functor.map_comp]
  have hi : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app catInfinity.{v}).hom =
      (SSet.opFunctorCompOpFunctorIso.app catInfinity.{v}.op).hom := rfl
  have hn : SSet.opFunctor.map (SSet.opFunctor.map f) ≫
      (SSet.opFunctorCompOpFunctorIso.app catInfinity.{v}.op).hom =
    (SSet.opFunctorCompOpFunctorIso.app X).hom ≫ f :=
    SSet.opFunctorCompOpFunctorIso.hom.naturality f
  rw [hi, hn, Iso.inv_hom_id_assoc]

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
      (isColimitDiagram_comp_iso eB _).2 ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq)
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
      ((isLimitDiagram_comp_iso_iff eC (oppositeCoconeDiagram (r ≫ f))).1 hFLim)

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

/-! ### Section 3: HTT Lemma 6.1.3.7 Clause (1) and the full 3-way equivalence -/

private theorem exists_isInfinityColimit_of_admitsSmallColimits_arrowClassLocality {X K : SSet.{max u v}}
    [X.Quasicategory] [FunctorToTypes.Small.{u} K]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X) (d : K ⟶ X) :
    ∃ c, IsInfinityColimit d c := by
  obtain ⟨q, hq, hc⟩ := hColim d
  exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by
      rw [Equiv.apply_symm_apply]
      exact hc)⟩

/-- **HTT Lemma 6.1.3.7, (1) ⇔ locality**, for any `catInfinity.op`-valued classifying functor of
`O_X^S ⟶ X`. -/
theorem preservesSmallColimits_arrowClassCatClassifier_iff_isLocal
    {X : SSet.{max u v}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{max u v, u} X)
    {S : Set ((Δ[1] : SSet.{max u v}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (f : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶ catInfinity.{max u v}.op)
    (hf : ClassifiesAsCartesian (arrowClassTarget S) f) :
    PresheafAmbient.PreservesSmallColimits.{u, max u v + 1} f ↔
      LocalMorphismClasses.IsLocalMorphismClass.{max u v, u} S := by
  have hp : IsCartesianFibration (arrowEndpoint X 1) :=
    arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits hUniv
  have hPull := isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp
  have hpS : IsCartesianFibration (arrowClassTarget S) :=
    isCartesianFibration_arrowClassTarget hS hPull
  have hfMark : CartesianFibrationClassifiedBy (liftedMarkedArrowClass.{max u v, max u v} hpS) f :=
    (classifiesAsCartesian_iff_cartesianFibrationClassifiedBy hpS f).1 hf
  have hDesc : LocalMorphismClasses.IsColimitDescentArrowClass.{max u v, u} S ↔
      ∀ (K : SSet.{max u v}) [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ X),
        IsColimitDiagram q → Descends S q :=
    (LocalMorphismClasses.isCartesianColimitStableArrowClass_iff_isColimitDescentArrowClass
      S).symm.trans isCartesianColimitStableArrowClass_iff_forall_descends
  rw [preservesSmallColimits_uliftDomain_iff.{u, v} f]
  refine ⟨fun h ↦ ⟨hS, hDesc.2 fun K _ q hq ↦ ?_⟩, fun h K _ q hq ↦ ?_⟩
  · exact ((isColimitDiagram_categoricalClassifier_iff_markedRestriction.{max u v, max u v}
        q hpS f hfMark).trans
      (categoricalEquivalences_markedRestriction_iff_descends q hq hS hPull
        (exists_isInfinityColimit_of_admitsSmallColimits_arrowClassLocality hColim) (hUniv K))).1 (h K q hq)
  · exact ((isColimitDiagram_categoricalClassifier_iff_markedRestriction.{max u v, max u v}
        q hpS f hfMark).trans
      (categoricalEquivalences_markedRestriction_iff_descends q hq hS hPull
        (exists_isInfinityColimit_of_admitsSmallColimits_arrowClassLocality hColim) (hUniv K))).2
      (hDesc.1 h.2 K q hq)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma 6.1.3.7, (1) ⇔ locality**, for any `ambientOppositeCatInfinity`-valued classifier
`χ : U(X) ⟶ ambientOppositeCatInfinity` (`ClassifiesCartesianFibration`). -/
theorem preservesSmallColimits_ambientCatClassifier_iff_isLocal
    {X : SSet.{max u v}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{max u v, u} X)
    {S : Set ((Δ[1] : SSet.{max u v}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (χ : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶
      ambientOppositeCatInfinity.{max u v})
    (hχ : ClassifiesCartesianFibration (arrowClassTarget S) χ) :
    PresheafAmbient.PreservesSmallColimits.{u, max u v + 1} χ ↔
      LocalMorphismClasses.IsLocalMorphismClass.{max u v, u} S := by
  let f : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶ catInfinity.{max u v}.op :=
    χ ≫ catInfinity.oppositeIso.inv
  have hf : ClassifiesAsCartesian (arrowClassTarget S) f := by
    unfold ClassifiesAsCartesian
    rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hIso : PresheafAmbient.PreservesSmallColimits.{u, max u v + 1} χ ↔
      PresheafAmbient.PreservesSmallColimits.{u, max u v + 1} f := by
    constructor
    · intro h K _ q hq
      have h' : IsColimitDiagram ((q ≫ χ) ≫ catInfinity.oppositeIso.inv) :=
        (isColimitDiagram_comp_iso catInfinity.oppositeIso.symm (q ≫ χ)).2 (h q hq)
      exact (congrArg (IsColimitDiagram (K := K)) (Category.assoc q χ _)).mp h'
    · intro h K _ q hq
      have h' : IsColimitDiagram ((q ≫ χ) ≫ catInfinity.oppositeIso.inv) :=
        (congrArg (IsColimitDiagram (K := K)) (Category.assoc q χ _)).mpr (h q hq)
      exact (isColimitDiagram_comp_iso catInfinity.oppositeIso.symm (q ≫ χ)).1 h'
  exact hIso.trans (preservesSmallColimits_arrowClassCatClassifier_iff_isLocal hColim hUniv hS f hf)

/-- **HTT Lemma 6.1.3.7, (1) ⇔ locality**, in the contravariant limit-preserving variance
`F : U(Xᵒᵖ) ⟶ catInfinity`. -/
theorem preservesSmallLimits_oppositeCatClassifier_iff_isLocal
    {X : SSet.{max u v}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{max u v, u} X)
    {S : Set ((Δ[1] : SSet.{max u v}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (F : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X.op ⟶ catInfinity.{max u v})
    (hF : ClassifiesAsCartesian (arrowClassTarget S)
      (catClassifierOfOpposite (X := (SSet.uliftFunctor.{max u v + 1, max u v}).obj X) F)) :
    PreservesSmallLimits.{u, max u v + 1} F ↔
      LocalMorphismClasses.IsLocalMorphismClass.{max u v, u} S := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  let F' : (L.obj X).op ⟶ catInfinity.{max u v} := F
  have hLim := preservesSmallColimits_iff_preservesSmallLimits_opposite.{u, max u v + 1}
    (catClassifierOfOpposite F')
  have hEq : SSet.opFunctor.map (catClassifierOfOpposite F') ≫
      (SSet.opFunctorCompOpFunctorIso.app catInfinity.{max u v}).hom = F' :=
    oppositeCatClassifier_catClassifierOfOpposite F'
  rw [hEq] at hLim
  exact hLim.symm.trans
    (preservesSmallColimits_arrowClassCatClassifier_iff_isLocal hColim hUniv hS _ hF)

/-- **HTT Lemma 6.1.3.7, (2) ⇔ locality**, for any `spaces.op`-valued right-fibration classifier
`f' : U(X) ⟶ spaces.op` of `O_X^(S) ⟶ X`. -/
theorem preservesSmallColimits_arrowClassRightClassifier_iff_isLocal
    {X : SSet.{max u v}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{max u v, u} X)
    {S : Set ((Δ[1] : SSet.{max u v}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (f' : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶ spaces.{max u v}.op)
    (hf' : RightFibrationClassifiedBy
      ((SSet.uliftFunctor.{max u v + 1, max u v}).map (arrowClassPullbackTarget S)) f') :
    PresheafAmbient.PreservesSmallColimits.{u, max u v + 1} f' ↔
      LocalMorphismClasses.IsLocalMorphismClass.{max u v, u} S := by
  have hp : IsCartesianFibration (arrowEndpoint X 1) :=
    arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits hUniv
  have hPull := isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp
  have hDesc : LocalMorphismClasses.IsColimitDescentArrowClass.{max u v, u} S ↔
      ∀ (K : SSet.{max u v}) [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ X),
        IsColimitDiagram q → Descends S q :=
    (LocalMorphismClasses.isCartesianColimitStableArrowClass_iff_isColimitDescentArrowClass
      S).symm.trans isCartesianColimitStableArrowClass_iff_forall_descends
  rw [preservesSmallColimits_uliftDomain_iff.{u, v} f']
  refine ⟨fun h ↦ ⟨hS, hDesc.2 fun K _ q hq ↦ ?_⟩, fun h K _ q hq ↦ ?_⟩
  · exact (isColimitDiagram_rightClassifier_iff_descends.{max u v, max u v} q hq hS hPull
      (exists_isInfinityColimit_of_admitsSmallColimits_arrowClassLocality hColim) (hUniv K) f' hf').1 (h K q hq)
  · exact (isColimitDiagram_rightClassifier_iff_descends.{max u v, max u v} q hq hS hPull
      (exists_isInfinityColimit_of_admitsSmallColimits_arrowClassLocality hColim) (hUniv K) f' hf').2
      (hDesc.1 h.2 K q hq)

/-- **HTT Lemma 6.1.3.7 (full three-way equivalence, supplied classifiers).**
For any quasicategory `X` admitting `u`-small universal colimits, any pullback-stable class `S`,
any `catInfinity.op`-classifier `f` of `O_X^S ⟶ X`, and any `spaces.op`-classifier `f'` of
`O_X^(S) ⟶ X`:
1. `f` preserves `u`-small colimits;
2. `f'` preserves `u`-small colimits;
3. `S` is stable under `u`-small coproducts and satisfies Cartesian pushout descent. -/
theorem arrowClassLocality_tfae_of_classifiers
    {X : SSet.{max u v}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{max u v, u} X)
    {S : Set ((Δ[1] : SSet.{max u v}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (f : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶ catInfinity.{max u v}.op)
    (f' : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶ spaces.{max u v}.op)
    (hf : ClassifiesAsCartesian (arrowClassTarget S) f)
    (hf' : RightFibrationClassifiedBy
      ((SSet.uliftFunctor.{max u v + 1, max u v}).map (arrowClassPullbackTarget S)) f') :
    List.TFAE
      [PresheafAmbient.PreservesSmallColimits.{u, max u v + 1} f,
        PresheafAmbient.PreservesSmallColimits.{u, max u v + 1} f',
        LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass.{max u v, u} S] := by
  have hp : IsCartesianFibration (arrowEndpoint X 1) :=
    arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits hUniv
  have hLoc3 : LocalMorphismClasses.IsLocalMorphismClass.{max u v, u} S ↔
      LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass.{max u v, u} S :=
    (LocalMorphismClasses.isLocalMorphismClass_iff_coproductAndPushoutDescent
      hp hColim hUniv S).trans ⟨And.right, fun h ↦ ⟨hS, h⟩⟩
  tfae_have 1 ↔ 3 :=
    (preservesSmallColimits_arrowClassCatClassifier_iff_isLocal hColim hUniv hS f hf).trans hLoc3
  tfae_have 2 ↔ 3 :=
    (preservesSmallColimits_arrowClassRightClassifier_iff_isLocal hColim hUniv hS f' hf').trans
      hLoc3
  tfae_finish

/-- **HTT Lemma 6.1.3.7 (full three-way equivalence, printed existential form).**
Let `X` be an ∞-category with `u`-small universal colimits and `S` a pullback-stable class of
morphisms in `X`. The following are equivalent:
1. The Cartesian fibration `O_X^S ⟶ X` is classified by a `u`-small-colimit-preserving functor
   `f : U(X) ⟶ catInfinity.op`.
2. The right fibration `O_X^(S) ⟶ X` is classified by a `u`-small-colimit-preserving functor
   `f' : U(X) ⟶ spaces.op`.
3. `S` is stable under `u`-small coproducts and satisfies Cartesian pushout descent in `Fun(Δ¹, X)`. -/
theorem arrowClassLocality_tfae
    {X : SSet.{max u v}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{max u v, u} X)
    {S : Set ((Δ[1] : SSet.{max u v}) ⟶ X)} (hS : IsPullbackStableArrowClass S) :
    List.TFAE
      [∃ f : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶ catInfinity.{max u v}.op,
          ClassifiesAsCartesian (arrowClassTarget S) f ∧
            PresheafAmbient.PreservesSmallColimits.{u, max u v + 1} f,
        ∃ f' : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶ spaces.{max u v}.op,
          RightFibrationClassifiedBy
            ((SSet.uliftFunctor.{max u v + 1, max u v}).map (arrowClassPullbackTarget S)) f' ∧
            PresheafAmbient.PreservesSmallColimits.{u, max u v + 1} f',
        LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass.{max u v, u} S] := by
  have hp : IsCartesianFibration (arrowEndpoint X 1) :=
    arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits hUniv
  have hPull := isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp
  have hpS : IsCartesianFibration (arrowClassTarget S) :=
    isCartesianFibration_arrowClassTarget hS hPull
  obtain ⟨f₀, hf₀⟩ := exists_classifiesAsCartesian hpS
  have hf'₀ : RightFibrationClassifiedBy
      ((SSet.uliftFunctor.{max u v + 1, max u v}).map (arrowClassPullbackTarget S))
      (arrowClassRightClassifier S) :=
    arrowClassRightClassifier_classifies hS hp
  have hLoc3 : LocalMorphismClasses.IsLocalMorphismClass.{max u v, u} S ↔
      LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass.{max u v, u} S :=
    (LocalMorphismClasses.isLocalMorphismClass_iff_coproductAndPushoutDescent
      hp hColim hUniv S).trans ⟨And.right, fun h ↦ ⟨hS, h⟩⟩
  tfae_have 1 ↔ 3 := by
    refine ⟨fun ⟨f, hf, hPres⟩ ↦ hLoc3.1
        ((preservesSmallColimits_arrowClassCatClassifier_iff_isLocal.{u, v}
          hColim hUniv hS f hf).1 hPres),
      fun h3 ↦ ⟨f₀, hf₀,
        (preservesSmallColimits_arrowClassCatClassifier_iff_isLocal.{u, v}
          hColim hUniv hS f₀ hf₀).2 (hLoc3.2 h3)⟩⟩
  tfae_have 2 ↔ 3 := by
    refine ⟨fun ⟨f', hf', hPres⟩ ↦ hLoc3.1
        ((preservesSmallColimits_arrowClassRightClassifier_iff_isLocal.{u, v}
          hColim hUniv hS f' hf').1 hPres),
      fun h3 ↦ ⟨arrowClassRightClassifier S, hf'₀,
        (preservesSmallColimits_arrowClassRightClassifier_iff_isLocal.{u, v}
          hColim hUniv hS (arrowClassRightClassifier S) hf'₀).2 (hLoc3.2 h3)⟩⟩
  tfae_finish

/-- **HTT Lemma 6.1.3.7 (full three-way equivalence, contravariant limit-preserving form).**
Let `X` be an ∞-category with `u`-small universal colimits and `S` a pullback-stable class of
morphisms in `X`. The following are equivalent:
1. The Cartesian fibration `O_X^S ⟶ X` is classified by a `u`-small-limit-preserving functor
   `F : U(Xᵒᵖ) ⟶ catInfinity`.
2. The canonical classifying presheaf `arrowClassPresheaf S : U(Xᵒᵖ) ⟶ spaces` of the right
   fibration `O_X^(S) ⟶ X` preserves `u`-small limits.
3. `S` is stable under `u`-small coproducts and satisfies Cartesian pushout descent in `Fun(Δ¹, X)`. -/
theorem arrowClassLocality_limit_tfae
    {X : SSet.{max u v}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{max u v, u} X)
    {S : Set ((Δ[1] : SSet.{max u v}) ⟶ X)} (hS : IsPullbackStableArrowClass S) :
    List.TFAE
      [∃ F : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X.op ⟶ catInfinity.{max u v},
          ClassifiesAsCartesian (arrowClassTarget S)
              (catClassifierOfOpposite (X := (SSet.uliftFunctor.{max u v + 1, max u v}).obj X) F) ∧
            PreservesSmallLimits.{u, max u v + 1} F,
        PreservesSmallLimits.{u, max u v + 1} (arrowClassPresheaf S),
        LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass.{max u v, u} S] := by
  have hp : IsCartesianFibration (arrowEndpoint X 1) :=
    arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits hUniv
  have hPull := isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp
  have hpS : IsCartesianFibration (arrowClassTarget S) :=
    isCartesianFibration_arrowClassTarget hS hPull
  obtain ⟨f₀, hf₀⟩ := exists_classifiesAsCartesian hpS
  have hf'₀ : RightFibrationClassifiedBy
      ((SSet.uliftFunctor.{max u v + 1, max u v}).map (arrowClassPullbackTarget S))
      (arrowClassRightClassifier S) :=
    arrowClassRightClassifier_classifies hS hp
  have hLoc3 : LocalMorphismClasses.IsLocalMorphismClass.{max u v, u} S ↔
      LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass.{max u v, u} S :=
    (LocalMorphismClasses.isLocalMorphismClass_iff_coproductAndPushoutDescent
      hp hColim hUniv S).trans ⟨And.right, fun h ↦ ⟨hS, h⟩⟩
  tfae_have 1 ↔ 3 := by
    refine ⟨fun ⟨F, hF, hLim⟩ ↦ hLoc3.1
        ((preservesSmallLimits_oppositeCatClassifier_iff_isLocal.{u, v}
          hColim hUniv hS F hF).1 hLim),
      fun h3 ↦ ?_⟩
    have hf₀' : ClassifiesAsCartesian (arrowClassTarget S)
        (catClassifierOfOpposite (X := (SSet.uliftFunctor.{max u v + 1, max u v}).obj X)
          (oppositeCatClassifier f₀)) := by
      rwa [catClassifierOfOpposite_oppositeCatClassifier]
    exact ⟨oppositeCatClassifier f₀, hf₀',
      (preservesSmallLimits_oppositeCatClassifier_iff_isLocal.{u, v}
        hColim hUniv hS (oppositeCatClassifier f₀) hf₀').2 (hLoc3.2 h3)⟩
  tfae_have 2 ↔ 3 := by
    have hDual := preservesSmallColimits_iff_preservesSmallLimits_opposite.{u, max u v + 1}
      (arrowClassRightClassifier S)
    have hEq : SSet.opFunctor.map (arrowClassRightClassifier S) ≫
        (SSet.opFunctorCompOpFunctorIso.app spaces.{max u v}).hom = arrowClassPresheaf S :=
      oppositeSpacesClassifier_arrowClassRightClassifier S
    rw [hEq] at hDual
    exact hDual.symm.trans
      ((preservesSmallColimits_arrowClassRightClassifier_iff_isLocal.{u, v} hColim hUniv hS
        (arrowClassRightClassifier S) hf'₀).trans hLoc3)
  tfae_finish

/-- **HTT Lemma 6.1.3.7 (ambient `ambientOppositeCatInfinity` form).**
Same three-way equivalence with clause (1) stated using `ClassifiesCartesianFibration` into
`ambientOppositeCatInfinity` (matching `UniversalColimitsClassifier.universalColimits_tfae`). -/
theorem arrowClassLocality_ambient_tfae
    {X : SSet.{max u v}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{max u v, u} X)
    {S : Set ((Δ[1] : SSet.{max u v}) ⟶ X)} (hS : IsPullbackStableArrowClass S) :
    List.TFAE
      [∃ χ : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶
            ambientOppositeCatInfinity.{max u v},
          ClassifiesCartesianFibration (arrowClassTarget S) χ ∧
            PresheafAmbient.PreservesSmallColimits.{u, max u v + 1} χ,
        ∃ f' : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶ spaces.{max u v}.op,
          RightFibrationClassifiedBy
            ((SSet.uliftFunctor.{max u v + 1, max u v}).map (arrowClassPullbackTarget S)) f' ∧
            PresheafAmbient.PreservesSmallColimits.{u, max u v + 1} f',
        LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass.{max u v, u} S] := by
  have hp : IsCartesianFibration (arrowEndpoint X 1) :=
    arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits hUniv
  have hPull := isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp
  have hpS : IsCartesianFibration (arrowClassTarget S) :=
    isCartesianFibration_arrowClassTarget hS hPull
  obtain ⟨χ₀, hχ₀⟩ := exists_classifiesCartesianFibration hpS
  have hLoc3 : LocalMorphismClasses.IsLocalMorphismClass.{max u v, u} S ↔
      LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass.{max u v, u} S :=
    (LocalMorphismClasses.isLocalMorphismClass_iff_coproductAndPushoutDescent
      hp hColim hUniv S).trans ⟨And.right, fun h ↦ ⟨hS, h⟩⟩
  tfae_have 1 ↔ 3 :=
    ⟨fun ⟨χ, hχ, hPres⟩ ↦ hLoc3.1
        ((preservesSmallColimits_ambientCatClassifier_iff_isLocal.{u, v}
          hColim hUniv hS χ hχ).1 hPres),
      fun h3 ↦ ⟨χ₀, hχ₀,
        (preservesSmallColimits_ambientCatClassifier_iff_isLocal.{u, v}
          hColim hUniv hS χ₀ hχ₀).2 (hLoc3.2 h3)⟩⟩
  tfae_have 2 ↔ 3 := (arrowClassLocality_tfae.{u, v} hColim hUniv hS).out 2 3
  tfae_finish

/-- **HTT Lemma 6.1.3.7**, with the printed ambient hypotheses (`IsPresentableQuasicategory` and
`HasSmallUniversalColimits`). -/
theorem arrowClassLocality_tfae_of_isPresentable
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)} (hS : IsPullbackStableArrowClass S) :
    List.TFAE
      [∃ f : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ catInfinity.{u + 1}.op,
          ClassifiesAsCartesian (arrowClassTarget S) f ∧
            PresheafAmbient.PreservesSmallColimits.{u, u + 2} f,
        ∃ f' : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ spaces.{u + 1}.op,
          RightFibrationClassifiedBy
            ((SSet.uliftFunctor.{u + 2, u + 1}).map (arrowClassPullbackTarget S)) f' ∧
            PresheafAmbient.PreservesSmallColimits.{u, u + 2} f',
        LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass.{u + 1, u} S] :=
  arrowClassLocality_tfae.{u, u + 1} hX.2 hUniv hS

end

end HigherToposTheory
