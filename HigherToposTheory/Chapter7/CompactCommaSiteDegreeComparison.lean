module

public import HigherToposTheory.Chapter7.CompactCommaSiteIndex
public import HigherToposTheory.Chapter7.RelativeDegreeCoreSiteChange
public import HigherToposTheory.Chapter7.CompactCommaRepresentedSiteFamily
import all HigherToposTheory.Chapter7.CompactArrowCommaDegrees
import all HigherToposTheory.Chapter6.CartesianSectionDescent
import HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter3.MarkedInternalHom
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter3.CatInfinityOpposite
import HigherToposTheory.Chapter5.ArrowLimits
import LeanFormalizations.Quasicategories.CartesianCoherentSlicePath

/-!
# Degree cores of the compact comma on the opposite site

The two Cartesian classifiers differ by opposition on their values. Compare
their representable tests over the whole base, reversing the test simplex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

open MarkedSSet in
set_option backward.isDefEq.respectTransparency false in
private def coefficientCoreIso {E B : SSet.{v}} {p : E ⟶ B} (hp : IsCartesianFibration p)
    (K : SSet.{v}) :
    Over.mk (coefficientProjection K (MarkedSSetOver.mk (natural p hp) p)) ≅
      Over.mk (relativeDiagramCoreBase p K) := by
  let Z := MarkedSSetOver.mk (natural p hp) p
  let W := coefficientCotensor K Z
  have hW : markedAnodyne.rlp W.hom := rlp_coefficientCotensor K Z (rlp_markedAnodyne_naturalHom hp)
  have hm := ((rlp_markedAnodyne_toSharp_iff W.left W.hom.hom).1 hW).2
  have hCore : markedCore W.left = cartesianEdgeSubcomplex W.hom.hom := by
    ext n σ
    change (∀ θ : ⦋1⦌ ⟶ n.unop, SSet.yonedaEquiv.symm (W.left.obj.map θ.op σ) ∈ W.left.marked) ↔
      ∀ a : Δ[1] ⟶ stdSimplex.obj n.unop, IsCartesianEdge W.hom.hom (a ≫ SSet.yonedaEquiv.symm σ)
    constructor
    · intro h a
      obtain ⟨θ, rfl⟩ := stdSimplex.map_surjective a
      rw [SSet.yonedaEquiv_symm_naturality_left]
      exact (hm _).1 (h θ)
    · intro h θ
      rw [hm, ← SSet.yonedaEquiv_symm_naturality_left]
      exact h _
  let : PreservesLimits MarkedSSet.forget.{v} := flatAdjunction.rightAdjoint_preservesLimits
  let g := (ihom (flat.obj K)).map Z.hom
  let c := curry (snd (flat.obj K) (sharp.obj B))
  let e := MarkedSSet.forget.mapIso (ihomFlatIso K Z.left)
  let e' := MarkedSSet.forget.mapIso (ihomFlatIso K (sharp.obj B))
  have h : IsPullback ((pullback.fst g c).hom ≫ e.hom) W.hom.hom
      ((ihom K).map p) (curry (snd K B)) := by
    refine ((IsPullback.of_hasPullback g c).map MarkedSSet.forget).of_iso
      (Iso.refl _) e (Iso.refl _) e' ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.id_comp]; rfl
    · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
    · exact ihom_map_hom_ι (flat.obj K) Z.hom
    · rw [Iso.refl_hom, Category.id_comp]
      have hc : c = curryHom (snd (flat.obj K) (sharp.obj B)) := by
        unfold c curry
        rw [ihom_adjunction_homEquiv]
        rfl
      rw [hc]
      change (curryHom (snd (flat.obj K) (sharp.obj B))).hom ≫
        (ihomSubcomplex (flat.obj K) (sharp.obj B)).ι = _
      rw [curryHom_hom_ι]
      exact congrArg (fun t : K ⊗ B ⟶ B ↦ curry t) (MarkedSSet.snd_hom _ _)
  refine Over.isoMk (g := Over.mk ((cartesianEdgeSubcomplex W.hom.hom).ι ≫ W.hom.hom))
    (Subcomplex.eqToIso hCore) ?_ ≪≫
    cartesianCoreSliceIso (Over.isoMk h.isoPullback h.isoPullback_hom_snd)
  change (Subcomplex.eqToIso hCore).hom ≫ (cartesianEdgeSubcomplex W.hom.hom).ι ≫ W.hom.hom =
    (markedCore W.left).ι ≫ W.hom.hom
  rw [← Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]

set_option backward.isDefEq.respectTransparency false in
private theorem classifierTest_equivalent {E B : SSet.{u+1}} {p : E ⟶ B}
    {a : B ⟶ catInfinity.{u}.op}
    (hp : ClassifiesLargeCartesianFibration p (a ≫ catInfinity.oppositeIso.hom))
    (C : SmallQuasicategory.{u}) {K : SSet.{u+1}} (e : catInfinity.lift C ≅ K) :
    CartesianFibrationsEquivalent (classifierCoefficientOver a C).hom (relativeDiagramCoreBase p K) := by
  let Z := MarkedSSetOver.mk (MarkedSSet.natural p hp.1) p
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := MarkedSSet.rlp_markedAnodyne_naturalHom hp.1
  have hcl := CartesianSectionDescent.cartesianFibrationClassifiedBy_natural hp.1 a hp.2
  obtain ⟨m, hm⟩ := cartesianClassifierCoefficientProvider a Z hZ hcl C
  let : catInfinity.{u}.op.Quasicategory := quasicategory_op
  have hs : rightFibrations (classifierCoefficientOver a C).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have ht := MarkedSSet.rightFibrations_coefficientProjection (catInfinity.lift C) Z hZ
  have he := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence m hs ht).1 hm
  have hc := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    ((isRightFibration_iff_rightFibrations _).2 ht)).2
  let i := coefficientCoreIso hp.1 (catInfinity.lift C) ≪≫ (relativeDiagramCores hp.1).mapIso e.symm.op
  exact CartesianFibrationsEquivalent.trans (q := MarkedSSet.coefficientProjection (catInfinity.lift C) Z)
    ⟨m.left, m.w, fun _ _ ↦ hc _, he⟩ (.of_iso ((Over.forget B).mapIso i) i.hom.w)

private theorem sliceCartesian {B K : SSet.{v}} [B.Quasicategory] (x : K ⟶ B) :
    IsCartesianFibration (simplicialOvercategoryProjection x) :=
  ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    (isRightFibration_simplicialOvercategoryProjection x)).1

private theorem sliceTest_congr {B : SSet.{v}} [B.Quasicategory] {x y : Δ[0] ⟶ B}
    (h : AreHomotopic x y) : CartesianFibrationsEquivalent
      (simplicialOvercategoryProjection x) (simplicialOvercategoryProjection y) := by
  let : SSet.coherentIso.{v}.KanComplex := coherentIso_kanComplex
  obtain ⟨H, hx, hy⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  let c : SSet.coherentIso.{v} ⟶ B :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ H
  have hc (v : SSet.coherentIso.{v} _⦋0⦌) :
      (SSet.const v : Δ[0] ⟶ _) ≫ c =
        CartesianMonoidalCategory.lift (𝟙 _) (SSet.const v) ≫ H := by
    rw [show c = _ ≫ H from rfl, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
      Category.comp_id, stdSimplex.isTerminalObj₀.hom_ext
        ((SSet.const v : Δ[0] ⟶ _) ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _)]
  have aux {z : Δ[0] ⟶ B} (k : Δ[0] ⟶ SSet.coherentIso.{v})
      (hk : leftAnodyneExtensions k) (hz : k ≫ c = z) :
      CartesianFibrationsEquivalent (simplicialOvercategoryProjection c)
        (simplicialOvercategoryProjection z) := by
    have ht := Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne k hk hz
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
    exact ⟨_, simplicialOvercategoryRestrict_projection k hz, fun _ _ ↦
      ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
        (isRightFibration_simplicialOvercategoryProjection z)).2 _,
      .of_categoricalEquivalences _ (categoricalEquivalence_of_rlp_monomorphisms ht)⟩
  have hs := aux _ (SSet.coherentIso.sourceInclusion_eq_const ▸ leftAnodyneExtensions_coherentSource)
    ((hc _).trans hx)
  exact (hs.symm (sliceCartesian c) (sliceCartesian x)).trans
    (aux _ leftAnodyneExtensions_coherentTarget ((hc _).trans hy))

private theorem sliceTest_change {B D : SSet.{v}} [B.Quasicategory] [D.Quasicategory]
    (x : Δ[0] ⟶ B) (y : Δ[0] ⟶ D) (f : B ⟶ D) (hf : categoricalEquivalences f)
    (h : AreHomotopic (x ≫ f) y) :
    CartesianFibrationsEquivalent (simplicialOvercategoryProjection x)
      (pullback.snd (simplicialOvercategoryProjection y) f) := by
  let p := simplicialOvercategoryProjection (x ≫ f)
  let g := pullback.lift (simplicialOvercategoryPostcomp x f) (simplicialOvercategoryProjection x)
    (simplicialOvercategoryPostcomp_projection x f)
  have hfst := (sliceCartesian (x ≫ f)).isCategoricalEquivalence_pullback_fst
    (.of_categoricalEquivalences f hf)
  have hg : categoricalEquivalences g := by
    apply categoricalEquivalences.of_postcomp _ _ hfst.categoricalEquivalences
    unfold g
    rw [pullback.lift_fst]
    exact categoricalEquivalences_simplicialOvercategoryPostcomp x f hf
  have hr : rightFibrations (pullback.snd p f) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  refine CartesianFibrationsEquivalent.trans (q := pullback.snd p f) ?_
    ((sliceTest_congr h).pullback_snd (sliceCartesian _) (sliceCartesian _) f)
  exact ⟨g, pullback.lift_snd _ _ _, fun _ _ ↦
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
      ((isRightFibration_iff_rightFibrations _).2 hr)).2 _, .of_categoricalEquivalences _ hg⟩

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeTestPoint (C : SmallQuasicategory.{u}) :
    AreHomotopic ((SSet.const (categoricalClassifierVertex C) : Δ[0] ⟶ _) ≫
      opFunctor.map catInfinityOpposite)
      (SSet.const (categoricalClassifierVertex (oppositeQuasicategory C))) := by
  have hv (A : SmallQuasicategory.{u}) (f : A.1 ⟶ A.1) :
      stdSimplex.δ (1 : Fin 2) ≫ ((catInfinity.edgeEquiv A A).symm f).val =
        SSet.const (catInfinity.vertexEquiv.symm A) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact catInfinity.vertexEquiv.eq_symm_apply.mpr ((catInfinity.edgeEquiv A A).symm f).property.1
  have h := (areHomotopic_edge_catInfinityOpposite (C := C) (D := C) (𝟙 C.1)).comp_left
    (stdSimplex.δ (1 : Fin 2))
  rw [← Category.assoc, hv, hv, SSet.const_comp] at h
  rw [SSet.const_comp]
  exact h.op.comp_left (stdSimplex.opIso ⦋0⦌).inv

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeClassifierTest {B : SSet.{u+1}} (a : B ⟶ catInfinity.{u}.op)
    (C : SmallQuasicategory.{u}) :
    CartesianFibrationsEquivalent (classifierCoefficientOver a C).hom
      (classifierCoefficientOver (a ≫ opFunctor.map catInfinityOpposite) (oppositeQuasicategory C)).hom := by
  let : catInfinity.{u}.op.Quasicategory := quasicategory_op
  let f := opFunctor.map catInfinityOpposite.{u}
  let y := SSet.const (X := Δ[0]) (categoricalClassifierVertex (oppositeQuasicategory C))
  let r := simplicialOvercategoryProjection y
  have h := sliceTest_change _ y f ((categoricalEquivalences_op_iff _).2 catInfinityOpposite_equivalence)
    (oppositeTestPoint C)
  have hr := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback r f) (sliceCartesian y)
  exact (h.pullback_snd (sliceCartesian _) hr a).trans
    (.of_iso (pullbackLeftPullbackSndIso r f a) (pullbackLeftPullbackSndIso_hom_snd r f a))

private theorem coreCartesian {B E : SSet.{v}} {p : E ⟶ B} (hp : IsCartesianFibration p)
    (K : SSet.{v}) : IsCartesianFibration (relativeDiagramCoreBase p K) :=
  ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    (isRightFibration_relativeDiagramCoreBase hp K)).1

set_option backward.isDefEq.respectTransparency false in
/-- Over the double opposite of the site, the replacement and the strict pullback of the
original have equivalent right fibrations of degree cores. The test on the replacement
is the opposite simplex, identified with the standard simplex by order reversal. -/
theorem cartesianFibrationsEquivalent_oppositeSiteDegreeCore
    {E T J : SSet.{u+1}} {p : E ⟶ T} {q : J ⟶ T.op} {χ : T.op ⟶ catInfinity.{u}}
    (hp : ClassifiesLargeCartesianFibration p (oppositeOfClassifier χ))
    (hq : ClassifiesLargeCocartesianFibration q χ) (n : ℕ) :
    CartesianFibrationsEquivalent (relativeDiagramCoreBase (opFunctor.map q) Δ[n])
      (relativeDiagramCoreBase (pullback.snd p (opFunctorCompOpFunctorIso.app T).hom) Δ[n]) := by
  let j := opFunctorCompOpFunctorIso.app T
  let a := opFunctor.map χ
  let C : SmallQuasicategory.{u} := ⟨Δ[n], quasicategory_stdSimplex n⟩
  let e : catInfinity.lift (oppositeQuasicategory C) ≅ (Δ[n] : SSet.{u+1}) :=
    (SSet.uliftFunctor.{u+1,u}).mapIso (stdSimplex.opIso ⦋n⦌) ≪≫ uliftStdIso ⦋n⦌
  have hp' : ClassifiesLargeCartesianFibration (pullback.snd p j.hom)
      (a ≫ catInfinity.oppositeIso.hom) := by
    have h := hp.of_isPullback (IsPullback.of_hasPullback p j.hom)
    change ClassifiesLargeCartesianFibration _ (j.hom ≫ j.inv ≫ a ≫ catInfinity.oppositeIso.hom) at h
    rwa [Iso.hom_inv_id_assoc] at h
  have hq' : ClassifiesLargeCartesianFibration (opFunctor.map q)
      ((a ≫ opFunctor.map catInfinityOpposite) ≫ catInfinity.oppositeIso.hom) := by
    rw [show a = opFunctor.map χ from rfl, ← Functor.map_comp]
    exact hq.2
  let : catInfinity.{u}.op.Quasicategory := quasicategory_op
  have htest : IsCartesianFibration (classifierCoefficientOver a C).hom :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) (sliceCartesian _)
  have h := (oppositeClassifierTest a C).trans (classifierTest_equivalent hq' _ e)
  exact (h.symm htest (coreCartesian hq.2.1 _)).trans
    (classifierTest_equivalent hp' C (uliftStdIso ⦋n⦌))

set_option backward.isDefEq.respectTransparency false in
/-- The degree comparison required by `exists_compactCommaRepresentedSiteFamily`.
The original compact comma is pulled back first to the site, then along its
double-opposite isomorphism. The opposite of this composite is the precise
coefficient restriction used by the family construction. -/
theorem compactCommaSiteDegreeZigzag
    {Y T J : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌) (i : T ⟶ Y) {q : J ⟶ T.op} {χ : T.op ⟶ catInfinity.{u}}
    (hp : ClassifiesLargeCartesianFibration (pullback.snd (compactArrowPointCommaBase Y F) i)
      (oppositeOfClassifier χ)) (hq : ClassifiesLargeCocartesianFibration q χ)
    (d : (AsSmall.{u + 1} SimplexCategory)ᵒᵖ) :
    LeftFibrationCovariantZigzag ((relativeDiagramDegreeCoresOverOpposite hq.2.1).obj d)
      ((Over.pullback ((opFunctorCompOpFunctorIso.app T.op).hom ≫ opFunctor.map i)).obj
        ((relativeDiagramDegreeCoresOverOpposite
          (isCartesianFibration_compactArrowPointCommaBase hY F)).obj d)) := by
  let r := compactArrowPointCommaBase Y F
  let p := pullback.snd r i
  let j := (opFunctorCompOpFunctorIso.app T).hom
  let p' := pullback.snd p j
  have hr := isCartesianFibration_compactArrowPointCommaBase hY F
  have hpb : IsPullback (pullback.fst p j ≫ pullback.fst r i) p' r (j ≫ i) :=
    ((IsPullback.of_hasPullback p j).flip.paste_vert (IsPullback.of_hasPullback r i).flip).flip
  have hp' := isCartesianFibration_of_isPullback hpb hr
  let K : SSet.{u + 1} := stdSimplex.obj (AsSmall.down.obj d.unop)
  let P := (relativeDiagramDegreeCoresOverOpposite hp').obj d
  let Q := (relativeDiagramDegreeCoresOverOpposite hq.2.1).obj d
  obtain ⟨f, w, -, he⟩ := cartesianFibrationsEquivalent_oppositeSiteDegreeCore hp hq
    (AsSmall.down.obj d.unop).len
  let m : Q ⟶ P := Over.homMk (opFunctor.map f) (by
    change opFunctor.map f ≫ opFunctor.map (relativeDiagramCoreBase p' K) =
      opFunctor.map (relativeDiagramCoreBase (opFunctor.map q) K)
    rw [← Functor.map_comp]
    exact congrArg opFunctor.map w)
  have hP : leftFibrations P.hom :=
    (rightFibrations_iff_op_leftFibrations _).1 ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_relativeDiagramCoreBase hp' K))
  have hQ : leftFibrations Q.hom :=
    (rightFibrations_iff_op_leftFibrations _).1 ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_relativeDiagramCoreBase hq.2.1 K))
  have hQP : LeftFibrationCovariantZigzag Q P := Relation.EqvGen.rel _ _
    ⟨hQ, hP, m, covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence m
      ((categoricalEquivalences_op_iff f).2 he.categoricalEquivalences)⟩
  let e := (relativeDiagramDegreeCoresOverOppositeBaseChangeIso hpb hr).app d
  -- Opposition of the double-opposite counit is the counit at the opposite site.
  change LeftFibrationCovariantZigzag Q ((Over.pullback (opFunctor.map (j ≫ i))).obj
    ((relativeDiagramDegreeCoresOverOpposite hr).obj d))
  exact Relation.EqvGen.trans _ _ _ hQP
    (Relation.EqvGen.symm _ _ (LeftFibrationCovariantZigzag.of_iso e.symm hP))

end
end HigherToposTheory
