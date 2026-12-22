module

public import HigherToposTheory.Chapter6.InverseImageFunctors
public import HigherToposTheory.Chapter6.SectionCylinders

import Mathlib.CategoryTheory.LiftingProperties.Limits
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.PointedObjectsFibration
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter4.FiniteCofinalDesingularization

/-!
# Inverse image functors on a slice

Let `X` and `Z` be ∞-topoi, let `U` be an object of `X`, and let `r : X ⟶ X_{/U}` be a right adjoint
of the projection. A pair of an inverse image functor `φ : X ⟶ Z` and an arrow `s : 1 ⟶ φ(U)` is an
object of `sectionPairs U Z`, the pullback of `Z_* ⟶ Z` and the evaluation at `U`. The main result
`categoricalEquivalences_sectionComparison` says that
`Fun*(X_{/U}, Z) ⟶ sectionPairs U Z`, `F ↦ (F ∘ r, F(1_U) ⟶ F(r(U)))`, is an equivalence.

The inverse takes `(φ, s)` to the functor `(a ⟶ U) ↦ φ(a) ×_{φ(U)} 1` of `SectionCylinders`. It is
constructed for all pairs at once: the universal pair is a single functor with values in
`Fun(sectionPairs U Z, Z)`. The functor preserves small colimits because colimits in `Z` are
universal, and it is left exact because limits commute with limits.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

namespace SliceClassification

/-! ### The functor of a section cylinder is an inverse image functor -/

section Exactness

variable {X Z T : SSet.{u + 1}} {U : X _⦋0⦌}

private theorem isLeftExact_of_areHomotopic {A : SSet.{u}} [A.Quasicategory] {Z : SSet.{u}}
    [Z.Quasicategory] (hA : AdmitsFiniteColimits A.op) {F G : A ⟶ Z} (h : AreHomotopic F G)
    (hF : IsLeftExact F) : IsLeftExact G := by
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hA] at hF ⊢
  exact fun K _ q hq ↦ (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).1 (hF K q hq)

/-- Let `φ : X ⟶ Z` preserve small colimits and finite limits and let `s : o ⟶ φ(U)` be an edge with
final source. Then `V ↦ o ×_{φ(U)} φ(V)` preserves small colimits, since colimits in `Z` are
universal, and finite limits. -/
theorem IsSectionCylinder.isInverseImageFunctor (hX : IsInfinityTopos.{u, u + 1} X)
    (hZ : IsInfinityTopos.{u, u + 1} Z) {φ : X ⟶ Z} (hφ : IsInverseImageFunctor φ) {o : Z _⦋0⦌}
    (ho : IsFinal Z o) {s : Edge o (φ.app (op ⦋0⦌) U)}
    {Q : sliceOver U ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z}
    (h : IsSectionCylinder φ (SSet.yonedaEquiv.symm s.edge) Q) :
    IsInverseImageFunctor (cylinderFunctor Q) := by
  have := hX.quasicategory_ambient
  have := hZ.quasicategory_ambient
  have hZ' := hZ.connectivityAmbient.isCartesianFibration
  have hA : IsInfinityTopos.{u, u + 1} (sliceOver U) := isInfinityTopos_simplicialOvercategory hX U
  have := hA.quasicategory_ambient
  refine ⟨fun {K} _ q hq ↦ h.isColimitDiagram ?_ q ?_, ?_⟩
  · refine (hasUniversalColimitsOfShape_iff_cartesianTransformation hZ' fun d ↦ ?_).1
      (hZ.hasSmallUniversalColimits K)
    obtain ⟨c, hc, hcolim⟩ := hZ.admitsSmallColimits d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  · obtain ⟨g, -, hg, -⟩ := hX.exists_rightAdjoints_slice U
    exact (congrArg IsColimitDiagram (Category.assoc _ _ _)).mp
      (hφ.1 _ (hg.isColimitDiagram_comp q hq))
  · obtain ⟨Q', hQ', hlim⟩ := exists_isSectionCylinder hZ' φ s ho
    refine isLeftExact_of_areHomotopic hA.admitsFiniteColimits_op (hQ'.areHomotopic hZ' h) ?_
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams hA.admitsFiniteColimits_op _).2
      fun K _ q hq ↦ hlim K q hq fun r hr ↦ hφ.2.isLimitDiagram_postcomp (finite_rightCone K) hr

/-! ### Families of sections -/

/-- A family of arrows as an arrow of the functor category. -/
theorem exists_edge_swapFamily (g : T ⟶ (ihom X).obj Z)
    (p : T ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z)
    (hgp : p ≫ arrowEndpoint Z 1 = g ≫ evalAtVertex U Z) :
    ∃ s : Edge (functionSpaceVertexEquiv T Z (p ≫ arrowEndpoint Z 0))
      ((swapFamily g).app (op ⦋0⦌) U), SSet.yonedaEquiv.symm s.edge = swapFamily p := by
  refine ⟨Edge.mk (SSet.yonedaEquiv (swapFamily p)) ?_ ?_, Equiv.symm_apply_apply _ _⟩
  · rw [edge_δ_one]
    exact swapFamily_app p _
  · rw [edge_δ_zero, swapFamily_app g, ← hgp]
    exact swapFamily_app p _

/-- **Extension of families of functors to the slice.** Consider a family `g` of inverse image
functors `X ⟶ Z` together with a family `p` of sections `1 ⟶ g(U)`. There is a family `R` of inverse
image functors `X_{/U} ⟶ Z` whose value at `V ⟶ U` is `1 ×_{g(U)} g(V)`. -/
theorem exists_inverseImageFamily (hX : IsInfinityTopos.{u, u + 1} X)
    (hZ : IsInfinityTopos.{u, u + 1} Z) (g : T ⟶ (inverseImageFunctors X Z : SSet.{u + 1}))
    (p : T ⟶ (pointedObjects Z : SSet.{u + 1}))
    (hgp : p ≫ pointedObjectsTarget Z = g ≫ inverseImageEvaluation U Z) :
    ∃ (R : T ⟶ (inverseImageFunctors (sliceOver U) Z : SSet.{u + 1}))
      (Q : sliceOver U ⊗ (Δ[1] : SSet.{u + 1}) ⟶
        (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom T).obj Z)),
      IsSectionCylinder (swapFamily (g ≫ (inverseImageFunctors X Z).ι))
        (swapFamily (p ≫ (pointedObjects Z).ι)) Q ∧
      R ≫ (inverseImageFunctors (sliceOver U) Z).ι = swapFamily (cylinderFunctor Q) := by
  have := hZ.quasicategory_ambient
  have := functorSimplicialSet_quasicategory T Z
  have hZ' := hZ.connectivityAmbient.isCartesianFibration
  let g' := g ≫ (inverseImageFunctors X Z).ι
  let p' := p ≫ (pointedObjects Z).ι
  have hgp' : p' ≫ arrowEndpoint Z 1 = g' ≫ evalAtVertex U Z := by
    rw [Category.assoc, Category.assoc]
    exact hgp
  obtain ⟨s, hs⟩ := exists_edge_swapFamily g' p' hgp'
  have ho (t : T _⦋0⦌) : IsFinal Z ((evalAtVertex t Z).app (op ⦋0⦌)
      (functionSpaceVertexEquiv T Z (p' ≫ arrowEndpoint Z 0))) := by
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    exact isFinal_source_of_mem_pointedObjects (p.app (op ⦋0⦌) t).property
  obtain ⟨Q, hQ, -⟩ := exists_isSectionCylinder
    (isCartesianFibration_arrowEndpoint_functor hZ' T) (swapFamily g') s
    (isFinal_functor_of_pointwise ho)
  have hR (t : T _⦋0⦌) : IsInverseImageFunctor (cylinderFunctor Q ≫ evalAtVertex t Z) := by
    have h := hQ.map (evalAtVertex t Z) fun σ hσ ↦ isPullbackSquare_evaluation hZ' hσ t
    rw [← cylinderFunctor_map]
    refine IsSectionCylinder.isInverseImageFunctor hX hZ
      (φ := swapFamily g' ≫ evalAtVertex t Z) ?_ (ho t)
      (s := s.map (evalAtVertex t Z)) ?_
    · exact swapFamily_evaluation g' t ▸ mem_inverseImageFunctors.1 (g.app (op ⦋0⦌) t).property
    · exact (congrArg (fun k ↦ IsSectionCylinder (swapFamily g' ≫ evalAtVertex t Z) k _)
        (SSet.yonedaEquiv_symm_comp _ _)).mp h
  refine ⟨Subcomplex.lift (swapFamily (cylinderFunctor Q))
    (range_le_inverseImageFunctors _ fun t ↦ ?_), Q, hs ▸ hQ, Subcomplex.lift_ι _ _⟩
  rw [← swapFamily_evaluation, swapFamily_swapFamily]
  exact hR t

end Exactness

/-! ### The comparison functor and its inverse -/

section Comparison

variable {X Z T : SSet.{u + 1}} {U : X _⦋0⦌} {r : X ⟶ sliceOver U}

/-- The pairs of an inverse image functor `φ : X ⟶ Z` and an arrow `1 ⟶ φ(U)` with final source. -/
abbrev sectionPairs (U : X _⦋0⦌) (Z : SSet.{u + 1}) : SSet.{u + 1} :=
  pullback (pointedObjectsTarget Z) (inverseImageEvaluation U Z)

/-- Restriction along `f : X ⟶ Y`, together with the evaluation at an arrow `1 ⟶ f(U)` of `Y`. -/
def sectionComparison {Y : SSet.{u + 1}} {f : X ⟶ Y} (hf : IsInverseImageFunctor f) {o : Y _⦋0⦌}
    (α : Edge o (f.app (op ⦋0⦌) U)) (ho : IsFinal Y o) (Z : SSet.{u + 1}) :
    (inverseImageFunctors Y Z : SSet.{u + 1}) ⟶ sectionPairs U Z :=
  pullback.lift (inverseImagePointedEvaluation α ho Z) (inverseImageRestriction hf Z)
    (inverseImagePointedEvaluation_target hf α ho Z)

@[reassoc (attr := simp)]
theorem sectionComparison_fst {Y : SSet.{u + 1}} {f : X ⟶ Y} (hf : IsInverseImageFunctor f)
    {o : Y _⦋0⦌} (α : Edge o (f.app (op ⦋0⦌) U)) (ho : IsFinal Y o) (Z : SSet.{u + 1}) :
    sectionComparison hf α ho Z ≫ pullback.fst _ _ = inverseImagePointedEvaluation α ho Z :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem sectionComparison_snd {Y : SSet.{u + 1}} {f : X ⟶ Y} (hf : IsInverseImageFunctor f)
    {o : Y _⦋0⦌} (α : Edge o (f.app (op ⦋0⦌) U)) (ho : IsFinal Y o) (Z : SSet.{u + 1}) :
    sectionComparison hf α ho Z ≫ pullback.snd _ _ = inverseImageRestriction hf Z :=
  pullback.lift_snd _ _ _

/-- The projection from pairs `(φ, 1 ⟶ φ(U))` to inverse image functors is a left fibration. -/
theorem isLeftFibration_sectionPairs_snd (hZ : IsInfinityTopos.{u, u + 1} Z) (U : X _⦋0⦌) :
    IsLeftFibration (pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z)) := by
  have := hZ.quasicategory_ambient
  intro n i hi
  have : HasLiftingProperty (horn (n + 1) i).ι (pointedObjectsTarget Z) :=
    isLeftFibration_pointedObjectsTarget hZ.connectivityAmbient.exists_isFinal n i hi
  exact (IsPullback.of_hasPullback _ _).hasLiftingProperty (horn (n + 1) i).ι

theorem quasicategory_sectionPairs (hZ : IsInfinityTopos.{u, u + 1} Z) (U : X _⦋0⦌) :
    (sectionPairs U Z).Quasicategory := by
  have := hZ.quasicategory_ambient
  have := functorSimplicialSet_quasicategory X Z
  have : (inverseImageFunctors X Z : SSet.{u + 1}).Quasicategory :=
    quasicategory_inverseImageFunctors _ _
  have : InnerFibration (pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z)) :=
    ⟨fun _ _ _ ⟨i, _, hi⟩ ↦ isLeftFibration_sectionPairs_snd hZ U _ i hi⟩
  exact quasicategory_of_innerFibration
    (pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z))

/-- **Equivalences of pairs.** A natural transformation `K` between inverse image functors `X ⟶ Z`
and a compatible square `L` of arrows give an equivalence of families of pairs if the components of
`K` are equivalences. -/
theorem areHomotopic_sectionPairs (hZ : IsInfinityTopos.{u, u + 1} Z) {f g : T ⟶ sectionPairs U Z}
    (K : T ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom X).obj Z)
    (L : T ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z)
    (hK₀ : SSet.ι₀ ≫ K = (f ≫ pullback.snd _ _) ≫ (inverseImageFunctors X Z).ι)
    (hK₁ : SSet.ι₁ ≫ K = (g ≫ pullback.snd _ _) ≫ (inverseImageFunctors X Z).ι)
    (hL₀ : SSet.ι₀ ≫ L = (f ≫ pullback.fst _ _) ≫ (pointedObjects Z).ι)
    (hL₁ : SSet.ι₁ ≫ L = (g ≫ pullback.fst _ _) ≫ (pointedObjects Z).ι)
    (hKL : L ≫ arrowEndpoint Z 1 = K ≫ evalAtVertex U Z)
    (hK : ∀ (t : T _⦋0⦌) (a : X _⦋0⦌), ∃ (x y : Z _⦋0⦌) (e : Edge x y), IsIso (homMk e) ∧
      SSet.yonedaEquiv.symm e.edge =
        (lift (SSet.const t) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K) ≫ evalAtVertex a Z) :
    AreHomotopic f g := by
  have := hZ.quasicategory_ambient
  have := functorSimplicialSet_quasicategory X Z
  obtain ⟨K', hK', hK₀', hK₁'⟩ := exists_cylinder_lift (exists_inverseImageFunctors_eq X Z) K _ _
    hK₀ hK₁
  obtain ⟨L', hL', hL₀', hL₁'⟩ := exists_cylinder_lift
    ⟨_, pointedObjects_eq_fullSubcategory Z⟩ L _ _
    hL₀ hL₁
  have hKL' : L' ≫ pointedObjectsTarget Z = K' ≫ inverseImageEvaluation U Z := by
    rw [pointedObjectsTarget, inverseImageEvaluation, ← Category.assoc, ← Category.assoc, hL', hK',
      hKL]
  let H : SSet.Homotopy f g :=
    { h := pullback.lift L' K' hKL'
      h₀ := by
        change SSet.ι₀ ≫ pullback.lift L' K' hKL' = f
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, hL₀']
        · rw [Category.assoc, pullback.lift_snd, hK₀']
      h₁ := by
        change SSet.ι₁ ≫ pullback.lift L' K' hKL' = g
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, hL₁']
        · rw [Category.assoc, pullback.lift_snd, hK₁']
      rel := ((SSet.Subcomplex.isInitialBot (X := T)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u + 1}))).hom_ext _ _ }
  have hq := isLeftFibration_sectionPairs_snd hZ U
  have : (inverseImageFunctors X Z : SSet.{u + 1}).Quasicategory :=
    quasicategory_inverseImageFunctors _ _
  have : (sectionPairs U Z).Quasicategory := quasicategory_sectionPairs hZ U
  refine areHomotopic_of_homotopy H fun t ↦ isIso_homMk_of_isLeftFibration _ hq _
    (isIso_homMk_of_fullSubcategory_ι (exists_inverseImageFunctors_eq X Z) _ ?_)
  refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff
    (P := X) (Q := Z) _).2 fun a ↦ ?_
  obtain ⟨x, y, e, he, h⟩ := hK t a
  refine isIso_homMk_of_edge_eq e _ (SSet.yonedaEquiv.symm.injective (h.trans ?_)) he
  have h₂ : SSet.yonedaEquiv.symm (homEdge H t).edge ≫ pullback.snd _ _ ≫
      (inverseImageFunctors X Z).ι = lift (SSet.const t) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K := by
    rw [homEdge_yoneda, Category.assoc, ← Category.assoc H.h]
    refine congrArg (_ ≫ ·) (Eq.trans (congrArg (· ≫ _) ?_) hK')
    exact pullback.lift_snd _ _ _
  rw [← h₂]
  exact (Category.assoc _ _ _).trans (SSet.yonedaEquiv_symm_comp (homEdge H t).edge
    ((pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z) ≫
      (inverseImageFunctors X Z).ι) ≫ evalAtVertex a Z))

private theorem isPullbackSquare_swapFamily (hZ : IsInfinityTopos.{u, u + 1} Z)
    (g : T ⟶ (inverseImageFunctors X Z : SSet.{u + 1}))
    {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (hσ : IsPullbackSquare σ) :
    IsPullbackSquare (σ ≫ swapFamily (g ≫ (inverseImageFunctors X Z).ι)) := by
  have := hZ.quasicategory_ambient
  refine isPullbackSquare_functor_of_pointwise fun t ↦ ?_
  rw [Category.assoc, swapFamily_evaluation]
  exact (mem_inverseImageFunctors.1 (g.app (op ⦋0⦌) t).property).isPullbackSquare hσ

/-- Homotopic arrows `1 ⟶ f(U)` give equivalent comparison functors. -/
theorem areHomotopic_sectionComparison (hZ : IsInfinityTopos.{u, u + 1} Z) {Y : SSet.{u + 1}}
    [Y.Quasicategory] {f : X ⟶ Y} (hf : IsInverseImageFunctor f) {o : Y _⦋0⦌}
    {α β : Edge o (f.app (op ⦋0⦌) U)} (h : homMk α = homMk β) (ho : IsFinal Y o) :
    AreHomotopic (sectionComparison hf α ho Z) (sectionComparison hf β ho Z) := by
  have := hZ.quasicategory_ambient
  let j := (inverseImageFunctors Y Z).ι
  let S : Y ⟶ (ihom (inverseImageFunctors Y Z : SSet.{u + 1})).obj Z := swapFamily j
  obtain ⟨σ, hσ⟩ := exists_square_of_comp_eq α (Edge.id o) (Edge.id (f.app (op ⦋0⦌) U)) β (by
    rw [HomotopyCategory.homMk_id, HomotopyCategory.homMk_id, Category.comp_id,
      Category.id_comp, h])
  have hj {V : SSet.{u + 1}} (k : V ⟶ Y) : swapFamily (k ≫ S) = j ≫ (pre k).app Z := by
    rw [comp_swapFamily, swapFamily_swapFamily]
  have hid {C : SSet.{u + 1}} (x : C _⦋0⦌) :
      SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) x,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  let H : X ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom (inverseImageFunctors Y Z : SSet.{u + 1})).obj Z :=
    fst X (Δ[1] : SSet.{u + 1}) ≫ f ≫ S
  have hH (i : Fin 2) : lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = f ≫ S := by
    rw [lift_fst_assoc, Category.id_comp]
  have hH' (x : X _⦋0⦌) : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H =
      SSet.const (f.app (op ⦋0⦌) x) ≫ S := by
    rw [lift_fst_assoc, ← Category.assoc, SSet.const_comp]
  refine areHomotopic_sectionPairs hZ (swapCylinder H) (swapCylinder (σ ≫ S)) ?_ ?_ ?_ ?_ ?_
    fun t a ↦ ⟨_, _, Edge.id ((evalAtVertex t Z).app (op ⦋0⦌) (S.app (op ⦋0⦌)
      (f.app (op ⦋0⦌) a))), ?_, ?_⟩
  · rw [sectionComparison_snd, inverseImageRestriction_ι]
    exact (ι₀_swapCylinder H).trans ((congrArg swapFamily (hH 0)).trans (hj f))
  · rw [sectionComparison_snd, inverseImageRestriction_ι]
    exact (ι₁_swapCylinder H).trans ((congrArg swapFamily (hH 1)).trans (hj f))
  · rw [sectionComparison_fst, inverseImagePointedEvaluation_ι]
    refine (ι₀_swapCylinder _).trans (Eq.trans (congrArg swapFamily ?_) (hj _))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ S) hσ.left.symm)
  · rw [sectionComparison_fst, inverseImagePointedEvaluation_ι]
    refine (ι₁_swapCylinder _).trans (Eq.trans (congrArg swapFamily ?_) (hj _))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ S) hσ.right.symm)
  · refine (swapCylinder_comp_evaluation (σ ≫ S) (stdSimplex.obj₀Equiv.symm 1)).trans
      (Eq.trans (congrArg uncurry ?_) (swapCylinder_comp_evaluation H U).symm)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ S) ?_) (hH' U).symm)
    exact hσ.bottom.symm.trans (hid _)
  · rw [HomotopyCategory.homMk_id]
    infer_instance
  · rw [swapCylinder_evaluation, hH' a, SSet.const_comp, SSet.const_comp, hid]

/-- The universal family of functors on the slice. -/
theorem exists_universal_sectionCylinder (hX : IsInfinityTopos.{u, u + 1} X)
    (hZ : IsInfinityTopos.{u, u + 1} Z) (U : X _⦋0⦌) :
    ∃ (R : sectionPairs U Z ⟶ (inverseImageFunctors (sliceOver U) Z : SSet.{u + 1}))
      (Q : sliceOver U ⊗ (Δ[1] : SSet.{u + 1}) ⟶
        (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom (sectionPairs U Z)).obj Z)),
      IsSectionCylinder (swapFamily (pullback.snd _ _ ≫ (inverseImageFunctors X Z).ι))
        (swapFamily (pullback.fst _ _ ≫ (pointedObjects Z).ι)) Q ∧
      R ≫ (inverseImageFunctors (sliceOver U) Z).ι = swapFamily (cylinderFunctor Q) :=
  exists_inverseImageFamily hX hZ _ _ pullback.condition

variable [(sliceOver U).Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
  (hZ : IsInfinityTopos.{u, u + 1} Z)
  (hr : IsInverseImageFunctor r) (η : AdjunctionUnitTransformation (sliceProj U) r)
  (hη : η.IsUnit) (α : Edge (sliceOne U) (r.app (op ⦋0⦌) U))
  (hα : α.edge = (homEdge η (sliceOne U)).edge) (ho : IsFinal (sliceOver U) (sliceOne U))
  {R : sectionPairs U Z ⟶ (inverseImageFunctors (sliceOver U) Z : SSet.{u + 1})}
  {Q : sliceOver U ⊗ (Δ[1] : SSet.{u + 1}) ⟶
    (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom (sectionPairs U Z)).obj Z)}
  (hQ : IsSectionCylinder (swapFamily (pullback.snd _ _ ≫ (inverseImageFunctors X Z).ι))
    (swapFamily (pullback.fst _ _ ≫ (pointedObjects Z).ι)) Q)
  (hR : R ≫ (inverseImageFunctors (sliceOver U) Z).ι = swapFamily (cylinderFunctor Q))

include hX hZ η hη hα hQ hR

/-- A functor on the slice is recovered from its restriction to `X` and its section. -/
theorem areHomotopic_sectionComparison_comp :
    AreHomotopic (sectionComparison hr α ho Z ≫ R) (𝟙 _) := by
  have := hX.quasicategory_ambient
  have := hZ.quasicategory_ambient
  let F : SSet.{u + 1} := inverseImageFunctors (sliceOver U) Z
  let Φ : F ⟶ sectionPairs U Z := sectionComparison hr α ho Z
  let j : F ⟶ (ihom (sliceOver U)).obj Z := (inverseImageFunctors (sliceOver U) Z).ι
  have := functorSimplicialSet_quasicategory (sectionPairs U Z) Z
  have := functorSimplicialSet_quasicategory F Z
  have := functorSimplicialSet_quasicategory (sliceOver U) Z
  have hZ' := hZ.connectivityAmbient.isCartesianFibration
  -- the first cylinder
  have h₁ := hQ.map ((pre Φ).app Z) fun σ hσ ↦ isPullbackSquare_functor_of_pointwise fun t ↦ by
    have h := isPullbackSquare_evaluation hZ' hσ (Φ.app (op ⦋0⦌) t)
    rwa [Category.assoc, pre_evaluation]
  rw [swapFamily_pre, swapFamily_pre] at h₁
  -- the second cylinder
  have hF (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ sliceOver U) (hσ : IsPullbackSquare σ) :
      IsPullbackSquare (σ ≫ swapFamily j) := by
    refine isPullbackSquare_functor_of_pointwise fun t ↦ ?_
    rw [Category.assoc, swapFamily_evaluation]
    exact (mem_inverseImageFunctors.1 t.property).isPullbackSquare hσ
  obtain ⟨Q', h₂, hQ'⟩ := exists_isSectionCylinder_of_functor
    hX.connectivityAmbient.isCartesianFibration hX.connectivityAmbient.exists_isFinal η hη
    (swapFamily j) hF
  have e₁ : Φ ≫ pullback.snd _ _ ≫ (inverseImageFunctors X Z).ι = j ≫ (pre r).app Z := by
    rw [← Category.assoc, sectionComparison_snd, inverseImageRestriction_ι]
  have e₂ : Φ ≫ pullback.fst _ _ ≫ (pointedObjects Z).ι =
      j ≫ (pre (SSet.yonedaEquiv.symm α.edge)).app Z := by
    rw [← Category.assoc, sectionComparison_fst, inverseImagePointedEvaluation_ι]
  rw [e₁, e₂, ← comp_swapFamily, ← comp_swapFamily, hα] at h₁
  have h := h₁.areHomotopic (isCartesianFibration_arrowEndpoint_functor hZ' F) h₂
  rw [hQ', cylinderFunctor_map] at h
  refine areHomotopic_of_comp_fullSubcategory_ι (exists_inverseImageFunctors_eq _ Z) ?_
  have h' := areHomotopic_swapFamily h
  rw [swapFamily_swapFamily, ← comp_swapFamily, ← hR] at h'
  rw [Category.id_comp, Category.assoc]
  exact h'

/-- A functor on `X` with a section is recovered from the corresponding functor on the slice. -/
theorem areHomotopic_comp_sectionComparison :
    AreHomotopic (R ≫ sectionComparison hr α ho Z) (𝟙 _) := by
  have := hX.quasicategory_ambient
  have := hZ.quasicategory_ambient
  let E : SSet.{u + 1} := sectionPairs U Z
  let Φ := sectionComparison hr α ho Z
  let W := (ihom E).obj Z
  let g : E ⟶ (inverseImageFunctors X Z : SSet.{u + 1}) := pullback.snd _ _
  let p : E ⟶ (pointedObjects Z : SSet.{u + 1}) := pullback.fst _ _
  have : W.Quasicategory := functorSimplicialSet_quasicategory E Z
  have := functorSimplicialSet_quasicategory X Z
  have hZ' := hZ.connectivityAmbient.isCartesianFibration
  obtain ⟨t, ht⟩ := hX.connectivityAmbient.exists_isFinal
  let g' := g ≫ (inverseImageFunctors X Z).ι
  let p' := p ≫ (pointedObjects Z).ι
  have hgp' : p' ≫ arrowEndpoint Z 1 = g' ≫ evalAtVertex U Z := by
    rw [Category.assoc, Category.assoc]
    exact pullback.condition
  obtain ⟨s, hs⟩ := exists_edge_swapFamily g' p' hgp'
  have hfinal {v : W _⦋0⦌} (h : ∀ x : E _⦋0⦌, IsFinal Z ((evalAtVertex x Z).app (op ⦋0⦌) v)) :
      IsFinal W v := isFinal_functor_of_pointwise h
  have ho' : IsFinal W (functionSpaceVertexEquiv E Z (p' ≫ arrowEndpoint Z 0)) := by
    refine hfinal fun x ↦ ?_
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    exact isFinal_source_of_mem_pointedObjects (p.app (op ⦋0⦌) x).property
  have ht' : IsFinal W ((swapFamily g').app (op ⦋0⦌) t) := by
    refine hfinal fun x ↦ ?_
    have h := (mem_inverseImageFunctors.1 (g.app (op ⦋0⦌) x).property).isFinal ht
    rwa [show (functionSpaceVertexEquiv X Z).symm (g.app (op ⦋0⦌) x).val =
      swapFamily g' ≫ evalAtVertex x Z from (swapFamily_evaluation g' x).symm] at h
  -- the equivalence of functors on `X`
  obtain ⟨e, w, he, hw, hrel⟩ := IsSectionCylinder.exists_homotopy
    hX.connectivityAmbient.isCartesianFibration ht η hη
    (fun σ hσ ↦ isPullbackSquare_swapFamily hZ g hσ) ht' ho' (hs.symm ▸ hQ) α hα
  obtain ⟨σ, hσ⟩ := exists_square_of_comp_eq _ _ _ _ hrel
  -- the two components of the homotopy
  have hσ₀ : SSet.ι₀ ≫ σ = SSet.yonedaEquiv.symm α.edge ≫ cylinderFunctor Q :=
    hσ.left.symm.trans (SSet.yonedaEquiv_symm_comp α.edge (cylinderFunctor Q)).symm
  have hR' {V : SSet.{u + 1}} (k : V ⟶ sliceOver U) :
      R ≫ (inverseImageFunctors (sliceOver U) Z).ι ≫ (pre k).app Z =
        swapFamily (k ≫ cylinderFunctor Q) := by
    rw [← Category.assoc, hR, swapFamily_pre]
  refine areHomotopic_sectionPairs hZ (swapCylinder e.h) (swapCylinder σ) ?_ ?_ ?_ ?_ ?_
    fun x a ↦ ⟨_, _, (homEdge e a).map (evalAtVertex x Z), ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, sectionComparison_snd_assoc,
      inverseImageRestriction_ι, hR']
    exact (ι₀_swapCylinder e.h).trans (congrArg swapFamily e.h₀)
  · rw [Category.id_comp]
    exact (ι₁_swapCylinder e.h).trans ((congrArg swapFamily e.h₁).trans (swapFamily_swapFamily g'))
  · rw [Category.assoc, Category.assoc, sectionComparison_fst_assoc,
      inverseImagePointedEvaluation_ι, hR']
    exact (ι₀_swapCylinder σ).trans (congrArg swapFamily hσ₀)
  · rw [Category.id_comp]
    exact (ι₁_swapCylinder σ).trans ((congrArg swapFamily (hσ.right.symm.trans hs)).trans
      (swapFamily_swapFamily p'))
  · refine (swapCylinder_comp_evaluation σ (stdSimplex.obj₀Equiv.symm 1)).trans
      (Eq.trans ?_ (swapCylinder_comp_evaluation e.h U).symm)
    exact congrArg uncurry (hσ.bottom.symm.trans (homEdge_yoneda e U))
  · have := he a
    exact inferInstanceAs (IsIso
      ((mapHomotopyCategory (evalAtVertex x Z)).map (homMk (homEdge e a))))
  · refine Eq.trans ?_ (swapCylinder_evaluation e.h x a).symm
    rw [← homEdge_yoneda]
    exact (SSet.yonedaEquiv_symm_comp (homEdge e a).edge (evalAtVertex x Z)).symm

end Comparison

/-- **The comparison is an equivalence.** Inverse image functors `X_{/U} ⟶ Z` are the same as pairs
of an inverse image functor `φ : X ⟶ Z` and an arrow `1 ⟶ φ(U)`. -/
theorem categoricalEquivalences_sectionComparison
    {X Z : SSet.{u + 1}} {U : X _⦋0⦌} {r : X ⟶ sliceOver U} [(sliceOver U).Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (hZ : IsInfinityTopos.{u, u + 1} Z)
    (hr : IsInverseImageFunctor r) (η : AdjunctionUnitTransformation (sliceProj U) r)
    (hη : η.IsUnit) (α : Edge (sliceOne U) (r.app (op ⦋0⦌) U))
    (hα : α.edge = (homEdge η (sliceOne U)).edge) (ho : IsFinal (sliceOver U) (sliceOne U)) :
    categoricalEquivalences (sectionComparison hr α ho Z) := by
  obtain ⟨R, Q, hQ, hR⟩ := exists_universal_sectionCylinder hX hZ U
  have := quasicategory_sectionPairs hZ U
  have := hZ.quasicategory_ambient
  have := functorSimplicialSet_quasicategory (sliceOver U) Z
  have : (inverseImageFunctors (sliceOver U) Z : SSet.{u + 1}).Quasicategory :=
    quasicategory_inverseImageFunctors _ _
  exact (categoricalEquivalences_iff_exists_inverse _).2 ⟨R,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (areHomotopic_sectionComparison_comp hX hZ hr η hη α hα ho hQ hR),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (areHomotopic_comp_sectionComparison hX hZ hr η hη α hα ho hQ hR)⟩

end SliceClassification

end

end HigherToposTheory
