module

public import HigherToposTheory.Chapter6.RealizationConnectivityReduction
public import HigherToposTheory.Chapter6.RealizationOuterSkeletonWeakEquivalence
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter5.TruncatedObjects
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# The classical model comparison in HTT 6.5.3.10

A transformation that is a weak equivalence through outer degree `n`
has a realization representative which lifts against Kan fibrations with
`(n - 1)`-truncated fibers. The representative is obtained from the original
transformation by an actual geometric weak equivalence on its target.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.BisimplicialDiagonal
open scoped Simplicial

universe u

namespace HigherToposTheory.RealizationConnectivity

noncomputable section

local instance realizationConnectivityLiftingKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem mono_realizationMap {F G : Diagram.{u}} (q : F ⟶ G)
    (hq : ∀ d, Mono (q.app d)) : Mono (realizationMap q) := by
  let hd : Mono (diagonal.map q) := (NatTrans.mono_iff_mono_app _).2 (fun d ↦ by
    change Mono ((q.app d).app d)
    let : Mono (q.app d) := hq d
    infer_instance)
  let : Mono ((realizationIso F).hom ≫ diagonal.map q) := mono_comp _ _
  exact mono_of_mono_fac (realizationIso_natural q)

/-- For an original rowwise monomorphism, the low-degree weak equivalences
suffice for strict lifting of the original realization map against every
Kan fibration with the indicated truncated vertex fibers. -/
theorem realization_lifts_of_weak_through_boundaryAbove {F G : Diagram.{u}} (q : F ⟶ G)
    (hm : ∀ d, Mono (q.app d)) (n : ℕ)
    (h : ∀ d : ℕ, d ≤ n → simplicialGeometricWeakEquivalences (q.app (op ⦋d⦌)))
    {A B : SSet.{u}} (p : A ⟶ B) [Fibration p]
    (hp : (boundaryAbove n).rlp p) :
    HasLiftingProperty (realizationMap q) p := by
  let i := relativeOuterSkeletonFromSource q n
  let j := relativeOuterSkeletonToTarget q n
  have hfac : realizationMap i ≫ realizationMap j = realizationMap q := by
    rw [← realizationMap_comp, relativeOuterSkeleton_fac]
  let : Mono (realizationMap q) := mono_realizationMap q hm
  have hiM : Mono (realizationMap i) := mono_of_mono_fac hfac
  have hiW : simplicialGeometricWeakEquivalences (realizationMap i) :=
    realizationMap_weak_of_pointwise i (relativeOuterSkeletonFromSource_weak_of_rowMap_weak q hm n
      (outerSkeletonRowMap_weak q n h))
  have hAn := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2 ⟨hiM, hiW⟩
  have hi := hAn p ((fibration_iff p).1 inferInstance)
  have hj := relativeOuterSkeleton_realization_lifts q n p hp
  rw [← hfac]
  constructor
  intro a b sq
  let si : CommSq a (realizationMap i) p (realizationMap j ≫ b) :=
    ⟨by rw [← Category.assoc]; exact sq.w⟩
  obtain ⟨li⟩ := (hi.sq_hasLift si).exists_lift
  let sj : CommSq li.l (realizationMap j) p b := ⟨li.fac_right⟩
  obtain ⟨lj⟩ := (hj.sq_hasLift sj).exists_lift
  exact ⟨⟨lj.l, by rw [Category.assoc, lj.fac_left, li.fac_left], lj.fac_right⟩⟩

/-- The classical realization comparison lifts against any Kan fibration
with `(n - 1)`-truncated vertex fibers. -/
theorem realization_lifts_of_weak_through {F G : Diagram.{u}} (q : F ⟶ G)
    (hm : ∀ d, Mono (q.app d)) (n : ℕ)
    (h : ∀ d : ℕ, d ≤ n → simplicialGeometricWeakEquivalences (q.app (op ⦋d⦌)))
    {A B : SSet.{u}} (p : A ⟶ B) [Fibration p]
    (hp : ∀ v : (Δ[0] : SSet.{u}) ⟶ B, IsHomotopyTruncated ((n : ℤ) - 1) (pullback p v)) :
    HasLiftingProperty (realizationMap q) p :=
  realization_lifts_of_weak_through_boundaryAbove q hm n h p ((boundaryAbove_rlp_iff p n).2
    (fun d hd ↦ hasLiftingProperty_boundary_of_fibration_of_truncated_vertexFibers p hp d
      (by simpa using (Int.ofNat_lt.mpr hd))))

private theorem boundaryAbove_pullbackHom_boundary {A B : SSet.{u}} (p : A ⟶ B)
    (n m : ℕ) (hp : (boundaryAbove n).rlp p)
    (P : internalHom.PullbackObjObj (boundary.{u} m).ι p) :
    (boundaryAbove n).rlp P.π := by
  apply (boundaryAbove_rlp_iff P.π n).2
  intro d hd
  let Q := Subcomplex.unionProd.pushoutObjObj (boundary.{u} m) (boundary.{u} d)
  apply (internalHomAdjunction₂.hasLiftingProperty_iff Q P).1
  change HasLiftingProperty ((boundary.{u} m).unionProd (boundary.{u} d)).ι p
  refine hasLiftingProperty_of_surjective_through _ p n ?_ ((boundaryAbove_rlp_iff p n).1 hp)
  intro k hk z
  have hz : z.2 ∈ (boundary.{u} d).obj (op ⦋k⦌) := by
    rw [boundary_obj_eq_univ k d (hk.trans_lt hd)]
    exact Set.mem_univ _
  exact ⟨⟨z, (Subcomplex.mem_unionProd_iff (boundary.{u} m) (boundary.{u} d) z).2 (Or.inl hz)⟩, rfl⟩

/-- The comparison on the genuine simplicial mapping objects is a trivial
Kan fibration for any truncated Kan fibration used to test connectivity. -/
theorem realization_pullbackHom_rlp_monomorphisms {F G : Diagram.{u}} (q : F ⟶ G)
    (hm : ∀ d, Mono (q.app d)) (n : ℕ)
    (h : ∀ d : ℕ, d ≤ n → simplicialGeometricWeakEquivalences (q.app (op ⦋d⦌)))
    {A B : SSet.{u}} (p : A ⟶ B) [Fibration p] (hp : (boundaryAbove n).rlp p)
    (P : internalHom.PullbackObjObj (realizationMap q) p) :
    (monomorphisms SSet.{u}).rlp P.π := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (realizationMap q)
    (boundary.{u} m).ι
  apply (internalHomAdjunction₂.hasLiftingProperty_iff Q P).1
  have e : Arrow.mk Q.ι ≅ Arrow.mk Q.flipTensor.ι := Arrow.isoMk (Iso.refl _) (β_ _ _)
  apply (HasLiftingProperty.iff_of_arrow_iso_left e p).2
  let R := Functor.PullbackObjObj.ofHasPullback internalHom (boundary.{u} m).ι p
  let : Fibration R.π := SSet.fibration_pullbackObjObjπ R
  apply (internalHomAdjunction₂.hasLiftingProperty_iff Q.flipTensor R).2
  exact realization_lifts_of_weak_through_boundaryAbove q hm n h R.π
    (boundaryAbove_pullbackHom_boundary p n m hp R)

/-- Every literal weak comparison through `n` has a row-monic realization
representative with the preceding lifting property. The arrow back to the
given target is an actual geometric weak equivalence of realizations. -/
theorem exists_realization_weak_lifting_representative {F G : Diagram.{u}} (q : F ⟶ G) (n : ℕ)
    (h : ∀ d : ℕ, d ≤ n → simplicialGeometricWeakEquivalences (q.app (op ⦋d⦌))) :
    ∃ (T : Diagram.{u}) (i : F ⟶ T) (j : T ⟶ G),
      realizationMap i ≫ realizationMap j = realizationMap q ∧
      simplicialGeometricWeakEquivalences (realizationMap j) ∧
      ∀ {A B : SSet.{u}} (p : A ⟶ B) [Fibration p],
        (∀ v : (Δ[0] : SSet.{u}) ⟶ B,
          IsHomotopyTruncated ((n : ℤ) - 1) (pullback p v)) →
        HasLiftingProperty (realizationMap i) p := by
  obtain ⟨T, i, j, hfac, hi, hlow, _, hj⟩ := exists_mono_factorization q n h
  refine ⟨T, i, j, ?_, hj, ?_⟩
  · rw [← realizationMap_comp, hfac]
  · intro A B p _ hp
    exact realization_lifts_of_weak_through i hi n hlow p hp

/-- The mapping comparison for an arbitrary literal transformation can be
computed on a row-monic representative with the same source and a weak
equivalence back to the original target. -/
theorem exists_realization_orthogonal_representative {F G : Diagram.{u}} (q : F ⟶ G) (n : ℕ)
    (h : ∀ d : ℕ, d ≤ n → simplicialGeometricWeakEquivalences (q.app (op ⦋d⦌))) :
    ∃ (T : Diagram.{u}) (i : F ⟶ T) (j : T ⟶ G),
      (∀ d, Mono (i.app d)) ∧
      realizationMap i ≫ realizationMap j = realizationMap q ∧
      simplicialGeometricWeakEquivalences (realizationMap j) ∧
      ∀ {A B : SSet.{u}} (p : A ⟶ B) [Fibration p],
        (∀ v : (Δ[0] : SSet.{u}) ⟶ B,
          IsHomotopyTruncated ((n : ℤ) - 1) (pullback p v)) →
        ∀ P : internalHom.PullbackObjObj (realizationMap i) p,
          (monomorphisms SSet.{u}).rlp P.π := by
  obtain ⟨T, i, j, hfac, hi, hlow, _, hj⟩ := exists_mono_factorization q n h
  refine ⟨T, i, j, hi, ?_, hj, ?_⟩
  · rw [← realizationMap_comp, hfac]
  · intro A B p _ hp P
    exact realization_pullbackHom_rlp_monomorphisms i hi n hlow p
      ((boundaryAbove_rlp_iff p n).2 (fun d hd ↦
        hasLiftingProperty_boundary_of_fibration_of_truncated_vertexFibers p hp d
          (by simpa using (Int.ofNat_lt.mpr hd)))) P

end

end HigherToposTheory.RealizationConnectivity
