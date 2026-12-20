module

public import HigherToposTheory.Chapter5.FilteredTopologicalCategories
public import HigherToposTheory.Chapter5.TopologicalNerveCommonTarget
import HigherToposTheory.Chapter1.SingularSphereComparison
import HigherToposTheory.Chapter1.WeakHomotopySphere
import HigherToposTheory.Chapter2.PointBaseTopologicalStraightening
import HigherToposTheory.Chapter4.JoinRealizationEquivalence
import HigherToposTheory.Chapter5.CollapsedInitialBoundaryCone
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import all HigherToposTheory.Chapter1.GeometricRealizationUniverse

/-!
# Sphere postcomposition in a filtered topological nerve

For the forward implication of
[HTT Proposition 5.3.1.15, pp. 384–385](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=402),
the sphere map is represented on the marked collapsed boundary. The coherent
realization of a join has weakly contractible mapping spaces from the first
factor to the second. This gives a nullhomotopy after enriched postcomposition
by the leg from the surviving vertex to the cone point.
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial Topology MonoidalCategory

universe u v w

namespace HigherToposTheory

noncomputable section

local notation "R" => coherentRealization
local notation "G" => cgGeometricRealization
local notation "T" => topologicalCoherentRealization
local notation "J" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "L" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "P" => LeanFormalizations.Quasicategories.simplicialJoinInr

private abbrev homContinuous {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}}
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D) (x y : C) :
    C(TopologicalCategory.homSpace x y, TopologicalCategory.homSpace (F.obj x) (F.obj y)) :=
  (cgForgetToTop.map (F.map x y)).hom

private theorem map_composePoints {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}}
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D) {x y z : C}
    (p : TopologicalCategory.homSpace x y) (q : TopologicalCategory.homSpace y z) :
    homContinuous F x z (TopologicalCategory.composePoints p q) =
      TopologicalCategory.composePoints (homContinuous F x y p) (homContinuous F y z q) := by
  let A := x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y
  let B := y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z
  let D' := F.obj x ⟶[CompactlyGeneratedWeakHausdorff.{u}] F.obj z
  exact congrArg (fun k : (A ⊗ B) ⟶ D' => (cgForgetToTop.map k) (p, q)) (F.map_comp x y z)

private abbrev joinLeft {K : SSet.{u}} (x : (R).obj K) :
    (R).obj (J K Δ[0]) := ((R).map (L K Δ[0])).obj x

private abbrev joinApex (K : SSet.{u}) : (R).obj (J K Δ[0]) :=
  ((R).map (P K Δ[0])).obj (vertex R coherentRealizationObjectsIso (stdSimplex.obj₀Equiv.symm 0))

set_option backward.isDefEq.respectTransparency false in
private theorem crossHom_toPoint (K : SSet.{u}) (x : (R).obj K) :
    simplicialGeometricWeakEquivalences
      (stdSimplex.isTerminalObj₀.from (joinLeft x ⟶[SSet.{u}] joinApex K)) := by
  let C := (R).obj K
  let D := (R).obj (Δ[0] : SSet.{u})
  let y : D := vertex R coherentRealizationObjectsIso (stdSimplex.obj₀Equiv.symm 0)
  let f := coherentRealizationJoinComparison K (Δ[0] : SSet.{u})
  have hl : f.obj (joinLeft x) = EnrichedJoin.left (D := D) x :=
    coherentRealizationJoinComparison_obj_inl K _ x
  have hr : f.obj (joinApex K) = EnrichedJoin.right (C := C) y :=
    coherentRealizationJoinComparison_obj_inr K _ y
  have ht : IsTerminal (f.obj (joinLeft x) ⟶[SSet.{u}] f.obj (joinApex K)) := by
    rw [hl, hr]
    exact (EnrichedJoin.simplicialPresentation.{u} C D).forward x y
  let e := ht.uniqueUpToIso stdSimplex.isTerminalObj₀
  have he : f.map (joinLeft x) (joinApex K) ≫ e.hom = stdSimplex.isTerminalObj₀.from _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← he]
  apply simplicialGeometricWeakEquivalences.comp_mem
  · apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    exact (SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory f).1
      (isFullyFaithful_coherentRealizationJoinComparison K (Δ[0] : SSet.{u})) _ _
  · exact simplicialGeometricWeakEquivalences.of_isIso e.hom

private theorem crossHom_weak (K : SSet.{u}) (x : (R).obj K) :
    IsWeakHomotopyEquivalence
      (toTop.map (stdSimplex.isTerminalObj₀.from (joinLeft x ⟶[SSet.{u}] joinApex K))).hom :=
  crossHom_toPoint K x

private instance subsingletonRealizedPoint : Subsingleton |(Δ[0] : SSet.{u})| :=
  (SimplexCategory.toTopHomeo ⦋0⦌).injective.subsingleton

private theorem crossHom_nonempty (K : SSet.{u}) (x : (R).obj K) :
    Nonempty (TopologicalCategory.homSpace (C := (T).obj (J K Δ[0])) (joinLeft x) (joinApex K)) := by
  obtain ⟨p, _⟩ := (crossHom_weak K x).1.surjective (ZerothHomotopy.mk default)
  obtain ⟨t, rfl⟩ := ZerothHomotopy.mk_surjective p
  exact ⟨t⟩

private theorem crossHom_sphere_nullhomotopic (K : SSet.{u}) (x : (R).obj K) (n : ℕ)
    (a : C(TopologicalCategory.unitSphere n,
      TopologicalCategory.homSpace (C := (T).obj (J K Δ[0])) (joinLeft x) (joinApex K))) :
    a.Nullhomotopic :=
  (crossHom_weak K x).sphere_nullhomotopic_of_map_to_point a

set_option backward.isDefEq.respectTransparency false in
-- Postcomposition in a realized cone factors through its cross-block Hom.
private theorem exists_sphere_nullhomotopic_of_topologicalCoherentCone
    {C : TopologicalCategory.{u, v}} {K : SSet.{u}}
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} ((T).obj (J K Δ[0])) C)
    (x y : (T).obj K) (n : ℕ)
    (a : C(TopologicalCategory.unitSphere n, TopologicalCategory.homSpace x y)) :
    ∃ g : TopologicalCategory.homSpace (F.obj (joinLeft y)) (F.obj (joinApex K)),
      ((TopologicalCategory.postcomposeHomSpace (F.obj (joinLeft x)) g).comp
        ((homContinuous F (joinLeft x) (joinLeft y)).comp
          ((homContinuous ((T).map (L K Δ[0])) x y).comp a))).Nullhomotopic := by
  let j := (T).map (L K Δ[0])
  obtain ⟨q⟩ := crossHom_nonempty K y
  let b := (TopologicalCategory.postcomposeHomSpace (joinLeft x) q).comp
    ((homContinuous j x y).comp a)
  obtain ⟨c, hc⟩ := crossHom_sphere_nullhomotopic K x n b
  refine ⟨homContinuous F (joinLeft y) (joinApex K) q,
    homContinuous F (joinLeft x) (joinApex K) c, ?_⟩
  have he := (ContinuousMap.Homotopic.refl (homContinuous F (joinLeft x) (joinApex K))).comp hc
  convert he using 1
  · ext s
    change TopologicalCategory.postcomposeHomSpace (F.obj (joinLeft x))
        (homContinuous F (joinLeft y) (joinApex K) q)
        (homContinuous F (joinLeft x) (joinLeft y) (homContinuous j x y (a s))) =
      homContinuous F (joinLeft x) (joinApex K)
        (TopologicalCategory.postcomposeHomSpace (joinLeft x) q (homContinuous j x y (a s)))
    exact (map_composePoints F (homContinuous j x y (a s)) q).symm
  · exact (ContinuousMap.comp_const _ _).symm

private abbrev boundarySphereMap (n : ℕ) :
    C(|(∂Δ[n + 1] : SSet.{u})|, TopologicalCategory.unitSphere n) :=
  SingularSphereComparison.realizedBoundarySphereHomeo n

private def sphereComparison (n : ℕ) :
    C(TopologicalCategory.homSpace (pointBaseTopologicalSource (∂Δ[n + 1] : SSet.{u}))
      (pointBaseTopologicalTarget (∂Δ[n + 1] : SSet.{u})), TopologicalCategory.unitSphere n) :=
  (boundarySphereMap n).comp
    (toTop.map ((pointBaseStraighteningIso (∂Δ[n + 1] : SSet.{u})).inv ≫
      coherentRightMappingProjection.app _)).hom

private theorem sphereComparison_weak (n : ℕ) :
    IsWeakHomotopyEquivalence (sphereComparison.{u} n) := by
  unfold sphereComparison
  apply IsWeakHomotopyEquivalence.comp
  · exact isWeakHomotopyEquivalence_homeomorph
      (SingularSphereComparison.realizedBoundarySphereHomeo.{u} n)
  · exact (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso
      (pointBaseStraighteningIso (∂Δ[n + 1] : SSet.{u})).inv _).2
      (coherentRightMappingProjection_geometricWeakEquivalence _)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_markedSphereFunctor (C : TopologicalCategory.{u, v}) (x y : C) (n : ℕ)
    (a : C(TopologicalCategory.unitSphere n, TopologicalCategory.homSpace x y)) :
    ∃ F : PointBaseMarkedTopologicalFunctor (∂Δ[n + 1] : SSet.{u}) x y,
      (cgForgetToTop.map (TopologicalCategory.markedHomMap F.val F.property.1 F.property.2)).hom =
        a.comp (sphereComparison n) := by
  let B : SSet.{u} := ∂Δ[n + 1]
  let S := pointBaseStraighteningIso B
  let p := coherentRightMappingProjection.app B
  let a' : (G).obj B ⟶ (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) :=
    cgHom (a.comp (boundarySphereMap n))
  let k := (G).map p ≫ a'
  let F := (pointBaseMarkedTopologicalFunctorEquiv B x y).symm k
  refine ⟨F, ?_⟩
  have h := pointBaseMarkedTopologicalFunctorEquiv_symm_apply B x y k
  change (G).map S.hom ≫ TopologicalCategory.markedHomMap F.val F.property.1 F.property.2 = k at h
  have he : TopologicalCategory.markedHomMap F.val F.property.1 F.property.2 =
      (G).map (S.inv ≫ p) ≫ a' := by
    calc
      _ = (G).map S.inv ≫ ((G).map S.hom ≫
          TopologicalCategory.markedHomMap F.val F.property.1 F.property.2) := by
        rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, (G).map_id, Category.id_comp]
      _ = _ := by rw [h, Functor.map_comp, Category.assoc]
  rw [he]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coneExtension {C : TopologicalCategory.{u, u}} {K : SSet.{u}} [K.Finite]
    (h : IsFiltered (topologicalNerve C)) (F : (T).obj K ⟶ C) :
    ∃ E : (T).obj (J K Δ[0]) ⟶ C, (T).map (L K Δ[0]) ≫ E = F := by
  let e := topologicalCoherentRealizationAdjunction
  obtain ⟨f, hf⟩ := ((isFiltered_iff _).1 h).2 inferInstance ((e.homEquiv K C) F)
  refine ⟨(e.homEquiv _ C).symm f, ?_⟩
  rw [← e.homEquiv_naturality_left_symm]
  change (e.homEquiv _ C).symm (simplicialRightConeDiagram.app K ≫ f) = _
  rw [hf]
  exact Equiv.symm_apply_apply _ _

set_option backward.isDefEq.respectTransparency false in
private theorem spherePostcomposition {C : TopologicalCategory.{u, u}}
    (h : IsFiltered (topologicalNerve C)) (x y : C) (n : ℕ)
    (a : C(TopologicalCategory.unitSphere n, TopologicalCategory.homSpace x y)) :
    ∃ (z : C) (g : TopologicalCategory.homSpace y z),
      ((TopologicalCategory.postcomposeHomSpace x g).comp a).Nullhomotopic := by
  let B : SSet.{u} := ∂Δ[n + 1]
  let K := rightMappingCone B
  let x₀ := pointBaseTopologicalSource B
  let y₀ := pointBaseTopologicalTarget B
  let : K.Finite := SSet.finite_of_epi (CollapsedInitialBoundary.coneIso.{u} n).inv
  obtain ⟨⟨F, hx, hy⟩, hF⟩ := exists_markedSphereFunctor C x y n a
  change F.obj x₀ = x at hx
  change F.obj y₀ = y at hy
  subst x
  subst y
  change (cgForgetToTop.map (TopologicalCategory.markedHomMap F rfl rfl)).hom = _ at hF
  rw [TopologicalCategory.markedHomMap, eqToHom_refl, Category.comp_id] at hF
  have hF' : homContinuous F x₀ y₀ = a.comp (sphereComparison n) := hF
  obtain ⟨E, hE⟩ := coneExtension h F
  obtain ⟨s, hs⟩ := (sphereComparison_weak.{u} n).exists_homotopyRightInverse_sphere
  -- Apply the cone to the homotopy section of the actual sphere comparison.
  subst F
  obtain ⟨g, hg⟩ := exists_sphere_nullhomotopic_of_topologicalCoherentCone E x₀ y₀ n s
  refine ⟨E.obj (joinApex K), g, ?_⟩
  have hcomp : (homContinuous E (joinLeft x₀) (joinLeft y₀)).comp
      ((homContinuous ((T).map (L K Δ[0])) x₀ y₀).comp s) =
      a.comp ((sphereComparison n).comp s) := by
    calc
      _ = (homContinuous ((T).map (L K Δ[0]) ≫ E) x₀ y₀).comp s := rfl
      _ = (a.comp (sphereComparison n)).comp s := congrArg (fun k => k.comp s) hF'
      _ = _ := rfl
  obtain ⟨b, hb⟩ := hg
  refine ⟨b, ?_⟩
  let af := (TopologicalCategory.postcomposeHomSpace _ g).comp a
  have hh : (af.comp ((sphereComparison n).comp s)).Homotopic af :=
    ((ContinuousMap.Homotopic.refl af).comp hs).trans (ContinuousMap.Homotopic.refl _)
  have hb' : (af.comp ((sphereComparison n).comp s)).Homotopic (ContinuousMap.const _ b) := by
    rw [← ContinuousMap.comp_assoc]
    exact congrArg (fun k => ((TopologicalCategory.postcomposeHomSpace _ g).comp k).Homotopic
      (ContinuousMap.const _ b)) hcomp ▸ hb
  exact hh.symm.trans hb'

/-- The forward implication of HTT Proposition 5.3.1.15. A filtered coherent
nerve gives both the common-target and the actual sphere clauses. -/
theorem TopologicalCategory.isFiltered_of_topologicalNerve {C : TopologicalCategory.{u, u}}
    (h : HigherToposTheory.IsFiltered (topologicalNerve C)) : C.IsFiltered := by
  refine ⟨?_, spherePostcomposition h⟩
  intro n f
  obtain ⟨z, ⟨g⟩⟩ := exists_topologicalCommonTarget_of_isFiltered h n f
  exact ⟨z, fun i => ⟨g i⟩⟩

end

end HigherToposTheory
