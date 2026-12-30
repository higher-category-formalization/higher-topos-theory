module

import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter7.CellLikeToposFibres
import HigherToposTheory.Chapter7.CompactHausdorffProperGlobalSections
import HigherToposTheory.Chapter7.EnoughPointsSheaves
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.LocalCoveringDimension
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Cell-like morphisms to spaces and to sheaves on the rational numbers

HTT Proposition 7.3.6.4 for two bases.

1. The base `𝒮`. Every point of `𝒮` is homotopic to the identity, so all pullbacks along points
  exist, and `𝒮` has enough points. A proper geometric morphism `X ⟶ 𝒮` is cell-like if and only if
  `X` has trivial shape.
2. The sheaves on the two-point space `{0, 1}` are the pullback of `Shv({0, 1}) ⟶ 𝒮` along the
  identity, and they do not have trivial shape. So this geometric morphism is not cell-like. It is
  proper, because `{0, 1}` is compact Hausdorff (HTT Corollary 7.3.4.11), so HTT Proposition 7.3.6.4
  applies to it as printed: some fibre over a point of `𝒮` does not have trivial shape.
3. The base `Shv(ℚ)`, for a proper geometric morphism from any ∞-topos. The space `ℚ` is not locally
  compact.
4. HTT Proposition 7.3.6.4 as printed for the base `Shv(ℚ)` and for `Shv(K) ⟶ 𝒮` with `K` compact
  Hausdorff, and the fiber product `Shv({0, 1}) ×_𝒮 Shv(ℚ)` in `RTop`.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.CellLikeFiberVsToposComparison SSet
open HigherToposTheory.CellLikeShapeEquivalence HigherToposTheory.CellLikeToposFibres
open HigherToposTheory.ProperGeometricMorphisms

universe u

namespace Examples.CellLikeToposFibres

/-- The direct image of a point of `𝒮` is an equivalence. -/
theorem categoricalEquivalences_point (q : InfinityToposPoint spaces.{u}) :
    categoricalEquivalences q.pushforward :=
  categoricalEquivalences_of_areHomotopic
    (areHomotopic_pushforward_spaces idSpacesGeometricMorphism.{u} q)
    (categoricalEquivalences.id_mem _)

/-- Every ∞-topos over `𝒮` is its own pullback along every point of `𝒮`. -/
theorem isToposFiberProduct_point {X : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X spaces.{u})
    (q : InfinityToposPoint spaces.{u}) :
    IsToposFiberProduct (identityGeometricMorphism p.sourceTopos) p p q :=
  isToposFiberProduct_of_equivalences (categoricalEquivalences.id_mem _)
    (categoricalEquivalences_point q)
    (areHomotopic_pushforward_spaces ((identityGeometricMorphism p.sourceTopos).comp p) (p.comp q))

/-- The ∞-topos of spaces has enough points: the identity is a point. -/
theorem hasEnoughPoints_spaces : HasEnoughPoints spaces.{u} := fun _ _ _ h ↦
  h idSpacesGeometricMorphism.{u}

/-- A proper geometric morphism `X ⟶ 𝒮` is cell-like if and only if `X` has trivial shape. This is
HTT Proposition 7.3.6.4 for the base `𝒮`. -/
theorem isToposCellLike_spaces_iff {X : SSet.{u + 1}}
    {p : GeometricMorphism.{u, u + 1} X spaces.{u}} (hp : IsProperGeometricMorphism p) :
    IsToposCellLike IsProperGeometricMorphism p ↔ HasTrivialShape p :=
  ⟨fun h ↦ hasTrivialShape_of_isToposCellLike h
      (isToposFiberProduct_point p idSpacesGeometricMorphism.{u}),
    fun h ↦ (isToposCellLike_iff_forall_hasTrivialShape hp hasEnoughPoints_spaces
      fun q ↦ ⟨_, _, _, isToposFiberProduct_point p q⟩).2 fun q X' q' s hs ↦ by
        have : X.Quasicategory := p.leftExact.2.1
        obtain ⟨adj⟩ := p.adjunction.nonempty_adjunction
        have h₁ := (hasTrivialShape_iff_forall_isIso_map_unit hp (isToposFiberProduct_point p q)
          adj).1 h
        exact (hasTrivialShape_iff_forall_isIso_map_unit hp hs adj).2 h₁⟩

/-- The sheaves of spaces on the discrete space `{0, 1}` do not have trivial shape. -/
theorem not_hasTrivialShape_bool :
    ¬ HasTrivialShape (sheafGlobalSectionsGeometricMorphism (ULift.{1} Bool)) := by
  intro h
  have := connectedSpace_of_hasTrivialSheafShape
    ((hasTrivialShape_sheafGlobalSectionsGeometricMorphism_iff (ULift.{1} Bool)).1 h)
  have hf : Continuous fun x : ULift.{1} Bool ↦ x.down := by fun_prop
  exact Bool.false_ne_true (hf.isConst_of_preconnectedSpace ⟨false⟩ ⟨true⟩)

/-- The geometric morphism `Shv({0, 1}) ⟶ 𝒮` is not cell-like: its pullback along the identity of
`𝒮` does not have trivial shape. -/
theorem not_isToposCellLike_bool : ¬ IsToposCellLike IsProperGeometricMorphism
    (sheafGlobalSectionsGeometricMorphism (ULift.{1} Bool)) := fun h ↦
  not_hasTrivialShape_bool (hasTrivialShape_of_isToposCellLike h
    (isToposFiberProduct_point _ idSpacesGeometricMorphism.{0}))

/-- The ∞-topos `Shv(ℚ)` has enough points. -/
theorem hasEnoughPoints_rat :
    HasEnoughPoints (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1}) :=
  hasEnoughPoints_sheavesOfSpace_iff.2
    (hasCoveringDimLE_zero_of_zeroDimensionalSpace ℚ).hypercompletion_eq_top_of_paracompactSpace

/-- HTT Proposition 7.3.6.4 for the base `Shv(ℚ)`, without a hypothesis on pullbacks. -/
theorem isToposCellLike_rat_iff {X : SSet.{1}}
    {p : GeometricMorphism.{0, 1} X (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1})}
    (hp : IsProperGeometricMorphism p) :
    IsToposCellLike IsProperGeometricMorphism p ↔
      ∀ (q : InfinityToposPoint (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1}))
        (X' : SSet.{1}) (q' : GeometricMorphism.{0, 1} X' X)
        (s : GeometricMorphism.{0, 1} X' spaces.{0}),
        IsToposFiberProduct q' s p q → HasTrivialShape s :=
  have : T1Space (ULift.{1} ℚ) := Homeomorph.ulift.symm.t1Space
  isToposCellLike_iff_of_t1Space hp hasEnoughPoints_rat

/-- The geometric morphism `Shv({0, 1}) ⟶ 𝒮` is proper: `{0, 1}` is compact Hausdorff. -/
theorem isProperGeometricMorphism_bool : IsProperGeometricMorphism
    (sheafGlobalSectionsGeometricMorphism (ULift.{1} Bool)) :=
  CompactHausdorffProperGlobalSections.isProperGeometricMorphism_cellLikeSheafGlobalSections _

/-- **HTT Proposition 7.3.6.4 for `Shv(K) ⟶ 𝒮`, `K` compact Hausdorff.** The global sections
geometric morphism of a compact Hausdorff space is cell-like if and only if all of its pullbacks along
the points of `𝒮` have trivial shape. -/
theorem isToposCellLike_compactSpace_iff (K : Type 1) [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [Small.{0} K] :
    IsToposCellLike IsProperGeometricMorphism (sheafGlobalSectionsGeometricMorphism K) ↔
      ∀ (q : InfinityToposPoint spaces.{0}) (X' : SSet.{1})
        (q' : GeometricMorphism.{0, 1} X' (sheavesOfSpace K spaces.{0} : SSet.{1}))
        (s : GeometricMorphism.{0, 1} X' spaces.{0}),
        IsToposFiberProduct q' s (sheafGlobalSectionsGeometricMorphism K) q → HasTrivialShape s :=
  isToposCellLike_iff_of_hasEnoughPoints
    (CompactHausdorffProperGlobalSections.isProperGeometricMorphism_cellLikeSheafGlobalSections K)
    hasEnoughPoints_spaces

/-- HTT Proposition 7.3.6.4 for the proper, not cell-like `Shv({0, 1}) ⟶ 𝒮`: some pullback along a
point of `𝒮` in `RTop` does not have trivial shape. -/
theorem exists_not_hasTrivialShape_bool :
    ∃ (q : InfinityToposPoint spaces.{0}) (X' : SSet.{1})
      (q' : GeometricMorphism.{0, 1} X' (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1}))
      (s : GeometricMorphism.{0, 1} X' spaces.{0}),
      IsToposFiberProduct q' s (sheafGlobalSectionsGeometricMorphism (ULift.{1} Bool)) q ∧
        ¬ HasTrivialShape s := by
  by_contra h
  exact not_isToposCellLike_bool ((isToposCellLike_compactSpace_iff (ULift.{1} Bool)).2
    fun q X' q' s hs ↦ Classical.not_not.1 fun hs' ↦ h ⟨q, X', q', s, hs, hs'⟩)

/-- The geometric morphisms `Shv({0, 1}) ⟶ 𝒮` and `Shv(ℚ) ⟶ 𝒮` have a fiber product in `RTop`. -/
theorem exists_isToposFiberProduct_bool_rat :
    ∃ (X' : SSet.{1})
      (q' : GeometricMorphism.{0, 1} X' (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1}))
      (p' : GeometricMorphism.{0, 1} X' (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1})),
      IsToposFiberProduct q' p' (sheafGlobalSectionsGeometricMorphism (ULift.{1} Bool))
        (sheafGlobalSectionsGeometricMorphism (ULift.{1} ℚ)) :=
  exists_isToposFiberProduct _ _

/-- HTT Proposition 7.3.6.4 as printed for the base `Shv(ℚ)`, from the general statement. -/
theorem isToposCellLike_rat_iff' {X : SSet.{1}}
    {p : GeometricMorphism.{0, 1} X (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1})}
    (hp : IsProperGeometricMorphism p) :
    IsToposCellLike IsProperGeometricMorphism p ↔
      ∀ (q : InfinityToposPoint (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1}))
        (X' : SSet.{1}) (q' : GeometricMorphism.{0, 1} X' X)
        (s : GeometricMorphism.{0, 1} X' spaces.{0}),
        IsToposFiberProduct q' s p q → HasTrivialShape s :=
  isToposCellLike_iff_of_hasEnoughPoints hp hasEnoughPoints_rat

end Examples.CellLikeToposFibres
