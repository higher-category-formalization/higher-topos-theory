module

import HigherToposTheory.Chapter5.CompletelyCompactSpaces
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.YonedaColimitGeneration
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.CellLikeSliceShapeEquivalence
import HigherToposTheory.Chapter7.CompactHausdorffProperGlobalSections
import HigherToposTheory.Chapter7.ContractibleSpaceShape
import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import HigherToposTheory.Chapter7.EnoughPointsSheaves
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.LocalCoveringDimension
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Examples for HTT Remark 7.3.6.7 (cell-like morphisms via slice shape equivalences)

Concrete positive instances, a non-trivial colimit-generator witness, and negative controls
exercising the exported theorems of `HigherToposTheory.Chapter7.CellLikeSliceShapeEquivalence`:

1. **Non-identity positive witness over a non-point base (`I × I → I`)**: for the first projection
   `projection : ULift (I × I) → ULift I`, `sheafPullback projection` is fully faithful, so
   `sliceInverseImage (sheafGeometricMorphism projection) U` is fully faithful and
   `sliceGeometricMorphism (sheafGeometricMorphism projection) U` is a
   `ToposShape.IsShapeEquivalence` for every object `U ∈ Shv(I)` and every `q_U : Shv(I)_{/U} ⟶ 𝒮`.
   We also instantiate the unconditional finite-covering-dimension biconditional
   `isToposCellLike_iff_forall_isShapeEquivalence_slice_of_hasCoveringDimLE` on the base `I`.
2. **Non-identity positive witness over spaces (`I → *`)**: for the global-sections geometric
   morphism `sheafGlobalSectionsGeometricMorphism (ULift I) : Shv(I) ⟶ 𝒮`, every slice morphism
   `Shv(I)_{/q^* U} ⟶ 𝒮_{/U}` is a shape equivalence.
3. **Concrete single-object generating-family witness (`{*}` in `𝒮`)**: we prove
   `GeneratesUnderSmallColimits.{0} {printedPointYonedaValue.{0}}` in `𝒮` and apply
   `forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits_iff` and
   `isToposCellLike_iff_forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits`: for any
   proper geometric morphism `p : X ⟶ 𝒮`, `p` is cell-like iff the single slice over the point
   `printedPointYonedaValue` is a shape equivalence iff every slice over `U ∈ 𝒮` is a shape
   equivalence.
4. **Negative control (`Shv({0, 1}) ⟶ 𝒮`)**: `sheafGlobalSectionsGeometricMorphism (ULift Bool)`
   fails slice shape equivalence already at the single generator `printedPointYonedaValue`, hence
   is not cell-like.
5. **Non-locally-compact `T1Space` base (`Shv(ℚ)`)**: instantiates the unconditional
   `isToposCellLike_iff_forall_isShapeEquivalence_slice_of_t1Space` (no point-pullback or
   terminal-morphism hypotheses) for any proper `p : X ⟶ Shv(ℚ)` and any generating family `A`.
6. **The remark with no auxiliary hypotheses**: for the proper global sections morphism
   `Shv(K) ⟶ 𝒮` of any compact Hausdorff space `K`, cell-like iff all slices are shape
   equivalences; `Shv({0, 1}) ⟶ 𝒮` is proper and some slice is not a shape equivalence; and the
   colimit-generator reduction for `Shv(ℚ)` without a geometric morphism to `𝒮`.
7. **Base change**: the pullback of the cell-like `Shv(I) ⟶ 𝒮` along `Shv(ℚ) ⟶ 𝒮` in `RTop` is
   a cell-like morphism onto `Shv(ℚ)`, all of whose slice morphisms are shape equivalences.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.CellLikeFiberVsToposComparison
  HigherToposTheory.CellLikeShapeEquivalence HigherToposTheory.CellLikeSliceShapeEquivalence
  HigherToposTheory.CellLikeToposFibres HigherToposTheory.ProperGeometricMorphisms
  HigherToposTheory.SliceClassification HigherToposTheory.ToposShape Opposite SSet
open scoped Simplicial unitInterval

namespace Examples.CellLikeSliceShapeEquivalence

noncomputable section

/-! ### 1. Non-identity positive witness over the unit interval `I × I → I` -/

/-- The projection of the unit square onto the unit interval, lifted to universe `1`. -/
abbrev squareProjection : C(ULift.{1} (I × I), ULift.{1} I) :=
  uliftContinuousMap.{0, 1} (.fst : C(I × I, I))

/-- `sheafPullback squareProjection` is fully faithful (HTT 7.3.6.5 on `I × I → I`). -/
theorem isFullyFaithful_sheafPullback_squareProjection :
    SimplicialMap.IsFullyFaithful (sheafGeometricMorphism squareProjection).inverseImage :=
  isFullyFaithful_sheafPullback_fst hasCoveringDimLE_one_unitInterval
    hasTrivialSheafShape_unitInterval

/-- For every object `U ∈ Shv(I)`, the slice inverse image induced by `I × I → I` is fully
faithful. -/
theorem isFullyFaithful_sliceInverseImage_squareProjection
    (U : (sheavesOfSpace (ULift.{1} I) spaces.{0} : SSet.{1}) _⦋0⦌) :
    SimplicialMap.IsFullyFaithful (sliceInverseImage (sheafGeometricMorphism squareProjection) U) :=
  isFullyFaithful_sliceInverseImage_of_isFullyFaithful (sheafGeometricMorphism squareProjection) U
    isFullyFaithful_sheafPullback_squareProjection

/-- For every object `U ∈ Shv(I)` and every `q_U : Shv(I)_{/U} ⟶ 𝒮`, the slice geometric morphism
`Shv(I × I)_{/p^* U} ⟶ Shv(I)_{/U}` induced by `I × I → I` is a shape equivalence. -/
theorem isShapeEquivalence_slice_squareProjection
    (U : (sheavesOfSpace (ULift.{1} I) spaces.{0} : SSet.{1}) _⦋0⦌)
    (q_U : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0}) :
    ToposShape.IsShapeEquivalence
      (sliceGeometricMorphism (sheafGeometricMorphism squareProjection) U) q_U :=
  isShapeEquivalence_sliceGeometricMorphism_of_isFullyFaithful
    (sheafGeometricMorphism squareProjection) isFullyFaithful_sheafPullback_squareProjection U q_U

/-- Unconditional HTT Remark 7.3.6.7 biconditional for any continuous map `f : S → I` whose direct
image is proper, tested on any generating family `A` of `Shv(I)`. -/
theorem isToposCellLike_unitInterval_iff {S : Type} [TopologicalSpace S] {f : C(S, I)}
    (hp : IsProperGeometricMorphism (sheafGeometricMorphism (uliftContinuousMap.{0, 1} f)))
    {A : Set ((sheavesOfSpace (ULift.{1} I) spaces.{0} : SSet.{1}) _⦋0⦌)}
    (hA : GeneratesUnderSmallColimits.{0} A) :
    IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{0, 1} f)) ↔
      ∀ U ∈ A, ∀ q_U : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0},
        ToposShape.IsShapeEquivalence
          (sliceGeometricMorphism (sheafGeometricMorphism (uliftContinuousMap.{0, 1} f)) U) q_U :=
  isToposCellLike_iff_forall_isShapeEquivalence_slice_of_hasCoveringDimLE
    hasCoveringDimLE_one_unitInterval hp hA

/-! ### 2. Non-identity positive witness `Shv(I) ⟶ 𝒮` -/

/-- Every slice of the global-sections morphism `Shv(I) ⟶ 𝒮` over any space `U ∈ 𝒮` is a shape
equivalence. -/
theorem isShapeEquivalence_slice_unitInterval_globalSections
    (U : spaces.{0} _⦋0⦌) (q_U : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0}) :
    ToposShape.IsShapeEquivalence
      (sliceGeometricMorphism (sheafGlobalSectionsGeometricMorphism (ULift.{1} I)) U) q_U :=
  isShapeEquivalence_sliceGeometricMorphism_of_isFullyFaithful _
    ((hasTrivialShape_iff_isFullyFaithful_inverseImage _).1
      ((hasTrivialShape_sheafGlobalSectionsGeometricMorphism_iff (ULift.{1} I)).2
        hasTrivialSheafShape_unitInterval)) U q_U

/-! ### 3. Concrete single-object generating-family witness in `𝒮` -/

/-- The single point `printedPointYonedaValue.{0}` generates `𝒮` under small colimits. -/
theorem generatesUnderSmallColimits_singleton_point :
    GeneratesUnderSmallColimits.{0} ({printedPointYonedaValue.{0}} : Set (spaces.{0} _⦋0⦌)) := by
  intro P hpt hP
  have h1 := printedYonedaEmbedding_generatesUnderSmallColimits (Δ[0] : SSet.{0})
  let e := presheaves.pointIso.{0}
  have hP' : IsStableUnderSmallColimits.{0} (P.inverseImage (mapHomotopyCategory e.hom)) :=
    hP.comap fun {_} _ c hc ↦
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso e.hom) c).2 hc
  have hgen : fullSubcategory (printedPresheaves (Δ[0] : SSet.{0}))
      (P.inverseImage (mapHomotopyCategory e.hom)) = ⊤ := by
    refine h1 _ (fun x hx ↦ ?_) hP'
    rcases hx with ⟨⟨v⟩, rfl⟩
    have hv : v = stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.obj₀Equiv.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.eq_zero _
    subst hv
    exact hpt printedPointYonedaValue.{0} rfl
  apply top_le_iff.mp
  intro d x _
  refine (mem_fullSubcategory_obj P x).2 fun a ↦ ?_
  have hy : (e.inv.app (op ⦋0⦌) (spaces.{0}.map a.op x)) ∈
      (fullSubcategory (printedPresheaves (Δ[0] : SSet.{0}))
        (P.inverseImage (mapHomotopyCategory e.hom))).obj (op ⦋0⦌) := by
    rw [hgen]; trivial
  have hmem := (mem_fullSubcategory_obj_zero _ _).1 hy
  change P (HomotopyCategory.mk (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) _))) at hmem
  have heq : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) (spaces.{0}.map a.op x)) =
      spaces.{0}.map a.op x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _
  rwa [heq] at hmem

/-- Colimit-generator reduction for any geometric morphism `p : X ⟶ 𝒮`: slice shape equivalence at
the single point `printedPointYonedaValue` is equivalent to slice shape equivalence over all spaces
`U ∈ 𝒮`. -/
theorem forall_isShapeEquivalence_slice_spaces_iff_point {X : SSet.{1}}
    (p : GeometricMorphism.{0, 1} X spaces.{0}) :
    (∀ q_U : GeometricMorphism.{0, 1} (sliceOver printedPointYonedaValue.{0}) spaces.{0},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p printedPointYonedaValue.{0}) q_U) ↔
      ∀ (U : spaces.{0} _⦋0⦌) (q_U : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0}),
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U := by
  refine Iff.trans
    ⟨fun h U hU q_U ↦ by rcases Set.mem_singleton_iff.1 hU with rfl; exact h q_U,
      fun h q_U ↦ h _ rfl q_U⟩
    (forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits_iff p
      idSpacesGeometricMorphism.{0} generatesUnderSmallColimits_singleton_point)

/-- Every point of `𝒮` is an equivalence, so `𝒮` has enough points and all pullbacks along points
exist. -/
private theorem hasEnoughPoints_spaces : HasEnoughPoints spaces.{0} := fun _ _ _ h ↦
  h idSpacesGeometricMorphism.{0}

private theorem isToposFiberProduct_point {X : SSet.{1}}
    (p : GeometricMorphism.{0, 1} X spaces.{0}) (q : InfinityToposPoint spaces.{0}) :
    IsToposFiberProduct (identityGeometricMorphism p.sourceTopos) p p q :=
  isToposFiberProduct_of_equivalences (categoricalEquivalences.id_mem _)
    (categoricalEquivalences_of_areHomotopic
      (areHomotopic_pushforward_spaces idSpacesGeometricMorphism.{0} q)
      (categoricalEquivalences.id_mem _))
    (areHomotopic_pushforward_spaces ((identityGeometricMorphism p.sourceTopos).comp p) (p.comp q))

/-- HTT Remark 7.3.6.7 for any proper geometric morphism `p : X ⟶ 𝒮`: `p` is cell-like iff the
slice over the single point `printedPointYonedaValue` is a shape equivalence. -/
theorem isToposCellLike_spaces_iff_slice_point {X : SSet.{1}}
    {p : GeometricMorphism.{0, 1} X spaces.{0}} (hp : IsProperGeometricMorphism p) :
    IsToposCellLike IsProperGeometricMorphism p ↔
      ∀ q_U : GeometricMorphism.{0, 1} (sliceOver printedPointYonedaValue.{0}) spaces.{0},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p printedPointYonedaValue.{0}) q_U := by
  refine (isToposCellLike_iff_forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits
    hp idSpacesGeometricMorphism.{0} hasEnoughPoints_spaces
    (fun q ↦ ⟨_, _, _, isToposFiberProduct_point p q⟩)
    generatesUnderSmallColimits_singleton_point).trans ?_
  exact ⟨fun h q_U ↦ h _ rfl q_U,
    fun h U hU q_U ↦ by rcases Set.mem_singleton_iff.1 hU with rfl; exact h q_U⟩

/-! ### 4. Negative control: `Shv({0, 1}) ⟶ 𝒮` fails slice shape equivalence -/

/-- `Shv({0, 1}) ⟶ 𝒮` does not have trivial shape, so its slice over the point
`printedPointYonedaValue` is not a shape equivalence. -/
theorem not_forall_isShapeEquivalence_slice_bool :
    ¬ ∀ q_U : GeometricMorphism.{0, 1} (sliceOver printedPointYonedaValue.{0}) spaces.{0},
        ToposShape.IsShapeEquivalence
          (sliceGeometricMorphism (sheafGlobalSectionsGeometricMorphism (ULift.{1} Bool))
            printedPointYonedaValue.{0}) q_U := by
  intro h
  let p := sheafGlobalSectionsGeometricMorphism (ULift.{1} Bool)
  have : (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1}).Quasicategory :=
    p.sourceTopos.quasicategory_ambient
  obtain ⟨adj_p⟩ := p.adjunction.nonempty_adjunction
  have hconst :=
    (forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits_iff_forall_isIso_unit_constant
      p idSpacesGeometricMorphism.{0} adj_p generatesUnderSmallColimits_singleton_point).1
      (fun U hU q_U ↦ by rcases Set.mem_singleton_iff.1 hU with rfl; exact h q_U)
  have hff : SimplicialMap.IsFullyFaithful p.inverseImage :=
    (p.adjunction.isFullyFaithful_iff_isIso_unit adj_p).2 fun K ↦ hconst K
  have htriv : HasTrivialSheafShape (ULift.{1} Bool) :=
    (hasTrivialShape_sheafGlobalSectionsGeometricMorphism_iff (ULift.{1} Bool)).1
      ((hasTrivialShape_iff_isFullyFaithful_inverseImage p).2 hff)
  have := connectedSpace_of_hasTrivialSheafShape htriv
  have hf : Continuous fun x : ULift.{1} Bool ↦ x.down := by fun_prop
  exact Bool.false_ne_true (hf.isConst_of_preconnectedSpace ⟨false⟩ ⟨true⟩)

/-- Consequently, `Shv({0, 1}) ⟶ 𝒮` is not cell-like. -/
theorem not_isToposCellLike_bool :
    ¬ IsToposCellLike IsProperGeometricMorphism
        (sheafGlobalSectionsGeometricMorphism (ULift.{1} Bool)) := fun h ↦
  not_forall_isShapeEquivalence_slice_bool fun q_U ↦
    isShapeEquivalence_sliceGeometricMorphism_of_isToposCellLike _ h _ q_U

/-! ### 5. Non-locally-compact `T1Space` base `Shv(ℚ)` -/

/-- Unconditional HTT Remark 7.3.6.7 biconditional for any proper geometric morphism `p : X ⟶ Shv(ℚ)`
from any ∞-topos `X` and any generating family `A` of `Shv(ℚ)` (`ℚ` is not locally compact). -/
theorem isToposCellLike_rat_iff {X : SSet.{1}}
    {p : GeometricMorphism.{0, 1} X (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1})}
    (hp : IsProperGeometricMorphism p)
    {A : Set ((sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1}) _⦋0⦌)}
    (hA : GeneratesUnderSmallColimits.{0} A) :
    IsToposCellLike IsProperGeometricMorphism p ↔
      ∀ U ∈ A, ∀ q_U : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U :=
  have : T1Space (ULift.{1} ℚ) := Homeomorph.ulift.symm.t1Space
  isToposCellLike_iff_forall_isShapeEquivalence_slice_of_t1Space hp
    (hasEnoughPoints_sheavesOfSpace_iff.2
      (hasCoveringDimLE_zero_of_zeroDimensionalSpace ℚ).hypercompletion_eq_top_of_paracompactSpace)
    hA

/-! ### 6. The remark with no auxiliary hypotheses -/

/-- **HTT Remark 7.3.6.7 for `Shv(K) ⟶ 𝒮`, `K` compact Hausdorff.** The global sections morphism
is proper, and it is cell-like if and only if every slice morphism `Shv(K)_{/q^* U} ⟶ 𝒮_{/U}` is a
shape equivalence. -/
theorem isToposCellLike_compactSpace_iff_slice (K : Type 1) [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [Small.{0} K] :
    IsToposCellLike IsProperGeometricMorphism (sheafGlobalSectionsGeometricMorphism K) ↔
      ∀ (U : spaces.{0} _⦋0⦌) (q_U : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0}),
        ToposShape.IsShapeEquivalence
          (sliceGeometricMorphism (sheafGlobalSectionsGeometricMorphism K) U) q_U :=
  isToposCellLike_iff_forall_isShapeEquivalence_slice
    (CompactHausdorffProperGlobalSections.isProperGeometricMorphism_cellLikeSheafGlobalSections K)
    hasEnoughPoints_spaces

/-- The global sections morphism `Shv(I) ⟶ 𝒮` of the unit interval is cell-like. -/
theorem isToposCellLike_unitInterval_globalSections :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGlobalSectionsGeometricMorphism (ULift.{1} I)) :=
  (isToposCellLike_compactSpace_iff_slice (ULift.{1} I)).2
    isShapeEquivalence_slice_unitInterval_globalSections

/-- The proper morphism `Shv({0, 1}) ⟶ 𝒮` has a slice morphism that is not a shape equivalence,
by the remark with no auxiliary hypotheses. -/
theorem exists_not_isShapeEquivalence_slice_bool :
    ∃ (U : spaces.{0} _⦋0⦌) (q_U : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0}),
      ¬ ToposShape.IsShapeEquivalence
        (sliceGeometricMorphism (sheafGlobalSectionsGeometricMorphism (ULift.{1} Bool)) U) q_U := by
  by_contra h
  push Not at h
  exact not_isToposCellLike_bool ((isToposCellLike_compactSpace_iff_slice (ULift.{1} Bool)).2 h)

/-- The colimit-generator reduction on `Shv(ℚ)` for any geometric morphism into it, with no
auxiliary geometric morphism to `𝒮`. -/
theorem forall_isShapeEquivalence_slice_rat_iff {X : SSet.{1}}
    (p : GeometricMorphism.{0, 1} X (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1}))
    {A : Set ((sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1}) _⦋0⦌)}
    (hA : GeneratesUnderSmallColimits.{0} A) :
    (∀ U ∈ A, ∀ q_U : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U) ↔
      ∀ (U : (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1}) _⦋0⦌)
        (q_U : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0}),
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U :=
  forall_isShapeEquivalence_slice_iff_of_generatesUnderSmallColimits p hA

/-! ### 7. Base change of `Shv(I) ⟶ 𝒮` along `Shv(ℚ) ⟶ 𝒮` -/

/-- The pullback of the cell-like morphism `Shv(I) ⟶ 𝒮` along `Shv(ℚ) ⟶ 𝒮` in `RTop` is a
cell-like morphism `X' ⟶ Shv(ℚ)`, and every slice morphism of it is a shape equivalence. -/
theorem exists_isToposCellLike_pullback_unitInterval_rat :
    ∃ (X' : SSet.{1})
      (g' : GeometricMorphism.{0, 1} X' (sheavesOfSpace (ULift.{1} I) spaces.{0} : SSet.{1}))
      (p' : GeometricMorphism.{0, 1} X' (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1})),
      IsToposFiberProduct g' p' (sheafGlobalSectionsGeometricMorphism (ULift.{1} I))
          (sheafGlobalSectionsGeometricMorphism (ULift.{1} ℚ)) ∧
        IsToposCellLike IsProperGeometricMorphism p' ∧
        ∀ (V : (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1}) _⦋0⦌)
          (q_V : GeometricMorphism.{0, 1} (sliceOver V) spaces.{0}),
          ToposShape.IsShapeEquivalence (sliceGeometricMorphism p' V) q_V := by
  obtain ⟨X', g', p', hpb⟩ := exists_isToposFiberProduct
    (sheafGlobalSectionsGeometricMorphism (ULift.{1} I))
    (sheafGlobalSectionsGeometricMorphism (ULift.{1} ℚ))
  have hrat : HasEnoughPoints (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1}) :=
    hasEnoughPoints_sheavesOfSpace_iff.2
      (hasCoveringDimLE_zero_of_zeroDimensionalSpace ℚ).hypercompletion_eq_top_of_paracompactSpace
  have hcl := isToposCellLike_of_isToposFiberProduct_of_hasEnoughPoints
    isToposCellLike_unitInterval_globalSections hpb hrat
  exact ⟨X', g', p', hpb, hcl,
    (isToposCellLike_iff_forall_isShapeEquivalence_slice hcl.1 hrat).1 hcl⟩

end

end Examples.CellLikeSliceShapeEquivalence
