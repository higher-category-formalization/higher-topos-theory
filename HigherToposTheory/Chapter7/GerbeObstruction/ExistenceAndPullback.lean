module

public import HigherToposTheory.Chapter5.SliceAdjunction
public import HigherToposTheory.Chapter6.CechDecalage
public import HigherToposTheory.Chapter6.CechTruncation
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.EtalePropositionComplete
public import HigherToposTheory.Chapter6.SliceProjectionAdjoint
public import HigherToposTheory.Chapter6.SlicePullbackSquares
public import HigherToposTheory.Chapter6.SmallColimitDescent
public import HigherToposTheory.Chapter7.CechNerveEilenbergMacLane
public import HigherToposTheory.Chapter7.ConnectiveSliceTruncatedDescent
public import HigherToposTheory.Chapter7.ContractibleFiberSummands
public import HigherToposTheory.Chapter7.EilenbergMacLaneClassification
public import HigherToposTheory.Chapter7.GerbeCohomologyClassification
public import HigherToposTheory.Chapter7.GerbeObstruction.BandedRelativeGerbes
public import HigherToposTheory.Chapter7.GerbesCohomologicalDimension
public import HigherToposTheory.Chapter7.HomotopyGroupCommGrpNatural

import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter2.RightMappingSpaceFibrations
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.UndercategoryMappingFiber
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.ArrowsOfRightFibrations
import HigherToposTheory.Chapter6.CechShiftedSquares
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.HypercoverDescent
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SliceMappingSpaces
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter6.TruncationConnectivityDescent
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.BandedGerbeCompatibility
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import HigherToposTheory.Chapter7.CohomologyProductFunctoriality
import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation
import HigherToposTheory.Chapter7.HomotopyGroupLoopObjects
import HigherToposTheory.Chapter7.IteratedLoopObjects
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
import HigherToposTheory.Foundations.NaturalMonoidStructures
import LeanFormalizations.Quasicategories.ComponentSubcomplexComparison
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.RightMappingSpaceFibrations
import LeanFormalizations.Quasicategories.RightMappingSpacePullbacks
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import all HigherToposTheory.Chapter4.RelativeColimitBaseChange
import all HigherToposTheory.Chapter6.ConstantConeMappingSets
import all HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.ProductDiagramLegs
import all HigherToposTheory.Chapter6.PullbackObjects
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import all HigherToposTheory.Chapter7.ArrowsOverEdge
import all HigherToposTheory.Chapter7.ArrowsOverEdgeFibres
import all HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

/-!
# Existence, delooping, and pullback comparison of banded relative gerbes

Internal infrastructure for `HigherToposTheory.Chapter7.GerbeObstructionConstruction`, targeting
[HTT Theorem 7.2.2.29](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=753) and
[HTT Corollary 7.2.2.27 with Remark 7.2.2.28](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=753)
(Lurie, *Higher Topos Theory*, April 9, 2017, printed p. 735).

This module proves:
1. `exists_bandedRelativeGerbe_of_isGerbe`: every `(m + 2)`-gerbe `x` in an `∞`-topos `X` admits a
   canonical band `A ∈ CommGrp(Disc(X))` and a `BandedRelativeGerbe` structure over the final
   object `t` (using HTT Lemma 7.2.1.13 / relative `π_{m+2}`).
2. `exists_eilenbergMacLane_bandedRelativeGerbe`: every `A ∈ CommGrp(Disc(X))` deloops via HTT
   Proposition 7.2.2.12 to an Eilenberg–MacLane object `p : s ⟶ E = K(A, m + 3)` carrying a
   matching `BandedRelativeGerbe` structure over `E`.
3. Slice pullback comparisons (`sliceComparison`, `exists_sliceComparison_comp_triangle`,
   `slicePullbackEq`, `sliceComparison_slicePullbackId`), band-compatibility invariance
   (`bandCompatEq`, `bandCompat_iff_of_triangle`), and Čech décalage section existence
   (`exists_section_decalage_vertex`, `isEffectiveEpimorphism_cechNerve_edge`).

## Attribution

Follows the direct gerbe obstruction-class strategy outlined by `@Yonoha` in
`higher-category-formalization/synthetic-and-analytic-higher-categories#3704`
([comment `#issuecomment-8021126608`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3704#issuecomment-8021126608)).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.BandedGerbeMappingSpaces
  (bijective_mapπ₀_of_hasSimplicialHomotopyInverse)
open HigherToposTheory.CohomologyProductFunctoriality
  (sharedRightMappingComponentsEquiv sharedRightMappingComponentsEquiv_postcompose)
open HigherToposTheory.GerbeCohomologyClassification (IsComponentSummand)
open HigherToposTheory.LowDegreeNonabelianCohomologyDim (IsGerbe)
open HigherToposTheory.HomotopyVsCohomologicalDim
  (HasTruncatedConnectiveGlobalSections HasEilenbergMacLaneCohomologicalDimLE)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge
    arrowVertexOfEdge_endpoint_zero arrowVertexOfEdge_endpoint_one
    boundaryLastVertex componentSubcomplex componentSubcomplexMap componentSubcomplexMap_ι
    exists_edge_of_homotopyCategory_hom kanComplex_standardPoint
    mem_componentSubcomplex_iff mem_componentSubcomplex_obj_zero)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen MonObj

universe u

namespace HigherToposTheory.GerbeObstructionConstruction

noncomputable section



section BandAndDelooping

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
  [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  [(discreteObjectsInclusion X).Monoidal]
  {t : X _⦋0⦌} (ht : IsFinal X t)

set_option backward.isDefEq.respectTransparency false

/-- Helper: transporting a `GrpObj` across an isomorphism in a Cartesian monoidal category. -/
@[instance_reducible]
private def grpObjOfIso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {a b : C} [GrpObj a] (e : a ≅ b) : GrpObj b where
  one := η[a] ≫ e.hom
  mul := (e.inv ⊗ₘ e.inv) ≫ μ[a] ≫ e.hom
  inv := e.inv ≫ ι[a] ≫ e.hom
  one_mul := by
    have h1 : (η[a] ≫ e.hom) ▷ b ≫ (e.inv ⊗ₘ e.inv) = (𝟙_ C ◁ e.inv) ≫ η[a] ▷ a := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, e.hom_inv_id,
        Category.comp_id, Category.id_comp, ← id_tensorHom, ← tensorHom_id,
        tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    rw [← Category.assoc ((η[a] ≫ e.hom) ▷ b), h1, Category.assoc, ← Category.assoc (η[a] ▷ a),
      MonObj.one_mul, ← Category.assoc, leftUnitor_naturality, Category.assoc, e.inv_hom_id,
      Category.comp_id]
  mul_one := by
    have h1 : b ◁ (η[a] ≫ e.hom) ≫ (e.inv ⊗ₘ e.inv) = (e.inv ▷ 𝟙_ C) ≫ a ◁ η[a] := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.assoc, e.hom_inv_id,
        Category.comp_id, Category.id_comp, ← tensorHom_id, ← id_tensorHom,
        tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    rw [← Category.assoc (b ◁ _), h1, Category.assoc, ← Category.assoc (a ◁ η[a]),
      MonObj.mul_one, ← Category.assoc, rightUnitor_naturality, Category.assoc, e.inv_hom_id,
      Category.comp_id]
  mul_assoc := by
    have h1 : ((e.inv ⊗ₘ e.inv) ≫ μ[a] ≫ e.hom) ▷ b ≫ (e.inv ⊗ₘ e.inv) =
        ((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫ μ[a] ▷ a := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
        e.hom_inv_id, Category.comp_id, Category.id_comp, ← tensorHom_id,
        tensorHom_comp_tensorHom, Category.comp_id]
    have h2 : (α_ b b b).hom ≫ b ◁ ((e.inv ⊗ₘ e.inv) ≫ μ[a] ≫ e.hom) ≫ (e.inv ⊗ₘ e.inv) =
        ((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫ (α_ a a a).hom ≫ a ◁ μ[a] := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
        e.hom_inv_id, Category.comp_id, Category.id_comp]
      have h3 : (e.inv ⊗ₘ ((e.inv ⊗ₘ e.inv) ≫ μ[a])) =
          (e.inv ⊗ₘ (e.inv ⊗ₘ e.inv)) ≫ a ◁ μ[a] := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      rw [h3, ← Category.assoc, ← associator_naturality, Category.assoc]
    calc ((e.inv ⊗ₘ e.inv) ≫ μ[a] ≫ e.hom) ▷ b ≫ (e.inv ⊗ₘ e.inv) ≫ μ[a] ≫ e.hom
        = (((e.inv ⊗ₘ e.inv) ≫ μ[a] ≫ e.hom) ▷ b ≫ (e.inv ⊗ₘ e.inv)) ≫ μ[a] ≫ e.hom := by
          simp only [Category.assoc]
      _ = (((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫ μ[a] ▷ a) ≫ μ[a] ≫ e.hom := by rw [h1]
      _ = ((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫ ((α_ a a a).hom ≫ a ◁ μ[a] ≫ μ[a]) ≫ e.hom := by
          rw [Category.assoc, ← Category.assoc (μ[a] ▷ a), MonObj.mul_assoc]
      _ = (((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫ (α_ a a a).hom ≫ a ◁ μ[a]) ≫ μ[a] ≫ e.hom := by
          simp only [Category.assoc]
      _ = ((α_ b b b).hom ≫ b ◁ ((e.inv ⊗ₘ e.inv) ≫ μ[a] ≫ e.hom) ≫ (e.inv ⊗ₘ e.inv)) ≫
            μ[a] ≫ e.hom := by rw [← h2]
      _ = (α_ b b b).hom ≫ b ◁ ((e.inv ⊗ₘ e.inv) ≫ μ[a] ≫ e.hom) ≫ (e.inv ⊗ₘ e.inv) ≫
            μ[a] ≫ e.hom := by simp only [Category.assoc]
  left_inv := by
    have h1 : lift (e.inv ≫ ι[a] ≫ e.hom) (𝟙 b) ≫ (e.inv ⊗ₘ e.inv) =
        e.inv ≫ lift ι[a] (𝟙 a) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, h1, Category.assoc, GrpObj.left_inv_assoc, ← Category.assoc e.inv (toUnit a),
      toUnit_unique (e.inv ≫ toUnit a) (toUnit b)]
  right_inv := by
    have h1 : lift (𝟙 b) (e.inv ≫ ι[a] ≫ e.hom) ≫ (e.inv ⊗ₘ e.inv) =
        e.inv ≫ lift (𝟙 a) ι[a] := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, h1, Category.assoc, GrpObj.right_inv_assoc, ← Category.assoc e.inv (toUnit a),
      toUnit_unique (e.inv ≫ toUnit a) (toUnit b)]

private theorem grpObjOfIso_mul_hom {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {a b : C} [GrpObj a] (e : a ≅ b) {W : C} (f g : W ⟶ a) :
    letI := grpObjOfIso e
    (f * g) ≫ e.hom = (f ≫ e.hom) * (g ≫ e.hom) := by
  let := grpObjOfIso e
  rw [Hom.mul_def, Hom.mul_def]
  change (lift f g ≫ μ[a]) ≫ e.hom = lift (f ≫ e.hom) (g ≫ e.hom) ≫ (e.inv ⊗ₘ e.inv) ≫ μ[a] ≫ e.hom
  rw [lift_map_assoc]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem isCommMonObj_grpObjOfIso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {a b : C} [GrpObj a] [IsCommMonObj a] (e : a ≅ b) :
    letI := grpObjOfIso e
    IsCommMonObj b := by
  let := grpObjOfIso e
  rw [isCommMonObj_iff_isMulCommutative]
  intro W
  refine ⟨⟨fun f g ↦ ?_⟩⟩
  have h1 : f = (f ≫ e.inv) ≫ e.hom := by simp
  have h2 : g = (g ≫ e.inv) ≫ e.hom := by simp
  rw [h1, h2, ← grpObjOfIso_mul_hom e, ← grpObjOfIso_mul_hom e]
  congr 1
  exact ((isCommMonObj_iff_isMulCommutative a).1 inferInstance W).1.1 _ _

/-- Helper: transporting a `GrpObj` along an equivalence of Cartesian monoidal categories. -/
private theorem isMonHom_equiv_map {C D : Type*} [Category C] [Category D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    (E : C ≌ D) [E.functor.Monoidal] {a : C} [GrpObj a] :
    letI := E.functor.monObjObj a
    ∀ {W : C} (f g : W ⟶ a), E.functor.map (f * g) = E.functor.map f * E.functor.map g := by
  let := E.functor.monObjObj a
  intro W f g
  exact E.functor.map_mul f g

/-- Helper: a `Grp` isomorphism in `hX` between the images of two `CommGrp (Disc X)` objects
lifts to a `CommGrp (Disc X)` isomorphism. -/
private def commGrpIsoOfMapGrpIso {A B : CommGrp (discreteObjectsCategory X)}
    (e : (discreteObjectsInclusion X).mapGrp.obj A.toGrp ≅
      (discreteObjectsInclusion X).mapGrp.obj B.toGrp) : A ≅ B := by
  let hFF := ((isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 X)).ordinary).some
  let iX : A.X ≅ B.X := hFF.preimageIso ((Grp.forget _).mapIso e)
  have hiX_hom : (discreteObjectsInclusion X).map iX.hom = e.hom.hom.hom := hFF.map_preimage _
  have hmul : ∀ {Z : discreteObjectsCategory X} (f g : Z ⟶ A.X),
      (f * g) ≫ iX.hom = (f ≫ iX.hom) * (g ≫ iX.hom) := by
    let := (discreteObjectsInclusion X).monObjObj A.X
    let := (discreteObjectsInclusion X).monObjObj B.X
    intro Z f g
    apply hFF.map_injective
    change (discreteObjectsInclusion X).map ((f * g) ≫ iX.hom) =
      (discreteObjectsInclusion X).map ((f ≫ iX.hom) * (g ≫ iX.hom))
    rw [(discreteObjectsInclusion X).map_comp, (discreteObjectsInclusion X).map_mul,
      (discreteObjectsInclusion X).map_mul, hiX_hom,
      (discreteObjectsInclusion X).map_comp, (discreteObjectsInclusion X).map_comp, hiX_hom]
    have hmon : IsMonHom e.hom.hom.hom := e.hom.hom.isMonHom_hom
    rw [Hom.mul_def, Hom.mul_def, Category.assoc, hmon.mul_hom, lift_map_assoc]
  have hmul_hom : μ[A.X] ≫ iX.hom = (iX.hom ⊗ₘ iX.hom) ≫ μ[B.X] := by
    have h := hmul (fst A.X A.X) (snd A.X A.X)
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp, Hom.mul_def] at h
    simpa only [lift_fst_comp_snd_comp] using h
  have hone_hom : η[A.X] ≫ iX.hom = η[B.X] := by
    have h1 : (1 : 𝟙_ (discreteObjectsCategory X) ⟶ A.X) = η[A.X] := by
      rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    have h2 : (1 : 𝟙_ (discreteObjectsCategory X) ⟶ B.X) = η[B.X] := by
      rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    have hidem : (η[A.X] ≫ iX.hom) * (η[A.X] ≫ iX.hom) = η[A.X] ≫ iX.hom := by
      rw [← hmul, ← h1, one_mul]
    exact (mul_eq_left.1 hidem).trans h2
  exact CommGrp.mkIso iX hone_hom hmul_hom

omit hX ht [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)] [(discreteObjectsInclusion X).Monoidal] in
/-- Helper: for a right adjoint `r : X ⟶ X_{/G}` with counit homotopy `ε`, pushing a group object
`A_v` forward along `r` makes `α ↦ πG(α) ≫ ε_{A_v}` multiplicative. -/
private theorem counit_mul_comp {G A_v : X _⦋0⦌}
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    (r : X ⟶ simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ X))
    [(SSet.mapHomotopyCategory r).Monoidal]
    (ε : SSet.Homotopy (r ≫ simplicialOvercategoryProjection (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ X)) (𝟙 X))
    [GrpObj (HomotopyCategory.mk A_v)]
    {Z : (simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory}
    (α β : Z ⟶ (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk A_v)) :
    let πG := simplicialOvercategoryProjection (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let εA : Edge (πG.app (op ⦋0⦌) (r.app (op ⦋0⦌) A_v)) A_v :=
      (SliceClassification.homEdge ε A_v).ofEq rfl rfl
    letI := (SSet.mapHomotopyCategory r).grpObjObj (G := HomotopyCategory.mk A_v)
    (SSet.mapHomotopyCategory πG).map (α * β) ≫ homMk εA =
      ((SSet.mapHomotopyCategory πG).map α ≫ homMk εA) *
      ((SSet.mapHomotopyCategory πG).map β ≫ homMk εA) := by
  let πG := simplicialOvercategoryProjection (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let εA : Edge (πG.app (op ⦋0⦌) (r.app (op ⦋0⦌) A_v)) A_v :=
    (SliceClassification.homEdge ε A_v).ofEq rfl rfl
  let : (simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hε_nat : ∀ {a b : X _⦋0⦌} (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b),
      (SSet.mapHomotopyCategory πG).map ((SSet.mapHomotopyCategory r).map φ) ≫
        homMk (SliceClassification.homEdge ε b) =
      homMk (SliceClassification.homEdge ε a) ≫ φ := by
    intro a b φ
    obtain ⟨e0, he0⟩ := exists_edge_of_homotopyCategory_hom φ
    let e : Edge a b := e0.ofEq rfl rfl
    have he : homMk e = φ := he0
    rw [← he, SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
    have hsq := SliceClassification.isSquareWithSides_homotopy ε e
    have hcomm := homMk_comp_eq_of_square hsq.left hsq.top hsq.bottom hsq.right
    have hL : (e.map (r ≫ πG)).edge = ((e.map r).map πG).edge := rfl
    have hR : (e.map (𝟙 X)).edge = e.edge := rfl
    rw [homMk_eq_of_edge_eq hL, homMk_eq_of_edge_eq hR] at hcomm
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hcomm
  let p : X _⦋0⦌ := HomotopyCategory.objEquiv (HomotopyCategory.mk A_v ⊗ HomotopyCategory.mk A_v)
  have hp : HomotopyCategory.mk p = HomotopyCategory.mk A_v ⊗ HomotopyCategory.mk A_v :=
    HomotopyCategory.objEquiv.symm_apply_apply _
  let γ : Z ⟶ (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk p) :=
    lift α β ≫ Functor.LaxMonoidal.μ (SSet.mapHomotopyCategory r)
      (HomotopyCategory.mk A_v) (HomotopyCategory.mk A_v) ≫
      (SSet.mapHomotopyCategory r).map (eqToHom hp.symm)
  have hγ_fst : ((SSet.mapHomotopyCategory πG).map γ ≫
      homMk (SliceClassification.homEdge ε p) ≫ eqToHom hp) ≫ fst (HomotopyCategory.mk A_v) _ =
      (SSet.mapHomotopyCategory πG).map α ≫ homMk (SliceClassification.homEdge ε A_v) := by
    have h1 : γ ≫ (SSet.mapHomotopyCategory r).map (eqToHom hp ≫ fst (HomotopyCategory.mk A_v) _) =
        α := by
      dsimp only [γ]
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Functor.Monoidal.μ_fst, lift_fst]
    calc ((SSet.mapHomotopyCategory πG).map γ ≫
            homMk (SliceClassification.homEdge ε p) ≫ eqToHom hp) ≫
            fst (HomotopyCategory.mk A_v) _
        = (SSet.mapHomotopyCategory πG).map γ ≫
            (homMk (SliceClassification.homEdge ε p) ≫
              (eqToHom hp ≫ fst (HomotopyCategory.mk A_v) _)) := by simp only [Category.assoc]
      _ = (SSet.mapHomotopyCategory πG).map γ ≫
            ((SSet.mapHomotopyCategory πG).map ((SSet.mapHomotopyCategory r).map
              (eqToHom hp ≫ fst (HomotopyCategory.mk A_v) _)) ≫
              homMk (SliceClassification.homEdge ε A_v)) :=
          congrArg (_ ≫ ·) (hε_nat (eqToHom hp ≫ fst (HomotopyCategory.mk A_v) _)).symm
      _ = ((SSet.mapHomotopyCategory πG).map (γ ≫ (SSet.mapHomotopyCategory r).map
            (eqToHom hp ≫ fst (HomotopyCategory.mk A_v) _))) ≫
            homMk (SliceClassification.homEdge ε A_v) := by
          rw [← Category.assoc, ← (SSet.mapHomotopyCategory πG).map_comp]
      _ = (SSet.mapHomotopyCategory πG).map α ≫ homMk (SliceClassification.homEdge ε A_v) :=
          congrArg (fun k ↦ (SSet.mapHomotopyCategory πG).map k ≫ _) h1
  have hγ_snd : ((SSet.mapHomotopyCategory πG).map γ ≫
      homMk (SliceClassification.homEdge ε p) ≫ eqToHom hp) ≫ snd (HomotopyCategory.mk A_v) _ =
      (SSet.mapHomotopyCategory πG).map β ≫ homMk (SliceClassification.homEdge ε A_v) := by
    have h1 : γ ≫ (SSet.mapHomotopyCategory r).map (eqToHom hp ≫ snd (HomotopyCategory.mk A_v) _) =
        β := by
      dsimp only [γ]
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Functor.Monoidal.μ_snd, lift_snd]
    calc ((SSet.mapHomotopyCategory πG).map γ ≫
            homMk (SliceClassification.homEdge ε p) ≫ eqToHom hp) ≫
            snd (HomotopyCategory.mk A_v) _
        = (SSet.mapHomotopyCategory πG).map γ ≫
            (homMk (SliceClassification.homEdge ε p) ≫
              (eqToHom hp ≫ snd (HomotopyCategory.mk A_v) _)) := by simp only [Category.assoc]
      _ = (SSet.mapHomotopyCategory πG).map γ ≫
            ((SSet.mapHomotopyCategory πG).map ((SSet.mapHomotopyCategory r).map
              (eqToHom hp ≫ snd (HomotopyCategory.mk A_v) _)) ≫
              homMk (SliceClassification.homEdge ε A_v)) :=
          congrArg (_ ≫ ·) (hε_nat (eqToHom hp ≫ snd (HomotopyCategory.mk A_v) _)).symm
      _ = ((SSet.mapHomotopyCategory πG).map (γ ≫ (SSet.mapHomotopyCategory r).map
            (eqToHom hp ≫ snd (HomotopyCategory.mk A_v) _))) ≫
            homMk (SliceClassification.homEdge ε A_v) := by
          rw [← Category.assoc, ← (SSet.mapHomotopyCategory πG).map_comp]
      _ = (SSet.mapHomotopyCategory πG).map β ≫ homMk (SliceClassification.homEdge ε A_v) :=
          congrArg (fun k ↦ (SSet.mapHomotopyCategory πG).map k ≫ _) h1
  have hγ_lift : (SSet.mapHomotopyCategory πG).map γ ≫
      homMk (SliceClassification.homEdge ε p) ≫ eqToHom hp =
      lift ((SSet.mapHomotopyCategory πG).map α ≫ homMk (SliceClassification.homEdge ε A_v))
        ((SSet.mapHomotopyCategory πG).map β ≫ homMk (SliceClassification.homEdge ε A_v)) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact hγ_fst.trans (lift_fst _ _).symm
    · exact hγ_snd.trans (lift_snd _ _).symm
  have hmul_r : (letI := (SSet.mapHomotopyCategory r).grpObjObj (G := HomotopyCategory.mk A_v); α * β) =
      γ ≫ (SSet.mapHomotopyCategory r).map (eqToHom hp ≫ μ[HomotopyCategory.mk A_v]) := by
    dsimp only [γ]
    change lift α β ≫ Functor.LaxMonoidal.μ (SSet.mapHomotopyCategory r) _ _ ≫
        (SSet.mapHomotopyCategory r).map μ[HomotopyCategory.mk A_v] = _
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  calc (SSet.mapHomotopyCategory πG).map
          (letI := (SSet.mapHomotopyCategory r).grpObjObj (G := HomotopyCategory.mk A_v); α * β) ≫
          homMk εA
      = (SSet.mapHomotopyCategory πG).map (γ ≫ (SSet.mapHomotopyCategory r).map
          (eqToHom hp ≫ μ[HomotopyCategory.mk A_v])) ≫
          homMk (SliceClassification.homEdge ε A_v) :=
        congrArg (fun k ↦ (SSet.mapHomotopyCategory πG).map k ≫ _) hmul_r
    _ = (SSet.mapHomotopyCategory πG).map γ ≫
          ((SSet.mapHomotopyCategory πG).map ((SSet.mapHomotopyCategory r).map
            (eqToHom hp ≫ μ[HomotopyCategory.mk A_v])) ≫
            homMk (SliceClassification.homEdge ε A_v)) := by
        rw [(SSet.mapHomotopyCategory πG).map_comp, Category.assoc]
    _ = (SSet.mapHomotopyCategory πG).map γ ≫
          (homMk (SliceClassification.homEdge ε p) ≫
            (eqToHom hp ≫ μ[HomotopyCategory.mk A_v])) :=
        congrArg (_ ≫ ·) (hε_nat (eqToHom hp ≫ μ[HomotopyCategory.mk A_v]))
    _ = ((SSet.mapHomotopyCategory πG).map γ ≫
          homMk (SliceClassification.homEdge ε p) ≫ eqToHom hp) ≫
          μ[HomotopyCategory.mk A_v] := by simp only [Category.assoc]
    _ = lift ((SSet.mapHomotopyCategory πG).map α ≫ homMk εA)
          ((SSet.mapHomotopyCategory πG).map β ≫ homMk εA) ≫
          μ[HomotopyCategory.mk A_v] := congrArg (· ≫ _) hγ_lift
    _ = ((SSet.mapHomotopyCategory πG).map α ≫ homMk εA) *
        ((SSet.mapHomotopyCategory πG).map β ≫ homMk εA) :=
        (Hom.mul_def _ _).symm

set_option maxHeartbeats 600000 in
/-- **Piece 5.1 (Band extraction)**: Every `(m + 2)`-gerbe `x` over a final object `t` in an
`∞`-topos `X` admits a band `A_obj : CommGrp (Disc X)` and a `BandedRelativeGerbe` structure on
`overcategoryVertex f` in `X_{/t}` (using HTT Lemma 7.2.1.13 to descend `π_{m+2}(x)` from `X_{/x}`
to `X`). -/
theorem exists_bandedRelativeGerbe_of_isGerbe (m : ℕ) {x : X _⦋0⦌} (hx : IsGerbe (m + 2) x)
    (f : Edge x t) :
    ∃ A_obj : CommGrp (discreteObjectsCategory X),
      Nonempty (BandedRelativeGerbe hX ht m A_obj t (overcategoryVertex f)) := by
  let Y := simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Y.Quasicategory := quasicategory_simplicialOvercategory _
  let hY : IsInfinityTopos.{u, u + 1} Y := isInfinityTopos_simplicialOvercategory hX t
  let g : Y _⦋0⦌ := overcategoryVertex f
  have hGx : (simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌) g = x :=
    simplicialOvercategoryProjection_overcategoryVertex f
  have hg_gerbe : IsGerbe (m + 2) g := by
    rw [LowDegreeNonabelianCohomologyDim.isGerbe_overcategoryVertex_iff hX]
    refine ⟨?_, (isNConnectiveObject_iff ht f).1 hx.2⟩
    exact (isTruncatedObject_source_iff_isTruncatedMorphism
      (((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono (by omega)) f).1 hx.1
  let : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have := (isInfinityTopos_simplicialOvercategory hY g).hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory (simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u + 1}) ⟶ Y)).HomotopyCategory := .ofHasFiniteProducts
  have : BraidedCategory (simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u + 1}) ⟶ Y)).HomotopyCategory := .ofCartesianMonoidalCategory
  obtain ⟨q, hq, hlim⟩ := hY.connectivityAmbient.exists_isLimitDiagram
    (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) (SSet.const g)
  obtain ⟨t_g, τ, hτ, -⟩ := hY.exists_isLocalizationMorphism_overcategory (n := 0) (by omega)
    (cotensorEvaluation q hq (boundaryLastVertex (m + 1 + 1)))
  have ht_g_trunc : IsTruncatedObject 0 t_g :=
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ).1 hτ).1
  obtain ⟨G_g, hτ_mon, -⟩ := hY.existsUnique_grpObj_sphereHomotopyGroup hq hlim hτ
  let := G_g
  have hComm_g : IsCommMonObj (HomotopyCategory.mk t_g) :=
    hY.isCommMonObj_sphereHomotopyGroup hq hlim hτ hτ_mon
  -- Equivalence `Φ : Y_{/g} ≃ X_{/G}` where `G = π_t(g) = x`.
  let G := (simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌) g
  let : (simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have := (isInfinityTopos_simplicialOvercategory hX G).hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory (simplicialOvercategory (SSet.const G :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory := .ofHasFiniteProducts
  have : BraidedCategory (simplicialOvercategory (SSet.const G :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory := .ofCartesianMonoidalCategory
  let Φ := pointSliceMap (simplicialOvercategoryProjection (SSet.const t :
      (Δ[0] : SSet.{u + 1}) ⟶ X)) g
  have hΦ_triv : trivialKanFibrations Φ :=
    (isRightFibration_simplicialOvercategoryProjection _).trivialKanFibrations_pointSliceMap g
  have hΦ_cat : SimplicialMap.IsCategoricalEquivalence Φ :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Φ).2
      (categoricalEquivalence_of_rlp_monomorphisms (by rwa [← trivialKanFibrations_eq_rlp_monomorphisms]))
  have hΦ_eq : (SSet.mapHomotopyCategory Φ).IsEquivalence := hΦ_cat.isEquivalence_mapHomotopyCategory
  let EΦ := (SSet.mapHomotopyCategory Φ).asEquivalence
  have : PreservesFiniteProducts EΦ.functor := inferInstance
  let : EΦ.functor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts EΦ.functor
  let t_x : (simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌ :=
    Φ.app (op ⦋0⦌) t_g
  have ht_x_trunc : IsTruncatedObject 0 t_x :=
    (isTruncatedObject_iff_of_categoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Φ).1 hΦ_cat) t_g).2
      ht_g_trunc
  -- Right adjoint `r : X ⟶ X_{/G}` and HTT Lemma 7.2.1.13 descent of `0`-truncated objects.
  obtain ⟨r, hrAdj, -⟩ := exists_rightAdjoint_simplicialOvercategoryProjection
    hX.connectivityAmbient.isCartesianFibration ⟨t, ht⟩ G
  have hG_conn : IsNConnectiveObject (connectivityDegreeOfInt ((1 : ℤ) + 1)) G := by
    change IsNConnectiveObject _ ((simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌) g)
    rw [hGx]
    have h2 : connectivityDegreeOfInt ((1 : ℤ) + 1) =
        (((2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) := rfl
    rw [h2]
    exact hx.2.mono (by exact_mod_cast (show 2 ≤ m + 2 by omega))
  let r₀ := truncatedObjectsMap r 0
    (ConnectiveSliceTruncatedDescent.isTruncatedObject_sliceRightAdjoint r hrAdj 0)
  have hr₀_cat : SimplicialMap.IsCategoricalEquivalence r₀ :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences r₀).2
      (ConnectiveSliceTruncatedDescent.categoricalEquivalences_truncatedObjectsMap_sliceRightAdjoint
        hX (m := 1) (k := 0) (by omega) (by omega) (by omega) hG_conn r hrAdj)
  have : (SSet.mapHomotopyCategory r₀).IsEquivalence := hr₀_cat.isEquivalence_mapHomotopyCategory
  let t_x_disc : (truncatedObjects 0 (simplicialOvercategory (SSet.const G :
      (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨t_x, (mem_fullSubcategory_obj_zero _ _).2 ht_x_trunc⟩
  obtain ⟨A_disc_obj, ⟨i_disc0⟩⟩ :=
    Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory r₀) (HomotopyCategory.mk t_x_disc)
  induction A_disc_obj using HomotopyCategory.rec with | mk A_disc => ?_
  let A_v : X _⦋0⦌ := A_disc.1
  have hA_trunc : IsTruncatedObject 0 A_v := (mem_fullSubcategory_obj_zero _ _).1 A_disc.2
  -- Image `i_slice : r(A_v) ≅ t_x` in `h(X_{/G})`.
  have hr₀_ι : r₀ ≫ (truncatedObjects 0 _).ι = (truncatedObjects 0 X).ι ≫ r :=
    truncatedObjectsMap_ι r 0 _
  have hr_A_eq : ((truncatedObjects 0 _).ι).app (op ⦋0⦌) (r₀.app (op ⦋0⦌) A_disc) =
      r.app (op ⦋0⦌) A_v :=
    ConcreteCategory.congr_hom (congr_app hr₀_ι (op ⦋0⦌)) A_disc
  let i_slice : HomotopyCategory.mk (r.app (op ⦋0⦌) A_v) ≅ HomotopyCategory.mk t_x :=
    eqToIso (congrArg HomotopyCategory.mk hr_A_eq.symm) ≪≫
      (discreteObjectsInclusion _).mapIso i_disc0
  -- Counit pullback square `s_counit` for `r(A_v) ≅ G ×_t A_v`.
  obtain ⟨ηAdj, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hrAdj
  obtain ⟨ε, hηε, hε⟩ := SliceClassification.exists_counit ηAdj hη
  obtain ⟨uG⟩ := exists_edge_of_isFinal ht G
  obtain ⟨uA⟩ := exists_edge_of_isFinal ht A_v
  obtain ⟨s_counit, hs_counit, hSq_counit⟩ :=
    SliceClassification.isPullbackSquare_counit G ε
      hX.connectivityAmbient.isCartesianFibration hε ht A_v uG uA
  -- Paste `s_counit` with the isomorphism `t_x ≅ r(A_v)` over `G` to get `sA`.
  let πG := simplicialOvercategoryProjection (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let πt := simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let πg := simplicialOvercategoryProjection (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ Y)
  have hΦ_proj : Φ ≫ πG = πg ≫ πt := pointSliceMap_projection πt g
  have htx_proj : πG.app (op ⦋0⦌) t_x = πt.app (op ⦋0⦌) (πg.app (op ⦋0⦌) t_g) :=
    ConcreteCategory.congr_hom (congr_app hΦ_proj (op ⦋0⦌)) t_g
  obtain ⟨e_inv0, he_inv0⟩ := exists_edge_of_homotopyCategory_hom i_slice.inv
  let e_inv : Edge t_x (r.app (op ⦋0⦌) A_v) := e_inv0.ofEq rfl rfl
  have he_inv : homMk e_inv = i_slice.inv := he_inv0
  let j_edge : Edge (πt.app (op ⦋0⦌) (πg.app (op ⦋0⦌) t_g)) (πG.app (op ⦋0⦌) (r.app (op ⦋0⦌) A_v)) :=
    (e_inv.map πG).ofEq htx_proj rfl
  have hj_iso : IsIso (homMk j_edge) := by
    have h1 : homMk j_edge = eqToHom (congrArg HomotopyCategory.mk htx_proj.symm) ≫
        (SSet.mapHomotopyCategory πG).map i_slice.inv := by
      rw [← he_inv, SSet.mapHomotopyCategory_map_homMk]
      simpa only [eqToHom_refl, Category.comp_id] using (homMk_eq_of_edge_eq (e₁ := j_edge) (e₂ := e_inv.map πG) rfl)
    rw [h1]
    exact IsIso.comp_isIso
  have hstruct_eq : ((overVertexEdgeStruct g t_g).map πt).edge = (overVertexEdgeStruct G t_x).edge := by
    have hΦ_tg : t_x = overcategoryVertex ((overVertexEdgeStruct g t_g).map πt) := by
      change Φ.app (op ⦋0⦌) t_g = _
      conv_lhs => rw [← overcategoryVertex_overVertexEdgeStruct g t_g]
      exact pointSliceMap_overcategoryVertex πt (overVertexEdgeStruct g t_g)
    rw [hΦ_tg, overVertexEdgeStruct_overcategoryVertex]
  have hcomm_j : homMk ((overVertexEdgeStruct g t_g).map πt) ≫ homMk (Edge.id G) =
      homMk j_edge ≫ homMk (SliceClassification.structEdge G (r.app (op ⦋0⦌) A_v)) := by
    rw [HomotopyCategory.homMk_id, Category.comp_id]
    have hover := overEdge_comp_homMk G e_inv
    have h1 : homMk j_edge = eqToHom (congrArg HomotopyCategory.mk htx_proj.symm) ≫
        homMk (e_inv.map πG) := by
      simpa only [eqToHom_refl, Category.comp_id] using (homMk_eq_of_edge_eq (e₁ := j_edge) (e₂ := e_inv.map πG) rfl)
    rw [h1, Category.assoc, hover]
    simpa only [eqToHom_refl, Category.comp_id] using
      (homMk_eq_of_edge_eq (e₁ := (overVertexEdgeStruct g t_g).map πt)
        (e₂ := overVertexEdgeStruct G t_x) hstruct_eq)
  obtain ⟨sJ, hSqJ⟩ := SliceClassification.exists_square_of_comp_eq
    ((overVertexEdgeStruct g t_g).map πt) j_edge (Edge.id G)
    (SliceClassification.structEdge G (r.app (op ⦋0⦌) A_v)) hcomm_j
  have hsJ : IsPullbackSquare sJ := by
    refine UniversalToposSheafMorphisms.isPullbackSquare_of_isIso_vertical sJ ?_ ?_
    · change UniversalToposSheafMorphisms.IsEquivalenceEdge
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sJ)
      rw [← hSqJ.top]
      exact BandedRelativeGerbe.isEquivalenceEdge_of_isIso j_edge hj_iso
    · change UniversalToposSheafMorphisms.IsEquivalenceEdge
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sJ)
      rw [← hSqJ.bottom]
      exact BandedRelativeGerbe.isEquivalenceEdge_of_isIso (Edge.id G)
        (by rw [HomotopyCategory.homMk_id]; infer_instance)
  have huG_id : homMk (Edge.id G) ≫ homMk uG = homMk uG := by
    rw [HomotopyCategory.homMk_id, Category.id_comp]
  obtain ⟨sA, pA, hsA, hSqA, hpA⟩ := exists_paste_with_top hsJ hs_counit hSqJ hSq_counit huG_id
  -- Construct `A_obj : CommGrp (Disc X)` by pulling back the `CommGrp` structure on `r(A_v) ≅ Φ(t_g)`.
  let G_tx : GrpObj (HomotopyCategory.mk t_x) := EΦ.functor.grpObjObj (G := HomotopyCategory.mk t_g)
  have hComm_tx : letI := G_tx; IsCommMonObj (HomotopyCategory.mk t_x) := by
    let := G_tx
    rw [isCommMonObj_iff_isMulCommutative]
    intro W
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    obtain ⟨a', ha'⟩ := EΦ.functor.map_surjective (X := EΦ.inverse.obj W)
      (Y := HomotopyCategory.mk t_g) (EΦ.counit.app W ≫ a)
    obtain ⟨b', hb'⟩ := EΦ.functor.map_surjective (X := EΦ.inverse.obj W)
      (Y := HomotopyCategory.mk t_g) (EΦ.counit.app W ≫ b)
    have hmul_counit : (EΦ.counit.app W ≫ a) * (EΦ.counit.app W ≫ b) =
        EΦ.counit.app W ≫ (a * b) := by
      rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]
    have hmul_counit' : (EΦ.counit.app W ≫ b) * (EΦ.counit.app W ≫ a) =
        EΦ.counit.app W ≫ (b * a) := by
      rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]
    apply (cancel_epi (EΦ.counit.app W)).1
    rw [← hmul_counit, ← hmul_counit', ← ha', ← hb', ← EΦ.functor.map_mul, ← EΦ.functor.map_mul]
    congr 1
    exact ((isCommMonObj_iff_isMulCommutative (HomotopyCategory.mk t_g)).1 hComm_g _).1.1 a' b'
  let G_rA : GrpObj (HomotopyCategory.mk (r.app (op ⦋0⦌) A_v)) :=
    letI := G_tx; grpObjOfIso i_slice.symm
  have hComm_rA : letI := G_rA; IsCommMonObj (HomotopyCategory.mk (r.app (op ⦋0⦌) A_v)) :=
    letI := G_tx; isCommMonObj_grpObjOfIso i_slice.symm
  -- Fully faithful functor `F_r : Disc X ⥤ h(X_{/G})` sending `A_disc ↦ r(A_v)`.
  let F_r : discreteObjectsCategory X ⥤
      (simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory :=
    discreteObjectsInclusion X ⋙ SSet.mapHomotopyCategory r
  have hFr_eq : F_r = SSet.mapHomotopyCategory r₀ ⋙ discreteObjectsInclusion _ := by
    change SSet.mapHomotopyCategory (truncatedObjects 0 X).ι ⋙ SSet.mapHomotopyCategory r =
      SSet.mapHomotopyCategory r₀ ⋙ SSet.mapHomotopyCategory (truncatedObjects 0 _).ι
    have hc1 := congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (truncatedObjects 0 X).ι r)
    have hc2 := congrArg Cat.Hom.toFunctor (hoFunctor.map_comp r₀ (truncatedObjects 0 _).ι)
    exact hc1.symm.trans ((congrArg (fun k ↦ (hoFunctor.map k).toFunctor) hr₀_ι.symm).trans hc2)
  obtain ⟨hDisc_ff⟩ := (isFullyFaithful_fullSubcategory_ι
    (truncatedObjectProperty 0 (simplicialOvercategory (SSet.const G :
      (Δ[0] : SSet.{u + 1}) ⟶ X)))).ordinary
  have hFr_ff : F_r.FullyFaithful := by
    rw [hFr_eq]
    exact (Functor.FullyFaithful.ofFullyFaithful (SSet.mapHomotopyCategory r₀)).comp hDisc_ff
  let : GrpObj (F_r.obj (HomotopyCategory.mk A_disc)) := G_rA
  have : IsCommMonObj (F_r.obj (HomotopyCategory.mk A_disc)) := hComm_rA
  obtain ⟨G_A_disc, hGA_mul, -⟩ := existsUnique_grpObj_of_fullyFaithful hFr_ff
    (HomotopyCategory.mk A_disc)
  let := G_A_disc
  have : F_r.Faithful := hFr_ff.faithful
  have hComm_A_disc : IsCommMonObj (HomotopyCategory.mk A_disc : discreteObjectsCategory X) :=
    isCommMonObj_of_faithful F_r (HomotopyCategory.mk A_disc) (fun f g ↦ hGA_mul f g)
  let A_obj : CommGrp (discreteObjectsCategory X) :=
    { X := HomotopyCategory.mk A_disc
      grp := G_A_disc
      comm := hComm_A_disc }
  -- Naturality of `homEdge ε` in `hX`.
  have hε_nat : ∀ {a b : X _⦋0⦌} (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b),
      (SSet.mapHomotopyCategory πG).map ((SSet.mapHomotopyCategory r).map φ) ≫
        homMk (SliceClassification.homEdge ε b) =
      homMk (SliceClassification.homEdge ε a) ≫ φ := by
    intro a b φ
    obtain ⟨e0, he0⟩ := exists_edge_of_homotopyCategory_hom φ
    let e : Edge a b := e0.ofEq rfl rfl
    have he : homMk e = φ := he0
    rw [← he, SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
    have hsq := SliceClassification.isSquareWithSides_homotopy ε e
    have hcomm := homMk_comp_eq_of_square hsq.left hsq.top hsq.bottom hsq.right
    have hL : (e.map (r ≫ πG)).edge = ((e.map r).map πG).edge := rfl
    have hR : (e.map (𝟙 X)).edge = e.edge := rfl
    rw [homMk_eq_of_edge_eq hL, homMk_eq_of_edge_eq hR] at hcomm
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hcomm
  -- Ordinary adjunction `πG ⊣ r` on homotopy categories from `hε` and `hε_nat`.
  let adj : SSet.mapHomotopyCategory πG ⊣ SSet.mapHomotopyCategory r :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun W Z ↦
          (Equiv.ofBijective
            (fun g : W ⟶ (SSet.mapHomotopyCategory r).obj Z ↦
              (SSet.mapHomotopyCategory πG).map g ≫
                eqToHom (congrArg (SSet.mapHomotopyCategory πG).obj
                  (congrArg (SSet.mapHomotopyCategory r).obj
                    (HomotopyCategory.objEquiv.symm_apply_apply Z).symm)) ≫
                homMk (SliceClassification.homEdge ε (HomotopyCategory.objEquiv Z)) ≫
                eqToHom (HomotopyCategory.objEquiv.symm_apply_apply Z))
            (by
              induction W using HomotopyCategory.rec with | mk w =>
              induction Z using HomotopyCategory.rec with | mk z =>
              simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
              exact hε w z)).symm
        homEquiv_naturality_left_symm := fun {W' W Z} f g ↦ by
          induction W' using HomotopyCategory.rec with | mk w' =>
          induction W using HomotopyCategory.rec with | mk w =>
          induction Z using HomotopyCategory.rec with | mk z =>
          change (SSet.mapHomotopyCategory πG).map (f ≫ g) ≫ eqToHom rfl ≫
              homMk (SliceClassification.homEdge ε z) ≫ eqToHom rfl =
            (SSet.mapHomotopyCategory πG).map f ≫
              ((SSet.mapHomotopyCategory πG).map g ≫ eqToHom rfl ≫
                homMk (SliceClassification.homEdge ε z) ≫ eqToHom rfl)
          rw [Functor.map_comp, Category.assoc]
        homEquiv_naturality_right := fun {W Z Z'} f k ↦ by
          induction W using HomotopyCategory.rec with | mk w =>
          induction Z using HomotopyCategory.rec with | mk z =>
          induction Z' using HomotopyCategory.rec with | mk z' =>
          let e1 := Equiv.ofBijective
            (fun g : HomotopyCategory.mk w ⟶ (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk z') ↦
              (SSet.mapHomotopyCategory πG).map g ≫
                eqToHom (congrArg (SSet.mapHomotopyCategory πG).obj
                  (congrArg (SSet.mapHomotopyCategory r).obj
                    (HomotopyCategory.objEquiv.symm_apply_apply (HomotopyCategory.mk z')).symm)) ≫
                homMk (SliceClassification.homEdge ε (HomotopyCategory.objEquiv (HomotopyCategory.mk z'))) ≫
                eqToHom (HomotopyCategory.objEquiv.symm_apply_apply (HomotopyCategory.mk z')))
            (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; exact hε w z')
          let e0 := Equiv.ofBijective
            (fun g : HomotopyCategory.mk w ⟶ (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk z) ↦
              (SSet.mapHomotopyCategory πG).map g ≫
                eqToHom (congrArg (SSet.mapHomotopyCategory πG).obj
                  (congrArg (SSet.mapHomotopyCategory r).obj
                    (HomotopyCategory.objEquiv.symm_apply_apply (HomotopyCategory.mk z)).symm)) ≫
                homMk (SliceClassification.homEdge ε (HomotopyCategory.objEquiv (HomotopyCategory.mk z))) ≫
                eqToHom (HomotopyCategory.objEquiv.symm_apply_apply (HomotopyCategory.mk z)))
            (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; exact hε w z)
          apply e1.injective
          change e1 (e1.symm (f ≫ k)) = e1 (e0.symm f ≫ (SSet.mapHomotopyCategory r).map k)
          rw [e1.apply_symm_apply]
          have h0 : (SSet.mapHomotopyCategory πG).map (e0.symm f) ≫
              homMk (SliceClassification.homEdge ε z) = f := by
            have h := e0.apply_symm_apply f
            dsimp only [e0, Equiv.ofBijective_apply] at h
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
            exact h
          dsimp only [e1, Equiv.ofBijective_apply]
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact (((SSet.mapHomotopyCategory πG).map_comp (e0.symm f)
              ((SSet.mapHomotopyCategory r).map k) |> congrArg (· ≫ _)).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (hε_nat k)).trans
                ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ k) h0))))).symm }
  have : PreservesFiniteProducts (SSet.mapHomotopyCategory r) := by
    have : (SSet.mapHomotopyCategory r).IsRightAdjoint := ⟨_, ⟨adj⟩⟩
    exact inferInstance
  let : (SSet.mapHomotopyCategory r).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts (SSet.mapHomotopyCategory r)
  let G_A_X : GrpObj (HomotopyCategory.mk A_v) := commGrpUnderlyingGrpObj A_obj
  let G_rA_2 : GrpObj ((SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk A_v)) :=
    (SSet.mapHomotopyCategory r).grpObjObj (G := HomotopyCategory.mk A_v)
  have hGr_eq : (G_rA : GrpObj ((SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk A_v))) =
      G_rA_2 := by
    have hμ_inv_fst : ∀ {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
        [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
        (F : C ⥤ D) [F.Monoidal] (a b : C),
        (Functor.Monoidal.μIso F a b).inv ≫ fst (F.obj a) (F.obj b) = F.map (fst a b) := by
      intro C D _ _ _ _ F _ a b
      rw [Iso.inv_comp_eq]
      exact (Functor.Monoidal.μ_fst F a b).symm
    have hμ_inv_snd : ∀ {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
        [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
        (F : C ⥤ D) [F.Monoidal] (a b : C),
        (Functor.Monoidal.μIso F a b).inv ≫ snd (F.obj a) (F.obj b) = F.map (snd a b) := by
      intro C D _ _ _ _ F _ a b
      rw [Iso.inv_comp_eq]
      exact (Functor.Monoidal.μ_snd F a b).symm
    -- For `Z = A_disc ⊗ A_disc` in `Disc X`, `F_r` preserves products and multiplication.
    let hProd_iso : (SSet.mapHomotopyCategory r).obj
        ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc ⊗ HomotopyCategory.mk A_disc)) ≅
        (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk A_v) ⊗
          (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk A_v) :=
      (SSet.mapHomotopyCategory r).mapIso
        (Functor.Monoidal.μIso (discreteObjectsInclusion X) _ _).symm ≪≫
      (Functor.Monoidal.μIso (SSet.mapHomotopyCategory r)
        (HomotopyCategory.mk A_v) (HomotopyCategory.mk A_v)).symm
    have h_eq_fst : hProd_iso.hom ≫ fst _ _ =
        F_r.map (fst (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)) := by
      calc hProd_iso.hom ≫ fst _ _
          = (SSet.mapHomotopyCategory r).map
              (Functor.Monoidal.μIso (discreteObjectsInclusion X)
                (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)).inv ≫
            ((Functor.Monoidal.μIso (SSet.mapHomotopyCategory r)
              (HomotopyCategory.mk A_v) (HomotopyCategory.mk A_v)).inv ≫ fst _ _) :=
            Category.assoc _ _ _
        _ = (SSet.mapHomotopyCategory r).map
              (Functor.Monoidal.μIso (discreteObjectsInclusion X)
                (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)).inv ≫
            (SSet.mapHomotopyCategory r).map
              (fst (HomotopyCategory.mk A_v) (HomotopyCategory.mk A_v)) :=
            congrArg (_ ≫ ·) (hμ_inv_fst (SSet.mapHomotopyCategory r)
              (HomotopyCategory.mk A_v) (HomotopyCategory.mk A_v))
        _ = (SSet.mapHomotopyCategory r).map
              ((Functor.Monoidal.μIso (discreteObjectsInclusion X)
                (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)).inv ≫
                fst ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc))
                  ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc))) :=
            ((SSet.mapHomotopyCategory r).map_comp _ _).symm
        _ = F_r.map (fst (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)) :=
            congrArg (SSet.mapHomotopyCategory r).map
              (hμ_inv_fst (discreteObjectsInclusion X)
                (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc))
    have h_eq_snd : hProd_iso.hom ≫ snd _ _ =
        F_r.map (snd (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)) := by
      calc hProd_iso.hom ≫ snd _ _
          = (SSet.mapHomotopyCategory r).map
              (Functor.Monoidal.μIso (discreteObjectsInclusion X)
                (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)).inv ≫
            ((Functor.Monoidal.μIso (SSet.mapHomotopyCategory r)
              (HomotopyCategory.mk A_v) (HomotopyCategory.mk A_v)).inv ≫ snd _ _) :=
            Category.assoc _ _ _
        _ = (SSet.mapHomotopyCategory r).map
              (Functor.Monoidal.μIso (discreteObjectsInclusion X)
                (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)).inv ≫
            (SSet.mapHomotopyCategory r).map
              (snd (HomotopyCategory.mk A_v) (HomotopyCategory.mk A_v)) :=
            congrArg (_ ≫ ·) (hμ_inv_snd (SSet.mapHomotopyCategory r)
              (HomotopyCategory.mk A_v) (HomotopyCategory.mk A_v))
        _ = (SSet.mapHomotopyCategory r).map
              ((Functor.Monoidal.μIso (discreteObjectsInclusion X)
                (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)).inv ≫
                snd ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc))
                  ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc))) :=
            ((SSet.mapHomotopyCategory r).map_comp _ _).symm
        _ = F_r.map (snd (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)) :=
            congrArg (SSet.mapHomotopyCategory r).map
              (hμ_inv_snd (discreteObjectsInclusion X)
                (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc))
    refine GrpObj.ext _ _ (MonObj.ext _ _ ?_)
    apply (cancel_epi hProd_iso.hom).1
    have h1 : hProd_iso.hom ≫ @MonObj.mul _ _ _ _ G_rA.toMonObj =
        F_r.map (fst (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc) *
          snd (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)) := by
      let : GrpObj ((SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk A_v)) := G_rA
      rw [hGA_mul]
      change hProd_iso.hom ≫ @MonObj.mul _ _ _ _ G_rA.toMonObj =
        letI : MonObj ((SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk A_v)) := G_rA.toMonObj
        (F_r.map (fst (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)) :
            _ ⟶ (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk A_v)) *
          (F_r.map (snd (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)) :
            _ ⟶ (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk A_v))
      rw [Hom.mul_def]
      calc hProd_iso.hom ≫ @MonObj.mul _ _ _ _ G_rA.toMonObj
          = (hProd_iso.hom ≫ 𝟙 _) ≫ @MonObj.mul _ _ _ _ G_rA.toMonObj := by rw [Category.comp_id]
        _ = (hProd_iso.hom ≫ lift (fst _ _) (snd _ _)) ≫ @MonObj.mul _ _ _ _ G_rA.toMonObj := by
            rw [lift_fst_snd]
        _ = lift (hProd_iso.hom ≫ fst _ _) (hProd_iso.hom ≫ snd _ _) ≫
              @MonObj.mul _ _ _ _ G_rA.toMonObj := by
            rw [comp_lift]
        _ = lift (F_r.map (fst (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)))
              (F_r.map (snd (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc))) ≫
              @MonObj.mul _ _ _ _ G_rA.toMonObj := by
            rw [h_eq_fst, h_eq_snd]
    have h2 : hProd_iso.hom ≫ @MonObj.mul _ _ _ _ G_rA_2.toMonObj =
        F_r.map (fst (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc) *
          snd (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)) := by
      let : MonObj ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc)) :=
        (discreteObjectsInclusion X).monObjObj (HomotopyCategory.mk A_disc)
      have hmul_A : (discreteObjectsInclusion X).map
          (fst (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc) *
            snd (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)) =
          (Functor.Monoidal.μIso (discreteObjectsInclusion X)
            (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)).inv ≫
            @MonObj.mul _ _ _ _ G_A_X.toMonObj := by
        rw [(discreteObjectsInclusion X).map_mul, Hom.mul_def]
        refine congrArg₂ (· ≫ ·) ?_ ?_
        · apply CartesianMonoidalCategory.hom_ext
          · exact (lift_fst _ _).trans (hμ_inv_fst (discreteObjectsInclusion X)
              (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)).symm
          · exact (lift_snd _ _).trans (hμ_inv_snd (discreteObjectsInclusion X)
              (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)).symm
        · change Functor.LaxMonoidal.μ (discreteObjectsInclusion X)
              (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc) ≫
              (discreteObjectsInclusion X).map (@MonObj.mul _ _ _ _ G_A_disc.toMonObj) =
            (𝟙 _ ⊗ₘ 𝟙 _) ≫
              (Functor.LaxMonoidal.μ (discreteObjectsInclusion X)
                (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc) ≫
                (discreteObjectsInclusion X).map (@MonObj.mul _ _ _ _ G_A_disc.toMonObj)) ≫
              𝟙 _
          simp
      change hProd_iso.hom ≫ @MonObj.mul _ _ _ _ G_rA_2.toMonObj =
        (SSet.mapHomotopyCategory r).map ((discreteObjectsInclusion X).map
          (fst (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc) *
            snd (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)))
      rw [hmul_A, Functor.map_comp]
      dsimp only [hProd_iso, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc]
      congr 1
      change (Functor.Monoidal.μIso (SSet.mapHomotopyCategory r) _ _).inv ≫
          Functor.LaxMonoidal.μ (SSet.mapHomotopyCategory r) _ _ ≫
            (SSet.mapHomotopyCategory r).map (@MonObj.mul _ _ _ _ G_A_X.toMonObj) = _
      rw [← Category.assoc, ← Functor.Monoidal.μIso_hom, Iso.inv_hom_id, Category.id_comp]
    exact h1.trans h2.symm
  -- Prove `hMul` using `G_rA = G_rA_2` and counit naturality.
  let pA' : Edge (πt.app (op ⦋0⦌) (πg.app (op ⦋0⦌) t_g)) A_v := pA.ofEq rfl rfl
  let εA : Edge (πG.app (op ⦋0⦌) (r.app (op ⦋0⦌) A_v)) A_v :=
    (SliceClassification.homEdge ε A_v).ofEq rfl rfl
  have hpA'_hom : homMk pA' = homMk j_edge ≫ homMk εA := hpA.symm
  have hSqA' : IsSquareWithSides sA ((overVertexEdgeStruct g t_g).map πt) pA' uG uA := hSqA
  have hMul :
      ∀ (W : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ Y)).HomotopyCategory)
        (a b : W ⟶ HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (m + 1 + 1)))),
        letI := sphereEvaluationGrpObj hq hlim
        letI := commGrpUnderlyingGrpObj A_obj
        (SSet.mapHomotopyCategory (πg ≫ πt)).map ((a * b) ≫ homMk τ) ≫ homMk pA' =
          ((SSet.mapHomotopyCategory (πg ≫ πt)).map (a ≫ homMk τ) ≫ homMk pA') *
          ((SSet.mapHomotopyCategory (πg ≫ πt)).map (b ≫ homMk τ) ≫ homMk pA') := by
    let := sphereEvaluationGrpObj hq hlim
    intro W a b
    -- First `τ` is a monoid homomorphism from `sphereEvaluationGrpObj` to `G_g`.
    have hτ_ab : (a * b) ≫ homMk τ = (a ≫ homMk τ) * (b ≫ homMk τ) := by
      rw [Hom.mul_def, Hom.mul_def, Category.assoc, hτ_mon.mul_hom, lift_map_assoc]
    rw [hτ_ab]
    -- Reduce to showing `u ↦ π(u) ≫ pA'` is multiplicative on maps `W ⟶ t_g`.
    suffices hMain : ∀ (u v : W ⟶ HomotopyCategory.mk t_g),
        (SSet.mapHomotopyCategory (πg ≫ πt)).map (u * v) ≫ homMk pA' =
          ((SSet.mapHomotopyCategory (πg ≫ πt)).map u ≫ homMk pA') *
          ((SSet.mapHomotopyCategory (πg ≫ πt)).map v ≫ homMk pA') by
      exact hMain (a ≫ homMk τ) (b ≫ homMk τ)
    intro u v
    -- Rewrite `π(w) ≫ pA'` as `πG(Φ(w) ≫ i_slice.inv) ≫ εA`.
    have hW_eq : (SSet.mapHomotopyCategory πG).obj (EΦ.functor.obj W) =
        (SSet.mapHomotopyCategory (πg ≫ πt)).obj W := by
      induction W using HomotopyCategory.rec with | mk w =>
      exact congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (congr_app hΦ_proj (op ⦋0⦌)) w)
    have hRewrite (w : W ⟶ HomotopyCategory.mk t_g) :
        (SSet.mapHomotopyCategory (πg ≫ πt)).map w ≫ homMk pA' =
          eqToHom hW_eq.symm ≫ (SSet.mapHomotopyCategory πG).map (EΦ.functor.map w ≫ i_slice.inv) ≫
            homMk εA := by
      have hmap : eqToHom hW_eq.symm ≫ (SSet.mapHomotopyCategory πG).map (EΦ.functor.map w) =
          (SSet.mapHomotopyCategory (πg ≫ πt)).map w ≫
            eqToHom (congrArg HomotopyCategory.mk htx_proj.symm) := by
        induction W using HomotopyCategory.rec with | mk w0 =>
        obtain ⟨ew0, hew0⟩ := exists_edge_of_homotopyCategory_hom w
        let ew : Edge w0 t_g := ew0.ofEq rfl rfl
        have hew : homMk ew = w := hew0
        rw [← hew]
        change eqToHom hW_eq.symm ≫ (SSet.mapHomotopyCategory πG).map
            ((SSet.mapHomotopyCategory Φ).map (homMk ew)) =
          (SSet.mapHomotopyCategory (πg ≫ πt)).map (homMk ew) ≫
            eqToHom (congrArg HomotopyCategory.mk htx_proj.symm)
        rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk,
          SSet.mapHomotopyCategory_map_homMk]
        have hedge : ((ew.map Φ).map πG).edge = (ew.map (πg ≫ πt)).edge :=
          ConcreteCategory.congr_hom (congr_app hΦ_proj (op ⦋1⦌)) ew.edge
        rw [homMk_eq_of_edge_eq hedge]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hj_eq : eqToHom (congrArg HomotopyCategory.mk htx_proj.symm) ≫
          (SSet.mapHomotopyCategory πG).map i_slice.inv = homMk j_edge := by
        rw [← he_inv, SSet.mapHomotopyCategory_map_homMk]
        simpa only [eqToHom_refl, Category.comp_id] using
          (homMk_eq_of_edge_eq (e₁ := j_edge) (e₂ := e_inv.map πG) rfl).symm
      calc (SSet.mapHomotopyCategory (πg ≫ πt)).map w ≫ homMk pA'
          = (SSet.mapHomotopyCategory (πg ≫ πt)).map w ≫ (homMk j_edge ≫ homMk εA) :=
            congrArg (_ ≫ ·) hpA'_hom
        _ = ((SSet.mapHomotopyCategory (πg ≫ πt)).map w ≫ homMk j_edge) ≫ homMk εA :=
            (Category.assoc _ _ _).symm
        _ = ((SSet.mapHomotopyCategory (πg ≫ πt)).map w ≫
              (eqToHom (congrArg HomotopyCategory.mk htx_proj.symm) ≫
                (SSet.mapHomotopyCategory πG).map i_slice.inv)) ≫ homMk εA :=
            congrArg (fun k ↦ (_ ≫ k) ≫ _) hj_eq.symm
        _ = ((eqToHom hW_eq.symm ≫ (SSet.mapHomotopyCategory πG).map (EΦ.functor.map w)) ≫
              (SSet.mapHomotopyCategory πG).map i_slice.inv) ≫ homMk εA := by
            rw [← Category.assoc, hmap]
        _ = eqToHom hW_eq.symm ≫
              (((SSet.mapHomotopyCategory πG).map (EΦ.functor.map w) ≫
                (SSet.mapHomotopyCategory πG).map i_slice.inv) ≫ homMk εA) := by
            simp only [Category.assoc]
        _ = eqToHom hW_eq.symm ≫ (SSet.mapHomotopyCategory πG).map (EΦ.functor.map w ≫ i_slice.inv) ≫
              homMk εA :=
            congrArg (fun k ↦ eqToHom hW_eq.symm ≫ (k ≫ homMk εA))
              ((SSet.mapHomotopyCategory πG).map_comp (EΦ.functor.map w) i_slice.inv).symm
    rw [hRewrite (u * v), hRewrite u, hRewrite v]
    let α : EΦ.functor.obj W ⟶ (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk A_v) :=
      EΦ.functor.map u ≫ i_slice.inv
    let β : EΦ.functor.obj W ⟶ (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk A_v) :=
      EΦ.functor.map v ≫ i_slice.inv
    have hΦ_uv : EΦ.functor.map (u * v) ≫ i_slice.inv =
        (letI := G_rA_2; α * β) := by
      have hG1 : EΦ.functor.map (u * v) ≫ i_slice.inv =
          (letI : GrpObj ((SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk A_v)) := G_rA;
            α * β) := by
        let : GrpObj (EΦ.functor.obj (HomotopyCategory.mk t_g)) := G_tx
        have h1 : EΦ.functor.map (u * v) = EΦ.functor.map u * EΦ.functor.map v :=
          EΦ.functor.map_mul u v
        exact (congrArg (· ≫ i_slice.inv) h1).trans
          (grpObjOfIso_mul_hom i_slice.symm (EΦ.functor.map u) (EΦ.functor.map v))
      exact hG1.trans (congrArg
        (fun G : GrpObj ((SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk A_v)) ↦
          (letI := G; α * β)) hGr_eq)
    let := G_A_X
    have hLHS_core : (SSet.mapHomotopyCategory πG).map (EΦ.functor.map (u * v) ≫ i_slice.inv) ≫
        homMk εA =
        ((SSet.mapHomotopyCategory πG).map α ≫ homMk εA) *
        ((SSet.mapHomotopyCategory πG).map β ≫ homMk εA) :=
      (congrArg (fun k : EΦ.functor.obj W ⟶ (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk A_v) ↦
          (SSet.mapHomotopyCategory πG).map k ≫ homMk εA) hΦ_uv).trans
        (counit_mul_comp r ε α β)
    have hRHS : (eqToHom hW_eq.symm ≫ (SSet.mapHomotopyCategory πG).map α ≫ homMk εA) *
        (eqToHom hW_eq.symm ≫ (SSet.mapHomotopyCategory πG).map β ≫ homMk εA) =
        eqToHom hW_eq.symm ≫
          (((SSet.mapHomotopyCategory πG).map α ≫ homMk εA) *
          ((SSet.mapHomotopyCategory πG).map β ≫ homMk εA)) := by
      rw [Hom.mul_def, Hom.mul_def, ← comp_lift, Category.assoc]
    exact (congrArg (eqToHom hW_eq.symm ≫ ·) hLHS_core).trans hRHS.symm
  refine ⟨A_obj, ⟨{
    isGerbe := hg_gerbe
    q := q
    hq := hq
    hlim := hlim
    t_g := t_g
    τ := τ
    hτ := hτ
    pA := pA'
    uG := uG
    uA := uA
    sA := sA
    hsA := hsA
    hSqA := hSqA'
    hMul := hMul }⟩⟩

end BandAndDelooping


section Delooping

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
  [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  [(discreteObjectsInclusion X).Monoidal]
  {t : X _⦋0⦌} (ht : IsFinal X t)

set_option backward.isDefEq.respectTransparency false

omit [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  [(discreteObjectsInclusion X).Monoidal] in
/-- Helper: two `IsPullbackSquare`s over the same cospan have isomorphic apices in `hX`. -/
private theorem nonempty_iso_of_isPullbackSquares {a b c x y : X _⦋0⦌}
    {s₁ s₂ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X}
    (hs₁ : IsPullbackSquare s₁) (hs₂ : IsPullbackSquare s₂)
    {xa : Edge x a} {xb : Edge x b} {ya : Edge y a} {yb : Edge y b}
    {ac : Edge a c} {bc : Edge b c}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ ya yb ac bc) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :=
  (hs₁.isPullbackObject h₁).nonempty_iso (hs₂.isPullbackObject h₂)

set_option maxHeartbeats 600000 in
/-- Helper 1 for Piece 5.2: For any `(m + 3)`-Eilenberg–MacLane object `p : t' ⟶ E`, construct its
native band `A_p : CommGrp (Disc X)` and a `BandedRelativeGerbe hX ht m A_p E (overcategoryVertex (evaluatedEdge p))`. -/
private theorem exists_native_bandedRelativeGerbe_of_isEilenbergMacLaneObject (m : ℕ)
    (p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌) (hp : IsEilenbergMacLaneObject (m + 3) p) :
    ∃ A_p : CommGrp (discreteObjectsCategory X),
      Nonempty (BandedRelativeGerbe hX ht m A_p ((arrowEndpoint X 1).app (op ⦋0⦌) p)
        (overcategoryVertex (evaluatedEdge p))) := by
  let t' := (arrowEndpoint X 0).app (op ⦋0⦌) p
  let E := (arrowEndpoint X 1).app (op ⦋0⦌) p
  let ep : Edge t' E := evaluatedEdge p
  have ht' : IsFinal X t' := (isEilenbergMacLaneObject_iff.1 hp).1
  let YE := simplicialOvercategory (SSet.const E : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : YE.Quasicategory := quasicategory_simplicialOvercategory _
  let hYE : IsInfinityTopos.{u, u + 1} YE := isInfinityTopos_simplicialOvercategory hX E
  let g_p : YE _⦋0⦌ := overcategoryVertex ep
  have hgp_proj : (simplicialOvercategoryProjection (SSet.const E)).app (op ⦋0⦌) g_p = t' :=
    simplicialOvercategoryProjection_overcategoryVertex ep
  have hgp_gerbe : IsGerbe (m + 2) g_p := by
    have hEM_arr : IsEilenbergMacLaneObject ((m + 2) + 1) (arrowVertexOfEdge ep) := by
      have hp_eq : arrowVertexOfEdge ep = p := by
        apply arrowVertex_ext
        have h1 := BandedRelativeGerbe.local_arrowVertexEdge_arrowVertexOfEdge ep
        have h2 := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry p
        have h3 := arrowVertexEdge_edge_eq p
        exact h1.trans (h2.trans h3.symm)
      rwa [hp_eq]
    have hrel := GerbeCohomologyClassification.isRelativeNGerbe_of_isEilenbergMacLaneObject hX (m + 2) ep hEM_arr
    rw [LowDegreeNonabelianCohomologyDim.isGerbe_overcategoryVertex_iff hX ep]
    let ep' := Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm ep.edge))
    have hedge : ep'.edge = ep.edge := Equiv.apply_symm_apply SSet.yonedaEquiv ep.edge
    have hhom : AreHomotopic (SSet.yonedaEquiv.symm ep'.edge) (SSet.yonedaEquiv.symm ep.edge) := by
      rw [hedge]; exact AreHomotopic.refl _
    exact ⟨(isTruncatedMorphism_iff_of_areHomotopic hhom).1 hrel.2,
      (isNConnective_iff_of_areHomotopic hhom ((m + 2 : ℕ) : WithBot (WithTop ℕ))).1 hrel.1⟩
  let : (simplicialOvercategory (SSet.const g_p : (Δ[0] : SSet.{u + 1}) ⟶ YE)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have := (isInfinityTopos_simplicialOvercategory hYE g_p).hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory (simplicialOvercategory (SSet.const g_p :
      (Δ[0] : SSet.{u + 1}) ⟶ YE)).HomotopyCategory := .ofHasFiniteProducts
  have : BraidedCategory (simplicialOvercategory (SSet.const g_p :
      (Δ[0] : SSet.{u + 1}) ⟶ YE)).HomotopyCategory := .ofCartesianMonoidalCategory
  obtain ⟨q_p, hq_p, hlim_p⟩ := hYE.connectivityAmbient.exists_isLimitDiagram
    (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) (SSet.const g_p)
  obtain ⟨t_p, τ_p, hτ_p, -⟩ := hYE.exists_isLocalizationMorphism_overcategory (n := 0) (by omega)
    (cotensorEvaluation q_p hq_p (boundaryLastVertex (m + 1 + 1)))
  have ht_p_trunc : IsTruncatedObject 0 t_p :=
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ_p).1 hτ_p).1
  obtain ⟨G_p, hτ_p_mon, -⟩ := hYE.existsUnique_grpObj_sphereHomotopyGroup hq_p hlim_p hτ_p
  let := G_p
  have hComm_p : IsCommMonObj (HomotopyCategory.mk t_p) :=
    hYE.isCommMonObj_sphereHomotopyGroup hq_p hlim_p hτ_p hτ_p_mon
  -- Double slice projection `π : YE_{/g_p} ⟶ X` is a categorical equivalence since `π_E(g_p) = t'` is final!
  let πg := simplicialOvercategoryProjection (SSet.const g_p : (Δ[0] : SSet.{u + 1}) ⟶ YE)
  let πE := simplicialOvercategoryProjection (SSet.const E : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let π : simplicialOvercategory (SSet.const g_p : (Δ[0] : SSet.{u + 1}) ⟶ YE) ⟶ X := πg ≫ πE
  let G_v := πE.app (op ⦋0⦌) g_p
  have hG_final : IsFinal X G_v := by
    change IsFinal X (πE.app (op ⦋0⦌) g_p)
    rw [show πE.app (op ⦋0⦌) g_p = t' from hgp_proj]
    exact ht'
  let Φ := pointSliceMap πE g_p
  have hΦ_triv : trivialKanFibrations Φ :=
    (isRightFibration_simplicialOvercategoryProjection _).trivialKanFibrations_pointSliceMap g_p
  have hπG_triv : trivialKanFibrations (simplicialOvercategoryProjection (SSet.const G_v :
      (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection G_v).1 hG_final
  have hπ_eq_comp : π = Φ ≫ simplicialOvercategoryProjection (SSet.const G_v :
      (Δ[0] : SSet.{u + 1}) ⟶ X) := (pointSliceMap_projection πE g_p).symm
  have hπ_triv : trivialKanFibrations π := by
    rw [hπ_eq_comp]
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hΦ_triv hπG_triv ⊢
    exact MorphismProperty.comp_mem _ _ _ hΦ_triv hπG_triv
  have hπ_cat : SimplicialMap.IsCategoricalEquivalence π :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences π).2
      (categoricalEquivalence_of_rlp_monomorphisms (by rwa [← trivialKanFibrations_eq_rlp_monomorphisms]))
  have : (SSet.mapHomotopyCategory π).IsEquivalence := hπ_cat.isEquivalence_mapHomotopyCategory
  let Eπ := (SSet.mapHomotopyCategory π).asEquivalence
  have : PreservesFiniteProducts Eπ.functor := inferInstance
  let : Eπ.functor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts Eπ.functor
  let A_v : X _⦋0⦌ := π.app (op ⦋0⦌) t_p
  have hA_trunc : IsTruncatedObject 0 A_v :=
    (isTruncatedObject_iff_of_categoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences π).1 hπ_cat) t_p).2
      ht_p_trunc
  let G_Av : GrpObj (HomotopyCategory.mk A_v) := Eπ.functor.grpObjObj (G := HomotopyCategory.mk t_p)
  let : GrpObj (HomotopyCategory.mk A_v) := G_Av
  have : BraidedCategory X.HomotopyCategory := .ofCartesianMonoidalCategory
  have hComm_Av : IsCommMonObj (HomotopyCategory.mk A_v) := by
    rw [isCommMonObj_iff_isMulCommutative]
    intro W
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    obtain ⟨a', ha'⟩ := Eπ.functor.map_surjective (X := Eπ.inverse.obj W)
      (Y := HomotopyCategory.mk t_p) (Eπ.counit.app W ≫ a)
    obtain ⟨b', hb'⟩ := Eπ.functor.map_surjective (X := Eπ.inverse.obj W)
      (Y := HomotopyCategory.mk t_p) (Eπ.counit.app W ≫ b)
    have hmul_c : (Eπ.counit.app W ≫ a) * (Eπ.counit.app W ≫ b) = Eπ.counit.app W ≫ (a * b) := by
      rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]
    have hmul_c' : (Eπ.counit.app W ≫ b) * (Eπ.counit.app W ≫ a) = Eπ.counit.app W ≫ (b * a) := by
      rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]
    apply (cancel_epi (Eπ.counit.app W)).1
    rw [← hmul_c, ← hmul_c', ← ha', ← hb', ← Eπ.functor.map_mul, ← Eπ.functor.map_mul]
    congr 1
    exact ((isCommMonObj_iff_isMulCommutative (HomotopyCategory.mk t_p)).1 hComm_p _).1.1 a' b'
  -- Lift `G_Av` to `A_p : CommGrp (Disc X)` and verify `commGrpUnderlyingGrpObj A_p = G_Av`.
  let A_disc : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌ :=
    ⟨A_v, (mem_fullSubcategory_obj_zero _ _).2 hA_trunc⟩
  obtain ⟨G_Ap, hG_Ap_mul, -⟩ := existsUnique_grpObj_discreteObjectsCategory A_disc
  let := G_Ap
  let : IsCommMonObj (HomotopyCategory.mk A_disc.val) := hComm_Av
  have hComm_Ap : IsCommMonObj (HomotopyCategory.mk A_disc : discreteObjectsCategory X) :=
    isCommMonObj_discreteObjectsCategory A_disc (fun f g ↦ hG_Ap_mul f g)
  let A_p : CommGrp (discreteObjectsCategory X) :=
    { X := HomotopyCategory.mk A_disc
      grp := G_Ap
      comm := hComm_Ap }
  have hG_eq : commGrpUnderlyingGrpObj A_p = G_Av := by
    refine GrpObj.ext _ _ (MonObj.ext _ _ ?_)
    let i_prod := Functor.Monoidal.μIso (discreteObjectsInclusion X)
      (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)
    apply (cancel_epi i_prod.inv).1
    have hfst : i_prod.inv ≫ fst ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc))
          ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc)) =
        (discreteObjectsInclusion X).map (fst (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)) := by
      rw [Iso.inv_comp_eq]
      exact (Functor.Monoidal.μ_fst (discreteObjectsInclusion X)
        (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)).symm
    have hsnd : i_prod.inv ≫ snd ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc))
          ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc)) =
        (discreteObjectsInclusion X).map (snd (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)) := by
      rw [Iso.inv_comp_eq]
      exact (Functor.Monoidal.μ_snd (discreteObjectsInclusion X)
        (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)).symm
    have hL : i_prod.inv ≫ @MonObj.mul _ _ _ _ (commGrpUnderlyingGrpObj A_p).toMonObj =
        (discreteObjectsInclusion X).map
          (fst (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc) *
            snd (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)) := by
      let : MonObj ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc)) :=
        (discreteObjectsInclusion X).monObjObj (HomotopyCategory.mk A_disc)
      rw [(discreteObjectsInclusion X).map_mul, Hom.mul_def]
      refine (congrArg₂ (· ≫ ·) ?_ ?_).symm
      · apply CartesianMonoidalCategory.hom_ext
        · exact (lift_fst _ _).trans hfst.symm
        · exact (lift_snd _ _).trans hsnd.symm
      · change Functor.LaxMonoidal.μ (discreteObjectsInclusion X)
            (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc) ≫
            (discreteObjectsInclusion X).map (@MonObj.mul _ _ _ _ G_Ap.toMonObj) =
          (𝟙 _ ⊗ₘ 𝟙 _) ≫
            (Functor.LaxMonoidal.μ (discreteObjectsInclusion X)
              (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc) ≫
              (discreteObjectsInclusion X).map (@MonObj.mul _ _ _ _ G_Ap.toMonObj)) ≫
            𝟙 _
        simp
    have hR : i_prod.inv ≫ @MonObj.mul _ _ _ _ G_Av.toMonObj =
        (discreteObjectsInclusion X).map
          (fst (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc) *
            snd (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)) := by
      let : MonObj ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc)) := G_Av.toMonObj
      have hdm := hG_Ap_mul (fst (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc))
        (snd (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc))
      change (discreteObjectsInclusion X).map _ =
        (discreteObjectsInclusion X).map (fst (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)) *
          (discreteObjectsInclusion X).map (snd (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)) at hdm
      rw [hdm, Hom.mul_def]
      calc i_prod.inv ≫ @MonObj.mul _ _ _ _ G_Av.toMonObj
          = (i_prod.inv ≫ 𝟙 _) ≫ @MonObj.mul _ _ _ _ G_Av.toMonObj := by rw [Category.comp_id]
        _ = (i_prod.inv ≫ lift (fst ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc))
              ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc)))
            (snd ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc))
              ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc)))) ≫
              @MonObj.mul _ _ _ _ G_Av.toMonObj := by
            rw [lift_fst_snd]
        _ = lift (i_prod.inv ≫ fst ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc))
              ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc)))
            (i_prod.inv ≫ snd ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc))
              ((discreteObjectsInclusion X).obj (HomotopyCategory.mk A_disc))) ≫
              @MonObj.mul _ _ _ _ G_Av.toMonObj := by
            rw [comp_lift]
        _ = lift ((discreteObjectsInclusion X).map (fst (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc)))
              ((discreteObjectsInclusion X).map (snd (HomotopyCategory.mk A_disc) (HomotopyCategory.mk A_disc))) ≫
              @MonObj.mul _ _ _ _ G_Av.toMonObj := by
            rw [hfst, hsnd]
    exact hL.trans hR.symm
  -- Build the trivial pullback square `sA` (both `pA = Edge.id A_v` and `uG : G_v ⟶ t` are isos!).
  obtain ⟨uG⟩ := exists_edge_of_isFinal ht G_v
  obtain ⟨uA⟩ := exists_edge_of_isFinal ht A_v
  have huG_iso : IsIso (homMk uG) := by
    have hT1 := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hG_final)).isTerminal_homotopyCategory.some
    have hT2 := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory.some
    have hEq : homMk uG = (hT1.uniqueUpToIso hT2).hom := hT2.hom_ext _ _
    rw [hEq]; infer_instance
  let pA : Edge (πE.app (op ⦋0⦌) (πg.app (op ⦋0⦌) t_p)) A_v := (Edge.id A_v).ofEq rfl rfl
  have hpA_id : homMk pA = 𝟙 (HomotopyCategory.mk A_v) := HomotopyCategory.homMk_id A_v
  have hcomm_sA : homMk ((overVertexEdgeStruct g_p t_p).map πE) ≫ homMk uG =
      homMk pA ≫ homMk uA := by
    have hT := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory.some
    exact hT.hom_ext _ _
  obtain ⟨sA, hSqA⟩ := SliceClassification.exists_square_of_comp_eq
    ((overVertexEdgeStruct g_p t_p).map πE) pA uG uA hcomm_sA
  have hsA : IsPullbackSquare sA := by
    refine UniversalToposSheafMorphisms.isPullbackSquare_of_isIso_vertical sA ?_ ?_
    · change UniversalToposSheafMorphisms.IsEquivalenceEdge
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sA)
      rw [← hSqA.top]
      exact BandedRelativeGerbe.isEquivalenceEdge_of_isIso pA
        (by rw [hpA_id]; exact inferInstanceAs (IsIso (𝟙 (HomotopyCategory.mk A_v))))
    · change UniversalToposSheafMorphisms.IsEquivalenceEdge
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sA)
      rw [← hSqA.bottom]
      exact BandedRelativeGerbe.isEquivalenceEdge_of_isIso uG huG_iso
  refine ⟨A_p, ⟨{
    isGerbe := hgp_gerbe
    q := q_p
    hq := hq_p
    hlim := hlim_p
    t_g := t_p
    τ := τ_p
    hτ := hτ_p
    pA := pA
    uG := uG
    uA := uA
    sA := sA
    hsA := hsA
    hSqA := hSqA
    hMul := ?_ }⟩⟩
  dsimp only
  intro W a b
  let := sphereEvaluationGrpObj hq_p hlim_p
  let fπ (u : W ⟶ HomotopyCategory.mk t_p) : Eπ.functor.obj W ⟶ HomotopyCategory.mk A_v :=
    Eπ.functor.map u
  have hcomp_pA (u : W ⟶ HomotopyCategory.mk t_p) :
      (SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const (overcategoryVertex (evaluatedEdge p))) ≫
          simplicialOvercategoryProjection (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p)))).map u ≫
        homMk pA = fπ u := by
    have h1 : homMk pA = 𝟙 (HomotopyCategory.mk A_v) := HomotopyCategory.homMk_id A_v
    exact (congrArg (fun f : HomotopyCategory.mk A_v ⟶ HomotopyCategory.mk A_v ↦
      fπ u ≫ f) h1).trans (Category.comp_id _)
  have hτ_ab : (a * b) ≫ homMk τ_p = (a ≫ homMk τ_p) * (b ≫ homMk τ_p) := by
    rw [Hom.mul_def, Hom.mul_def, Category.assoc, hτ_p_mon.mul_hom, lift_map_assoc]
  rw [hτ_ab, hcomp_pA, hcomp_pA, hcomp_pA]
  have hmap : fπ ((a ≫ homMk τ_p) * (b ≫ homMk τ_p)) =
      (letI := G_Av; fπ (a ≫ homMk τ_p) * fπ (b ≫ homMk τ_p)) :=
    Eπ.functor.map_mul (a ≫ homMk τ_p) (b ≫ homMk τ_p)
  exact hmap.trans (congrArg (fun G : GrpObj (HomotopyCategory.mk A_v) ↦
    (letI := G; fπ (a ≫ homMk τ_p) * fπ (b ≫ homMk τ_p))) hG_eq.symm)

/-- Helper: naturality of `P.edge` for arbitrary morphisms in the homotopy category. -/
private theorem slicePullback_homMk_edge_naturality {C : SSet.{u}} [C.Quasicategory]
    {s L : C _⦋0⦌} {e : Edge s L}
    (P : SlicePullback (SSet.const s) (SSet.const L) (SSet.yonedaEquiv.symm e.edge))
    {a b : (simplicialOvercategory (SSet.const L : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
    P.fibreFunctor.map f ≫ homMk (P.edge b) =
      homMk (P.edge a) ≫ (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const L))).map f := by
  let : (simplicialOvercategory (SSet.const L : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨σ, rfl⟩ := SliceClassification.exists_homMk_eq f
  exact (P.homMk_edge_naturality σ).symm

/-- Helper: if `ψ : π_L(t₁) ⟶ A_v` makes `u ↦ π_L(u) ≫ ψ` multiplicative from `G₁` to `G_A`,
then `P.edge t₁ ≫ ψ : P.fibreFunctor(t₁) ⟶ A_v` is a monoid homomorphism. -/
private theorem isMonHom_slicePullback_edge_comp {X : SSet.{u + 1}} [X.Quasicategory]
    [CartesianMonoidalCategory X.HomotopyCategory]
    {s L : X _⦋0⦌} {e : Edge s L}
    (P : SlicePullback (SSet.const s) (SSet.const L) (SSet.yonedaEquiv.symm e.edge))
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const L : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [P.fibreFunctor.Monoidal]
    {t₁ : (simplicialOvercategory (SSet.const L : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    [GrpObj (HomotopyCategory.mk t₁)]
    {A_v : X _⦋0⦌} [GrpObj (HomotopyCategory.mk A_v)]
    (ψ : HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const L)).app (op ⦋0⦌) t₁) ⟶
      HomotopyCategory.mk A_v)
    (hψ : ∀ (W : (simplicialOvercategory (SSet.const L : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory)
      (a b : W ⟶ HomotopyCategory.mk t₁),
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const L))).map (a * b) ≫ ψ =
        ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const L))).map a ≫ ψ) *
        ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const L))).map b ≫ ψ)) :
    letI : MonObj (P.fibreFunctor.obj (HomotopyCategory.mk t₁)) :=
      P.fibreFunctor.monObjObj (HomotopyCategory.mk t₁)
    IsMonHom (M := P.fibreFunctor.obj (HomotopyCategory.mk t₁)) (N := HomotopyCategory.mk A_v)
      (homMk (P.edge t₁) ≫ ψ) := by
  let : (simplicialOvercategory (SSet.const L : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : GrpObj (P.fibreFunctor.obj (HomotopyCategory.mk t₁)) :=
    P.fibreFunctor.grpObjObj (G := HomotopyCategory.mk t₁)
  let φ : P.fibreFunctor.obj (HomotopyCategory.mk t₁) ⟶ HomotopyCategory.mk A_v :=
    homMk (P.edge t₁) ≫ ψ
  have hmul : (φ ⊗ₘ φ) ≫ μ[HomotopyCategory.mk A_v] =
      μ[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] ≫ φ := by
    let i := Functor.Monoidal.μIso P.fibreFunctor (HomotopyCategory.mk t₁) (HomotopyCategory.mk t₁)
    apply (cancel_epi i.inv).1
    let W := HomotopyCategory.mk t₁ ⊗ HomotopyCategory.mk t₁
    let w₀ := HomotopyCategory.objEquiv W
    have hW : W = HomotopyCategory.mk w₀ := (HomotopyCategory.objEquiv.symm_apply_apply W).symm
    let a : HomotopyCategory.mk w₀ ⟶ HomotopyCategory.mk t₁ :=
      eqToHom hW.symm ≫ fst (HomotopyCategory.mk t₁) (HomotopyCategory.mk t₁)
    let b : HomotopyCategory.mk w₀ ⟶ HomotopyCategory.mk t₁ :=
      eqToHom hW.symm ≫ snd (HomotopyCategory.mk t₁) (HomotopyCategory.mk t₁)
    have hab : a * b = eqToHom hW.symm ≫ μ[HomotopyCategory.mk t₁] := by
      rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
    have hnat (f : HomotopyCategory.mk w₀ ⟶ HomotopyCategory.mk t₁) :
        P.fibreFunctor.map f ≫ φ =
          homMk (P.edge w₀) ≫
            (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const L))).map f ≫ ψ := by
      dsimp only [φ]
      rw [← Category.assoc, slicePullback_homMk_edge_naturality P f, Category.assoc]
    have hfst_i : i.inv ≫ fst _ _ = P.fibreFunctor.map (fst (HomotopyCategory.mk t₁) (HomotopyCategory.mk t₁)) := by
      rw [Iso.inv_comp_eq]; exact (Functor.Monoidal.μ_fst P.fibreFunctor _ _).symm
    have hsnd_i : i.inv ≫ snd _ _ = P.fibreFunctor.map (snd (HomotopyCategory.mk t₁) (HomotopyCategory.mk t₁)) := by
      rw [Iso.inv_comp_eq]; exact (Functor.Monoidal.μ_snd P.fibreFunctor _ _).symm
    have hRHS : i.inv ≫ μ[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] ≫ φ =
        P.fibreFunctor.map (eqToHom hW) ≫ ((P.fibreFunctor.map a ≫ φ) * (P.fibreFunctor.map b ≫ φ)) := by
      have h1 : i.inv ≫ μ[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] =
          P.fibreFunctor.map μ[HomotopyCategory.mk t₁] := by
        change i.inv ≫ i.hom ≫ P.fibreFunctor.map μ[HomotopyCategory.mk t₁] = _
        rw [Iso.inv_hom_id_assoc]
      rw [← Category.assoc, h1]
      have h2 : P.fibreFunctor.map μ[HomotopyCategory.mk t₁] =
          P.fibreFunctor.map (eqToHom hW) ≫ P.fibreFunctor.map (a * b) := by
        rw [hab, ← P.fibreFunctor.map_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [h2, Category.assoc, hnat (a * b), hψ (HomotopyCategory.mk w₀) a b]
      congr 1
      rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift, hnat a, hnat b]
    have hLHS : i.inv ≫ (φ ⊗ₘ φ) ≫ μ[HomotopyCategory.mk A_v] =
        P.fibreFunctor.map (eqToHom hW) ≫ ((P.fibreFunctor.map a ≫ φ) * (P.fibreFunctor.map b ≫ φ)) := by
      rw [Hom.mul_def, ← Category.assoc (P.fibreFunctor.map (eqToHom hW)), comp_lift]
      have ha' : P.fibreFunctor.map (eqToHom hW) ≫ P.fibreFunctor.map a = i.inv ≫ fst _ _ := by
        rw [← P.fibreFunctor.map_comp]; dsimp only [a]
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hfst_i]
      have hb' : P.fibreFunctor.map (eqToHom hW) ≫ P.fibreFunctor.map b = i.inv ≫ snd _ _ := by
        rw [← P.fibreFunctor.map_comp]; dsimp only [b]
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hsnd_i]
      rw [← Category.assoc (P.fibreFunctor.map (eqToHom hW)) (P.fibreFunctor.map a), ha',
        ← Category.assoc (P.fibreFunctor.map (eqToHom hW)) (P.fibreFunctor.map b), hb',
        Category.assoc, Category.assoc, ← comp_lift, Category.assoc i.inv (lift _ _)]
      refine congrArg (i.inv ≫ ·) (congrArg (· ≫ μ[HomotopyCategory.mk A_v]) ?_)
      apply CartesianMonoidalCategory.hom_ext
      · simp [tensorHom_fst]
      · simp [tensorHom_snd]
    exact hLHS.trans hRHS.symm
  refine ⟨?_, hmul.symm⟩
  have h1_M : (1 : 𝟙_ _ ⟶ P.fibreFunctor.obj (HomotopyCategory.mk t₁)) =
      η[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] := by
    rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  have h1_N : (1 : 𝟙_ _ ⟶ HomotopyCategory.mk A_v) = η[HomotopyCategory.mk A_v] := by
    rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  have h1 : (η[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] ≫ φ) *
      (η[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] ≫ φ) =
      η[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] ≫ φ := by
    rw [Hom.mul_def]
    calc lift (η[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] ≫ φ)
            (η[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] ≫ φ) ≫ μ[HomotopyCategory.mk A_v]
        = (lift η[P.fibreFunctor.obj (HomotopyCategory.mk t₁)]
            η[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] ≫ (φ ⊗ₘ φ)) ≫ μ[HomotopyCategory.mk A_v] := by
          rw [lift_map]
      _ = lift η[P.fibreFunctor.obj (HomotopyCategory.mk t₁)]
            η[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] ≫
            μ[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] ≫ φ := by
          rw [Category.assoc, hmul]
      _ = (η[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] *
            η[P.fibreFunctor.obj (HomotopyCategory.mk t₁)]) ≫ φ := by
          rw [← Category.assoc, Hom.mul_def]
      _ = η[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] ≫ φ := by
          rw [← h1_M, one_mul]
  have h2 : η[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] ≫ φ =
      (1 : 𝟙_ _ ⟶ HomotopyCategory.mk A_v) :=
    mul_left_cancel (h1.trans (mul_one _).symm)
  exact h2.trans h1_N

set_option maxHeartbeats 600000 in
/-- Helper: transport `IsMonHom (homMk τ)` along `pointSliceMap F x` when `pointSliceMap F x` is a
categorical equivalence, keeping `CartesianMonoidalCategory` opaque to avoid `whnf` blowup. -/
private theorem isMonHom_pointSliceMap_tau {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) {x : C _⦋0⦌} {n : ℕ}
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 2] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    (hq' : simplicialJoinInr _ _ ≫ q ≫ F = SSet.const (F.app (op ⦋0⦌) x))
    (hlim' : IsLimitDiagram (q ≫ F))
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D)).HomotopyCategory]
    (hΦ : (SSet.mapHomotopyCategory (pointSliceMap F x)).IsEquivalence)
    [(SSet.mapHomotopyCategory (pointSliceMap F x)).Monoidal]
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1))) t)
    [GrpObj (HomotopyCategory.mk t)]
    (hτ_mon : letI := sphereEvaluationGrpObj hq hlim; IsMonHom (homMk τ)) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI := sphereEvaluationGrpObj hq' hlim'
    letI : GrpObj (HomotopyCategory.mk ((pointSliceMap F x).app (op ⦋0⦌) t)) :=
      (SSet.mapHomotopyCategory (pointSliceMap F x)).grpObjObj (G := HomotopyCategory.mk t)
    IsMonHom (homMk ((τ.map (pointSliceMap F x)).ofEq
      (pointSliceMap_cotensorEvaluation F hq hq' (boundaryLastVertex (n + 1))) rfl)) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let EΦ := (SSet.mapHomotopyCategory (pointSliceMap F x)).asEquivalence
  let τ₁ := (τ.map (pointSliceMap F x)).ofEq
    (pointSliceMap_cotensorEvaluation F hq hq' (boundaryLastVertex (n + 1))) rfl
  let ε : HomotopyCategory.mk ((pointSliceMap F x).app (op ⦋0⦌)
      (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) ≅
      HomotopyCategory.mk (cotensorEvaluation (q ≫ F) hq' (boundaryLastVertex (n + 1))) :=
    eqToIso (congrArg HomotopyCategory.mk
      (pointSliceMap_cotensorEvaluation F hq hq' (boundaryLastVertex (n + 1))))
  have hτ₁_eq : ε.hom ≫ homMk τ₁ = EΦ.functor.map (homMk τ) := by
    have h1 : homMk τ₁ = ε.inv ≫ EΦ.functor.map (homMk τ) := by
      have h2 := homMk_eq_of_edge_eq (e₁ := τ₁) (e₂ := τ.map (pointSliceMap F x)) rfl
      rw [eqToHom_refl, Category.comp_id] at h2
      exact h2
    rw [h1, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  let := sphereEvaluationGrpObj hq' hlim'
  let : GrpObj (HomotopyCategory.mk ((pointSliceMap F x).app (op ⦋0⦌) t)) :=
    (SSet.mapHomotopyCategory (pointSliceMap F x)).grpObjObj (G := HomotopyCategory.mk t)
  have hmul : ∀ (W : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D)).HomotopyCategory)
      (a b : W ⟶ HomotopyCategory.mk (cotensorEvaluation (q ≫ F) hq' (boundaryLastVertex (n + 1)))),
      (a * b) ≫ homMk τ₁ = (a ≫ homMk τ₁) * (b ≫ homMk τ₁) := by
    intro W a b
    obtain ⟨a', ha'⟩ := EΦ.functor.map_surjective (X := EΦ.inverse.obj W)
      (Y := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))))
      (EΦ.counit.app W ≫ a ≫ ε.inv)
    obtain ⟨b', hb'⟩ := EΦ.functor.map_surjective (X := EΦ.inverse.obj W)
      (Y := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))))
      (EΦ.counit.app W ≫ b ≫ ε.inv)
    have ha_eq : EΦ.counit.app W ≫ a = EΦ.functor.map a' ≫ ε.hom := by
      rw [ha', Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hb_eq : EΦ.counit.app W ≫ b = EΦ.functor.map b' ≫ ε.hom := by
      rw [hb', Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply (cancel_epi (EΦ.counit.app W)).1
    have hL : EΦ.counit.app W ≫ (a * b) ≫ homMk τ₁ =
        ((EΦ.counit.app W ≫ a) * (EΦ.counit.app W ≫ b)) ≫ homMk τ₁ := by
      rw [← Category.assoc]; congr 1
      rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]
    have hR : EΦ.counit.app W ≫ ((a ≫ homMk τ₁) * (b ≫ homMk τ₁)) =
        ((EΦ.counit.app W ≫ a) ≫ homMk τ₁) * ((EΦ.counit.app W ≫ b) ≫ homMk τ₁) := by
      rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift, Category.assoc, Category.assoc]
    rw [hL, hR, ha_eq, hb_eq]
    let := sphereEvaluationGrpObj hq hlim
    have hmc : EΦ.functor.map (a' * b') ≫ ε.hom =
        (EΦ.functor.map a' ≫ ε.hom) * (EΦ.functor.map b' ≫ ε.hom) :=
      map_mul_cotensorEvaluation F hq hlim hq' hlim' a' b'
    rw [← hmc, Category.assoc, hτ₁_eq, ← EΦ.functor.map_comp]
    have hτ_ab : (a' * b') ≫ homMk τ = (a' ≫ homMk τ) * (b' ≫ homMk τ) := by
      rw [Hom.mul_def, Hom.mul_def, Category.assoc, hτ_mon.mul_hom, lift_map_assoc]
    let u₁ : EΦ.functor.obj (EΦ.inverse.obj W) ⟶
        HomotopyCategory.mk ((pointSliceMap F x).app (op ⦋0⦌) t) :=
      EΦ.functor.map (a' ≫ homMk τ)
    let v₁ : EΦ.functor.obj (EΦ.inverse.obj W) ⟶
        HomotopyCategory.mk ((pointSliceMap F x).app (op ⦋0⦌) t) :=
      EΦ.functor.map (b' ≫ homMk τ)
    have hmap_mul : (EΦ.functor.map ((a' ≫ homMk τ) * (b' ≫ homMk τ)) :
          EΦ.functor.obj (EΦ.inverse.obj W) ⟶
          HomotopyCategory.mk ((pointSliceMap F x).app (op ⦋0⦌) t)) = u₁ * v₁ := by
      let M := SSet.mapHomotopyCategory (pointSliceMap F x)
      rw [Hom.mul_def, Hom.mul_def]
      change M.map (lift (a' ≫ homMk τ) (b' ≫ homMk τ) ≫ μ[HomotopyCategory.mk t]) =
        lift (M.map (a' ≫ homMk τ)) (M.map (b' ≫ homMk τ)) ≫
          Functor.LaxMonoidal.μ M (HomotopyCategory.mk t) (HomotopyCategory.mk t) ≫
          M.map μ[HomotopyCategory.mk t]
      rw [M.map_comp, ← Category.assoc]
      congr 1
      apply (cancel_mono (Functor.OplaxMonoidal.δ M (HomotopyCategory.mk t) (HomotopyCategory.mk t))).1
      rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Functor.OplaxMonoidal.δ_fst, ← M.map_comp, lift_fst, lift_fst]
      · rw [Category.assoc, Functor.OplaxMonoidal.δ_snd, ← M.map_comp, lift_snd, lift_snd]
    rw [hτ_ab, hmap_mul]
    dsimp only [u₁, v₁]
    rw [EΦ.functor.map_comp, EΦ.functor.map_comp, ← hτ₁_eq, Category.assoc, Category.assoc]
  have hmul_hom : (homMk τ₁ ⊗ₘ homMk τ₁) ≫ μ[HomotopyCategory.mk ((pointSliceMap F x).app (op ⦋0⦌) t)] =
      μ[HomotopyCategory.mk (cotensorEvaluation (q ≫ F) hq' (boundaryLastVertex (n + 1)))] ≫
        homMk τ₁ := by
    have h := hmul (_ ⊗ _) (fst _ _) (snd _ _)
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp, Hom.mul_def, ← lift_map, lift_fst_snd,
      Category.id_comp] at h
    exact h.symm
  refine ⟨?_, hmul_hom.symm⟩
  have h1 := hmul (𝟙_ _) (1 : 𝟙_ _ ⟶ _) 1
  rw [one_mul] at h1
  have h1_L : (1 : 𝟙_ _ ⟶ HomotopyCategory.mk (cotensorEvaluation (q ≫ F) hq' (boundaryLastVertex (n + 1)))) =
      η[HomotopyCategory.mk (cotensorEvaluation (q ≫ F) hq' (boundaryLastVertex (n + 1)))] := by
    rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  have h1_R : (1 : 𝟙_ _ ⟶ HomotopyCategory.mk ((pointSliceMap F x).app (op ⦋0⦌) t)) =
      η[HomotopyCategory.mk ((pointSliceMap F x).app (op ⦋0⦌) t)] := by
    rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  have h2 : (1 : 𝟙_ _ ⟶ _) ≫ homMk τ₁ =
      (1 : 𝟙_ _ ⟶ HomotopyCategory.mk ((pointSliceMap F x).app (op ⦋0⦌) t)) :=
    mul_left_cancel (h1.symm.trans (mul_one _).symm)
  rw [h1_L, h1_R] at h2
  exact h2

set_option maxHeartbeats 600000 in
/-- Helper: transport projection-multiplicativity along `Φ_loop = pointSliceMap πt' g_loop`,
keeping `CartesianMonoidalCategory` opaque to avoid `whnf` timeouts. -/
private theorem proj_mul_of_pointSliceMap {X : SSet.{u + 1}} [X.Quasicategory]
    [CartesianMonoidalCategory X.HomotopyCategory]
    {t' : X _⦋0⦌}
    {g_loop : (simplicialOvercategory (SSet.const t' : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const g_loop :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const t' : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory]
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
      ((simplicialOvercategoryProjection (SSet.const t')).app (op ⦋0⦌) g_loop) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    (hΦ : (SSet.mapHomotopyCategory (pointSliceMap (simplicialOvercategoryProjection (SSet.const t')) g_loop)).IsEquivalence)
    [(SSet.mapHomotopyCategory (pointSliceMap (simplicialOvercategoryProjection (SSet.const t')) g_loop)).Monoidal]
    {t_g : (simplicialOvercategory (SSet.const g_loop :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const t' : (Δ[0] : SSet.{u + 1}) ⟶ X))) _⦋0⦌}
    [GrpObj (HomotopyCategory.mk t_g)]
    {A_v : X _⦋0⦌} [GrpObj (HomotopyCategory.mk A_v)]
    (pA : Edge ((simplicialOvercategoryProjection (SSet.const t')).app (op ⦋0⦌)
      ((simplicialOvercategoryProjection (SSet.const g_loop)).app (op ⦋0⦌) t_g)) A_v)
    (hB_mul : ∀ (W : (simplicialOvercategory (SSet.const g_loop :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const t' : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory)
      (a b : W ⟶ HomotopyCategory.mk t_g),
      (SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const g_loop) ≫
          simplicialOvercategoryProjection (SSet.const t'))).map (a * b) ≫ homMk pA =
        ((SSet.mapHomotopyCategory
          (simplicialOvercategoryProjection (SSet.const g_loop) ≫
            simplicialOvercategoryProjection (SSet.const t'))).map a ≫ homMk pA) *
        ((SSet.mapHomotopyCategory
          (simplicialOvercategoryProjection (SSet.const g_loop) ≫
            simplicialOvercategoryProjection (SSet.const t'))).map b ≫ homMk pA)) :
    let πt' := simplicialOvercategoryProjection (SSet.const t' : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let L₁ := πt'.app (op ⦋0⦌) g_loop
    let πL₁ := simplicialOvercategoryProjection (SSet.const L₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let Φ_loop := pointSliceMap πt' g_loop
    let t₁ := Φ_loop.app (op ⦋0⦌) t_g
    have ht₁_proj : πL₁.app (op ⦋0⦌) t₁ =
        πt'.app (op ⦋0⦌) ((simplicialOvercategoryProjection (SSet.const g_loop)).app (op ⦋0⦌) t_g) :=
      ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection πt' g_loop) (op ⦋0⦌)) t_g
    let pA_L₁ : Edge (πL₁.app (op ⦋0⦌) t₁) A_v := pA.ofEq ht₁_proj.symm rfl
    letI : (simplicialOvercategory (SSet.const L₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : GrpObj (HomotopyCategory.mk t₁) :=
      (SSet.mapHomotopyCategory Φ_loop).grpObjObj (G := HomotopyCategory.mk t_g)
    ∀ (W : (simplicialOvercategory (SSet.const L₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory)
      (a b : W ⟶ HomotopyCategory.mk t₁),
      (SSet.mapHomotopyCategory πL₁).map (a * b) ≫ homMk pA_L₁ =
        ((SSet.mapHomotopyCategory πL₁).map a ≫ homMk pA_L₁) *
        ((SSet.mapHomotopyCategory πL₁).map b ≫ homMk pA_L₁) := by
  intro πt' L₁ πL₁ Φ_loop t₁ ht₁_proj pA_L₁ W a b
  let : (simplicialOvercategory (SSet.const t' : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const g_loop : (Δ[0] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const t' : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const L₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : GrpObj (HomotopyCategory.mk t₁) :=
    (SSet.mapHomotopyCategory Φ_loop).grpObjObj (G := HomotopyCategory.mk t_g)
  let EΦ := (SSet.mapHomotopyCategory Φ_loop).asEquivalence
  let πg_loop := simplicialOvercategoryProjection (SSet.const g_loop :
    (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const t' : (Δ[0] : SSet.{u + 1}) ⟶ X))
  have hΦ_proj : Φ_loop ≫ πL₁ = πg_loop ≫ πt' := pointSliceMap_projection πt' g_loop
  obtain ⟨a', ha'⟩ := EΦ.functor.map_surjective (X := EΦ.inverse.obj W)
    (Y := HomotopyCategory.mk t_g) (EΦ.counit.app W ≫ a)
  obtain ⟨b', hb'⟩ := EΦ.functor.map_surjective (X := EΦ.inverse.obj W)
    (Y := HomotopyCategory.mk t_g) (EΦ.counit.app W ≫ b)
  apply (cancel_epi ((SSet.mapHomotopyCategory πL₁).map (EΦ.counit.app W))).1
  let u₁ : EΦ.functor.obj (EΦ.inverse.obj W) ⟶ HomotopyCategory.mk t₁ := EΦ.functor.map a'
  let v₁ : EΦ.functor.obj (EΦ.inverse.obj W) ⟶ HomotopyCategory.mk t₁ := EΦ.functor.map b'
  have hmap_mul : (EΦ.functor.map (a' * b') : EΦ.functor.obj (EΦ.inverse.obj W) ⟶ HomotopyCategory.mk t₁) =
      u₁ * v₁ := by
    let M := SSet.mapHomotopyCategory Φ_loop
    rw [Hom.mul_def, Hom.mul_def]
    change M.map (lift a' b' ≫ μ[HomotopyCategory.mk t_g]) =
      lift (M.map a') (M.map b') ≫
        Functor.LaxMonoidal.μ M (HomotopyCategory.mk t_g) (HomotopyCategory.mk t_g) ≫
        M.map μ[HomotopyCategory.mk t_g]
    rw [M.map_comp, ← Category.assoc]
    congr 1
    apply (cancel_mono (Functor.OplaxMonoidal.δ M (HomotopyCategory.mk t_g) (HomotopyCategory.mk t_g))).1
    rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Functor.OplaxMonoidal.δ_fst, ← M.map_comp, lift_fst, lift_fst]
    · rw [Category.assoc, Functor.OplaxMonoidal.δ_snd, ← M.map_comp, lift_snd, lift_snd]
  have hL : (SSet.mapHomotopyCategory πL₁).map (EΦ.counit.app W) ≫
      (SSet.mapHomotopyCategory πL₁).map (a * b) ≫ homMk pA_L₁ =
      (SSet.mapHomotopyCategory πL₁).map
        (EΦ.functor.map (a' * b') : EΦ.functor.obj (EΦ.inverse.obj W) ⟶ HomotopyCategory.mk t₁) ≫
        homMk pA_L₁ := by
    rw [← Category.assoc, ← (SSet.mapHomotopyCategory πL₁).map_comp, hmap_mul]
    have hu₁ : u₁ = EΦ.counit.app W ≫ a := ha'
    have hv₁ : v₁ = EΦ.counit.app W ≫ b := hb'
    rw [hu₁, hv₁]
    congr 2
    rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]
  have hR : (SSet.mapHomotopyCategory πL₁).map (EΦ.counit.app W) ≫
      (((SSet.mapHomotopyCategory πL₁).map a ≫ homMk pA_L₁) *
      ((SSet.mapHomotopyCategory πL₁).map b ≫ homMk pA_L₁)) =
      ((SSet.mapHomotopyCategory πL₁).map
        (EΦ.functor.map a' : EΦ.functor.obj (EΦ.inverse.obj W) ⟶ HomotopyCategory.mk t₁) ≫
        homMk pA_L₁) *
      ((SSet.mapHomotopyCategory πL₁).map
        (EΦ.functor.map b' : EΦ.functor.obj (EΦ.inverse.obj W) ⟶ HomotopyCategory.mk t₁) ≫
        homMk pA_L₁) := by
    rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift, ← Category.assoc, ← Category.assoc,
      ← (SSet.mapHomotopyCategory πL₁).map_comp, ← (SSet.mapHomotopyCategory πL₁).map_comp,
      ha', hb']
  rw [hL, hR]
  have hcomp_π (u : EΦ.inverse.obj W ⟶ HomotopyCategory.mk t_g) :
      (SSet.mapHomotopyCategory πL₁).map
        (EΦ.functor.map u : EΦ.functor.obj (EΦ.inverse.obj W) ⟶ HomotopyCategory.mk t₁) ≫
        homMk pA_L₁ =
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hΦ_proj (op ⦋0⦌))
            (HomotopyCategory.objEquiv (EΦ.inverse.obj W)))) ≫
        (SSet.mapHomotopyCategory (πg_loop ≫ πt')).map u ≫ homMk pA := by
    let w' := HomotopyCategory.objEquiv (EΦ.inverse.obj W)
    have hw' : EΦ.inverse.obj W = HomotopyCategory.mk w' :=
      (HomotopyCategory.objEquiv.symm_apply_apply (EΦ.inverse.obj W)).symm
    obtain ⟨σ, hσ⟩ := SliceClassification.exists_homMk_eq
      (eqToHom hw'.symm ≫ u : HomotopyCategory.mk w' ⟶ HomotopyCategory.mk t_g)
    have hu : u = eqToHom hw' ≫ homMk σ := by
      rw [hσ, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    subst hu
    have hedge : ((σ.map Φ_loop).map πL₁).edge = (σ.map (πg_loop ≫ πt')).edge :=
      ConcreteCategory.congr_hom (congr_app hΦ_proj (op ⦋1⦌)) σ.edge
    have h1 := homMk_eq_of_edge_eq (e₁ := (σ.map Φ_loop).map πL₁) (e₂ := σ.map (πg_loop ≫ πt')) hedge
    have hpA_eq : homMk pA_L₁ = eqToHom (congrArg HomotopyCategory.mk ht₁_proj) ≫ homMk pA := by
      have h2 := homMk_eq_of_edge_eq (e₁ := pA_L₁) (e₂ := pA) rfl
      simpa only [eqToHom_refl, Category.comp_id] using h2
    have hnat' : (SSet.mapHomotopyCategory πL₁).map
          (EΦ.functor.map (eqToHom hw' ≫ homMk σ) :
            EΦ.functor.obj (EΦ.inverse.obj W) ⟶ HomotopyCategory.mk t₁) ≫
          eqToHom (congrArg HomotopyCategory.mk ht₁_proj) =
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hΦ_proj (op ⦋0⦌)) w')) ≫
          (SSet.mapHomotopyCategory (πg_loop ≫ πt')).map (eqToHom hw' ≫ homMk σ) := by
      simp only [Functor.map_comp, eqToHom_map, Category.assoc]
      have hσ_map : (SSet.mapHomotopyCategory πL₁).map (EΦ.functor.map (homMk σ)) =
          homMk ((σ.map Φ_loop).map πL₁) := rfl
      have hσ_map2 : (SSet.mapHomotopyCategory (πg_loop ≫ πt')).map (homMk σ) =
          homMk (σ.map (πg_loop ≫ πt')) := rfl
      rw [hσ_map, hσ_map2, h1]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp]
    rw [hpA_eq, ← Category.assoc, hnat', Category.assoc]
  rw [hcomp_π (a' * b'), hcomp_π a', hcomp_π b', hB_mul (EΦ.inverse.obj W) a' b']
  rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]

/-- Helper: build `P₁.fibreFunctor.mapGrp.obj ⟨t₁⟩ ≅ (discreteObjectsInclusion X).mapGrp.obj A_p.toGrp`
from an `IsIso` + `IsMonHom` morphism, keeping `CartesianMonoidalCategory` opaque. -/
private def grpIso_fibreFunctor_commGrp {X : SSet.{u + 1}} [X.Quasicategory]
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [(discreteObjectsInclusion X).Monoidal]
    {s L : X _⦋0⦌} {e : Edge s L}
    (P : SlicePullback (SSet.const s) (SSet.const L) (SSet.yonedaEquiv.symm e.edge))
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const L : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [P.fibreFunctor.Monoidal]
    {t₁ : (simplicialOvercategory (SSet.const L : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    [GrpObj (HomotopyCategory.mk t₁)]
    (A_p : CommGrp (discreteObjectsCategory X))
    (φ : P.fibreFunctor.obj (HomotopyCategory.mk t₁) ⟶
      HomotopyCategory.mk (HomotopyCategory.objEquiv A_p.X).val)
    (hφ_iso : IsIso φ)
    (hφ_mon : letI : MonObj (P.fibreFunctor.obj (HomotopyCategory.mk t₁)) :=
        P.fibreFunctor.monObjObj (HomotopyCategory.mk t₁)
      letI := commGrpUnderlyingGrpObj A_p
      IsMonHom (M := P.fibreFunctor.obj (HomotopyCategory.mk t₁))
        (N := HomotopyCategory.mk (HomotopyCategory.objEquiv A_p.X).val) φ) :
    P.fibreFunctor.mapGrp.obj ⟨HomotopyCategory.mk t₁⟩ ≅
      (discreteObjectsInclusion X).mapGrp.obj A_p.toGrp := by
  let : (simplicialOvercategory (SSet.const L : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let e_A : HomotopyCategory.mk (HomotopyCategory.objEquiv A_p.X).val ≅
      (discreteObjectsInclusion X).obj A_p.X :=
    eqToIso (congrArg (discreteObjectsInclusion X).obj
      (HomotopyCategory.objEquiv.symm_apply_apply A_p.X))
  let : MonObj (P.fibreFunctor.obj (HomotopyCategory.mk t₁)) :=
    P.fibreFunctor.monObjObj (HomotopyCategory.mk t₁)
  let : GrpObj (HomotopyCategory.mk (HomotopyCategory.objEquiv A_p.X).val) :=
    commGrpUnderlyingGrpObj A_p
  let : GrpObj ((discreteObjectsInclusion X).obj A_p.X) :=
    ((discreteObjectsInclusion X).mapGrp.obj A_p.toGrp).grp
  refine Grp.mkIso (@asIso _ _ _ _ _ hφ_iso ≪≫ e_A) ?_ ?_
  · change η[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] ≫ φ ≫ e_A.hom =
      η[(discreteObjectsInclusion X).obj A_p.X]
    rw [← Category.assoc, hφ_mon.one_hom]
    change (η[(discreteObjectsInclusion X).obj A_p.X] ≫ e_A.inv) ≫ e_A.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · change μ[P.fibreFunctor.obj (HomotopyCategory.mk t₁)] ≫ φ ≫ e_A.hom =
      ((φ ≫ e_A.hom) ⊗ₘ (φ ≫ e_A.hom)) ≫ μ[(discreteObjectsInclusion X).obj A_p.X]
    rw [← Category.assoc, hφ_mon.mul_hom, Category.assoc]
    change (φ ⊗ₘ φ) ≫ ((e_A.hom ⊗ₘ e_A.hom) ≫ μ[(discreteObjectsInclusion X).obj A_p.X] ≫ e_A.inv) ≫
        e_A.hom = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Category.assoc,
      ← MonoidalCategory.tensorHom_comp_tensorHom]

omit [CartesianMonoidalCategory X.HomotopyCategory] [(discreteObjectsInclusion X).Monoidal] in
include ht in
/-- Helper 2a: Given `p₀ ∈ EM_{m+3}(X)` with `ep = evaluatedEdge p₀.1 : t' ⟶ E` and a
`SlicePullback` `P_p` along `ep`, there exists `v₁ ∈ EM_{m+2}(X)` with target
`L₁ = π_{t'}(P_p(overcategoryVertex ep))` whose `eilenbergMacLaneToCommGrp` value is isomorphic
to that of `p₀`. -/
private theorem exists_em_loop_of_slicePullback (m : ℕ)
    (p₀ : (eilenbergMacLaneObjects X (m + 3) : SSet.{u + 1}) _⦋0⦌)
    (P_p : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p₀.1))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p₀.1))
      (SSet.yonedaEquiv.symm (evaluatedEdge p₀.1).edge)) :
    let t' := (arrowEndpoint X 0).app (op ⦋0⦌) p₀.1
    let g_loop := P_p.functor.app (op ⦋0⦌) (overcategoryVertex (evaluatedEdge p₀.1))
    let L₁ := (simplicialOvercategoryProjection (SSet.const t' : (Δ[0] : SSet.{u + 1}) ⟶ X)).app
      (op ⦋0⦌) g_loop
    ∃ (t₀ : X _⦋0⦌) (e₁ : Edge t₀ L₁)
      (v₁ : (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}) _⦋0⦌),
      IsFinal X t₀ ∧ (arrowVertexEdge v₁.1).edge = e₁.edge ∧
      Nonempty (nerveEquiv ((eilenbergMacLaneToCommGrp hX.connectivityAmbient
        (SiteSheafUniversalProperty.giraud hX).2.2.2 (m + 1)).app (op ⦋0⦌) p₀) ≅
        nerveEquiv ((eilenbergMacLaneToCommGrp hX.connectivityAmbient
        (SiteSheafUniversalProperty.giraud hX).2.2.2 m).app (op ⦋0⦌) v₁)) := by
  let p := p₀.1
  let t' := (arrowEndpoint X 0).app (op ⦋0⦌) p
  let E := (arrowEndpoint X 1).app (op ⦋0⦌) p
  let ep : Edge t' E := evaluatedEdge p
  let g_p := overcategoryVertex ep
  let g_loop := P_p.functor.app (op ⦋0⦌) g_p
  let πt' := simplicialOvercategoryProjection (SSet.const t' : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let πE := simplicialOvercategoryProjection (SSet.const E : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let L₁ : X _⦋0⦌ := πt'.app (op ⦋0⦌) g_loop
  let v_loop : (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}) _⦋0⦌ :=
    (eilenbergMacLaneLoop hX.connectivityAmbient (m + 2)).app (op ⦋0⦌) p₀
  have hv_loop_commGrp : (eilenbergMacLaneToCommGrp hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 (m + 1)).app (op ⦋0⦌) p₀ =
      (eilenbergMacLaneToCommGrp hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 m).app (op ⦋0⦌) v_loop := by
    rw [eilenbergMacLaneToCommGrp_succ]; rfl
  let L₀ : X _⦋0⦌ := (arrowEndpoint X 1).app (op ⦋0⦌) v_loop.1
  let W : AugmentedSimplicialObjectIn X :=
    (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u + 1} X).symm
      ((cechNerveFunctor X hX.connectivityAmbient.hasZeroTruncationLimits).app (op ⦋0⦌) p)
  have hW : IsCechNerveOf W (arrowVertexEdge p) :=
    isCechNerveOf_cechNerveFunctor X hX.connectivityAmbient.hasZeroTruncationLimits p
  have hL₀_eq : L₀ = W.app (op ⦋0⦌) (augmentedSimplexVertex 1) := by
    have h1 : (eilenbergMacLaneLoop hX.connectivityAmbient (m + 2) ≫
        Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (m + 2)) ≫
        pointedObjectsTarget X) =
      Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (m + 3)) ≫
        (pointedObjects X).ι ≫ cechUnderlyingGroupoid X hX.connectivityAmbient.hasZeroTruncationLimits ≫
        evalAtDegree X 1 := by
      rw [eilenbergMacLaneLoop_ι_assoc]
      congr 1
    have h2 := ConcreteCategory.congr_hom (congr_app h1 (op ⦋0⦌)) p₀
    change L₀ = (evalAtDegree X 1).app (op ⦋0⦌)
      ((cechUnderlyingGroupoid X hX.connectivityAmbient.hasZeroTruncationLimits).app (op ⦋0⦌) p) at h2
    rw [h2]
    have h3 : (evalAtDegree X 1).app (op ⦋0⦌)
        ((cechUnderlyingGroupoid X hX.connectivityAmbient.hasZeroTruncationLimits).app (op ⦋0⦌) p) =
        (simplicialObjectVertexEquiv X ((cechUnderlyingGroupoid X
          hX.connectivityAmbient.hasZeroTruncationLimits).app (op ⦋0⦌) p)).app (op ⦋0⦌)
          (simplexVertex 1) := by
      let U := simplicialObjectVertexEquiv X
        ((cechUnderlyingGroupoid X hX.connectivityAmbient.hasZeroTruncationLimits).app (op ⦋0⦌) p)
      have hU : (cechUnderlyingGroupoid X hX.connectivityAmbient.hasZeroTruncationLimits).app
          (op ⦋0⦌) p = functionSpaceVertexEquiv (simplexCategoryNerve.{u + 1}).op X U :=
        ((simplicialObjectVertexEquiv X).symm_apply_apply _).symm
      rw [hU]
      exact evalAtVertex_app_functionSpaceVertexEquiv U (simplexVertex 1)
    rw [h3, cechUnderlyingGroupoid_vertex_eq]
    rfl
  obtain ⟨fw, fw', hSqW⟩ := hW.exists_isSquareWithSides_cechSquare_zero
  have hPbW : IsPullbackSquare (cechSquare W 0) := isPullbackSquare_cechSquare hW.1 0
  have hep_eq_ave : ep.edge = (arrowVertexEdge p).edge :=
    (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry p).trans
      (arrowVertexEdge_edge_eq p).symm
  have hSqW' : IsSquareWithSides (cechSquare W 0) (fw.ofEq hL₀_eq.symm rfl)
      (fw'.ofEq hL₀_eq.symm rfl) ep ep := by
    refine ⟨hSqW.left, hSqW.top, ?_, ?_⟩
    · rw [← hSqW.bottom, hep_eq_ave]
    · rw [← hSqW.right, hep_eq_ave]
  have hgp_proj : πE.app (op ⦋0⦌) g_p = t' := simplicialOvercategoryProjection_overcategoryVertex ep
  have hSqP : IsSquareWithSides (P_p.objectSquare g_p)
      (overVertexEdgeStruct t' g_loop) ((P_p.edge g_p).ofEq rfl hgp_proj) ep ep := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact P_p.yonedaEquiv_symm_overVertexEdgeStruct_functor g_p
    · exact (P_p.objectSquare_zero g_p).symm
    · exact (P_p.objectSquare_one g_p).symm
    · exact (congrArg SSet.yonedaEquiv.symm (overVertexEdgeStruct_overcategoryVertex ep).symm).trans
        (P_p.yonedaEquiv_symm_overVertexEdgeStruct g_p)
  obtain ⟨j_L⟩ := nonempty_iso_of_isPullbackSquares hPbW (P_p.isPullbackSquare_objectSquare g_p)
    hSqW' hSqP
  let t₀ : X _⦋0⦌ := (arrowEndpoint X 0).app (op ⦋0⦌) v_loop.1
  let e_v : Edge t₀ L₀ := evaluatedEdge v_loop.1
  have ht₀ : IsFinal X t₀ :=
    (isEilenbergMacLaneObject_iff.1 ((mem_fullSubcategory_obj_zero _ _).1 v_loop.2)).1
  obtain ⟨e₁₀, he₁₀⟩ := exists_edge_of_homotopyCategory_hom (homMk e_v ≫ j_L.hom)
  let e₁ : Edge t₀ L₁ := e₁₀.ofEq rfl rfl
  have he₁ : homMk e₁ = homMk e_v ≫ j_L.hom := he₁₀
  obtain ⟨φ_arr, hφ₀, hφ₁⟩ := SliceClassification.exists_arrowHom (v := v_loop.1)
    (w := arrowVertexOfEdge e₁)
    (eqToHom (congrArg HomotopyCategory.mk (arrowVertexOfEdge_endpoint_zero e₁).symm))
    (j_L.hom ≫ eqToHom (congrArg HomotopyCategory.mk (arrowVertexOfEdge_endpoint_one e₁).symm))
    (by
      have h1 : SliceClassification.arrowClass (arrowVertexOfEdge e₁) =
          eqToHom (congrArg HomotopyCategory.mk (arrowVertexOfEdge_endpoint_zero e₁)) ≫
            homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk (arrowVertexOfEdge_endpoint_one e₁).symm) := by
        unfold SliceClassification.arrowClass
        have hedge : (evaluatedEdge (arrowVertexOfEdge e₁)).edge = e₁.edge :=
          ((LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry _).trans
            (arrowVertexEdge_edge_eq _).symm).trans
            (BandedRelativeGerbe.local_arrowVertexEdge_arrowVertexOfEdge e₁)
        exact homMk_eq_of_edge_eq hedge
      rw [h1, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, he₁, Category.assoc])
  have hφ_iso : IsIso φ_arr := SliceClassification.isIso_arrowHom φ_arr (by rw [hφ₀]; infer_instance)
    (by rw [hφ₁]; infer_instance)
  have hv₁_EM : IsEilenbergMacLaneObject (m + 2) (arrowVertexOfEdge e₁) := by
    have hv_EM := (mem_fullSubcategory_obj_zero _ _).1 v_loop.2
    rw [isEilenbergMacLaneObject_iff] at hv_EM ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [arrowVertexOfEdge_endpoint_zero]; exact ht₀
    · rw [arrowVertexOfEdge_endpoint_one]
      exact (isTruncatedObject_iff_of_iso j_L ((m + 2 : ℕ) : ℤ)).1 hv_EM.2.1
    · rw [arrowVertexOfEdge_endpoint_one]
      obtain ⟨e_j0, he_j0⟩ := exists_edge_of_homotopyCategory_hom j_L.hom
      let e_j : Edge L₀ L₁ := e_j0.ofEq rfl rfl
      have he_j_iso : IsIso (homMk e_j) := by change IsIso (homMk e_j0); rw [he_j0]; infer_instance
      obtain ⟨e_t0⟩ := exists_edge_of_isFinal ht L₀
      obtain ⟨e_t1⟩ := exists_edge_of_isFinal ht L₁
      have hcomm_t : homMk e_j ≫ homMk e_t1 = homMk e_t0 :=
        ((isTruncatedObject_neg_two_iff_isHFinal _).1
          ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory.some.hom_ext _ _
      exact (isNConnectiveObject_iff ht e_t1).2
        ((hX.connectivityAmbient.isNConnective_iff_comp hcomm_t
          (isNConnective_of_isIso e_j he_j_iso _)).2
          ((isNConnectiveObject_iff ht e_t0).1 hv_EM.2.2))
  let v₁ : (eilenbergMacLaneObjects X (m + 2) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨arrowVertexOfEdge e₁, (mem_fullSubcategory_obj_zero _ _).2 hv₁_EM⟩
  have hv_iso : Nonempty (HomotopyCategory.mk v_loop ≅ HomotopyCategory.mk v₁) := by
    have hFF := (isFullyFaithful_fullSubcategory_ι (C := (ihom (Δ[1] : SSet.{u + 1})).obj X)
      (fun v ↦ IsEilenbergMacLaneObject (m + 2) (HomotopyCategory.objEquiv v))).ordinary.some
    exact ⟨hFF.preimageIso (asIso φ_arr)⟩
  obtain ⟨i_v⟩ := hv_iso
  refine ⟨t₀, e₁, v₁, ht₀, BandedRelativeGerbe.local_arrowVertexEdge_arrowVertexOfEdge e₁, ⟨?_⟩⟩
  exact eqToIso (congrArg nerveEquiv hv_loop_commGrp) ≪≫
    eqToIso (eilenbergMacLaneCommGrpFunctor_obj hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 m v_loop).symm ≪≫
    (eilenbergMacLaneCommGrpFunctor hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 m).mapIso i_v ≪≫
    eqToIso (eilenbergMacLaneCommGrpFunctor_obj hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 m v₁)

set_option maxHeartbeats 600000 in
/-- Helper 2 for Piece 5.2: For any `p₀ ∈ EM_{m+3}(X)` and any `BandedRelativeGerbe` for `p₀` with
band `A_p`, the band `A_p` is isomorphic in `CommGrp(Disc X)` to `eilenbergMacLaneToCommGrp (m+1) p₀`. -/
private theorem nonempty_iso_band_eilenbergMacLane (m : ℕ)
    (p₀ : (eilenbergMacLaneObjects X (m + 3) : SSet.{u + 1}) _⦋0⦌)
    (A_p : CommGrp (discreteObjectsCategory X))
    (B_p : BandedRelativeGerbe hX ht m A_p ((arrowEndpoint X 1).app (op ⦋0⦌) p₀.1)
      (overcategoryVertex (evaluatedEdge p₀.1))) :
    Nonempty (nerveEquiv ((eilenbergMacLaneToCommGrp hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 (m + 1)).app (op ⦋0⦌) p₀) ≅ A_p) := by
  let p := p₀.1
  let t' := (arrowEndpoint X 0).app (op ⦋0⦌) p
  let E := (arrowEndpoint X 1).app (op ⦋0⦌) p
  let ep : Edge t' E := evaluatedEdge p
  have hp_EM : IsEilenbergMacLaneObject (m + 3) p := (mem_fullSubcategory_obj_zero _ _).1 p₀.2
  have ht' : IsFinal X t' := (isEilenbergMacLaneObject_iff.1 hp_EM).1
  let g_p := overcategoryVertex ep
  obtain ⟨P_p⟩ := nonempty_slicePullback
    (isCartesianFibration_of_admits hX.connectivityAmbient.admitsFiniteColimits_op) ep
  let B_loop := B_p.pullback P_p
  let g_loop := P_p.functor.app (op ⦋0⦌) g_p
  let πt' := simplicialOvercategoryProjection (SSet.const t' : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let L₁ : X _⦋0⦌ := πt'.app (op ⦋0⦌) g_loop
  obtain ⟨t₀, e₁, v₁, ht₀, hv₁_edge, ⟨i_comm_v⟩⟩ :=
    exists_em_loop_of_slicePullback hX ht m p₀ P_p
  -- Push `B_loop` along the categorical equivalence `πt' : X_{/t'} ⟶ X` to `X_{/L₁}`,
  -- then apply `IsInfinityTopos.nonempty_iso_eilenbergMacLaneToCommGrp` to `v₁`.
  let Yt' := simplicialOvercategory (SSet.const t' : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Yt'.Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const g_loop : (Δ[0] : SSet.{u + 1}) ⟶ Yt')).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const L₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have := (isInfinityTopos_simplicialOvercategory (isInfinityTopos_simplicialOvercategory hX t')
    g_loop).hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory (simplicialOvercategory (SSet.const g_loop :
      (Δ[0] : SSet.{u + 1}) ⟶ Yt')).HomotopyCategory := .ofHasFiniteProducts
  have := (isInfinityTopos_simplicialOvercategory hX L₁).hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory (simplicialOvercategory (SSet.const L₁ :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory := .ofHasFiniteProducts
  have hπt'_triv : trivialKanFibrations πt' :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t').1 ht'
  have hπt'_cat : SimplicialMap.IsCategoricalEquivalence πt' :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences πt').2
      (categoricalEquivalence_of_rlp_monomorphisms
        (by rwa [← trivialKanFibrations_eq_rlp_monomorphisms]))
  let q₁ := B_loop.q ≫ πt'
  have hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const L₁ := by
    rw [← Category.assoc, B_loop.hq, SSet.const_comp]
  have hlim₁ : IsLimitDiagram q₁ :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences πt').1 hπt'_cat)
      B_loop.q).2 B_loop.hlim
  let Φ_loop := pointSliceMap πt' g_loop
  have hΦ_triv : trivialKanFibrations Φ_loop :=
    (isRightFibration_simplicialOvercategoryProjection _).trivialKanFibrations_pointSliceMap g_loop
  have hΦ_cat : SimplicialMap.IsCategoricalEquivalence Φ_loop :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Φ_loop).2
      (categoricalEquivalence_of_rlp_monomorphisms
        (by rwa [← trivialKanFibrations_eq_rlp_monomorphisms]))
  have : (SSet.mapHomotopyCategory Φ_loop).IsEquivalence := hΦ_cat.isEquivalence_mapHomotopyCategory
  let EΦ := (SSet.mapHomotopyCategory Φ_loop).asEquivalence
  have : PreservesFiniteProducts (SSet.mapHomotopyCategory Φ_loop) := inferInstance
  let : (SSet.mapHomotopyCategory Φ_loop).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts (SSet.mapHomotopyCategory Φ_loop)
  let t₁ : (simplicialOvercategory (SSet.const L₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌ :=
    Φ_loop.app (op ⦋0⦌) B_loop.t_g
  let τ₁ : Edge (cotensorEvaluation q₁ hq₁ (boundaryLastVertex (m + 1 + 1))) t₁ :=
    (B_loop.τ.map Φ_loop).ofEq (pointSliceMap_cotensorEvaluation πt' B_loop.hq hq₁ _) rfl
  have hτ₁ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ₁.edge) := by
    have hY_gg := isInfinityTopos_simplicialOvercategory (isInfinityTopos_simplicialOvercategory hX t') g_loop
    have hY_L₁ := isInfinityTopos_simplicialOvercategory hX L₁
    have hτ_loop := (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ B_loop.τ).1 B_loop.hτ
    have ht₁_trunc : IsTruncatedObject 0 t₁ :=
      (isTruncatedObject_iff_of_categoricalEquivalence
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Φ_loop).1 hΦ_cat)
        B_loop.t_g).2 hτ_loop.1
    obtain ⟨t_loc, τ_loc, hτ'Loc, hτ'Conn⟩ := hY_gg.exists_isLocalizationMorphism_truncated (n := 0) (by omega)
      (cotensorEvaluation B_loop.q B_loop.hq (boundaryLastVertex (m + 1 + 1)))
    have ht'_trunc : IsTruncatedObject 0 t_loc :=
      ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ_loc).1 hτ'Loc).1
    obtain ⟨f₁, hf₁⟩ := (hτ'Loc.bijective_homMk_comp hτ_loop.1).2 (homMk B_loop.τ)
    obtain ⟨f₂, hf₂⟩ := (B_loop.hτ.bijective_homMk_comp ht'_trunc).2 (homMk τ_loc)
    dsimp only at hf₁ hf₂
    have hf₁₂ : f₁ ≫ f₂ = 𝟙 (HomotopyCategory.mk t_loc) := (hτ'Loc.bijective_homMk_comp ht'_trunc).1 (by
      dsimp only; rw [← Category.assoc, hf₁, hf₂, Category.comp_id])
    have hf₂₁ : f₂ ≫ f₁ = 𝟙 (HomotopyCategory.mk B_loop.t_g) := (B_loop.hτ.bijective_homMk_comp hτ_loop.1).1 (by
      dsimp only; rw [← Category.assoc, hf₂, hf₁, Category.comp_id])
    have hτ_loop_conn : IsNConnective (connectivityDegreeOfInt (0 + 1)) B_loop.τ :=
      (isNConnective_iff_of_commSq (Iso.refl _) ⟨f₁, f₂, hf₁₂, hf₂₁⟩
        (hf₁.trans (Category.id_comp _).symm) _).1 hτ'Conn
    have hτ₁_conn : IsNConnective (connectivityDegreeOfInt (0 + 1)) τ₁ := by
      have h1 : IsNConnective (connectivityDegreeOfInt (0 + 1))
          ((B_loop.τ.map (simplicialOvercategoryProjection (SSet.const g_loop))).map πt') :=
        (isNConnective_iff_map_sliceProjection (SSet.const t')
          (fun d ↦ hX.connectivityAmbient.exists_isInfinityColimit d) _ _).1
          ((isNConnective_iff_map_sliceProjection (SSet.const g_loop)
            (fun d ↦ (isInfinityTopos_simplicialOvercategory hX t').connectivityAmbient.exists_isInfinityColimit d)
            B_loop.τ _).1 hτ_loop_conn)
      have h2 : IsNConnective (connectivityDegreeOfInt (0 + 1))
          (τ₁.map (simplicialOvercategoryProjection (SSet.const L₁))) := by
        have hΦ_proj : Φ_loop ≫ simplicialOvercategoryProjection (SSet.const L₁) =
            simplicialOvercategoryProjection (SSet.const g_loop) ≫ πt' :=
          pointSliceMap_projection πt' g_loop
        have hedge : (τ₁.map (simplicialOvercategoryProjection (SSet.const L₁))).edge =
            ((B_loop.τ.map (simplicialOvercategoryProjection (SSet.const g_loop))).map πt').edge := by
          change ((simplicialOvercategoryProjection (SSet.const L₁)).app (op ⦋1⦌))
              (Φ_loop.app (op ⦋1⦌) B_loop.τ.edge) = _
          exact ConcreteCategory.congr_hom (congr_app hΦ_proj (op ⦋1⦌)) B_loop.τ.edge
        exact (isNConnective_iff_of_areHomotopic (by
          rw [hedge]; exact AreHomotopic.refl _) _).2 h1
      exact (isNConnective_iff_map_sliceProjection (SSet.const L₁)
        (fun d ↦ hX.connectivityAmbient.exists_isInfinityColimit d) τ₁ _).2 h2
    exact (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ₁).2
      ⟨ht₁_trunc, fun _ hz ↦ hY_L₁.connectivityAmbient.isIso_nativePrecomposition τ₁ hτ₁_conn hz⟩
  let : GrpObj (HomotopyCategory.mk B_loop.t_g) := B_loop.grpObj
  let G₁ : GrpObj (HomotopyCategory.mk t₁) :=
    (SSet.mapHomotopyCategory Φ_loop).grpObjObj (G := HomotopyCategory.mk B_loop.t_g)
  let : GrpObj (HomotopyCategory.mk t₁) := G₁
  have hG₁_mon : letI := sphereEvaluationGrpObj hq₁ hlim₁; IsMonHom (homMk τ₁) :=
    isMonHom_pointSliceMap_tau πt' B_loop.hq B_loop.hlim hq₁ hlim₁ inferInstance B_loop.τ B_loop.isMonHom_τ
  -- Apply `IsInfinityTopos.nonempty_iso_eilenbergMacLaneToCommGrp` to `v₁`!
  obtain ⟨P₁⟩ := nonempty_slicePullback
    (isCartesianFibration_of_admits hX.connectivityAmbient.admitsFiniteColimits_op) e₁
  have : PreservesFiniteProducts P₁.fibreFunctor :=
    P₁.preservesFiniteProducts_fibreFunctor hX.connectivityAmbient.admitsFiniteColimits_op ht₀
  let : P₁.fibreFunctor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts P₁.fibreFunctor
  obtain ⟨i_EM⟩ := hX.nonempty_iso_eilenbergMacLaneToCommGrp v₁ hv₁_edge P₁ hq₁ hlim₁ hτ₁ hG₁_mon
  -- Compare `P₁.fibreFunctor.mapGrp.obj ⟨t₁⟩` with `(discreteObjectsInclusion X).mapGrp.obj A_p.toGrp`.
  let πL₁ := simplicialOvercategoryProjection (SSet.const L₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let πg_loop := simplicialOvercategoryProjection (SSet.const g_loop : (Δ[0] : SSet.{u + 1}) ⟶ Yt')
  have hΦ_proj : Φ_loop ≫ πL₁ = πg_loop ≫ πt' := pointSliceMap_projection πt' g_loop
  have ht₁_proj : πL₁.app (op ⦋0⦌) t₁ = πt'.app (op ⦋0⦌) (πg_loop.app (op ⦋0⦌) B_loop.t_g) :=
    ConcreteCategory.congr_hom (congr_app hΦ_proj (op ⦋0⦌)) B_loop.t_g
  let A_v := (HomotopyCategory.objEquiv A_p.X).val
  let pA_L₁ : Edge (πL₁.app (op ⦋0⦌) t₁) A_v := B_loop.pA.ofEq ht₁_proj.symm rfl
  have hstruct_t₁ : (overVertexEdgeStruct L₁ t₁).edge =
      ((overVertexEdgeStruct g_loop B_loop.t_g).map πt').edge := by
    have hΦ_tg : t₁ = overcategoryVertex ((overVertexEdgeStruct g_loop B_loop.t_g).map πt') := by
      change Φ_loop.app (op ⦋0⦌) B_loop.t_g = _
      conv_lhs => rw [← overcategoryVertex_overVertexEdgeStruct g_loop B_loop.t_g]
      exact pointSliceMap_overcategoryVertex πt' (overVertexEdgeStruct g_loop B_loop.t_g)
    rw [hΦ_tg, overVertexEdgeStruct_overcategoryVertex]
  have hSqA_L₁ : IsSquareWithSides B_loop.sA (overVertexEdgeStruct L₁ t₁) pA_L₁ B_loop.uG B_loop.uA := by
    refine ⟨?_, B_loop.hSqA.top, B_loop.hSqA.bottom, B_loop.hSqA.right⟩
    rw [← B_loop.hSqA.left, hstruct_t₁]
  have hSqP₁ : IsSquareWithSides (P₁.objectSquare t₁)
      (overVertexEdgeStruct t₀ (P₁.functor.app (op ⦋0⦌) t₁)) (P₁.edge t₁) e₁
      (overVertexEdgeStruct L₁ t₁) :=
    ⟨P₁.yonedaEquiv_symm_overVertexEdgeStruct_functor t₁,
     (P₁.objectSquare_zero t₁).symm, (P₁.objectSquare_one t₁).symm,
     P₁.yonedaEquiv_symm_overVertexEdgeStruct t₁⟩
  obtain ⟨u₀⟩ := exists_edge_of_isFinal ht t₀
  have hu₀_eq : homMk e₁ ≫ homMk B_loop.uG = homMk u₀ := by
    have hT := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory.some
    exact hT.hom_ext _ _
  obtain ⟨s_paste, p_paste, hs_paste, hSq_paste, hp_paste⟩ :=
    exists_paste_with_top (P₁.isPullbackSquare_objectSquare t₁) B_loop.hsA hSqP₁ hSqA_L₁ hu₀_eq
  have hu₀_iso : IsIso (homMk u₀) := by
    have hT1 := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht₀)).isTerminal_homotopyCategory.some
    have hT2 := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory.some
    rw [hT2.hom_ext (homMk u₀) (hT1.uniqueUpToIso hT2).hom]; infer_instance
  have hp_paste_iso : IsIso (homMk p_paste) :=
    SliceClassification.isIso_top_of_isPullbackSquare hSq_paste hs_paste hu₀_iso
  let := commGrpUnderlyingGrpObj A_p
  have hψ_mul : ∀ (W : (simplicialOvercategory (SSet.const L₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory)
      (a b : W ⟶ HomotopyCategory.mk t₁),
      (SSet.mapHomotopyCategory πL₁).map (a * b) ≫ homMk pA_L₁ =
        ((SSet.mapHomotopyCategory πL₁).map a ≫ homMk pA_L₁) *
        ((SSet.mapHomotopyCategory πL₁).map b ≫ homMk pA_L₁) :=
    proj_mul_of_pointSliceMap inferInstance B_loop.pA (fun W a b ↦ B_loop.grpObj_mul_comp W a b)
  have hφ_mon : letI : MonObj (P₁.fibreFunctor.obj (HomotopyCategory.mk t₁)) :=
      P₁.fibreFunctor.monObjObj (HomotopyCategory.mk t₁)
      IsMonHom (M := P₁.fibreFunctor.obj (HomotopyCategory.mk t₁)) (N := HomotopyCategory.mk A_v)
        (homMk (P₁.edge t₁) ≫ homMk pA_L₁) :=
    isMonHom_slicePullback_edge_comp P₁ (homMk pA_L₁) hψ_mul
  have hφ_iso : IsIso (homMk (P₁.edge t₁) ≫ homMk pA_L₁) := by
    rw [hp_paste]; exact hp_paste_iso
  let i_fibre : P₁.fibreFunctor.mapGrp.obj ⟨HomotopyCategory.mk t₁⟩ ≅
      (discreteObjectsInclusion X).mapGrp.obj A_p.toGrp :=
    grpIso_fibreFunctor_commGrp P₁ A_p (homMk (P₁.edge t₁) ≫ homMk pA_L₁) hφ_iso hφ_mon
  exact ⟨i_comm_v ≪≫ commGrpIsoOfMapGrpIso (i_EM ≪≫ i_fibre)⟩

/-- Piece 5.2: For every `A_obj : CommGrp(Disc X)` and `m : ℕ`, there exists an `(m + 3)`-
Eilenberg–MacLane object `p : t' ⟶ E` carrying a `BandedRelativeGerbe` with band `A_obj`. -/
theorem exists_eilenbergMacLane_bandedRelativeGerbe (m : ℕ)
    (A_obj : CommGrp (discreteObjectsCategory X)) :
    ∃ (p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌),
      IsEilenbergMacLaneObject (m + 3) p ∧
      Nonempty (BandedRelativeGerbe hX ht m A_obj ((arrowEndpoint X 1).app (op ⦋0⦌) p)
        (overcategoryVertex (evaluatedEdge p))) := by
  have : (eilenbergMacLaneObjects X (m + 3) : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X (m + 3)
  let F := eilenbergMacLaneCommGrpFunctor hX.connectivityAmbient
    (SiteSheafUniversalProperty.giraud hX).2.2.2 (m + 1)
  have : F.IsEquivalence := isEquivalence_eilenbergMacLaneCommGrpFunctor
    hX.connectivityAmbient (SiteSheafUniversalProperty.giraud hX).2.2.2 (m + 1)
  let p₀' := F.objPreimage A_obj
  let i_F : F.obj p₀' ≅ A_obj := F.objObjPreimageIso A_obj
  let p₀ := HomotopyCategory.objEquiv p₀'
  have hp₀_iso : nerveEquiv ((eilenbergMacLaneToCommGrp hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 (m + 1)).app (op ⦋0⦌) p₀) ≅ A_obj :=
    eqToIso (eilenbergMacLaneCommGrpFunctor_obj hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 (m + 1) p₀).symm ≪≫
    F.mapIso (eqToIso (HomotopyCategory.objEquiv.symm_apply_apply p₀')) ≪≫ i_F
  have hp₀_EM : IsEilenbergMacLaneObject (m + 3) p₀.1 :=
    (mem_fullSubcategory_obj_zero _ _).1 p₀.2
  obtain ⟨A_p, ⟨B_p⟩⟩ := exists_native_bandedRelativeGerbe_of_isEilenbergMacLaneObject hX ht m p₀.1 hp₀_EM
  obtain ⟨i_band⟩ := nonempty_iso_band_eilenbergMacLane hX ht m p₀ A_p B_p
  exact ⟨p₀.1, hp₀_EM, ⟨B_p.mapIso (i_band.symm ≪≫ hp₀_iso)⟩⟩

end Delooping


section CechDescentInfrastructure

/-! ### Part 5c.1: Functoriality and pullback naturality of `inducedCotensorMap` -/

set_option backward.isDefEq.respectTransparency false in
/-- `inducedCotensorMap` of the identity morphism is the identity. -/
private theorem inducedCotensorMap_id {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {n : ℕ} {g : Y _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const g) (hlim : IsLimitDiagram q) :
    BandedRelativeGerbe.inducedCotensorMap hY hq hlim hq hlim (𝟙 (HomotopyCategory.mk g)) =
      𝟙 (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))) := by
  obtain ⟨Q, hQ, hQlim, hQ₀, hQ₁⟩ :=
    BandedGerbeCompatibility.exists_sphereCotensorArrowCone hY n (Edge.id g)
  rw [BandedRelativeGerbe.inducedCotensorMap_eq hY hq hlim hq hlim (HomotopyCategory.homMk_id g)
      hQ hQlim hQ₀ hQ₁, ← Category.assoc,
    BandedRelativeGerbe.local_sphereCotensorApexEdge_id_eq hq hlim hQ hQlim hQ₀ hQ₁,
    BandedRelativeGerbe.localLimitConeApexIso_trans,
    BandedRelativeGerbe.localLimitConeApexIso_refl]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- `inducedCotensorMap` respects composition in `hY`. -/
theorem inducedCotensorMap_comp {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {n : ℕ} {g₁ g₂ g₃ : Y _⦋0⦌}
    {q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const g₁) (hlim₁ : IsLimitDiagram q₁)
    {q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const g₂) (hlim₂ : IsLimitDiagram q₂)
    {q₃ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
    (hq₃ : simplicialJoinInr _ _ ≫ q₃ = SSet.const g₃) (hlim₃ : IsLimitDiagram q₃)
    (f₁ : HomotopyCategory.mk g₁ ⟶ HomotopyCategory.mk g₂)
    (f₂ : HomotopyCategory.mk g₂ ⟶ HomotopyCategory.mk g₃) :
    BandedRelativeGerbe.inducedCotensorMap hY hq₁ hlim₁ hq₃ hlim₃ (f₁ ≫ f₂) =
      BandedRelativeGerbe.inducedCotensorMap hY hq₁ hlim₁ hq₂ hlim₂ f₁ ≫
      BandedRelativeGerbe.inducedCotensorMap hY hq₂ hlim₂ hq₃ hlim₃ f₂ := by
  obtain ⟨e₁₀, he₁₀⟩ := exists_edge_of_homotopyCategory_hom f₁
  obtain ⟨e₂₀, he₂₀⟩ := exists_edge_of_homotopyCategory_hom f₂
  obtain ⟨e₃₀, he₃₀⟩ := exists_edge_of_homotopyCategory_hom (f₁ ≫ f₂)
  let e₁ : Edge g₁ g₂ := e₁₀.ofEq rfl rfl
  let e₂ : Edge g₂ g₃ := e₂₀.ofEq rfl rfl
  let e₃ : Edge g₁ g₃ := e₃₀.ofEq rfl rfl
  have he₁ : homMk e₁ = f₁ := he₁₀
  have he₂ : homMk e₂ = f₂ := he₂₀
  have he₃ : homMk e₃ = f₁ ≫ f₂ := he₃₀
  have hcomp : homMk e₁ ≫ homMk e₂ = homMk e₃ := by rw [he₁, he₂, he₃]
  obtain ⟨c⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ Y := SSet.yonedaEquiv.symm c.simplex
  let vσ := SSet.functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) Y σ
  have : (∂Δ[n + 1] : SSet.{u + 1}).Finite := inferInstance
  obtain ⟨R_raw, hRbase_raw, _, hRpt_raw⟩ :=
    exists_pointwiseLimitDiagram (K := (∂Δ[n + 1] : SSet.{u + 1})) (A := (Δ[2] : SSet.{u + 1}))
      (C := Y) (SSet.const vσ) (fun a ↦
        hY.connectivityAmbient.exists_isLimitDiagram (∂Δ[n + 1] : SSet.{u + 1})
          (SSet.const vσ ≫ evalAtVertex a Y))
  let R : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[2] : SSet.{u + 1})).obj Y := R_raw
  have hRbase' : simplicialJoinInr _ _ ≫ R = SSet.const vσ := hRbase_raw
  have hRpt (a : (Δ[2] : SSet.{u + 1}) _⦋0⦌) : IsLimitDiagram (R ≫ evalAtVertex a Y) := hRpt_raw a
  let faceMap (j : Fin 3) := (MonoidalClosed.pre (stdSimplex.δ j)).app Y
  let apexR := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ≫ R)
  let τ := (SSet.functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) Y).symm apexR
  let Rface (j : Fin 3) : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj Y := R ≫ faceMap j
  have hRface_base (j : Fin 3) {a b : Y _⦋0⦌} (ej : Edge a b)
      (hj : stdSimplex.δ j ≫ σ = SSet.yonedaEquiv.symm ej.edge) :
      simplicialJoinInr _ _ ≫ Rface j = SSet.const (arrowVertexOfEdge ej) := by
    dsimp only [Rface, faceMap]
    rw [← Category.assoc, hRbase', SSet.const_comp, SSet.functionSpaceVertexEquiv_pre, hj,
      BandedRelativeGerbe.local_functionSpaceVertexEquiv_eq_arrowVertexOfEdge]
  have hRface_lim (j : Fin 3) : IsLimitDiagram (Rface j) ∧
      IsLimitDiagram (Rface j ≫ arrowEndpoint Y 0) ∧ IsLimitDiagram (Rface j ≫ arrowEndpoint Y 1) := by
    have h0 : IsLimitDiagram (Rface j ≫ arrowEndpoint Y 0) := by
      dsimp only [Rface, faceMap]
      rw [Category.assoc, BandedRelativeGerbe.local_pre_comp_arrowEndpoint]
      exact hRpt _
    have h1 : IsLimitDiagram (Rface j ≫ arrowEndpoint Y 1) := by
      dsimp only [Rface, faceMap]
      rw [Category.assoc, BandedRelativeGerbe.local_pre_comp_arrowEndpoint]
      exact hRpt _
    refine ⟨isLimitDiagram_functor_of_pointwise (Rface j) fun a ↦ ?_, h0, h1⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases i
    · exact h0
    · exact h1
  have hR2_base : simplicialJoinInr _ _ ≫ Rface 2 = SSet.const (arrowVertexOfEdge e₁) :=
    hRface_base 2 e₁ (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂])
  have hR0_base : simplicialJoinInr _ _ ≫ Rface 0 = SSet.const (arrowVertexOfEdge e₂) :=
    hRface_base 0 e₂ (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀])
  have hR1_base : simplicialJoinInr _ _ ≫ Rface 1 = SSet.const (arrowVertexOfEdge e₃) :=
    hRface_base 1 e₃ (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁])
  have hτ_edge (j : Fin 3) :
      (BandedRelativeGerbe.localSphereCotensorApexEdge (Rface j)).edge = Y.δ j (SSet.yonedaEquiv τ) := by
    change (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ R ≫ faceMap j))).edge = _
    have h1 : SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ R ≫ faceMap j) =
        (faceMap j).app (op ⦋0⦌) apexR := by rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rw [h1, show apexR = SSet.functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) Y τ from
      (Equiv.apply_symm_apply _ _).symm, SSet.functionSpaceVertexEquiv_pre]
    have hj : (stdSimplex.δ j ≫ τ) = SSet.yonedaEquiv.symm (Y.δ j (SSet.yonedaEquiv τ)) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
    have hEdge : (Edge.mk' (Y.δ j (SSet.yonedaEquiv τ))).edge = Y.δ j (SSet.yonedaEquiv τ) := rfl
    rw [hj, ← hEdge, BandedRelativeGerbe.local_functionSpaceVertexEquiv_eq_arrowVertexOfEdge,
      BandedRelativeGerbe.local_arrowVertexEdge_arrowVertexOfEdge]
  have hEq01 : Rface 2 ≫ arrowEndpoint Y 1 = Rface 0 ≫ arrowEndpoint Y 0 := by
    dsimp only [Rface, faceMap]
    rw [Category.assoc, Category.assoc, BandedRelativeGerbe.local_pre_comp_arrowEndpoint,
      BandedRelativeGerbe.local_pre_comp_arrowEndpoint]
    exact congrArg (fun v ↦ R ≫ evalAtVertex v Y) (stdSimplex.obj₀Equiv.injective rfl)
  have hEq21 : Rface 2 ≫ arrowEndpoint Y 0 = Rface 1 ≫ arrowEndpoint Y 0 := by
    dsimp only [Rface, faceMap]
    rw [Category.assoc, Category.assoc, BandedRelativeGerbe.local_pre_comp_arrowEndpoint,
      BandedRelativeGerbe.local_pre_comp_arrowEndpoint]
    exact congrArg (fun v ↦ R ≫ evalAtVertex v Y) (stdSimplex.obj₀Equiv.injective rfl)
  have hEq02 : Rface 0 ≫ arrowEndpoint Y 1 = Rface 1 ≫ arrowEndpoint Y 1 := by
    dsimp only [Rface, faceMap]
    rw [Category.assoc, Category.assoc, BandedRelativeGerbe.local_pre_comp_arrowEndpoint,
      BandedRelativeGerbe.local_pre_comp_arrowEndpoint]
    exact congrArg (fun v ↦ R ≫ evalAtVertex v Y) (stdSimplex.obj₀Equiv.injective rfl)
  have hTri := BandedRelativeGerbe.local_homMk_triangle_of_simplex (SSet.yonedaEquiv τ)
    (BandedRelativeGerbe.localSphereCotensorApexEdge (Rface 2))
    (BandedRelativeGerbe.localSphereCotensorApexEdge (Rface 0))
    (BandedRelativeGerbe.localSphereCotensorApexEdge (Rface 1))
    (hτ_edge 2) (hτ_edge 0) (hτ_edge 1)
    (congrArg (fun r ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r)) hEq01)
    (congrArg (fun r ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r)) hEq21)
    (congrArg (fun r ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r)) hEq02.symm)
  have hIsoEq {a : Y _⦋0⦌} {q q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
      (heq : q = q') (hq : simplicialJoinInr _ _ ≫ q = SSet.const a) (hl : IsLimitDiagram q)
      (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const a) (hl' : IsLimitDiagram q') :
      (BandedRelativeGerbe.localLimitConeApexIso hq hl hq' hl').hom =
        eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) heq) := by
    subst heq; rw [BandedRelativeGerbe.localLimitConeApexIso_refl, eqToHom_refl]
  rw [BandedRelativeGerbe.inducedCotensorMap_eq hY hq₁ hlim₁ hq₃ hlim₃ he₃ hR1_base
      (hRface_lim 1).1 (hRface_lim 1).2.1 (hRface_lim 1).2.2,
    BandedRelativeGerbe.inducedCotensorMap_eq hY hq₁ hlim₁ hq₂ hlim₂ he₁ hR2_base
      (hRface_lim 2).1 (hRface_lim 2).2.1 (hRface_lim 2).2.2,
    BandedRelativeGerbe.inducedCotensorMap_eq hY hq₂ hlim₂ hq₃ hlim₃ he₂ hR0_base
      (hRface_lim 0).1 (hRface_lim 0).2.1 (hRface_lim 0).2.2]
  have hmid :
      (BandedRelativeGerbe.localLimitConeApexIso
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR2_base) (hRface_lim 2).2.2
          hq₂ hlim₂).hom ≫
      (BandedRelativeGerbe.localLimitConeApexIso hq₂ hlim₂
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR0_base) (hRface_lim 0).2.1).hom =
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq01) := by
    rw [BandedRelativeGerbe.localLimitConeApexIso_trans]
    exact hIsoEq hEq01 _ _ _ _
  have hleft :
      (BandedRelativeGerbe.localLimitConeApexIso hq₁ hlim₁
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR2_base) (hRface_lim 2).2.1).hom ≫
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq21) =
      (BandedRelativeGerbe.localLimitConeApexIso hq₁ hlim₁
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR1_base) (hRface_lim 1).2.1).hom := by
    rw [← hIsoEq hEq21 (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR2_base) (hRface_lim 2).2.1
      (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR1_base) (hRface_lim 1).2.1,
      BandedRelativeGerbe.localLimitConeApexIso_trans]
  have hright :
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq02.symm) ≫
      (BandedRelativeGerbe.localLimitConeApexIso
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR0_base) (hRface_lim 0).2.2
          hq₃ hlim₃).hom =
      (BandedRelativeGerbe.localLimitConeApexIso
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR1_base) (hRface_lim 1).2.2
          hq₃ hlim₃).hom := by
    rw [← hIsoEq hEq02.symm (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR1_base) (hRface_lim 1).2.2
      (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR0_base) (hRface_lim 0).2.2,
      BandedRelativeGerbe.localLimitConeApexIso_trans]
  have hTri' := congrArg (· ≫ (BandedRelativeGerbe.localLimitConeApexIso
      (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR0_base) (hRface_lim 0).2.2
      hq₃ hlim₃).hom) hTri
  simp only [Category.assoc, hright] at hTri'
  simp only [Category.assoc]
  rw [← Category.assoc _ (BandedRelativeGerbe.localLimitConeApexIso hq₂ hlim₂ _ _).hom,
    hmid, hTri', ← Category.assoc _ (eqToHom (congrArg (fun r ↦
      HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq21)),
    hleft]

set_option backward.isDefEq.respectTransparency false in
/-- Any functor `F : Y ⟶ Z` that preserves limit diagrams preserves `localLimitConeApexIso`. -/
private theorem map_localLimitConeApexIso {Y Z : SSet.{u + 1}} [Y.Quasicategory] [Z.Quasicategory]
    (F : Y ⟶ Z) {n : ℕ} {g : Y _⦋0⦌}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const g) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const g) (hlim₂ : IsLimitDiagram q₂)
    (hlim₁' : IsLimitDiagram (q₁ ≫ F)) (hlim₂' : IsLimitDiagram (q₂ ≫ F)) :
    have hq₁' : simplicialJoinInr _ _ ≫ (q₁ ≫ F) = SSet.const (F.app (op ⦋0⦌) g) := by
      rw [← Category.assoc, hq₁, SSet.const_comp]
    have hq₂' : simplicialJoinInr _ _ ≫ (q₂ ≫ F) = SSet.const (F.app (op ⦋0⦌) g) := by
      rw [← Category.assoc, hq₂, SSet.const_comp]
    (SSet.mapHomotopyCategory F).map (BandedRelativeGerbe.localLimitConeApexIso hq₁ hlim₁ hq₂ hlim₂).hom =
      eqToHom (congrArg HomotopyCategory.mk (by rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl)) ≫
      (BandedRelativeGerbe.localLimitConeApexIso hq₁' hlim₁' hq₂' hlim₂').hom ≫
      eqToHom (congrArg HomotopyCategory.mk (by rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl)) := by
  intro hq₁' hq₂'
  let : (simplicialOvercategory (SSet.const g : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) g) :
      (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Z)).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨em, hem⟩ := exists_edge_of_homotopyCategory_hom
    (BandedGerbeCompatibility.limitConeIso hq₁ hlim₁ hq₂ hlim₂).hom
  let post := simplicialOvercategoryPostcomp (SSet.const g : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y) F
  have hbase : (SSet.const g : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y) ≫ F =
      SSet.const (F.app (op ⦋0⦌) g) := SSet.const_comp _ _
  let Φ := post ≫ (eqToIso (congrArg simplicialOvercategory hbase)).hom
  have hΦ_v {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
      (hq : simplicialJoinInr _ _ ≫ q = SSet.const g)
      (hq' : simplicialJoinInr _ _ ≫ (q ≫ F) = SSet.const (F.app (op ⦋0⦌) g)) :
      Φ.app (op ⦋0⦌) (coneSliceVertex q hq) = coneSliceVertex (q ≫ F) hq' := by
    have key {d₁ d₂ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Z} (hd : d₁ = d₂)
        (q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Z)
        (h₁ : simplicialJoinInr _ _ ≫ q' = d₁) (h₂ : simplicialJoinInr _ _ ≫ q' = d₂) :
        (eqToIso (congrArg simplicialOvercategory hd)).hom.app (op ⦋0⦌) (coneSliceVertex q' h₁) =
          coneSliceVertex q' h₂ := by subst hd; rfl
    have hpost : post.app (op ⦋0⦌) (coneSliceVertex q hq) =
        coneSliceVertex (q ≫ F) (by rw [← Category.assoc, hq]) := by
      apply (simplicialOvercategoryVertexEquiv _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val,
        coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change ((eqToIso (congrArg simplicialOvercategory hbase)).hom.app (op ⦋0⦌))
      (post.app (op ⦋0⦌) (coneSliceVertex q hq)) = _
    rw [hpost]
    exact key hbase _ _ _
  have hΦ_proj : Φ ≫ simplicialOvercategoryProjection (SSet.const (F.app (op ⦋0⦌) g)) =
      simplicialOvercategoryProjection (SSet.const g) ≫ F := by
    have key {d₁ d₂ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Z} (hd : d₁ = d₂) :
        (eqToIso (congrArg simplicialOvercategory hd)).hom ≫
          simplicialOvercategoryProjection d₂ = simplicialOvercategoryProjection d₁ := by
      subst hd; simp
    dsimp only [Φ]
    rw [Category.assoc, key hbase, simplicialOvercategoryPostcomp_projection]
  have t₂ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hlim₂' hq₂'))).isTerminal_homotopyCategory.some
  have hΦ_eq : homMk ((em.map Φ).ofEq (hΦ_v hq₁ hq₁') (hΦ_v hq₂ hq₂')) =
      (BandedGerbeCompatibility.limitConeIso hq₁' hlim₁' hq₂' hlim₂').hom := t₂.hom_ext _ _
  dsimp only [BandedRelativeGerbe.localLimitConeApexIso,
    BandedRelativeGerbe.localHomotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
  rw [← hem, ← hΦ_eq, BandedRelativeGerbe.local_homotopyCategoryMap_homMk,
    BandedRelativeGerbe.local_homotopyCategoryMap_homMk, Functor.map_comp, Functor.map_comp,
    SSet.mapHomotopyCategory_map_homMk]
  have hedge : ((em.map (simplicialOvercategoryProjection (SSet.const g))).map F).edge =
      (((em.map Φ).ofEq (hΦ_v hq₁ hq₁') (hΦ_v hq₂ hq₂')).map
        (simplicialOvercategoryProjection (SSet.const (F.app (op ⦋0⦌) g)))).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ_proj (op ⦋1⦌)) em.edge).symm
  rw [homMk_eq_of_edge_eq hedge, eqToHom_map, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any functor `F : Y ⟶ Z` between `∞`-topoi that preserves limit diagrams preserves
`inducedCotensorMap` up to the canonical apex identifications. -/
private theorem map_inducedCotensorMap_of_preservesLimits {Y Z : SSet.{u + 1}}
    [Y.Quasicategory] [Z.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (hZ : IsInfinityTopos.{u, u + 1} Z)
    (F : Y ⟶ Z)
    (hF : ∀ {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y},
      IsLimitDiagram q → IsLimitDiagram (q ≫ F))
    {g₁ g₂ : Y _⦋0⦌}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const g₁) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const g₂) (hlim₂ : IsLimitDiagram q₂)
    (f : HomotopyCategory.mk g₁ ⟶ HomotopyCategory.mk g₂) :
    have hq₁' : simplicialJoinInr _ _ ≫ (q₁ ≫ F) = SSet.const (F.app (op ⦋0⦌) g₁) := by
      rw [← Category.assoc, hq₁, SSet.const_comp]
    have hq₂' : simplicialJoinInr _ _ ≫ (q₂ ≫ F) = SSet.const (F.app (op ⦋0⦌) g₂) := by
      rw [← Category.assoc, hq₂, SSet.const_comp]
    (SSet.mapHomotopyCategory F).map
        (BandedRelativeGerbe.inducedCotensorMap hY hq₁ hlim₁ hq₂ hlim₂ f) =
      eqToHom (congrArg HomotopyCategory.mk (by rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl)) ≫
      BandedRelativeGerbe.inducedCotensorMap hZ hq₁' (hF hlim₁) hq₂' (hF hlim₂)
        ((SSet.mapHomotopyCategory F).map f) ≫
      eqToHom (congrArg HomotopyCategory.mk (by rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl)) := by
  intro hq₁' hq₂'
  obtain ⟨e0, he0⟩ := exists_edge_of_homotopyCategory_hom f
  let e : Edge g₁ g₂ := e0.ofEq rfl rfl
  have he : homMk e = f := he0
  obtain ⟨Q, hQ, hQlim, hQ₀, hQ₁⟩ := BandedGerbeCompatibility.exists_sphereCotensorArrowCone hY n e
  let Q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj Z := Q ≫ (ihom (Δ[1] : SSet.{u + 1})).map F
  have hmap_arrow (i : Fin 2) : (ihom (Δ[1] : SSet.{u + 1})).map F ≫ arrowEndpoint Z i =
      arrowEndpoint Y i ≫ F :=
    ihom_map_comp_evalAtVertex (stdSimplex.obj₀Equiv.symm i) F
  have hQ'_0 : Q' ≫ arrowEndpoint Z 0 = (Q ≫ arrowEndpoint Y 0) ≫ F := by
    dsimp only [Q']; rw [Category.assoc, hmap_arrow 0, ← Category.assoc]
  have hQ'_1 : Q' ≫ arrowEndpoint Z 1 = (Q ≫ arrowEndpoint Y 1) ≫ F := by
    dsimp only [Q']; rw [Category.assoc, hmap_arrow 1, ← Category.assoc]
  have hQ'lim₀ : IsLimitDiagram (Q' ≫ arrowEndpoint Z 0) := hQ'_0 ▸ hF hQ₀
  have hQ'lim₁ : IsLimitDiagram (Q' ≫ arrowEndpoint Z 1) := hQ'_1 ▸ hF hQ₁
  have hQ'lim : IsLimitDiagram Q' := isLimitDiagram_functor_of_pointwise Q' fun a ↦ by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases i
    · exact hQ'lim₀
    · exact hQ'lim₁
  have hmap_v {a b : Y _⦋0⦌} (e' : Edge a b) :
      ((ihom (Δ[1] : SSet.{u + 1})).map F).app (op ⦋0⦌) (arrowVertexOfEdge e') =
      arrowVertexOfEdge (e'.map F) := by
    rw [← BandedRelativeGerbe.local_functionSpaceVertexEquiv_eq_arrowVertexOfEdge,
      ← BandedRelativeGerbe.local_functionSpaceVertexEquiv_eq_arrowVertexOfEdge]
    have h1 : ((ihom (Δ[1] : SSet.{u + 1})).map F).app (op ⦋0⦌)
        (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) Y (SSet.yonedaEquiv.symm e'.edge)) =
        SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) Z
          (SSet.yonedaEquiv.symm e'.edge ≫ F) := by
      simp only [SSet.functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
        Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, ← SSet.yonedaEquiv_comp]
      congr 1
    rw [h1, SSet.yonedaEquiv_symm_comp]; rfl
  have hQ'_base : simplicialJoinInr _ _ ≫ Q' = SSet.const (arrowVertexOfEdge (e.map F)) := by
    dsimp only [Q']; rw [← Category.assoc, hQ, SSet.const_comp, hmap_v e]
  have hf' : homMk (e.map F) = (SSet.mapHomotopyCategory F).map f := by
    rw [← he, SSet.mapHomotopyCategory_map_homMk]
  rw [BandedRelativeGerbe.inducedCotensorMap_eq hY hq₁ hlim₁ hq₂ hlim₂ he hQ hQlim hQ₀ hQ₁,
    BandedRelativeGerbe.inducedCotensorMap_eq hZ hq₁' (hF hlim₁) hq₂' (hF hlim₂) hf'
      hQ'_base hQ'lim hQ'lim₀ hQ'lim₁,
    Functor.map_comp, Functor.map_comp,
    map_localLimitConeApexIso F hq₁ hlim₁ _ hQ₀ (hF hlim₁) (hF hQ₀),
    map_localLimitConeApexIso F _ hQ₁ hq₂ hlim₂ (hF hQ₁) (hF hlim₂),
    SSet.mapHomotopyCategory_map_homMk]
  have hapex_edge : ((BandedRelativeGerbe.localSphereCotensorApexEdge Q).map F).edge =
      (BandedRelativeGerbe.localSphereCotensorApexEdge Q').edge := by
    change (F.app (op ⦋1⦌)) (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q))).edge =
      (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q'))).edge
    have h1 : SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q') =
        ((ihom (Δ[1] : SSet.{u + 1})).map F).app (op ⦋0⦌)
          (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q)) := by
      dsimp only [Q']; rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rw [h1]
    set v := SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q)
    have hv : v = arrowVertexOfEdge (arrowVertexEdge v) :=
      arrowVertex_ext (BandedRelativeGerbe.local_arrowVertexEdge_arrowVertexOfEdge _).symm
    conv_rhs => rw [hv]
    rw [hmap_v (arrowVertexEdge v), BandedRelativeGerbe.local_arrowVertexEdge_arrowVertexOfEdge]; rfl
  have hIsoEq {a : Z _⦋0⦌} {r₁ r₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Z}
      (heq : r₁ = r₂) (hr₁ : simplicialJoinInr _ _ ≫ r₁ = SSet.const a) (hl₁ : IsLimitDiagram r₁)
      (hr₂ : simplicialJoinInr _ _ ≫ r₂ = SSet.const a) (hl₂ : IsLimitDiagram r₂) :
      (BandedRelativeGerbe.localLimitConeApexIso hr₁ hl₁ hr₂ hl₂).hom =
        eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) heq) := by
    subst heq; rw [BandedRelativeGerbe.localLimitConeApexIso_refl, eqToHom_refl]
  rw [homMk_eq_of_edge_eq hapex_edge]
  have hL : (BandedRelativeGerbe.localLimitConeApexIso hq₁' (hF hlim₁)
        (by rw [← Category.assoc, BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ, SSet.const_comp])
        (hF hQ₀)).hom ≫
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hQ'_0.symm) =
      (BandedRelativeGerbe.localLimitConeApexIso hq₁' (hF hlim₁)
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ'_base) hQ'lim₀).hom := by
    rw [← hIsoEq hQ'_0.symm
      (by rw [← Category.assoc, BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ, SSet.const_comp])
      (hF hQ₀)
      (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ'_base)
      hQ'lim₀,
      BandedRelativeGerbe.localLimitConeApexIso_trans]
  have hR : eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hQ'_1) ≫
      (BandedRelativeGerbe.localLimitConeApexIso
        (by rw [← Category.assoc, BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ, SSet.const_comp])
        (hF hQ₁) hq₂' (hF hlim₂)).hom =
      (BandedRelativeGerbe.localLimitConeApexIso
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ'_base) hQ'lim₁
        hq₂' (hF hlim₂)).hom := by
    rw [← hIsoEq hQ'_1
      (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ'_base)
      hQ'lim₁
      (by rw [← Category.assoc, BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ, SSet.const_comp])
      (hF hQ₁),
      BandedRelativeGerbe.localLimitConeApexIso_trans]
  rw [← hL, ← hR]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Pullback naturality of `inducedCotensorMap` along any `SlicePullback P`. -/
private theorem inducedCotensorMap_pullback {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ} {S' S : X _⦋0⦌} {h : Edge S' S}
    (P : SlicePullback (SSet.const S') (SSet.const S) (SSet.yonedaEquiv.symm h.edge))
    {g₁ g₂ : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const g₁) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const g₂) (hlim₂ : IsLimitDiagram q₂)
    (f : HomotopyCategory.mk g₁ ⟶ HomotopyCategory.mk g₂) :
    let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (SSet.const S' : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have hq₁' : simplicialJoinInr _ _ ≫ (q₁ ≫ P.functor) = SSet.const (P.functor.app (op ⦋0⦌) g₁) := by
      rw [← Category.assoc, hq₁, SSet.const_comp]
    have hq₂' : simplicialJoinInr _ _ ≫ (q₂ ≫ P.functor) = SSet.const (P.functor.app (op ⦋0⦌) g₂) := by
      rw [← Category.assoc, hq₂, SSet.const_comp]
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S'))).map
      (BandedRelativeGerbe.inducedCotensorMap (isInfinityTopos_simplicialOvercategory hX S')
        hq₁' (P.isLimitDiagram_comp_functor hlim₁) hq₂' (P.isLimitDiagram_comp_functor hlim₂)
        ((SSet.mapHomotopyCategory P.functor).map f)) ≫
      eqToHom (congrArg (fun z ↦ HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋0⦌) z))
        (by rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl)) ≫
      homMk (P.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₂))) =
    eqToHom (congrArg (fun z ↦ HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋0⦌) z))
        (by rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl)) ≫
      homMk (P.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₁))) ≫
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
        (BandedRelativeGerbe.inducedCotensorMap (isInfinityTopos_simplicialOvercategory hX S)
          hq₁ hlim₁ hq₂ hlim₂ f) := by
  intro _ _ hq₁' hq₂'
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const S' : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have h1 := map_inducedCotensorMap_of_preservesLimits
    (isInfinityTopos_simplicialOvercategory hX S) (isInfinityTopos_simplicialOvercategory hX S')
    P.functor (fun hl ↦ P.isLimitDiagram_comp_functor hl) hq₁ hlim₁ hq₂ hlim₂ f
  have hnat := slicePullback_homMk_edge_naturality P
    (BandedRelativeGerbe.inducedCotensorMap (isInfinityTopos_simplicialOvercategory hX S)
      hq₁ hlim₁ hq₂ hlim₂ f)
  dsimp only [SlicePullback.fibreFunctor] at hnat
  rw [BandedGerbeMappingSpaces.mapHomotopyCategory_comp_map, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.comp_id] at hnat
  rw [h1, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at hnat
  have heq1 : SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (q₁ ≫ P.functor)) =
      P.functor.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₁)) := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  have h2 := congrArg (eqToHom (congrArg (fun z ↦ HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋0⦌) z)) heq1.symm) ≫ ·) hnat
  simpa only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.assoc] using h2

/-! ### Part 5c.2: `sliceComparison` via `ArrowsOver` and 2-simplex pasting -/

/-- Lift an edge `α : Edge w p` of `Fun(Δ¹, X)` (over `h := α.map (arrowEndpoint X 1)`) to an
edge in `ArrowsOver h` from `ofSource h (overcategoryVertex (arrowVertexEdge w))` to
`ofTarget h (overcategoryVertex (arrowVertexEdge p))`. -/
private def overEdgeOfArrowEdge {X : SSet.{u}} {w p : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌}
    (α : Edge w p) :
    let h : Edge ((arrowEndpoint X 1).app (op ⦋0⦌) w) ((arrowEndpoint X 1).app (op ⦋0⦌) p) :=
      α.map (arrowEndpoint X 1)
    Edge ((ArrowsOver.ofSource h).app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w)))
      ((ArrowsOver.ofTarget h).app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge p))) :=
  let h : Edge ((arrowEndpoint X 1).app (op ⦋0⦌) w) ((arrowEndpoint X 1).app (op ⦋0⦌) p) :=
    α.map (arrowEndpoint X 1)
  have hcond : SSet.yonedaEquiv.symm α.edge ≫ arrowEndpoint X 1 =
      𝟙 (Δ[1] : SSet.{u}) ≫ SSet.yonedaEquiv.symm h.edge := by
    rw [Category.id_comp, SSet.yonedaEquiv_symm_comp]; rfl
  have hv_eq (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
      v = (overcategoryArrow (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) v))).app (op ⦋0⦌)
        (overcategoryVertex (arrowVertexEdge v)) :=
    arrowVertex_ext (((arrowVertexEdge_overcategoryArrow (overcategoryVertex (arrowVertexEdge v))).trans
      (overVertexEdgeStruct_overcategoryVertex (arrowVertexEdge v))).symm)
  Edge.mk (SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm α.edge) (𝟙 _) hcond))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, α.δ_one_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_comp, ← NatTrans.comp_app_apply, ArrowsOver.ofSource_toArrow]
        exact congrArg SSet.yonedaEquiv.symm (hv_eq w)
      · rw [Category.assoc, pullback.lift_snd, SSet.yonedaEquiv_symm_comp,
          ← NatTrans.comp_app_apply, ArrowsOver.ofSource_toInterval, Category.comp_id,
          stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_symm_zero]; rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, α.δ_zero_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_comp, ← NatTrans.comp_app_apply, ArrowsOver.ofTarget_toArrow]
        exact congrArg SSet.yonedaEquiv.symm (hv_eq p)
      · rw [Category.assoc, pullback.lift_snd, SSet.yonedaEquiv_symm_comp,
          ← NatTrans.comp_app_apply, ArrowsOver.ofTarget_toInterval, Category.comp_id,
          stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_symm_zero]; rfl)

private theorem yonedaEquiv_symm_overEdgeOfArrowEdge {X : SSet.{u}}
    {w p : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌} (α : Edge w p) :
    SSet.yonedaEquiv.symm (overEdgeOfArrowEdge α).edge ≫
      ArrowsOver.toArrow (α.map (arrowEndpoint X 1)) = SSet.yonedaEquiv.symm α.edge := by
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift _ _ _)) ≫ _ = _
  rw [Equiv.symm_apply_apply, pullback.lift_fst]

private theorem overEdgeOfArrowEdge_map_source {X : SSet.{u}}
    {w p : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌} (α : Edge w p) :
    ((overEdgeOfArrowEdge α).map (ArrowsOver.source (α.map (arrowEndpoint X 1)))).edge =
      (α.map (arrowEndpoint X 0)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ArrowsOver.source, ← Category.assoc,
    yonedaEquiv_symm_overEdgeOfArrowEdge, SSet.yonedaEquiv_symm_comp]
  rfl

private theorem isCartesianEdge_overEdgeOfArrowEdge_iff {X : SSet.{u}} [X.Quasicategory]
    (hCart : IsCartesianFibration (arrowEndpoint X 1))
    {w p : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌} (α : Edge w p) :
    IsCartesianEdge (ArrowsOver.toInterval (α.map (arrowEndpoint X 1)))
        (SSet.yonedaEquiv.symm (overEdgeOfArrowEdge α).edge) ↔
      IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm α.edge) := by
  have h := hCart.isCartesianEdge_iff_of_isPullback
    (IsPullback.of_hasPullback (arrowEndpoint X 1)
      (SSet.yonedaEquiv.symm (α.map (arrowEndpoint X 1)).edge))
    (SSet.yonedaEquiv.symm (overEdgeOfArrowEdge α).edge)
  rwa [yonedaEquiv_symm_overEdgeOfArrowEdge] at h

/-- Given an edge `α : Edge w p` in `Fun(Δ¹, X)` (with base edge `h := α.map (arrowEndpoint X 1)`)
and a pullback functor `P` along `h`, the canonical comparison morphism
`sliceComparison P α : g_w ⟶ P.functor g_p` in `h(X_{/S})`, uniquely determined by
`ofSource(sliceComparison P α) ≫ P.overEdge g_p = overEdgeOfArrowEdge α` in `h(ArrowsOver h)`. -/
def sliceComparison {X : SSet.{u}} [X.Quasicategory]
    {w p : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌} (α : Edge w p)
    (P : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p))
      (SSet.yonedaEquiv.symm (α.map (arrowEndpoint X 1)).edge)) :
    let : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w) :
        (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    HomotopyCategory.mk (overcategoryVertex (arrowVertexEdge w)) ⟶
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge p))) :=
  let h := α.map (arrowEndpoint X 1)
  let φ_over := (P.existsUnique_comp_overEdge (homMk (overEdgeOfArrowEdge α))).choose
  ((ArrowsOver.bijective_map_ofSource (e := h)
    (overcategoryVertex (arrowVertexEdge w))
    (P.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge p)))).2 φ_over).choose

private theorem sliceComparison_spec {X : SSet.{u}} [X.Quasicategory]
    {w p : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌} (α : Edge w p)
    (P : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p))
      (SSet.yonedaEquiv.symm (α.map (arrowEndpoint X 1)).edge)) :
    homotopyCategoryMap (ArrowsOver.ofSource (α.map (arrowEndpoint X 1))) (sliceComparison α P) ≫
      homMk (P.overEdge (overcategoryVertex (arrowVertexEdge p))) =
      homMk (overEdgeOfArrowEdge α) := by
  dsimp only [sliceComparison]
  rw [((ArrowsOver.bijective_map_ofSource (e := α.map (arrowEndpoint X 1)) _ _).2 _).choose_spec]
  exact (P.existsUnique_comp_overEdge (homMk (overEdgeOfArrowEdge α))).choose_spec.1

private theorem sliceComparison_unique {X : SSet.{u}} [X.Quasicategory]
    {w p : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌} (α : Edge w p)
    (P : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p))
      (SSet.yonedaEquiv.symm (α.map (arrowEndpoint X 1)).edge))
    (φ : HomotopyCategory.mk (overcategoryVertex (arrowVertexEdge w)) ⟶
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge p))))
    (hφ : homotopyCategoryMap (ArrowsOver.ofSource (α.map (arrowEndpoint X 1))) φ ≫
      homMk (P.overEdge (overcategoryVertex (arrowVertexEdge p))) =
      homMk (overEdgeOfArrowEdge α)) :
    φ = sliceComparison α P := by
  apply (ArrowsOver.bijective_map_ofSource (e := α.map (arrowEndpoint X 1)) _ _).1
  exact ((P.existsUnique_comp_overEdge (homMk (overEdgeOfArrowEdge α))).unique hφ
    (sliceComparison_spec α P))

set_option maxHeartbeats 600000 in
/-- For any inner fibration `p : E ⟶ Δ[k]` and vertex `v : Δ[k] _⦋0⦌`, the fiber inclusion
`pullback.fst p (SSet.const v) : pullback p (SSet.const v) ⟶ E` is fully faithful on
`HomotopyCategory`. -/
private theorem bijective_homotopyCategoryMap_pullback_const_stdSimplex
    {E : SSet.{u}} [E.Quasicategory] {k : ℕ} {p : E ⟶ (Δ[k] : SSet.{u})} [InnerFibration p]
    (v : (Δ[k] : SSet.{u}) _⦋0⦌)
    [(pullback p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Δ[k])).Quasicategory] :
    ∀ a b : (pullback p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Δ[k])) _⦋0⦌,
      Function.Bijective
        (homotopyCategoryMap (pullback.fst p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Δ[k]))
          (a := a) (b := b)) := by
  let F := pullback p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Δ[k])
  let j : F ⟶ E := pullback.fst p (SSet.const v)
  have hconst_std {m : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[k])
      (h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1))) : (Δ[0] : SSet.{u}) ⟶ Δ[m]) ≫
        f = SSet.const v)
      (hL : (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last m)) : (Δ[0] : SSet.{u}) ⟶ Δ[m]) ≫
        f = SSet.const v) :
      f = SSet.const v := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    have hv_pt (r : Fin (m + 1))
        (hr : (SSet.const (stdSimplex.obj₀Equiv.symm r) : (Δ[0] : SSet.{u}) ⟶ Δ[m]) ≫ f = SSet.const v) :
        (stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom r = stdSimplex.obj₀Equiv v := by
      have h1 := congrArg (fun g ↦ (stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom (0 : Fin 1)) hr
      have hL1 : (stdSimplex.objEquiv (SSet.yonedaEquiv
          ((SSet.const (stdSimplex.obj₀Equiv.symm r) : (Δ[0] : SSet.{u}) ⟶ Δ[m]) ≫ f))).toOrderHom (0 : Fin 1) =
          (stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom r := by
        have hconst_r : (SSet.const (stdSimplex.obj₀Equiv.symm r) : (Δ[0] : SSet.{u}) ⟶ Δ[m]) =
            stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ r) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective
          rfl
        have hy : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ r) ≫ f) =
            (Δ[k] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ r).op (SSet.yonedaEquiv f) := by
          rw [SSet.yonedaEquiv_comp]
          have hnat := ConcreteCategory.congr_hom
            (f.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ r).op) (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))
          exact hnat
        rw [hconst_r, hy]
        rfl
      rw [hL1, SSet.yonedaEquiv_const] at h1
      exact h1
    have hle : stdSimplex.obj₀Equiv v ≤ (stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom i := by
      rw [← hv_pt 0 h0]
      exact (stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom.monotone (Fin.zero_le i)
    have hge : (stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom i ≤ stdSimplex.obj₀Equiv v := by
      rw [← hv_pt (Fin.last m) hL]
      exact (stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom.monotone (Fin.le_last i)
    exact le_antisymm hge hle
  have hp_v (x : F _⦋0⦌) : p.app (op ⦋0⦌) (j.app (op ⦋0⦌) x) = v := by
    have h1 := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := p) (g := SSet.const v)) (op ⦋0⦌)) x
    have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    simpa only [j, NatTrans.comp_app, types_comp_apply, SSet.const_app, h0, op_id,
      CategoryTheory.Functor.map_id, types_id_apply, ConcreteCategory.hom_ofHom,
      TypeCat.Fun.coe_mk] using h1
  intro a b
  constructor
  · intro f₁ f₂ hf
    obtain ⟨e₁₀, he₁₀⟩ := exists_edge_of_homotopyCategory_hom f₁
    obtain ⟨e₂₀, he₂₀⟩ := exists_edge_of_homotopyCategory_hom f₂
    let e₁ : Edge a b := e₁₀.ofEq rfl rfl
    let e₂ : Edge a b := e₂₀.ofEq rfl rfl
    have he₁ : homMk e₁ = f₁ := he₁₀
    have he₂ : homMk e₂ = f₂ := he₂₀
    have hcompE : homMk (e₁.map j) ≫ homMk (Edge.id (j.app (op ⦋0⦌) b)) = homMk (e₂.map j) := by
      rw [HomotopyCategory.homMk_id, Category.comp_id, ← homotopyCategoryMap_homMk, ← homotopyCategoryMap_homMk, he₁, he₂, hf]
    obtain ⟨c⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcompE
    let σE : (Δ[2] : SSet.{u}) ⟶ E := SSet.yonedaEquiv.symm c.simplex
    have hσE_p : σE ≫ p = SSet.const v := by
      apply hconst_std (σE ≫ p)
      · have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
            SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ stdSimplex.δ (2 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
        rw [h0, Category.assoc, ← Category.assoc (stdSimplex.δ 2), stdSimplex.δ_comp_yonedaEquiv_symm,
          c.d₂, ← stdSimplex.δ_one_eq_const, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
          (e₁.map j).src_eq, SSet.yonedaEquiv_symm_zero, SSet.const_comp, hp_v a]
      · have hL : (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
            SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ stdSimplex.δ (0 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
        rw [hL, Category.assoc, ← Category.assoc (stdSimplex.δ 0), stdSimplex.δ_comp_yonedaEquiv_symm,
          c.d₀, ← stdSimplex.δ_zero_eq_const, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
          (Edge.id (j.app (op ⦋0⦌) b)).tgt_eq, SSet.yonedaEquiv_symm_zero, SSet.const_comp, hp_v b]
    let σF : (Δ[2] : SSet.{u}) ⟶ F := pullback.lift σE (stdSimplex.isTerminalObj₀.from _)
      (by rw [hσE_p, SSet.comp_const])
    have hd_eq (i : Fin 3) {x y : F _⦋0⦌} (e' : Edge x y)
        (he' : stdSimplex.δ i ≫ σE = SSet.yonedaEquiv.symm (e'.map j).edge) :
        F.δ i (SSet.yonedaEquiv σF) = e'.edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, he', Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hcompF : homMk e₁ ≫ homMk (Edge.id b) = homMk e₂ :=
      HomotopyCategory.homMk_comp_homMk
        ⟨SSet.yonedaEquiv σF,
          hd_eq 2 e₁ (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂]),
          hd_eq 0 (Edge.id b) (by
            rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀]
            congr 1
            exact (ConcreteCategory.congr_hom (j.naturality (SimplexCategory.σ (0 : Fin 1)).op) b).symm),
          hd_eq 1 e₂ (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁])⟩
    rw [← he₁, ← he₂, ← hcompF, HomotopyCategory.homMk_id, Category.comp_id]
  · intro g
    obtain ⟨e0, he0⟩ := exists_edge_of_homotopyCategory_hom g
    let e : Edge (j.app (op ⦋0⦌) a) (j.app (op ⦋0⦌) b) := e0.ofEq rfl rfl
    have he : homMk e = g := he0
    have he_p : SSet.yonedaEquiv.symm e.edge ≫ p = SSet.const v := by
      apply hconst_std (SSet.yonedaEquiv.symm e.edge ≫ p)
      · rw [← stdSimplex.δ_one_eq_const, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
          e.src_eq, SSet.yonedaEquiv_symm_zero, SSet.const_comp, hp_v a]
      · rw [show (Fin.last 1 : Fin 2) = 1 from rfl, ← stdSimplex.δ_zero_eq_const, ← Category.assoc,
          stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_zero, SSet.const_comp,
          hp_v b]
    let eF_map : (Δ[1] : SSet.{u}) ⟶ F :=
      pullback.lift (SSet.yonedaEquiv.symm e.edge) (stdSimplex.isTerminalObj₀.from _)
        (by rw [he_p, SSet.comp_const])
    have heF_end (i : Fin 2) (x : F _⦋0⦌) (hx : E.δ i e.edge = j.app (op ⦋0⦌) x) :
        F.δ i (SSet.yonedaEquiv eF_map) = x := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, stdSimplex.δ_comp_yonedaEquiv_symm, hx,
          SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let eF : Edge a b := Edge.mk (SSet.yonedaEquiv eF_map)
      (heF_end 1 a e.src_eq) (heF_end 0 b e.tgt_eq)
    refine ⟨homMk eF, ?_⟩
    rw [homotopyCategoryMap_homMk, ← he]
    congr 1
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv eF_map) ≫ pullback.fst _ _ = _
    rw [Equiv.symm_apply_apply]
    exact pullback.lift_fst _ _ _

/-- An edge over a constant vertex `v : Δ[k] _⦋0⦌` in a Cartesian fibration `p : E ⟶ Δ[k]` is
`p`-Cartesian if and only if it is an isomorphism in `hE`. -/
private theorem isCartesianEdge_iff_isIso_of_const {E : SSet.{u}} {k : ℕ}
    {p : E ⟶ (Δ[k] : SSet.{u})} (hp : IsCartesianFibration p) {x y : E _⦋0⦌} (e : Edge x y)
    (v : (Δ[k] : SSet.{u}) _⦋0⦌) (he : SSet.yonedaEquiv.symm e.edge ≫ p = SSet.const v) :
    have : E.Quasicategory := @quasicategory_of_innerFibration_stdSimplex E k p hp.innerFibration
    IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge) ↔ IsIso (homMk e) := by
  intro _
  have : InnerFibration p := hp.innerFibration
  let F := pullback p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Δ[k])
  have : InnerFibration (pullback.snd p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Δ[k])) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff p).1 inferInstance))
  have : F.Quasicategory := quasicategory_of_innerFibration_stdSimplex (pullback.snd _ _)
  let eF_map : (Δ[1] : SSet.{u}) ⟶ F :=
    pullback.lift (SSet.yonedaEquiv.symm e.edge) (stdSimplex.isTerminalObj₀.from _)
      (by rw [he, SSet.comp_const])
  let eF := Edge.mk' (SSet.yonedaEquiv eF_map)
  have heF_fst : eF_map ≫ pullback.fst p (SSet.const v) = SSet.yonedaEquiv.symm e.edge :=
    pullback.lift_fst _ _ _
  have h1 : IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge) ↔
      IsCartesianEdge (pullback.snd p (SSet.const v)) eF_map := by
    have h := hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p (SSet.const v)) eF_map
    rw [heF_fst] at h
    exact h.symm
  have heF_eq : eF_map = SSet.yonedaEquiv.symm eF.edge := (Equiv.symm_apply_apply _ _).symm
  rw [h1, heF_eq, isCartesianEdge_iff_isIso_homMk_of_isTerminal (pullback.snd p (SSet.const v))
    stdSimplex.isTerminalObj₀ eF]
  have : (pullback p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Δ[k])).Quasicategory :=
    quasicategory_of_innerFibration_stdSimplex (pullback.snd p (SSet.const v))
  have hbi := bijective_homotopyCategoryMap_pullback_const_stdSimplex (E := E) (k := k) (p := p) v
  have hedge : (eF.map (pullback.fst p (SSet.const v))).edge = e.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← heF_eq]
    exact heF_fst
  have hsrc : (pullback.fst p (SSet.const v)).app (op ⦋0⦌) (F.δ 1 (SSet.yonedaEquiv eF_map)) = x := by
    rw [← e.src_eq, ← hedge]; exact SSet.δ_naturality_apply (pullback.fst p (SSet.const v)) 1 eF.edge
  have htgt : (pullback.fst p (SSet.const v)).app (op ⦋0⦌) (F.δ 0 (SSet.yonedaEquiv eF_map)) = y := by
    rw [← e.tgt_eq, ← hedge]; exact SSet.δ_naturality_apply (pullback.fst p (SSet.const v)) 0 eF.edge
  have hmap_eF : (SSet.mapHomotopyCategory (pullback.fst p (SSet.const v))).map (homMk eF) =
      eqToHom (congrArg HomotopyCategory.mk hsrc) ≫ homMk e ≫
      eqToHom (congrArg HomotopyCategory.mk htgt.symm) :=
    (SSet.mapHomotopyCategory_map_homMk (pullback.fst p (SSet.const v)) eF).trans
      (homMk_eq_of_edge_eq hedge)
  constructor
  · intro hIso
    have hIso' : IsIso ((SSet.mapHomotopyCategory (pullback.fst p (SSet.const v))).map (homMk eF)) :=
      inferInstance
    rw [hmap_eF] at hIso'
    have : IsIso (eqToHom (congrArg HomotopyCategory.mk hsrc) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk htgt.symm)) := hIso'
    have : IsIso (eqToHom (congrArg HomotopyCategory.mk hsrc)) :=
      (eqToIso (congrArg HomotopyCategory.mk hsrc)).isIso_hom
    have : IsIso (eqToHom (congrArg HomotopyCategory.mk htgt.symm)) :=
      (eqToIso (congrArg HomotopyCategory.mk htgt.symm)).isIso_hom
    have : IsIso (homMk e ≫ eqToHom (congrArg HomotopyCategory.mk htgt.symm)) :=
      IsIso.of_isIso_comp_left (eqToHom (congrArg HomotopyCategory.mk hsrc)) _
    exact IsIso.of_isIso_comp_right (homMk e) (eqToHom (congrArg HomotopyCategory.mk htgt.symm))
  · intro hIso
    have : IsIso (homMk e) := hIso
    have hIso' : IsIso (homotopyCategoryMap (pullback.fst p (SSet.const v)) (homMk eF)) := by
      change IsIso ((SSet.mapHomotopyCategory (pullback.fst p (SSet.const v))).map (homMk eF))
      rw [hmap_eF]
      exact (eqToIso (congrArg HomotopyCategory.mk hsrc) ≪≫ asIso (homMk e) ≪≫
        eqToIso (congrArg HomotopyCategory.mk htgt.symm)).isIso_hom
    obtain ⟨g, hg⟩ := (hbi _ _).2 (inv (homotopyCategoryMap (pullback.fst p (SSet.const v)) (homMk eF)))
    refine ⟨⟨g, ?_, ?_⟩⟩
    · apply (hbi _ _).1
      rw [homotopyCategoryMap_comp, hg, IsIso.hom_inv_id]
      exact ((SSet.mapHomotopyCategory (pullback.fst p (SSet.const v))).map_id (HomotopyCategory.mk _)).symm
    · apply (hbi _ _).1
      rw [homotopyCategoryMap_comp, hg, IsIso.inv_hom_id]
      exact ((SSet.mapHomotopyCategory (pullback.fst p (SSet.const v))).map_id (HomotopyCategory.mk _)).symm

theorem isIso_sliceComparison_iff {X : SSet.{u}} [X.Quasicategory]
    (hCart : IsCartesianFibration (arrowEndpoint X 1))
    {w p : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌} (α : Edge w p)
    (P : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p))
      (SSet.yonedaEquiv.symm (α.map (arrowEndpoint X 1)).edge)) :
    IsIso (sliceComparison α P) ↔
      IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm α.edge) := by
  let h := α.map (arrowEndpoint X 1)
  let g_w := overcategoryVertex (arrowVertexEdge w)
  let g_p := overcategoryVertex (arrowVertexEdge p)
  have htoInt : IsCartesianFibration (ArrowsOver.toInterval h) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hCart
  have : InnerFibration (ArrowsOver.toInterval h) := htoInt.innerFibration
  rw [← isCartesianEdge_overEdgeOfArrowEdge_iff hCart α]
  constructor
  · intro hIso
    have hIso' : IsIso (homotopyCategoryMap (ArrowsOver.ofSource h) (sliceComparison α P)) :=
      (SSet.mapHomotopyCategory (ArrowsOver.ofSource h)).map_isIso (sliceComparison α P)
    obtain ⟨f_ov, hf_ov⟩ := exists_edge_of_homotopyCategory_hom (sliceComparison α P)
    let f_e := f_ov.map (ArrowsOver.ofSource h)
    have hf_e : homMk f_e = homotopyCategoryMap (ArrowsOver.ofSource h) (sliceComparison α P) := by
      rw [← hf_ov]; rfl
    have hcomp : homMk f_e ≫ homMk (P.overEdge g_p) = homMk (overEdgeOfArrowEdge α) := by
      rw [hf_e]; exact sliceComparison_spec α P
    obtain ⟨c⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
    have hf_iso : IsIso (homMk f_e) := hf_e ▸ hIso'
    have hf_base : SSet.yonedaEquiv.symm f_e.edge ≫ ArrowsOver.toInterval h =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      change SSet.yonedaEquiv.symm (f_ov.map (ArrowsOver.ofSource h)).edge ≫ _ = _
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
        ArrowsOver.ofSource_toInterval, SSet.comp_const]
    have hf_cart : IsCartesianEdge (ArrowsOver.toInterval h) (SSet.yonedaEquiv.symm f_e.edge) :=
      (isCartesianEdge_iff_isIso_of_const htoInt f_e _ hf_base).2 hf_iso
    have hlong := htoInt.isCartesianEdge_first_iff_long (SSet.yonedaEquiv.symm c.simplex)
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀]; exact P.isCartesianEdge_overEdge g_p)
    have h1 := hlong.1 (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂]; exact hf_cart)
    rwa [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁] at h1
  · intro hα_cart
    obtain ⟨ψ_over, hψ_over⟩ := (ArrowsOver.bijective_comp (overEdgeOfArrowEdge α) hα_cart
      (ArrowsOver.ofSource_app_toInterval h _ _)).2 (homMk (P.overEdge g_p))
    dsimp only at hψ_over
    obtain ⟨ψ, hψ⟩ := (ArrowsOver.bijective_map_ofSource (e := h)
      (P.functor.app (op ⦋0⦌) g_p) g_w).2 ψ_over
    refine ⟨⟨ψ, ?_, ?_⟩⟩
    · apply (ArrowsOver.bijective_map_ofSource (e := h) g_w g_w).1
      apply (ArrowsOver.bijective_comp (overEdgeOfArrowEdge α) hα_cart
        (ArrowsOver.ofSource_app_toInterval h _ _)).1
      dsimp only
      rw [homotopyCategoryMap_comp, Category.assoc, hψ, hψ_over, sliceComparison_spec α P,
        show homotopyCategoryMap (ArrowsOver.ofSource h) (𝟙 _) = 𝟙 _ from
          (SSet.mapHomotopyCategory (ArrowsOver.ofSource h)).map_id _, Category.id_comp]
    · apply (ArrowsOver.bijective_map_ofSource (e := h) (P.functor.app (op ⦋0⦌) g_p)
        (P.functor.app (op ⦋0⦌) g_p)).1
      apply (ArrowsOver.bijective_comp (P.overEdge g_p) (P.isCartesianEdge_overEdge g_p)
        (ArrowsOver.ofSource_app_toInterval h _ _)).1
      dsimp only
      rw [homotopyCategoryMap_comp, Category.assoc, sliceComparison_spec α P, hψ, hψ_over,
        show homotopyCategoryMap (ArrowsOver.ofSource h) (𝟙 _) = 𝟙 _ from
          (SSet.mapHomotopyCategory (ArrowsOver.ofSource h)).map_id _, Category.id_comp]

set_option maxHeartbeats 600000 in
/-- Comparing the apex edges of two limit arrow-cones `Q₁, Q₂` on homotopic edges `e₁, e₂` in any
quasicategory `C` where limit cones `qy, qz` on the endpoints exist. -/
private theorem cotensorApexEdge_eq_of_homMk_eq_in_quasicategory
    {C : SSet.{u + 1}} [C.Quasicategory] {n : ℕ} {y z : C _⦋0⦌}
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ C}
    (hqy : simplicialJoinInr _ _ ≫ qy = SSet.const y) (hlimy : IsLimitDiagram qy)
    {qz : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ C}
    (hqz : simplicialJoinInr _ _ ≫ qz = SSet.const z) (hlimz : IsLimitDiagram qz)
    {e₁ e₂ : Edge y z} (he : homMk e₁ = homMk e₂)
    {Q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj C}
    (hQ₁ : simplicialJoinInr _ _ ≫ Q₁ = SSet.const (arrowVertexOfEdge e₁))
    (hQ₁_lim : IsLimitDiagram Q₁) (hQ₁_lim0 : IsLimitDiagram (Q₁ ≫ arrowEndpoint C 0))
    (hQ₁_lim1 : IsLimitDiagram (Q₁ ≫ arrowEndpoint C 1))
    {Q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj C}
    (hQ₂ : simplicialJoinInr _ _ ≫ Q₂ = SSet.const (arrowVertexOfEdge e₂))
    (hQ₂_lim : IsLimitDiagram Q₂) (hQ₂_lim0 : IsLimitDiagram (Q₂ ≫ arrowEndpoint C 0))
    (hQ₂_lim1 : IsLimitDiagram (Q₂ ≫ arrowEndpoint C 1)) :
    (BandedRelativeGerbe.localLimitConeApexIso hqy hlimy
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ₁) hQ₁_lim0).hom ≫
      homMk (BandedRelativeGerbe.localSphereCotensorApexEdge Q₁) ≫
      (BandedRelativeGerbe.localLimitConeApexIso
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ₁) hQ₁_lim1 hqz hlimz).hom =
    (BandedRelativeGerbe.localLimitConeApexIso hqy hlimy
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ₂) hQ₂_lim0).hom ≫
      homMk (BandedRelativeGerbe.localSphereCotensorApexEdge Q₂) ≫
      (BandedRelativeGerbe.localLimitConeApexIso
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ₂) hQ₂_lim1 hqz hlimz).hom := by
  have hcomp : homMk (Edge.id y) ≫ homMk e₁ = homMk e₂ := by
    rw [HomotopyCategory.homMk_id, Category.id_comp, he]
  obtain ⟨c⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ C := SSet.yonedaEquiv.symm c.simplex
  let vσ := SSet.functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) C σ
  have : (∂Δ[n + 1] : SSet.{u + 1}).Finite := inferInstance
  obtain ⟨R_raw, hRbase_raw, _, hRpt_raw⟩ :=
    exists_pointwiseLimitDiagram (K := (∂Δ[n + 1] : SSet.{u + 1})) (A := (Δ[2] : SSet.{u + 1}))
      (C := C) (SSet.const vσ) (fun a ↦ by
        have ha_eq : (SSet.const vσ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ _) ≫ evalAtVertex a C =
            SSet.const (σ.app (op ⦋0⦌) a) := by
          rw [SSet.const_comp]; congr 1; exact evalAtVertex_app_functionSpaceVertexEquiv σ a
        rw [ha_eq]
        obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
        fin_cases j
        · dsimp only [Fin.zero_eta]
          have hv : σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) = y := by
            have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) =
                stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
              apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; apply stdSimplex.obj₀Equiv.injective; rfl
            have h2 := congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ σ)) h1
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Category.assoc,
              stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂, stdSimplex.yonedaEquiv_δ_comp,
              Equiv.apply_symm_apply] at h2
            exact h2.trans (Edge.id y).src_eq
          rw [hv]; exact ⟨qy, hqy, hlimy⟩
        · dsimp only [Fin.mk_one]
          have hv : σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) = y := by
            have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) =
                stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
              apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; apply stdSimplex.obj₀Equiv.injective; rfl
            have h2 := congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ σ)) h1
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Category.assoc,
              stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂, stdSimplex.yonedaEquiv_δ_comp,
              Equiv.apply_symm_apply] at h2
            exact h2.trans (Edge.id y).tgt_eq
          rw [hv]; exact ⟨qy, hqy, hlimy⟩
        · dsimp only [Fin.reduceFinMk]
          have hv : σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) = z := by
            have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) =
                stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
              apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; apply stdSimplex.obj₀Equiv.injective; rfl
            have h2 := congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ σ)) h1
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Category.assoc,
              stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀, stdSimplex.yonedaEquiv_δ_comp,
              Equiv.apply_symm_apply] at h2
            exact h2.trans e₁.tgt_eq
          rw [hv]; exact ⟨qz, hqz, hlimz⟩)
  let R : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[2] : SSet.{u + 1})).obj C := R_raw
  have hRbase' : simplicialJoinInr _ _ ≫ R = SSet.const vσ := hRbase_raw
  have hRpt (a : (Δ[2] : SSet.{u + 1}) _⦋0⦌) : IsLimitDiagram (R ≫ evalAtVertex a C) := hRpt_raw a
  let faceMap (j : Fin 3) := (MonoidalClosed.pre (stdSimplex.δ j)).app C
  let apexR := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ≫ R)
  let τR := (SSet.functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) C).symm apexR
  let Rface (j : Fin 3) : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj C := R ≫ faceMap j
  have hRface_base (j : Fin 3) {a b : C _⦋0⦌} (ej : Edge a b)
      (hj : stdSimplex.δ j ≫ σ = SSet.yonedaEquiv.symm ej.edge) :
      simplicialJoinInr _ _ ≫ Rface j = SSet.const (arrowVertexOfEdge ej) := by
    dsimp only [Rface, faceMap]
    rw [← Category.assoc, hRbase', SSet.const_comp, SSet.functionSpaceVertexEquiv_pre, hj,
      BandedRelativeGerbe.local_functionSpaceVertexEquiv_eq_arrowVertexOfEdge]
  have hRface_lim (j : Fin 3) : IsLimitDiagram (Rface j) ∧
      IsLimitDiagram (Rface j ≫ arrowEndpoint C 0) ∧ IsLimitDiagram (Rface j ≫ arrowEndpoint C 1) := by
    have h0 : IsLimitDiagram (Rface j ≫ arrowEndpoint C 0) := by
      dsimp only [Rface, faceMap]
      rw [Category.assoc, BandedRelativeGerbe.local_pre_comp_arrowEndpoint]; exact hRpt _
    have h1 : IsLimitDiagram (Rface j ≫ arrowEndpoint C 1) := by
      dsimp only [Rface, faceMap]
      rw [Category.assoc, BandedRelativeGerbe.local_pre_comp_arrowEndpoint]; exact hRpt _
    refine ⟨isLimitDiagram_functor_of_pointwise (Rface j) fun a ↦ ?_, h0, h1⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a; fin_cases i <;> assumption
  have hR2_base : simplicialJoinInr _ _ ≫ Rface 2 = SSet.const (arrowVertexOfEdge (Edge.id y)) :=
    hRface_base 2 _ (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂])
  have hR0_base : simplicialJoinInr _ _ ≫ Rface 0 = SSet.const (arrowVertexOfEdge e₁) :=
    hRface_base 0 _ (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀])
  have hR1_base : simplicialJoinInr _ _ ≫ Rface 1 = SSet.const (arrowVertexOfEdge e₂) :=
    hRface_base 1 _ (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁])
  have hτ_edge (j : Fin 3) :
      (BandedRelativeGerbe.localSphereCotensorApexEdge (Rface j)).edge = C.δ j (SSet.yonedaEquiv τR) := by
    change (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ R ≫ faceMap j))).edge = _
    have h1 : SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ R ≫ faceMap j) =
        (faceMap j).app (op ⦋0⦌) apexR := by rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rw [h1, show apexR = SSet.functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) C τR from
      (Equiv.apply_symm_apply _ _).symm, SSet.functionSpaceVertexEquiv_pre]
    have hj : (stdSimplex.δ j ≫ τR) = SSet.yonedaEquiv.symm (C.δ j (SSet.yonedaEquiv τR)) := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
    have hEdge : (Edge.mk' (C.δ j (SSet.yonedaEquiv τR))).edge = C.δ j (SSet.yonedaEquiv τR) := rfl
    rw [hj, ← hEdge, BandedRelativeGerbe.local_functionSpaceVertexEquiv_eq_arrowVertexOfEdge,
      BandedRelativeGerbe.local_arrowVertexEdge_arrowVertexOfEdge]
  have hSwap {e : Edge y z}
      {Pa Pb : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
        (ihom (Δ[1] : SSet.{u + 1})).obj C}
      (hPa : simplicialJoinInr _ _ ≫ Pa = SSet.const (arrowVertexOfEdge e)) (hla : IsLimitDiagram Pa)
      (hla₀ : IsLimitDiagram (Pa ≫ arrowEndpoint C 0)) (hla₁ : IsLimitDiagram (Pa ≫ arrowEndpoint C 1))
      (hPb : simplicialJoinInr _ _ ≫ Pb = SSet.const (arrowVertexOfEdge e)) (hlb : IsLimitDiagram Pb)
      (hlb₀ : IsLimitDiagram (Pb ≫ arrowEndpoint C 0)) (hlb₁ : IsLimitDiagram (Pb ≫ arrowEndpoint C 1)) :
      (BandedRelativeGerbe.localLimitConeApexIso hqy hlimy
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hPb) hlb₀).hom ≫
        homMk (BandedRelativeGerbe.localSphereCotensorApexEdge Pb) ≫
        (BandedRelativeGerbe.localLimitConeApexIso
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hPb) hlb₁ hqz hlimz).hom =
      (BandedRelativeGerbe.localLimitConeApexIso hqy hlimy
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hPa) hla₀).hom ≫
        homMk (BandedRelativeGerbe.localSphereCotensorApexEdge Pa) ≫
        (BandedRelativeGerbe.localLimitConeApexIso
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hPa) hla₁ hqz hlimz).hom := by
    have hNat := BandedRelativeGerbe.local_sphereCotensorApexEdge_natural
      hPa hla hla₀ hla₁ hPb hlb hlb₀ hlb₁
    calc
      _ = ((BandedRelativeGerbe.localLimitConeApexIso hqy hlimy
            (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hPa) hla₀).hom ≫
          (BandedRelativeGerbe.localLimitConeApexIso
            (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hPa) hla₀
            (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hPb) hlb₀).hom) ≫
          homMk (BandedRelativeGerbe.localSphereCotensorApexEdge Pb) ≫
          (BandedRelativeGerbe.localLimitConeApexIso
            (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hPb) hlb₁ hqz hlimz).hom := by
        rw [BandedRelativeGerbe.localLimitConeApexIso_trans]
      _ = (BandedRelativeGerbe.localLimitConeApexIso hqy hlimy
            (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hPa) hla₀).hom ≫
          ((BandedRelativeGerbe.localLimitConeApexIso
            (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hPa) hla₀
            (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hPb) hlb₀).hom ≫
            homMk (BandedRelativeGerbe.localSphereCotensorApexEdge Pb)) ≫
          (BandedRelativeGerbe.localLimitConeApexIso
            (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hPb) hlb₁ hqz hlimz).hom := by
        simp only [Category.assoc]
      _ = (BandedRelativeGerbe.localLimitConeApexIso hqy hlimy
            (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hPa) hla₀).hom ≫
          (homMk (BandedRelativeGerbe.localSphereCotensorApexEdge Pa) ≫
            (BandedRelativeGerbe.localLimitConeApexIso
              (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hPa) hla₁
              (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hPb) hlb₁).hom) ≫
          (BandedRelativeGerbe.localLimitConeApexIso
            (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hPb) hlb₁ hqz hlimz).hom := by
        rw [hNat]
      _ = _ := by simp only [Category.assoc, BandedRelativeGerbe.localLimitConeApexIso_trans]
  have hR2_simpl := BandedRelativeGerbe.local_sphereCotensorApexEdge_id_eq hqy hlimy
    hR2_base (hRface_lim 2).1 (hRface_lim 2).2.1 (hRface_lim 2).2.2
  have hL := hSwap hR0_base (hRface_lim 0).1 (hRface_lim 0).2.1 (hRface_lim 0).2.2
    hQ₁ hQ₁_lim hQ₁_lim0 hQ₁_lim1
  have hR := hSwap hR1_base (hRface_lim 1).1 (hRface_lim 1).2.1 (hRface_lim 1).2.2
    hQ₂ hQ₂_lim hQ₂_lim0 hQ₂_lim1
  have hEq01 : Rface 2 ≫ arrowEndpoint C 1 = Rface 0 ≫ arrowEndpoint C 0 := by
    dsimp only [Rface, faceMap]
    rw [Category.assoc, Category.assoc, BandedRelativeGerbe.local_pre_comp_arrowEndpoint,
      BandedRelativeGerbe.local_pre_comp_arrowEndpoint]
    exact congrArg (fun v ↦ R ≫ evalAtVertex v C) (stdSimplex.obj₀Equiv.injective rfl)
  have hEq21 : Rface 2 ≫ arrowEndpoint C 0 = Rface 1 ≫ arrowEndpoint C 0 := by
    dsimp only [Rface, faceMap]
    rw [Category.assoc, Category.assoc, BandedRelativeGerbe.local_pre_comp_arrowEndpoint,
      BandedRelativeGerbe.local_pre_comp_arrowEndpoint]
    exact congrArg (fun v ↦ R ≫ evalAtVertex v C) (stdSimplex.obj₀Equiv.injective rfl)
  have hEq02 : Rface 0 ≫ arrowEndpoint C 1 = Rface 1 ≫ arrowEndpoint C 1 := by
    dsimp only [Rface, faceMap]
    rw [Category.assoc, Category.assoc, BandedRelativeGerbe.local_pre_comp_arrowEndpoint,
      BandedRelativeGerbe.local_pre_comp_arrowEndpoint]
    exact congrArg (fun v ↦ R ≫ evalAtVertex v C) (stdSimplex.obj₀Equiv.injective rfl)
  have hTri := BandedRelativeGerbe.local_homMk_triangle_of_simplex (SSet.yonedaEquiv τR)
    (BandedRelativeGerbe.localSphereCotensorApexEdge (Rface 2))
    (BandedRelativeGerbe.localSphereCotensorApexEdge (Rface 0))
    (BandedRelativeGerbe.localSphereCotensorApexEdge (Rface 1))
    (hτ_edge 2) (hτ_edge 0) (hτ_edge 1)
    (congrArg (fun r ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r)) hEq01)
    (congrArg (fun r ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r)) hEq21)
    (congrArg (fun r ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r)) hEq02.symm)
  have hIsoEq {a : C _⦋0⦌} {r₁ r₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ C}
      (heq : r₁ = r₂) (hr₁ : simplicialJoinInr _ _ ≫ r₁ = SSet.const a) (hl₁ : IsLimitDiagram r₁)
      (hr₂ : simplicialJoinInr _ _ ≫ r₂ = SSet.const a) (hl₂ : IsLimitDiagram r₂) :
      (BandedRelativeGerbe.localLimitConeApexIso hr₁ hl₁ hr₂ hl₂).hom =
        eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) heq) := by
    subst heq; rw [BandedRelativeGerbe.localLimitConeApexIso_refl, eqToHom_refl]
  rw [hL, hR]
  have h01 : (BandedRelativeGerbe.localLimitConeApexIso hqy hlimy
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR2_base) (hRface_lim 2).2.2).hom ≫
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq01) =
      (BandedRelativeGerbe.localLimitConeApexIso hqy hlimy
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR0_base) (hRface_lim 0).2.1).hom := by
    rw [← hIsoEq hEq01 (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR2_base)
      (hRface_lim 2).2.2 (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR0_base)
      (hRface_lim 0).2.1, BandedRelativeGerbe.localLimitConeApexIso_trans]
  have h21 : (BandedRelativeGerbe.localLimitConeApexIso hqy hlimy
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR2_base) (hRface_lim 2).2.1).hom ≫
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq21) =
      (BandedRelativeGerbe.localLimitConeApexIso hqy hlimy
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR1_base) (hRface_lim 1).2.1).hom := by
    rw [← hIsoEq hEq21 (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR2_base)
      (hRface_lim 2).2.1 (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR1_base)
      (hRface_lim 1).2.1, BandedRelativeGerbe.localLimitConeApexIso_trans]
  have h02 : eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq02.symm) ≫
      (BandedRelativeGerbe.localLimitConeApexIso
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR0_base) (hRface_lim 0).2.2 hqz hlimz).hom =
      (BandedRelativeGerbe.localLimitConeApexIso
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR1_base) (hRface_lim 1).2.2 hqz hlimz).hom := by
    rw [← hIsoEq hEq02.symm (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR1_base)
      (hRface_lim 1).2.2 (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR0_base)
      (hRface_lim 0).2.2, BandedRelativeGerbe.localLimitConeApexIso_trans]
  have hTri' := congrArg (· ≫ (BandedRelativeGerbe.localLimitConeApexIso
    (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR0_base) (hRface_lim 0).2.2 hqz hlimz).hom) hTri
  simp only [Category.assoc] at hTri'
  rw [← h01, ← hR2_simpl, Category.assoc, Category.assoc, hTri', h02, ← Category.assoc, h21]

/-- Conjugating `homMk e` by `eqToHom` matches `homMk (e.ofEq hx hy)`. -/
theorem homMk_ofEq {C : SSet.{u}} [C.Quasicategory] {x y x' y' : C _⦋0⦌}
    (e : Edge x y) (hx : x = x') (hy : y = y') :
    eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk hy) = homMk (e.ofEq hx hy) :=
  (homMk_eq_of_edge_eq (e₁ := e.ofEq hx hy) (e₂ := e) rfl).symm

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Cotensor compatibility (Property 2 of `exists_sliceComparison_comp_triangle`) factored into a
clean-context helper so `whnf`/`isDefEq` stay fast. -/
private theorem sliceComparison_comp_cotensor {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {S₁ S₂ S₃ : X _⦋0⦌} {b : Edge S₁ S₂} {h₂ : Edge S₂ S₃} {h₁ : Edge S₁ S₃}
    (P_b : SlicePullback (SSet.const S₁) (SSet.const S₂) (SSet.yonedaEquiv.symm b.edge))
    (P₂ : SlicePullback (SSet.const S₂) (SSet.const S₃) (SSet.yonedaEquiv.symm h₂.edge))
    (P₁ : SlicePullback (SSet.const S₁) (SSet.const S₃) (SSet.yonedaEquiv.symm h₁.edge))
    {E₀ : SSet.{u + 1}} [E₀.Quasicategory]
    (J₀ : simplicialOvercategory (SSet.const S₁ : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ E₀)
    (hJ₀_cat : categoricalEquivalences J₀)
    (projE₀ : E₀ ⟶ X)
    (hJ₀_proj : J₀ ≫ projE₀ = simplicialOvercategoryProjection (SSet.const S₁))
    (H_arr : simplicialOvercategory (SSet.const S₃ : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj E₀)
    (hH_arr_0 : H_arr ≫ arrowEndpoint E₀ 0 = P₂.functor ≫ P_b.functor ≫ J₀)
    (hH_arr_1 : H_arr ≫ arrowEndpoint E₀ 1 = P₁.functor ≫ J₀)
    {g₃ : (simplicialOvercategory (SSet.const S₃ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (κ_hom :
      let : (simplicialOvercategory (SSet.const S₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) g₃)) ⟶
        HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) g₃))
    (hκ_H :
      let : (simplicialOvercategory (SSet.const S₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      (SSet.mapHomotopyCategory J₀).map κ_hom =
        homMk ((arrowVertexEdge (H_arr.app (op ⦋0⦌) g₃)).ofEq
          (ConcreteCategory.congr_hom (congr_app hH_arr_0 (op ⦋0⦌)) g₃)
          (ConcreteCategory.congr_hom (congr_app hH_arr_1 (op ⦋0⦌)) g₃)))
    (hRel : ∀ a₃ : (simplicialOvercategory (SSet.const S₃ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌,
      homMk (((arrowVertexEdge (H_arr.app (op ⦋0⦌) a₃)).ofEq
          (ConcreteCategory.congr_hom (congr_app hH_arr_0 (op ⦋0⦌)) a₃)
          (ConcreteCategory.congr_hom (congr_app hH_arr_1 (op ⦋0⦌)) a₃)).map projE₀) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hJ₀_proj (op ⦋0⦌)) (P₁.functor.app (op ⦋0⦌) a₃))) ≫
        homMk (P₁.edge a₃) =
      eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hJ₀_proj (op ⦋0⦌))
            (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) a₃)))) ≫
        homMk (P_b.edge (P₂.functor.app (op ⦋0⦌) a₃)) ≫ homMk (P₂.edge a₃))
    {n : ℕ}
    {q₃ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const S₃ : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hq₃ : simplicialJoinInr _ _ ≫ q₃ = SSet.const g₃) (hlim₃ : IsLimitDiagram q₃) :
    let : (simplicialOvercategory (SSet.const S₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have hq₁₂ : simplicialJoinInr _ _ ≫ ((q₃ ≫ P₂.functor) ≫ P_b.functor) =
        SSet.const (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) g₃)) := by
      rw [← Category.assoc, ← Category.assoc, hq₃, SSet.const_comp, SSet.const_comp]
    have hq₁ : simplicialJoinInr _ _ ≫ (q₃ ≫ P₁.functor) =
        SSet.const (P₁.functor.app (op ⦋0⦌) g₃) := by
      rw [← Category.assoc, hq₃, SSet.const_comp]
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S₁))).map
      (BandedRelativeGerbe.inducedCotensorMap (isInfinityTopos_simplicialOvercategory hX S₁)
        hq₁₂ (P_b.isLimitDiagram_comp_functor (P₂.isLimitDiagram_comp_functor hlim₃))
        hq₁ (P₁.isLimitDiagram_comp_functor hlim₃) κ_hom) ≫
      eqToHom (congrArg (fun z ↦ HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const S₁)).app (op ⦋0⦌) z))
        (by rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl)) ≫
      homMk (P₁.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₃))) =
    eqToHom (congrArg (fun z ↦ HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const S₁)).app (op ⦋0⦌) z))
        (by rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]; rfl)) ≫
      homMk (P_b.edge (P₂.functor.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₃)))) ≫
      homMk (P₂.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₃))) := by
  intro _ hq₁₂ hq₁
  let Y₁ := simplicialOvercategory (SSet.const S₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Y₁.Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const S₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const S₃ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let hY₁ := isInfinityTopos_simplicialOvercategory hX S₁
  let a₃ := SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₃)
  obtain ⟨eκ0, heκ0⟩ := exists_edge_of_homotopyCategory_hom κ_hom
  let eκ : Edge (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) g₃))
      (P₁.functor.app (op ⦋0⦌) g₃) := eκ0.ofEq rfl rfl
  have heκ : homMk eκ = κ_hom := heκ0
  obtain ⟨Qκ, hQκ_base, hQκ_lim, hQκ_0, hQκ_1⟩ :=
    BandedGerbeCompatibility.exists_sphereCotensorArrowCone hY₁ n eκ
  let Q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj E₀ := Qκ ≫ (ihom (Δ[1] : SSet.{u + 1})).map J₀
  let Q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj E₀ := q₃ ≫ H_arr
  have hmap_arrow (i : Fin 2) : (ihom (Δ[1] : SSet.{u + 1})).map J₀ ≫ arrowEndpoint E₀ i =
      arrowEndpoint Y₁ i ≫ J₀ :=
    ihom_map_comp_evalAtVertex (stdSimplex.obj₀Equiv.symm i) J₀
  have hQ₁_0 : Q₁ ≫ arrowEndpoint E₀ 0 = (Qκ ≫ arrowEndpoint Y₁ 0) ≫ J₀ := by
    dsimp only [Q₁]; rw [Category.assoc, hmap_arrow 0, ← Category.assoc]
  have hQ₁_1 : Q₁ ≫ arrowEndpoint E₀ 1 = (Qκ ≫ arrowEndpoint Y₁ 1) ≫ J₀ := by
    dsimp only [Q₁]; rw [Category.assoc, hmap_arrow 1, ← Category.assoc]
  have hQ₂_0 : Q₂ ≫ arrowEndpoint E₀ 0 = ((q₃ ≫ P₂.functor) ≫ P_b.functor) ≫ J₀ := by
    dsimp only [Q₂]; rw [Category.assoc, hH_arr_0, Category.assoc, Category.assoc]
  have hQ₂_1 : Q₂ ≫ arrowEndpoint E₀ 1 = (q₃ ≫ P₁.functor) ≫ J₀ := by
    dsimp only [Q₂]; rw [Category.assoc, hH_arr_1, Category.assoc]
  have hJ₀_lim {r : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y₁}
      (hr : IsLimitDiagram r) : IsLimitDiagram (r ≫ J₀) :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences hJ₀_cat r).2 hr
  have hQ₁_lim0 : IsLimitDiagram (Q₁ ≫ arrowEndpoint E₀ 0) := by
    rw [hQ₁_0]; exact hJ₀_lim hQκ_0
  have hQ₁_lim1 : IsLimitDiagram (Q₁ ≫ arrowEndpoint E₀ 1) := by
    rw [hQ₁_1]; exact hJ₀_lim hQκ_1
  have hQ₁_lim : IsLimitDiagram Q₁ := isLimitDiagram_functor_of_pointwise Q₁ fun a ↦ by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a; fin_cases i <;> assumption
  have hQ₂_lim0 : IsLimitDiagram (Q₂ ≫ arrowEndpoint E₀ 0) := by
    rw [hQ₂_0]; exact hJ₀_lim (P_b.isLimitDiagram_comp_functor (P₂.isLimitDiagram_comp_functor hlim₃))
  have hQ₂_lim1 : IsLimitDiagram (Q₂ ≫ arrowEndpoint E₀ 1) := by
    rw [hQ₂_1]; exact hJ₀_lim (P₁.isLimitDiagram_comp_functor hlim₃)
  have hQ₂_lim : IsLimitDiagram Q₂ := isLimitDiagram_functor_of_pointwise Q₂ fun a ↦ by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a; fin_cases i <;> assumption
  let eH₀_g₃ : Edge (J₀.app (op ⦋0⦌) (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) g₃)))
      (J₀.app (op ⦋0⦌) (P₁.functor.app (op ⦋0⦌) g₃)) :=
    (arrowVertexEdge (H_arr.app (op ⦋0⦌) g₃)).ofEq
      (ConcreteCategory.congr_hom (congr_app hH_arr_0 (op ⦋0⦌)) g₃)
      (ConcreteCategory.congr_hom (congr_app hH_arr_1 (op ⦋0⦌)) g₃)
  have heκ_eq_eH₀ : homMk (eκ.map J₀) = homMk eH₀_g₃ := by
    rw [← SSet.mapHomotopyCategory_map_homMk, heκ]
    exact hκ_H
  let qy₀ := ((q₃ ≫ P₂.functor) ≫ P_b.functor) ≫ J₀
  let qz₀ := (q₃ ≫ P₁.functor) ≫ J₀
  have hqy₀ : simplicialJoinInr _ _ ≫ qy₀ =
      SSet.const (J₀.app (op ⦋0⦌) (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) g₃))) := by
    dsimp only [qy₀]; rw [← Category.assoc, hq₁₂, SSet.const_comp]
  have hqz₀ : simplicialJoinInr _ _ ≫ qz₀ =
      SSet.const (J₀.app (op ⦋0⦌) (P₁.functor.app (op ⦋0⦌) g₃)) := by
    dsimp only [qz₀]; rw [← Category.assoc, hq₁, SSet.const_comp]
  have hlimy₀ : IsLimitDiagram qy₀ :=
    hJ₀_lim (P_b.isLimitDiagram_comp_functor (P₂.isLimitDiagram_comp_functor hlim₃))
  have hlimz₀ : IsLimitDiagram qz₀ := hJ₀_lim (P₁.isLimitDiagram_comp_functor hlim₃)
  have hmap_vJ {a b : Y₁ _⦋0⦌} (e' : Edge a b) :
      ((ihom (Δ[1] : SSet.{u + 1})).map J₀).app (op ⦋0⦌) (arrowVertexOfEdge e') =
      arrowVertexOfEdge (e'.map J₀) := by
    rw [← BandedRelativeGerbe.local_functionSpaceVertexEquiv_eq_arrowVertexOfEdge,
      ← BandedRelativeGerbe.local_functionSpaceVertexEquiv_eq_arrowVertexOfEdge]
    have h1 : ((ihom (Δ[1] : SSet.{u + 1})).map J₀).app (op ⦋0⦌)
        (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1})
          (simplicialOvercategory (SSet.const S₁ : (Δ[0] : SSet.{u + 1}) ⟶ X))
          (SSet.yonedaEquiv.symm e'.edge)) =
        SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) E₀ (SSet.yonedaEquiv.symm e'.edge ≫ J₀) := by
      simp only [SSet.functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
        Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, ← SSet.yonedaEquiv_comp]
      congr 1
    rw [h1, SSet.yonedaEquiv_symm_comp]; rfl
  have hQ₁_base : simplicialJoinInr _ _ ≫ Q₁ = SSet.const (arrowVertexOfEdge (eκ.map J₀)) := by
    dsimp only [Q₁]; rw [← Category.assoc, hQκ_base, SSet.const_comp, hmap_vJ eκ]
  have hQ₂_base : simplicialJoinInr _ _ ≫ Q₂ = SSet.const (arrowVertexOfEdge eH₀_g₃) := by
    dsimp only [Q₂]; rw [← Category.assoc, hq₃, SSet.const_comp]
    congr 1
    exact arrowVertex_ext (BandedRelativeGerbe.local_arrowVertexEdge_arrowVertexOfEdge eH₀_g₃).symm
  have hQ₁_eq_Q₂ := cotensorApexEdge_eq_of_homMk_eq_in_quasicategory hqy₀ hlimy₀ hqz₀ hlimz₀
    heκ_eq_eH₀ hQ₁_base hQ₁_lim hQ₁_lim0 hQ₁_lim1 hQ₂_base hQ₂_lim hQ₂_lim0 hQ₂_lim1
  have hIsoEq {a : E₀ _⦋0⦌} {r₁ r₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ E₀}
      (heq : r₁ = r₂) (hr₁ : simplicialJoinInr _ _ ≫ r₁ = SSet.const a) (hl₁ : IsLimitDiagram r₁)
      (hr₂ : simplicialJoinInr _ _ ≫ r₂ = SSet.const a) (hl₂ : IsLimitDiagram r₂) :
      (BandedRelativeGerbe.localLimitConeApexIso hr₁ hl₁ hr₂ hl₂).hom =
        eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) heq) := by
    subst heq; rw [BandedRelativeGerbe.localLimitConeApexIso_refl, eqToHom_refl]
  have hqy₀_apex : J₀.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (q₃ ≫ P₂.functor) ≫ P_b.functor)) =
      SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qy₀) := by
    dsimp only [qy₀]
    conv_rhs => rw [← Category.assoc, SSet.yonedaEquiv_comp]
  have hqz₀_apex : SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qz₀) =
      J₀.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₃ ≫ P₁.functor)) := by
    dsimp only [qz₀]
    rw [← Category.assoc (simplicialJoinInl _ _) (q₃ ≫ P₁.functor) J₀, SSet.yonedaEquiv_comp]
  have hLHS_J₀ :
      (SSet.mapHomotopyCategory J₀).map
        (BandedRelativeGerbe.inducedCotensorMap hY₁ hq₁₂
          (P_b.isLimitDiagram_comp_functor (P₂.isLimitDiagram_comp_functor hlim₃))
          hq₁ (P₁.isLimitDiagram_comp_functor hlim₃) κ_hom) =
      eqToHom (congrArg HomotopyCategory.mk hqy₀_apex) ≫
      ((BandedRelativeGerbe.localLimitConeApexIso hqy₀ hlimy₀
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ₁_base) hQ₁_lim0).hom ≫
        homMk (BandedRelativeGerbe.localSphereCotensorApexEdge Q₁) ≫
        (BandedRelativeGerbe.localLimitConeApexIso
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ₁_base) hQ₁_lim1 hqz₀ hlimz₀).hom) ≫
      eqToHom (congrArg HomotopyCategory.mk hqz₀_apex) := by
    rw [BandedRelativeGerbe.inducedCotensorMap_eq hY₁ hq₁₂ _ hq₁ _ heκ hQκ_base hQκ_lim hQκ_0 hQκ_1,
      Functor.map_comp, Functor.map_comp,
      map_localLimitConeApexIso J₀ hq₁₂ _ _ hQκ_0 hlimy₀ (hJ₀_lim hQκ_0),
      map_localLimitConeApexIso J₀ _ hQκ_1 hq₁ _ (hJ₀_lim hQκ_1) hlimz₀,
      SSet.mapHomotopyCategory_map_homMk]
    have hapex_edge : ((BandedRelativeGerbe.localSphereCotensorApexEdge Qκ).map J₀).edge =
        (BandedRelativeGerbe.localSphereCotensorApexEdge Q₁).edge := by
      change (J₀.app (op ⦋1⦌)) (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Qκ))).edge =
        (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q₁))).edge
      have h1 : SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q₁) =
          ((ihom (Δ[1] : SSet.{u + 1})).map J₀).app (op ⦋0⦌)
            (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Qκ)) := by
        dsimp only [Q₁]; rw [← Category.assoc, SSet.yonedaEquiv_comp]
      rw [h1]
      set v := SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Qκ)
      have hv : v = arrowVertexOfEdge (arrowVertexEdge v) :=
        arrowVertex_ext (BandedRelativeGerbe.local_arrowVertexEdge_arrowVertexOfEdge _).symm
      conv_rhs => rw [hv]
      rw [hmap_vJ (arrowVertexEdge v), BandedRelativeGerbe.local_arrowVertexEdge_arrowVertexOfEdge]; rfl
    rw [homMk_eq_of_edge_eq hapex_edge]
    have hQκ0_base : simplicialJoinInr _ _ ≫ (Qκ ≫ arrowEndpoint Y₁ 0) ≫ J₀ =
        SSet.const (J₀.app (op ⦋0⦌) (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) g₃))) := by
      rw [← Category.assoc, BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQκ_base,
        SSet.const_comp]
    have hQκ1_base : simplicialJoinInr _ _ ≫ (Qκ ≫ arrowEndpoint Y₁ 1) ≫ J₀ =
        SSet.const (J₀.app (op ⦋0⦌) (P₁.functor.app (op ⦋0⦌) g₃)) := by
      rw [← Category.assoc, BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQκ_base,
        SSet.const_comp]
    have hL : (BandedRelativeGerbe.localLimitConeApexIso hqy₀ hlimy₀ hQκ0_base (hJ₀_lim hQκ_0)).hom ≫
        eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hQ₁_0.symm) =
        (BandedRelativeGerbe.localLimitConeApexIso hqy₀ hlimy₀
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ₁_base) hQ₁_lim0).hom := by
      rw [← hIsoEq hQ₁_0.symm hQκ0_base (hJ₀_lim hQκ_0) _ hQ₁_lim0,
        BandedRelativeGerbe.localLimitConeApexIso_trans]
    have hR : eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hQ₁_1) ≫
        (BandedRelativeGerbe.localLimitConeApexIso hQκ1_base (hJ₀_lim hQκ_1) hqz₀ hlimz₀).hom =
        (BandedRelativeGerbe.localLimitConeApexIso
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ₁_base) hQ₁_lim1 hqz₀ hlimz₀).hom := by
      rw [← hIsoEq hQ₁_1 _ hQ₁_lim1 hQκ1_base (hJ₀_lim hQκ_1),
        BandedRelativeGerbe.localLimitConeApexIso_trans]
    simp only [Category.assoc, eqToHom_trans_assoc]
    rw [← hL, ← hR]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Category.id_comp _
  have hQ₂_apex_edge : (BandedRelativeGerbe.localSphereCotensorApexEdge Q₂).edge =
      (arrowVertexEdge (H_arr.app (op ⦋0⦌) a₃)).edge := by
    change (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₃ ≫ H_arr))).edge = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  have hQ₂_eq0 : SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qy₀) =
      (P₂.functor ≫ P_b.functor ≫ J₀).app (op ⦋0⦌) a₃ := by
    dsimp only [qy₀, a₃]
    rw [← Category.assoc (simplicialJoinInl _ _), SSet.yonedaEquiv_comp,
      ← Category.assoc (simplicialJoinInl _ _), SSet.yonedaEquiv_comp,
      ← Category.assoc (simplicialJoinInl _ _), SSet.yonedaEquiv_comp]
    rfl
  have hQ₂_eq1 : (P₁.functor ≫ J₀).app (op ⦋0⦌) a₃ =
      SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qz₀) := by
    dsimp only [qz₀, a₃]
    rw [← Category.assoc (simplicialJoinInl _ _), SSet.yonedaEquiv_comp,
      ← Category.assoc (simplicialJoinInl _ _), SSet.yonedaEquiv_comp]
    rfl
  have hQ₂_eq :
      (BandedRelativeGerbe.localLimitConeApexIso hqy₀ hlimy₀
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ₂_base) hQ₂_lim0).hom ≫
        homMk (BandedRelativeGerbe.localSphereCotensorApexEdge Q₂) ≫
        (BandedRelativeGerbe.localLimitConeApexIso
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ₂_base) hQ₂_lim1 hqz₀ hlimz₀).hom =
      eqToHom (congrArg HomotopyCategory.mk hQ₂_eq0) ≫
        homMk ((arrowVertexEdge (H_arr.app (op ⦋0⦌) a₃)).ofEq
          (ConcreteCategory.congr_hom (congr_app hH_arr_0 (op ⦋0⦌)) a₃)
          (ConcreteCategory.congr_hom (congr_app hH_arr_1 (op ⦋0⦌)) a₃)) ≫
        eqToHom (congrArg HomotopyCategory.mk hQ₂_eq1) := by
    rw [hIsoEq hQ₂_0.symm hqy₀ hlimy₀ _ hQ₂_lim0, hIsoEq hQ₂_1 _ hQ₂_lim1 hqz₀ hlimz₀,
      homMk_eq_of_edge_eq hQ₂_apex_edge, ← homMk_ofEq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hInd_eq : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S₁))).map
        (BandedRelativeGerbe.inducedCotensorMap hY₁ hq₁₂
          (P_b.isLimitDiagram_comp_functor (P₂.isLimitDiagram_comp_functor hlim₃))
          hq₁ (P₁.isLimitDiagram_comp_functor hlim₃) κ_hom) =
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (congr_app hJ₀_proj (op ⦋0⦌)) _).symm) ≫
      (SSet.mapHomotopyCategory projE₀).map
        ((SSet.mapHomotopyCategory J₀).map
          (BandedRelativeGerbe.inducedCotensorMap hY₁ hq₁₂
            (P_b.isLimitDiagram_comp_functor (P₂.isLimitDiagram_comp_functor hlim₃))
            hq₁ (P₁.isLimitDiagram_comp_functor hlim₃) κ_hom)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (congr_app hJ₀_proj (op ⦋0⦌)) _)) := by
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
      (BandedRelativeGerbe.inducedCotensorMap hY₁ hq₁₂
        (P_b.isLimitDiagram_comp_functor (P₂.isLimitDiagram_comp_functor hlim₃))
        hq₁ (P₁.isLimitDiagram_comp_functor hlim₃) κ_hom)
    rw [← he, SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk,
      SSet.mapHomotopyCategory_map_homMk]
    have hedge : (e.map (simplicialOvercategoryProjection (SSet.const S₁))).edge =
        ((e.map J₀).map projE₀).edge :=
      (ConcreteCategory.congr_hom (congr_app hJ₀_proj (op ⦋1⦌)) e.edge).symm
    rw [homMk_eq_of_edge_eq hedge]
  rw [hInd_eq, hLHS_J₀, hQ₁_eq_Q₂, hQ₂_eq]
  simp only [Functor.map_comp, eqToHom_map, SSet.mapHomotopyCategory_map_homMk,
    Category.assoc, eqToHom_trans_assoc]
  have hA₀ : SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (q₃ ≫ P₂.functor) ≫ P_b.functor) =
      P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) a₃) := by
    dsimp only [a₃]
    rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  have hRel_a₃ := hRel a₃
  have hRel' := congrArg (eqToHom (congrArg HomotopyCategory.mk
      ((congrArg ((simplicialOvercategoryProjection (SSet.const S₁)).app (op ⦋0⦌)) hA₀).trans
        (ConcreteCategory.congr_hom (congr_app hJ₀_proj (op ⦋0⦌))
          (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) a₃))).symm)) ≫ ·) hRel_a₃
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using hRel'

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Property 1 of `exists_sliceComparison_comp_triangle` factored into a clean-context helper. -/
private theorem sliceComparison_comp_property1 {X : SSet.{u + 1}} [X.Quasicategory]
    {w₁ w₂ w₃ : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
    (γ : Edge w₁ w₂) (α₂ : Edge w₂ w₃) (α₁ : Edge w₁ w₃)
    (P_b : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₂))
      (SSet.yonedaEquiv.symm (γ.map (arrowEndpoint X 1)).edge))
    (P₂ : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₂))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₃))
      (SSet.yonedaEquiv.symm (α₂.map (arrowEndpoint X 1)).edge))
    (P₁ : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₃))
      (SSet.yonedaEquiv.symm (α₁.map (arrowEndpoint X 1)).edge))
    {E : SSet.{u + 1}} [E.Quasicategory] {toTri : E ⟶ (Δ[2] : SSet.{u + 1})}
    (i₀ : simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁) : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ E)
    (i₁ : simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₂) : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ E)
    (i₂ : simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₃) : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ E)
    (emb₀ : ArrowsOver (α₂.map (arrowEndpoint X 1)) ⟶ E)
    (emb₁ : ArrowsOver (α₁.map (arrowEndpoint X 1)) ⟶ E)
    (emb₂ : ArrowsOver (γ.map (arrowEndpoint X 1)) ⟶ E)
    (hi₀_emb₁ : ArrowsOver.ofSource (α₁.map (arrowEndpoint X 1)) ≫ emb₁ = i₀)
    (hi₂_emb₁ : ArrowsOver.ofTarget (α₁.map (arrowEndpoint X 1)) ≫ emb₁ = i₂)
    (hi₀_emb₂ : ArrowsOver.ofSource (γ.map (arrowEndpoint X 1)) ≫ emb₂ = i₀)
    (hi₁_emb₂ : ArrowsOver.ofTarget (γ.map (arrowEndpoint X 1)) ≫ emb₂ = i₁)
    (hi₁_emb₀ : ArrowsOver.ofSource (α₂.map (arrowEndpoint X 1)) ≫ emb₀ = i₁)
    (hi₂_emb₀ : ArrowsOver.ofTarget (α₂.map (arrowEndpoint X 1)) ≫ emb₀ = i₂)
    (hbi_i₀ :
      let : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁) : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      ∀ x y, Function.Bijective (homotopyCategoryMap i₀ (a := x) (b := y)))
    (κ_hom :
      let : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁) : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w₃)))) ⟶
        HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w₃))))
    (eH_g₃ : Edge (i₀.app (op ⦋0⦌) (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w₃)))))
      (i₀.app (op ⦋0⦌) (P₁.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w₃)))))
    (hκ_hom :
      let : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁) : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      homotopyCategoryMap i₀ κ_hom = homMk eH_g₃)
    (hE_rel_g₃ :
      homMk eH_g₃ ≫
        homMk (((P₁.overEdge (overcategoryVertex (arrowVertexEdge w₃))).map emb₁).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₂_emb₁ (op ⦋0⦌)) _)) =
      homMk (((P_b.overEdge (P₂.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w₃)))).map emb₂).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _)) ≫
        homMk (((P₂.overEdge (overcategoryVertex (arrowVertexEdge w₃))).map emb₀).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₀ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₂_emb₀ (op ⦋0⦌)) _)))
    (heP₁_cart : IsCartesianEdge toTri (SSet.yonedaEquiv.symm
      ((((P₁.overEdge (overcategoryVertex (arrowVertexEdge w₃))).map emb₁).ofEq
        (ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (congr_app hi₂_emb₁ (op ⦋0⦌)) _))).edge))
    (hσE_tri :
      homMk (((overEdgeOfArrowEdge γ).map emb₂).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _)) ≫
        homMk (((overEdgeOfArrowEdge α₂).map emb₀).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₀ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₂_emb₀ (op ⦋0⦌)) _)) =
      homMk (((overEdgeOfArrowEdge α₁).map emb₁).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₂_emb₁ (op ⦋0⦌)) _))) :
    let : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁) : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₂) : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    sliceComparison γ P_b ≫
        (SSet.mapHomotopyCategory P_b.functor).map (sliceComparison α₂ P₂) ≫ κ_hom =
      sliceComparison α₁ P₁ := by
  intro _ _
  let g₁ := overcategoryVertex (arrowVertexEdge w₁)
  let g₂ := overcategoryVertex (arrowVertexEdge w₂)
  let g₃ := overcategoryVertex (arrowVertexEdge w₃)
  apply (hbi_i₀ _ _).1
  let eP₁_E := ((P₁.overEdge g₃).map emb₁).ofEq
    (ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋0⦌)) _)
    (ConcreteCategory.congr_hom (congr_app hi₂_emb₁ (op ⦋0⦌)) _)
  have hcancel : ∀ {φ ψ : HomotopyCategory.mk (i₀.app (op ⦋0⦌) g₁) ⟶
      HomotopyCategory.mk (i₀.app (op ⦋0⦌) (P₁.functor.app (op ⦋0⦌) g₃))},
      φ ≫ homMk eP₁_E = ψ ≫ homMk eP₁_E → φ = ψ := by
    intro φ ψ hEq
    obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
    obtain ⟨f', rfl⟩ := exists_edge_of_homotopyCategory_hom ψ
    obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom (homMk f ≫ homMk eP₁_E)
    obtain ⟨s⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hk.symm
    obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
      (hEq.symm.trans hk.symm)
    refine homMk_eq_of_isCartesianEdge toTri heP₁_cart s t ?_
    apply SSet.stdSimplex.ext; intro j; fin_cases j
    · have h1 := (SSet.δ_naturality_apply toTri 1 s.simplex).symm.trans
        ((congrArg _ (s.d₁.trans t.d₁.symm)).trans (SSet.δ_naturality_apply toTri 1 t.simplex))
      exact congrArg (fun r : (Δ[2] : SSet.{u + 1}) _⦋1⦌ ↦ SSet.stdSimplex.asOrderHom r 0) h1
    · have h0 := (SSet.δ_naturality_apply toTri 0 s.simplex).symm.trans
        ((congrArg _ (s.d₀.trans t.d₀.symm)).trans (SSet.δ_naturality_apply toTri 0 t.simplex))
      exact congrArg (fun r : (Δ[2] : SSet.{u + 1}) _⦋1⦌ ↦ SSet.stdSimplex.asOrderHom r 0) h0
    · have h0 := (SSet.δ_naturality_apply toTri 0 s.simplex).symm.trans
        ((congrArg _ (s.d₀.trans t.d₀.symm)).trans (SSet.δ_naturality_apply toTri 0 t.simplex))
      exact congrArg (fun r : (Δ[2] : SSet.{u + 1}) _⦋1⦌ ↦ SSet.stdSimplex.asOrderHom r 1) h0
  apply hcancel
  have hRHS : homotopyCategoryMap i₀ (sliceComparison α₁ P₁) ≫ homMk eP₁_E =
      homMk (((overEdgeOfArrowEdge α₁).map emb₁).ofEq
        (ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (congr_app hi₂_emb₁ (op ⦋0⦌)) _)) := by
    have hspec := congrArg (SSet.mapHomotopyCategory emb₁).map (sliceComparison_spec α₁ P₁)
    rw [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at hspec
    have hcomp_i₀ : (SSet.mapHomotopyCategory emb₁).map
        (homotopyCategoryMap (ArrowsOver.ofSource (α₁.map (arrowEndpoint X 1))) (sliceComparison α₁ P₁)) =
        eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋0⦌)) _)) ≫
        homotopyCategoryMap i₀ (sliceComparison α₁ P₁) ≫
        eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋0⦌)) _)).symm := by
      obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (sliceComparison α₁ P₁)
      rw [← he, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk, SSet.mapHomotopyCategory_map_homMk]
      have hmap_e_comp : ((e.map (ArrowsOver.ofSource _)).map emb₁).edge = (e.map i₀).edge :=
        ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋1⦌)) e.edge
      rw [homMk_eq_of_edge_eq hmap_e_comp]
    rw [hcomp_i₀] at hspec
    have hspec' := congrArg (eqToHom (congrArg HomotopyCategory.mk
      (ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋0⦌)) _)).symm ≫ · ≫
      eqToHom (congrArg HomotopyCategory.mk
      (ConcreteCategory.congr_hom (congr_app hi₂_emb₁ (op ⦋0⦌)) _))) hspec
    have h1 : eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋0⦌)) _)).symm ≫
        homMk ((P₁.overEdge g₃).map emb₁) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hi₂_emb₁ (op ⦋0⦌)) _)) = homMk eP₁_E :=
      homMk_ofEq ((P₁.overEdge g₃).map emb₁) _ _
    have h2 := homMk_ofEq ((overEdgeOfArrowEdge α₁).map emb₁)
      (ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom (congr_app hi₂_emb₁ (op ⦋0⦌)) _)
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hspec'
    exact (congrArg (homotopyCategoryMap i₀ (sliceComparison α₁ P₁) ≫ ·) h1.symm).trans
      (hspec'.trans h2)
  have hLHS_step :
      homotopyCategoryMap i₀ (sliceComparison γ P_b ≫
          (SSet.mapHomotopyCategory P_b.functor).map (sliceComparison α₂ P₂) ≫ κ_hom) ≫
        homMk eP₁_E =
      homMk (((overEdgeOfArrowEdge γ).map emb₂).ofEq
        (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _)) ≫
      homMk (((overEdgeOfArrowEdge α₂).map emb₀).ofEq
        (ConcreteCategory.congr_hom (congr_app hi₁_emb₀ (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (congr_app hi₂_emb₀ (op ⦋0⦌)) _)) := by
    rw [homotopyCategoryMap_comp, homotopyCategoryMap_comp, Category.assoc, Category.assoc,
      hκ_hom, hE_rel_g₃]
    obtain ⟨e₂₀, he₂₀⟩ := exists_edge_of_homotopyCategory_hom (sliceComparison α₂ P₂)
    let e₂ : Edge g₂ (P₂.functor.app (op ⦋0⦌) g₃) := e₂₀.ofEq rfl rfl
    have he₂ : homMk e₂ = sliceComparison α₂ P₂ := he₂₀
    have hnat_Pb := congrArg (SSet.mapHomotopyCategory emb₂).map (P_b.homMk_overEdge_naturality e₂)
    rw [Functor.map_comp, Functor.map_comp, SSet.mapHomotopyCategory_map_homMk,
      SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk,
      SSet.mapHomotopyCategory_map_homMk] at hnat_Pb
    have hnat_Pb' :
        homotopyCategoryMap i₀ ((SSet.mapHomotopyCategory P_b.functor).map (sliceComparison α₂ P₂)) ≫
          homMk (((P_b.overEdge (P₂.functor.app (op ⦋0⦌) g₃)).map emb₂).ofEq
            (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)
            (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _)) =
        homMk (((P_b.overEdge g₂).map emb₂).ofEq
            (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)
            (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _)) ≫
          homotopyCategoryMap i₁ (sliceComparison α₂ P₂) := by
      rw [← he₂, SSet.mapHomotopyCategory_map_homMk, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
      have h1 : (((e₂.map P_b.functor).map (ArrowsOver.ofSource _)).map emb₂).edge =
          ((e₂.map P_b.functor).map i₀).edge :=
        ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋1⦌)) (e₂.map P_b.functor).edge
      have h2 : ((e₂.map (ArrowsOver.ofTarget _)).map emb₂).edge = (e₂.map i₁).edge :=
        ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋1⦌)) e₂.edge
      rw [homMk_eq_of_edge_eq h1, homMk_eq_of_edge_eq h2] at hnat_Pb
      have h3 := congrArg (eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)).symm ≫ · ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _))) hnat_Pb.symm
      have ha := homMk_ofEq ((P_b.overEdge (P₂.functor.app (op ⦋0⦌) g₃)).map emb₂)
        (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _)
      have hb := homMk_ofEq ((P_b.overEdge g₂).map emb₂)
        (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _)
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] at h3
      rw [← ha, ← hb]
      simpa only [Category.assoc] using h3
    have hspec_γ :
        homotopyCategoryMap i₀ (sliceComparison γ P_b) ≫
          homMk (((P_b.overEdge g₂).map emb₂).ofEq
            (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)
            (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _)) =
        homMk (((overEdgeOfArrowEdge γ).map emb₂).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _)) := by
      have hspec := congrArg (SSet.mapHomotopyCategory emb₂).map (sliceComparison_spec γ P_b)
      rw [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at hspec
      obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (sliceComparison γ P_b)
      rw [← he, homotopyCategoryMap_homMk, SSet.mapHomotopyCategory_map_homMk] at hspec
      rw [← he, homotopyCategoryMap_homMk]
      have h1 : ((e.map (ArrowsOver.ofSource _)).map emb₂).edge = (e.map i₀).edge :=
        ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋1⦌)) e.edge
      rw [homMk_eq_of_edge_eq h1] at hspec
      have h2 := congrArg (eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)).symm ≫ · ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _))) hspec
      have ha := homMk_ofEq ((P_b.overEdge g₂).map emb₂)
        (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _)
      have hb := homMk_ofEq ((overEdgeOfArrowEdge γ).map emb₂)
        (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _)
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h2
      rw [← ha, ← hb]
      exact h2
    have hspec_α₂ :
        homotopyCategoryMap i₁ (sliceComparison α₂ P₂) ≫
          homMk (((P₂.overEdge g₃).map emb₀).ofEq
            (ConcreteCategory.congr_hom (congr_app hi₁_emb₀ (op ⦋0⦌)) _)
            (ConcreteCategory.congr_hom (congr_app hi₂_emb₀ (op ⦋0⦌)) _)) =
        homMk (((overEdgeOfArrowEdge α₂).map emb₀).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₀ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₂_emb₀ (op ⦋0⦌)) _)) := by
      have hspec := congrArg (SSet.mapHomotopyCategory emb₀).map (sliceComparison_spec α₂ P₂)
      rw [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at hspec
      obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (sliceComparison α₂ P₂)
      rw [← he, homotopyCategoryMap_homMk, SSet.mapHomotopyCategory_map_homMk] at hspec
      rw [← he, homotopyCategoryMap_homMk]
      have h1 : ((e.map (ArrowsOver.ofSource _)).map emb₀).edge = (e.map i₁).edge :=
        ConcreteCategory.congr_hom (congr_app hi₁_emb₀ (op ⦋1⦌)) e.edge
      rw [homMk_eq_of_edge_eq h1] at hspec
      have h2 := congrArg (eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₀ (op ⦋0⦌)) _)).symm ≫ · ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hi₂_emb₀ (op ⦋0⦌)) _))) hspec
      have ha := homMk_ofEq ((P₂.overEdge g₃).map emb₀)
        (ConcreteCategory.congr_hom (congr_app hi₁_emb₀ (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (congr_app hi₂_emb₀ (op ⦋0⦌)) _)
      have hb := homMk_ofEq ((overEdgeOfArrowEdge α₂).map emb₀)
        (ConcreteCategory.congr_hom (congr_app hi₁_emb₀ (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (congr_app hi₂_emb₀ (op ⦋0⦌)) _)
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h2
      rw [← ha, ← hb]
      exact h2
    rw [← Category.assoc (homotopyCategoryMap i₀ ((SSet.mapHomotopyCategory P_b.functor).map _)),
      hnat_Pb', Category.assoc, ← Category.assoc (homotopyCategoryMap i₀ (sliceComparison γ P_b)),
      hspec_γ, hspec_α₂]
  exact hLHS_step.trans (hσE_tri.trans hRHS.symm)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Property 2 wrapper of `exists_sliceComparison_comp_triangle` factored into a clean-context
helper so `whnf` never unfolds the `let`-bound pullback/horn-filler objects. -/
private theorem sliceComparison_comp_property2 {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {w₁ w₂ w₃ : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
    (γ : Edge w₁ w₂) (α₂ : Edge w₂ w₃) (α₁ : Edge w₁ w₃)
    (P_b : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₂))
      (SSet.yonedaEquiv.symm (γ.map (arrowEndpoint X 1)).edge))
    (P₂ : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₂))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₃))
      (SSet.yonedaEquiv.symm (α₂.map (arrowEndpoint X 1)).edge))
    (P₁ : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₃))
      (SSet.yonedaEquiv.symm (α₁.map (arrowEndpoint X 1)).edge))
    {E E₀ : SSet.{u + 1}} [E.Quasicategory] [E₀.Quasicategory]
    (J₀ : simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁) : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ E₀)
    (hJ₀_cat : categoricalEquivalences J₀)
    (jE₀ : E₀ ⟶ E) (srcE : E ⟶ X)
    (i₀ : simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁) : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ E)
    (i₁ : simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₂) : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ E)
    (i₂ : simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₃) : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ E)
    (hJ₀_jE₀ : J₀ ≫ jE₀ = i₀)
    (hJ₀_src : J₀ ≫ jE₀ ≫ srcE = simplicialOvercategoryProjection (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁)))
    (hi₂_src : i₂ ≫ srcE = simplicialOvercategoryProjection (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₃)))
    (hjE₀_bi : ∀ x y, Function.Bijective (homotopyCategoryMap jE₀ (a := x) (b := y)))
    (emb₀ : ArrowsOver (α₂.map (arrowEndpoint X 1)) ⟶ E)
    (emb₁ : ArrowsOver (α₁.map (arrowEndpoint X 1)) ⟶ E)
    (emb₂ : ArrowsOver (γ.map (arrowEndpoint X 1)) ⟶ E)
    (hi₀_emb₁ : ArrowsOver.ofSource (α₁.map (arrowEndpoint X 1)) ≫ emb₁ = i₀)
    (hi₂_emb₁ : ArrowsOver.ofTarget (α₁.map (arrowEndpoint X 1)) ≫ emb₁ = i₂)
    (hi₀_emb₂ : ArrowsOver.ofSource (γ.map (arrowEndpoint X 1)) ≫ emb₂ = i₀)
    (hi₁_emb₂ : ArrowsOver.ofTarget (γ.map (arrowEndpoint X 1)) ≫ emb₂ = i₁)
    (hi₁_emb₀ : ArrowsOver.ofSource (α₂.map (arrowEndpoint X 1)) ≫ emb₀ = i₁)
    (hi₂_emb₀ : ArrowsOver.ofTarget (α₂.map (arrowEndpoint X 1)) ≫ emb₀ = i₂)
    (hemb₁_src : emb₁ ≫ srcE = ArrowsOver.source (α₁.map (arrowEndpoint X 1)))
    (hemb₂_src : emb₂ ≫ srcE = ArrowsOver.source (γ.map (arrowEndpoint X 1)))
    (hemb₀_src : emb₀ ≫ srcE = ArrowsOver.source (α₂.map (arrowEndpoint X 1)))
    (H_arr : simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₃) : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj E₀)
    (hH_arr_0 : H_arr ≫ arrowEndpoint E₀ 0 = P₂.functor ≫ P_b.functor ≫ J₀)
    (hH_arr_1 : H_arr ≫ arrowEndpoint E₀ 1 = P₁.functor ≫ J₀)
    (κ_hom :
      let : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁) : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w₃)))) ⟶
        HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w₃))))
    (eH_g₃ : Edge (i₀.app (op ⦋0⦌) (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w₃)))))
      (i₀.app (op ⦋0⦌) (P₁.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w₃)))))
    (heH_g₃_edge : eH_g₃.edge = ((arrowVertexEdge (H_arr.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w₃)))).map jE₀).edge)
    (hκ_hom :
      let : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁) : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      homotopyCategoryMap i₀ κ_hom = homMk eH_g₃)
    (hE_rel : ∀ z : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₃) : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌,
      homMk (((arrowVertexEdge (H_arr.app (op ⦋0⦌) z)).map jE₀).ofEq
          (by
            have h0 := ConcreteCategory.congr_hom (congr_app hH_arr_0 (op ⦋0⦌)) z
            change jE₀.app (op ⦋0⦌) ((H_arr ≫ arrowEndpoint E₀ 0).app (op ⦋0⦌) z) = _
            rw [h0]; exact ConcreteCategory.congr_hom (congr_app hJ₀_jE₀ (op ⦋0⦌)) _)
          (by
            have h1 := ConcreteCategory.congr_hom (congr_app hH_arr_1 (op ⦋0⦌)) z
            change jE₀.app (op ⦋0⦌) ((H_arr ≫ arrowEndpoint E₀ 1).app (op ⦋0⦌) z) = _
            rw [h1]; exact ConcreteCategory.congr_hom (congr_app hJ₀_jE₀ (op ⦋0⦌)) _)) ≫
        homMk (((P₁.overEdge z).map emb₁).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₂_emb₁ (op ⦋0⦌)) _)) =
      homMk (((P_b.overEdge (P₂.functor.app (op ⦋0⦌) z)).map emb₂).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _)) ≫
        homMk (((P₂.overEdge z).map emb₀).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₀ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₂_emb₀ (op ⦋0⦌)) _)))
    {n : ℕ}
    {q₃ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₃) : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hq₃ : simplicialJoinInr _ _ ≫ q₃ = SSet.const (overcategoryVertex (arrowVertexEdge w₃)))
    (hlim₃ : IsLimitDiagram q₃) :
    let : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁) : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have hq₁₂ : simplicialJoinInr _ _ ≫ ((q₃ ≫ P₂.functor) ≫ P_b.functor) =
        SSet.const (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w₃)))) := by
      rw [← Category.assoc, ← Category.assoc, hq₃, SSet.const_comp, SSet.const_comp]
    have hq₁ : simplicialJoinInr _ _ ≫ (q₃ ≫ P₁.functor) =
        SSet.const (P₁.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w₃))) := by
      rw [← Category.assoc, hq₃, SSet.const_comp]
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁)))).map
      (BandedRelativeGerbe.inducedCotensorMap
        (isInfinityTopos_simplicialOvercategory hX ((arrowEndpoint X 1).app (op ⦋0⦌) w₁))
        hq₁₂ (P_b.isLimitDiagram_comp_functor (P₂.isLimitDiagram_comp_functor hlim₃))
        hq₁ (P₁.isLimitDiagram_comp_functor hlim₃) κ_hom) ≫
      eqToHom (congrArg (fun z ↦ HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁))).app (op ⦋0⦌) z))
        (by rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl)) ≫
      homMk (P₁.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₃))) =
    eqToHom (congrArg (fun z ↦ HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁))).app (op ⦋0⦌) z))
        (by rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]; rfl)) ≫
      homMk (P_b.edge (P₂.functor.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₃)))) ≫
      homMk (P₂.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₃))) := by
  intro _ hq₁₂ hq₁
  let g₃ := overcategoryVertex (arrowVertexEdge w₃)
  have hκ_H : (SSet.mapHomotopyCategory J₀).map κ_hom =
      homMk ((arrowVertexEdge (H_arr.app (op ⦋0⦌) g₃)).ofEq
        (ConcreteCategory.congr_hom (congr_app hH_arr_0 (op ⦋0⦌)) g₃)
        (ConcreteCategory.congr_hom (congr_app hH_arr_1 (op ⦋0⦌)) g₃)) := by
    apply (hjE₀_bi _ _).1
    obtain ⟨eκ0, heκ0⟩ := exists_edge_of_homotopyCategory_hom κ_hom
    let eκ : Edge (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) g₃))
        (P₁.functor.app (op ⦋0⦌) g₃) := eκ0.ofEq rfl rfl
    have heκ : homMk eκ = κ_hom := heκ0
    rw [← heκ, SSet.mapHomotopyCategory_map_homMk, homotopyCategoryMap_homMk,
      homotopyCategoryMap_homMk]
    have h1 : ((eκ.map J₀).map jE₀).edge = (eκ.map i₀).edge :=
      ConcreteCategory.congr_hom (congr_app hJ₀_jE₀ (op ⦋1⦌)) eκ.edge
    have h2 : (((arrowVertexEdge (H_arr.app (op ⦋0⦌) g₃)).ofEq
        (ConcreteCategory.congr_hom (congr_app hH_arr_0 (op ⦋0⦌)) g₃)
        (ConcreteCategory.congr_hom (congr_app hH_arr_1 (op ⦋0⦌)) g₃)).map jE₀).edge =
        eH_g₃.edge := heH_g₃_edge.symm
    have h3 : homMk (eκ.map i₀) = homMk eH_g₃ := by
      rw [← homotopyCategoryMap_homMk, heκ]; exact hκ_hom
    rw [homMk_eq_of_edge_eq h1, homMk_eq_of_edge_eq h2, h3]
  have hRel (a₃ : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₃) : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
      homMk (((arrowVertexEdge (H_arr.app (op ⦋0⦌) a₃)).ofEq
          (ConcreteCategory.congr_hom (congr_app hH_arr_0 (op ⦋0⦌)) a₃)
          (ConcreteCategory.congr_hom (congr_app hH_arr_1 (op ⦋0⦌)) a₃)).map (jE₀ ≫ srcE)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hJ₀_src (op ⦋0⦌)) (P₁.functor.app (op ⦋0⦌) a₃))) ≫
        homMk (P₁.edge a₃) =
      eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hJ₀_src (op ⦋0⦌))
            (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) a₃)))) ≫
        homMk (P_b.edge (P₂.functor.app (op ⦋0⦌) a₃)) ≫ homMk (P₂.edge a₃) := by
    have hE_rel_a₃ := congrArg (SSet.mapHomotopyCategory srcE).map (hE_rel a₃)
    rw [Functor.map_comp, Functor.map_comp, SSet.mapHomotopyCategory_map_homMk,
      SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk,
      SSet.mapHomotopyCategory_map_homMk] at hE_rel_a₃
    have heP₁_src : ((((P₁.overEdge a₃).map emb₁).ofEq
        (ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (congr_app hi₂_emb₁ (op ⦋0⦌)) _)).map srcE).edge = (P₁.edge a₃).edge :=
      (ConcreteCategory.congr_hom (congr_app hemb₁_src (op ⦋1⦌)) (P₁.overEdge a₃).edge).trans
        (P₁.overEdge_map_source a₃)
    have hePb_src : ((((P_b.overEdge (P₂.functor.app (op ⦋0⦌) a₃)).map emb₂).ofEq
        (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _)).map srcE).edge =
        (P_b.edge (P₂.functor.app (op ⦋0⦌) a₃)).edge :=
      (ConcreteCategory.congr_hom (congr_app hemb₂_src (op ⦋1⦌)) (P_b.overEdge _).edge).trans
        (P_b.overEdge_map_source _)
    have heP₂_src : ((((P₂.overEdge a₃).map emb₀).ofEq
        (ConcreteCategory.congr_hom (congr_app hi₁_emb₀ (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (congr_app hi₂_emb₀ (op ⦋0⦌)) _)).map srcE).edge =
        (P₂.edge a₃).edge :=
      (ConcreteCategory.congr_hom (congr_app hemb₀_src (op ⦋1⦌)) (P₂.overEdge a₃).edge).trans
        (P₂.overEdge_map_source a₃)
    let eHa₃ : Edge (i₀.app (op ⦋0⦌) (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) a₃)))
        (i₀.app (op ⦋0⦌) (P₁.functor.app (op ⦋0⦌) a₃)) :=
      ((arrowVertexEdge (H_arr.app (op ⦋0⦌) a₃)).map jE₀).ofEq
        (by
          have h0 := ConcreteCategory.congr_hom (congr_app hH_arr_0 (op ⦋0⦌)) a₃
          change jE₀.app (op ⦋0⦌) ((H_arr ≫ arrowEndpoint E₀ 0).app (op ⦋0⦌) a₃) = _
          rw [h0]; exact ConcreteCategory.congr_hom (congr_app hJ₀_jE₀ (op ⦋0⦌)) _)
        (by
          have h1 := ConcreteCategory.congr_hom (congr_app hH_arr_1 (op ⦋0⦌)) a₃
          change jE₀.app (op ⦋0⦌) ((H_arr ≫ arrowEndpoint E₀ 1).app (op ⦋0⦌) a₃) = _
          rw [h1]; exact ConcreteCategory.congr_hom (congr_app hJ₀_jE₀ (op ⦋0⦌)) _)
    have hMid : homMk (((arrowVertexEdge (H_arr.app (op ⦋0⦌) a₃)).ofEq
        (ConcreteCategory.congr_hom (congr_app hH_arr_0 (op ⦋0⦌)) a₃)
        (ConcreteCategory.congr_hom (congr_app hH_arr_1 (op ⦋0⦌)) a₃)).map (jE₀ ≫ srcE)) =
        eqToHom (congrArg HomotopyCategory.mk
          (congrArg (srcE.app (op ⦋0⦌)) (ConcreteCategory.congr_hom (congr_app hJ₀_jE₀ (op ⦋0⦌)) _))) ≫
        homMk (eHa₃.map srcE) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (congrArg (srcE.app (op ⦋0⦌)) (ConcreteCategory.congr_hom (congr_app hJ₀_jE₀ (op ⦋0⦌)) _)).symm) := by
      refine homMk_eq_of_edge_eq ?_
      rfl
    rw [homMk_eq_of_edge_eq heP₁_src, homMk_eq_of_edge_eq hePb_src,
      homMk_eq_of_edge_eq heP₂_src] at hE_rel_a₃
    rw [hMid]
    have hE' := congrArg (eqToHom (congrArg HomotopyCategory.mk
        (congrArg (srcE.app (op ⦋0⦌)) (ConcreteCategory.congr_hom (congr_app hJ₀_jE₀ (op ⦋0⦌))
          (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) a₃))))) ≫ · ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hi₂_src (op ⦋0⦌)) a₃))) hE_rel_a₃
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using hE'
  exact sliceComparison_comp_cotensor hX P_b P₂ P₁ J₀ hJ₀_cat (jE₀ ≫ srcE) hJ₀_src
    H_arr hH_arr_0 hH_arr_1 κ_hom hκ_H hRel hq₃ hlim₃

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- **2-simplex composition law for `sliceComparison` and `inducedCotensorMap`**.
Given a 2-simplex `σ : Δ[2] ⟶ Fun(Δ¹, X)` with faces `d₂ σ = γ : w₁ ⟶ w₂`, `d₀ σ = α₂ : w₂ ⟶ w₃`,
`d₁ σ = α₁ : w₁ ⟶ w₃` (over `b : S₁ ⟶ S₂`, `h₂ : S₂ ⟶ S₃`, `h₁ : S₁ ⟶ S₃`), and pullback functors
`P_b`, `P₂`, `P₁`, there exists an isomorphism `κ : P_b.functor (P₂.functor g₃) ≅ P₁.functor g₃`
in `h(X_{/S₁})` such that:
1. `sliceComparison γ P_b ≫ P_b.functor(sliceComparison α₂ P₂) ≫ κ.hom = sliceComparison α₁ P₁`;
2. for every limit cone `q₃` on `const g₃` in `X_{/S₃}`,
   `π_{S₁}(inducedCotensorMap κ.hom) ≫ P₁.edge (apex q₃) = P_b.edge (P₂.functor (apex q₃)) ≫ P₂.edge (apex q₃)`. -/
theorem exists_sliceComparison_comp_triangle {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    {w₁ w₂ w₃ : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
    (γ : Edge w₁ w₂) (α₂ : Edge w₂ w₃) (α₁ : Edge w₁ w₃)
    (hγ : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm γ.edge)
    (hα₂ : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm α₂.edge)
    (hα₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm α₁.edge)
    (P_b : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₂))
      (SSet.yonedaEquiv.symm (γ.map (arrowEndpoint X 1)).edge))
    (P₂ : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₂))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₃))
      (SSet.yonedaEquiv.symm (α₂.map (arrowEndpoint X 1)).edge))
    (P₁ : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₃))
      (SSet.yonedaEquiv.symm (α₁.map (arrowEndpoint X 1)).edge)) :
    let S₁ := (arrowEndpoint X 1).app (op ⦋0⦌) w₁
    let S₂ := (arrowEndpoint X 1).app (op ⦋0⦌) w₂
    let S₃ := (arrowEndpoint X 1).app (op ⦋0⦌) w₃
    let : (simplicialOvercategory (SSet.const S₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (SSet.const S₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (SSet.const S₃ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let g₃ := overcategoryVertex (arrowVertexEdge w₃)
    ∃ κ : HomotopyCategory.mk (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) g₃)) ≅
        HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) g₃),
      sliceComparison γ P_b ≫ (SSet.mapHomotopyCategory P_b.functor).map (sliceComparison α₂ P₂) ≫
        κ.hom = sliceComparison α₁ P₁ ∧
      ∀ {n : ℕ}
        {q₃ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
          simplicialOvercategory (SSet.const S₃ : (Δ[0] : SSet.{u + 1}) ⟶ X)}
        (hq₃ : simplicialJoinInr _ _ ≫ q₃ = SSet.const g₃) (hlim₃ : IsLimitDiagram q₃),
        have hq₁₂ : simplicialJoinInr _ _ ≫ ((q₃ ≫ P₂.functor) ≫ P_b.functor) =
            SSet.const (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) g₃)) := by
          rw [← Category.assoc, ← Category.assoc, hq₃, SSet.const_comp, SSet.const_comp]
        have hq₁ : simplicialJoinInr _ _ ≫ (q₃ ≫ P₁.functor) =
            SSet.const (P₁.functor.app (op ⦋0⦌) g₃) := by
          rw [← Category.assoc, hq₃, SSet.const_comp]
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S₁))).map
          (BandedRelativeGerbe.inducedCotensorMap (isInfinityTopos_simplicialOvercategory hX S₁)
            hq₁₂ (P_b.isLimitDiagram_comp_functor (P₂.isLimitDiagram_comp_functor hlim₃))
            hq₁ (P₁.isLimitDiagram_comp_functor hlim₃) κ.hom) ≫
          eqToHom (congrArg (fun z ↦ HomotopyCategory.mk
            ((simplicialOvercategoryProjection (SSet.const S₁)).app (op ⦋0⦌) z))
            (by rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl)) ≫
          homMk (P₁.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₃))) =
        eqToHom (congrArg (fun z ↦ HomotopyCategory.mk
            ((simplicialOvercategoryProjection (SSet.const S₁)).app (op ⦋0⦌) z))
            (by rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]; rfl)) ≫
          homMk (P_b.edge (P₂.functor.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₃)))) ≫
          homMk (P₂.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₃))) := by
  let S₁ := (arrowEndpoint X 1).app (op ⦋0⦌) w₁
  let S₂ := (arrowEndpoint X 1).app (op ⦋0⦌) w₂
  let S₃ := (arrowEndpoint X 1).app (op ⦋0⦌) w₃
  let Y₁ := simplicialOvercategory (SSet.const S₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let Y₂ := simplicialOvercategory (SSet.const S₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let Y₃ := simplicialOvercategory (SSet.const S₃ : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Y₁.Quasicategory := quasicategory_simplicialOvercategory _
  let : Y₂.Quasicategory := quasicategory_simplicialOvercategory _
  let : Y₃.Quasicategory := quasicategory_simplicialOvercategory _
  let g₁ := overcategoryVertex (arrowVertexEdge w₁)
  let g₂ := overcategoryVertex (arrowVertexEdge w₂)
  let g₃ := overcategoryVertex (arrowVertexEdge w₃)
  have hCartX : IsCartesianFibration (arrowEndpoint X 1) :=
    isCartesianFibration_of_admits hX.connectivityAmbient.admitsFiniteColimits_op
  let σ_base : (Δ[2] : SSet.{u + 1}) ⟶ X := σ ≫ arrowEndpoint X 1
  let E : SSet.{u + 1} := pullback (arrowEndpoint X 1) σ_base
  let toTri : E ⟶ Δ[2] := pullback.snd (arrowEndpoint X 1) σ_base
  let toArr : E ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X := pullback.fst (arrowEndpoint X 1) σ_base
  have hCartE : IsCartesianFibration toTri :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hCartX
  have : InnerFibration toTri := hCartE.innerFibration
  have : E.Quasicategory := quasicategory_of_innerFibration_stdSimplex toTri
  -- Check faces and vertices of `σ_base`.
  have hσ_d2 : stdSimplex.δ (2 : Fin 3) ≫ σ_base =
      SSet.yonedaEquiv.symm (γ.map (arrowEndpoint X 1)).edge := by
    dsimp only [σ_base]; rw [← Category.assoc, hγ, SSet.yonedaEquiv_symm_comp]; rfl
  have hσ_d0 : stdSimplex.δ (0 : Fin 3) ≫ σ_base =
      SSet.yonedaEquiv.symm (α₂.map (arrowEndpoint X 1)).edge := by
    dsimp only [σ_base]; rw [← Category.assoc, hα₂, SSet.yonedaEquiv_symm_comp]; rfl
  have hσ_d1 : stdSimplex.δ (1 : Fin 3) ≫ σ_base =
      SSet.yonedaEquiv.symm (α₁.map (arrowEndpoint X 1)).edge := by
    dsimp only [σ_base]; rw [← Category.assoc, hα₁, SSet.yonedaEquiv_symm_comp]; rfl
  have hσ_v0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫
      σ_base = SSet.const S₁ := by
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; apply stdSimplex.obj₀Equiv.injective; rfl
    rw [h0, Category.assoc, hσ_d2, (γ.map (arrowEndpoint X 1)).δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero]
  have hσ_v1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫
      σ_base = SSet.const S₂ := by
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; apply stdSimplex.obj₀Equiv.injective; rfl
    rw [h1, Category.assoc, hσ_d2, (γ.map (arrowEndpoint X 1)).δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero]
  have hσ_v2 : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫
      σ_base = SSet.const S₃ := by
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; apply stdSimplex.obj₀Equiv.injective; rfl
    rw [h2, Category.assoc, hσ_d0, (α₂.map (arrowEndpoint X 1)).δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero]
  -- Embed the three edges `ArrowsOver b`, `ArrowsOver h₂`, `ArrowsOver h₁` into `E`.
  let emb₂ : ArrowsOver (γ.map (arrowEndpoint X 1)) ⟶ E :=
    pullback.lift (ArrowsOver.toArrow _) (ArrowsOver.toInterval _ ≫ stdSimplex.δ (2 : Fin 3))
      (by rw [Category.assoc, hσ_d2, pullback.condition])
  let emb₀ : ArrowsOver (α₂.map (arrowEndpoint X 1)) ⟶ E :=
    pullback.lift (ArrowsOver.toArrow _) (ArrowsOver.toInterval _ ≫ stdSimplex.δ (0 : Fin 3))
      (by rw [Category.assoc, hσ_d0, pullback.condition])
  let emb₁ : ArrowsOver (α₁.map (arrowEndpoint X 1)) ⟶ E :=
    pullback.lift (ArrowsOver.toArrow _) (ArrowsOver.toInterval _ ≫ stdSimplex.δ (1 : Fin 3))
      (by rw [Category.assoc, hσ_d1, pullback.condition])
  -- Embed the three slices `Y₁, Y₂, Y₃` into `E` over vertices `0, 1, 2`.
  have hov_tgt (z : X _⦋0⦌) : overcategoryArrow (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫
      arrowEndpoint X 1 = SSet.const z := by
    rw [overcategoryArrow, Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
  let i₀ : Y₁ ⟶ E := pullback.lift (overcategoryArrow (SSet.const S₁))
    (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (by rw [hov_tgt, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from Y₁) S₁, ← hσ_v0,
      ← Category.assoc, SSet.comp_const])
  let i₁ : Y₂ ⟶ E := pullback.lift (overcategoryArrow (SSet.const S₂))
    (SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (by rw [hov_tgt, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from Y₂) S₂, ← hσ_v1,
      ← Category.assoc, SSet.comp_const])
  let i₂ : Y₃ ⟶ E := pullback.lift (overcategoryArrow (SSet.const S₃))
    (SSet.const (stdSimplex.obj₀Equiv.symm 2))
    (by rw [hov_tgt, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from Y₃) S₃, ← hσ_v2,
      ← Category.assoc, SSet.comp_const])
  have hi₀_emb₂ : ArrowsOver.ofSource (γ.map (arrowEndpoint X 1)) ≫ emb₂ = i₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ArrowsOver.ofSource_toArrow, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ArrowsOver.ofSource_toInterval,
        pullback.lift_snd, SSet.const_comp]; rfl
  have hi₁_emb₂ : ArrowsOver.ofTarget (γ.map (arrowEndpoint X 1)) ≫ emb₂ = i₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ArrowsOver.ofTarget_toArrow, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ArrowsOver.ofTarget_toInterval,
        pullback.lift_snd, SSet.const_comp]; rfl
  have hi₁_emb₀ : ArrowsOver.ofSource (α₂.map (arrowEndpoint X 1)) ≫ emb₀ = i₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ArrowsOver.ofSource_toArrow, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ArrowsOver.ofSource_toInterval,
        pullback.lift_snd, SSet.const_comp]; rfl
  have hi₂_emb₀ : ArrowsOver.ofTarget (α₂.map (arrowEndpoint X 1)) ≫ emb₀ = i₂ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ArrowsOver.ofTarget_toArrow, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ArrowsOver.ofTarget_toInterval,
        pullback.lift_snd, SSet.const_comp]; rfl
  have hi₀_emb₁ : ArrowsOver.ofSource (α₁.map (arrowEndpoint X 1)) ≫ emb₁ = i₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ArrowsOver.ofSource_toArrow, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ArrowsOver.ofSource_toInterval,
        pullback.lift_snd, SSet.const_comp]; rfl
  have hi₂_emb₁ : ArrowsOver.ofTarget (α₁.map (arrowEndpoint X 1)) ≫ emb₁ = i₂ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ArrowsOver.ofTarget_toArrow, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ArrowsOver.ofTarget_toInterval,
        pullback.lift_snd, SSet.const_comp]; rfl
  -- Strict fiber `E₀ := pullback toTri (const 0) ≅ fixedTargetArrowFiber (const S₁)`.
  let E₀ : SSet.{u + 1} :=
    pullback toTri (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2])
  let jE₀ : E₀ ⟶ E := pullback.fst _ _
  have pbE₀ : IsPullback (jE₀ ≫ toArr) (pullback.snd toTri _) (arrowEndpoint X 1) (SSet.const S₁) := by
    rw [← hσ_v0]
    exact ((IsPullback.of_hasPullback toTri _).flip.paste_vert
      (IsPullback.of_hasPullback (arrowEndpoint X 1) σ_base).flip).flip
  let J₀ : Y₁ ⟶ E₀ :=
    pullback.lift i₀ (stdSimplex.isTerminalObj₀.from _) (by rw [pullback.lift_snd, SSet.comp_const])
  have hJ₀_eq : J₀ = overcategoryToFixedTargetArrowFiber (SSet.const S₁) ≫ pbE₀.isoPullback.inv := by
    rw [Iso.eq_comp_inv]
    apply pullback.hom_ext
    · rw [Category.assoc, pbE₀.isoPullback_hom_fst, ← Category.assoc, pullback.lift_fst,
        pullback.lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hJ₀_cat : categoricalEquivalences J₀ := by
    rw [hJ₀_eq]
    exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _)
      (categoricalEquivalences.of_isIso _)
  have : E₀.Quasicategory := quasicategory_of_innerFibration_stdSimplex (pullback.snd toTri _)
  have hJ₀_ff : SimplicialMap.IsFullyFaithful J₀ :=
    BandedGerbeMappingSpaces.isFullyFaithful_of_isCategoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences J₀).2 hJ₀_cat)
  have hJ₀_jE₀ : J₀ ≫ jE₀ = i₀ := pullback.lift_fst _ _ _
  have hjE₀_bi := bijective_homotopyCategoryMap_pullback_const_stdSimplex (p := toTri)
    (stdSimplex.obj₀Equiv.symm (0 : Fin 3))
  have hbi_i₀ (a b : Y₁ _⦋0⦌) :
      Function.Bijective (homotopyCategoryMap i₀ (a := a) (b := b)) := by
    obtain ⟨ff⟩ := hJ₀_ff.ordinary
    have heq : (homotopyCategoryMap i₀ (a := a) (b := b)) =
        (fun φ ↦ eqToHom (congrArg (fun f : Y₁ ⟶ E ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) a)) hJ₀_jE₀.symm) ≫
          homotopyCategoryMap jE₀ (homotopyCategoryMap J₀ φ) ≫
          eqToHom (congrArg (fun f : Y₁ ⟶ E ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) b)) hJ₀_jE₀)) := by
      funext φ
      have hconj : ∀ (g₁ g₂ : Y₁ ⟶ E) (hg : g₁ = g₂),
          homotopyCategoryMap g₂ φ =
            eqToHom (congrArg (fun f : Y₁ ⟶ E ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) a)) hg.symm) ≫
            homotopyCategoryMap g₁ φ ≫
            eqToHom (congrArg (fun f : Y₁ ⟶ E ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) b)) hg) := by
        rintro g₁ _ rfl; simp
      rw [hconj (J₀ ≫ jE₀) i₀ hJ₀_jE₀]
      have hmc := BandedGerbeMappingSpaces.mapHomotopyCategory_comp_map J₀ jE₀ φ
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hmc
      exact congrArg (fun k ↦ _ ≫ k ≫ _) hmc
    rw [heq]
    have hcomp_bi : Function.Bijective (fun φ ↦ homotopyCategoryMap jE₀ (homotopyCategoryMap J₀ φ)) :=
      (hjE₀_bi (J₀.app (op ⦋0⦌) a) (J₀.app (op ⦋0⦌) b)).comp (ff.map_bijective _ _)
    refine ⟨fun φ₁ φ₂ h ↦ hcomp_bi.1 ?_, fun ψ ↦ ?_⟩
    · have h' := congrArg (eqToHom (congrArg (fun f : Y₁ ⟶ E ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) a)) hJ₀_jE₀) ≫ · ≫
        eqToHom (congrArg (fun f : Y₁ ⟶ E ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) b)) hJ₀_jE₀.symm)) h
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h'
    · obtain ⟨φ, hφ⟩ := hcomp_bi.2
        (eqToHom (congrArg (fun f : Y₁ ⟶ E ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) a)) hJ₀_jE₀) ≫ ψ ≫
          eqToHom (congrArg (fun f : Y₁ ⟶ E ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) b)) hJ₀_jE₀.symm))
      refine ⟨φ, ?_⟩
      dsimp only at hφ ⊢
      rw [hφ]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]
  -- Construct the natural comparison homotopy `H_E0 : Y₃ ⟶ Fun(Δ¹, E₀)` via `Fun(Y₃, E) ⟶ Fun(Y₃, Δ[2])`.
  let qFun : (ihom Y₃).obj E ⟶ (ihom Y₃).obj (Δ[2] : SSet.{u + 1}) := (ihom Y₃).map toTri
  have hqFun : IsCartesianFibration qFun := isCartesianFibration_ihom_map hCartE Y₃
  have : InnerFibration qFun := hqFun.innerFibration
  -- Edges in `Fun(Y₃, E)` representing `P_b ∘ P₂`, `P₂`, and `P₁` (`uncurry` has type `Y₃ ⊗ Δ[1] ⟶ E`).
  let mPb : (Δ[1] : SSet.{u + 1}) ⟶ (ihom Y₃).obj E :=
    curry ((P₂.functor ▷ (Δ[1] : SSet.{u + 1})) ≫ P_b.overMap ≫ emb₂)
  let mP₂ : (Δ[1] : SSet.{u + 1}) ⟶ (ihom Y₃).obj E :=
    curry (P₂.overMap ≫ emb₀)
  let mP₁ : (Δ[1] : SSet.{u + 1}) ⟶ (ihom Y₃).obj E :=
    curry (P₁.overMap ≫ emb₁)
  -- Helper: check `mPb, mP₂, mP₁` base images in `Fun(Y₃, Δ[2])`.
  have hbase_map (f : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2])
      (g : Y₃ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ E) (hg : g ≫ toTri = snd _ _ ≫ f) :
      curry g ≫ qFun = curry (snd Y₃ (Δ[1] : SSet.{u + 1}) ≫ f) := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, uncurry_curry, hg]
  have hmPb_base : mPb ≫ qFun = curry (snd Y₃ (Δ[1] : SSet.{u + 1}) ≫ stdSimplex.δ (2 : Fin 3)) :=
    hbase_map _ _ (by
      simp only [Category.assoc, emb₂]
      rw [pullback.lift_snd, ← Category.assoc P_b.overMap]
      dsimp only [SlicePullback.overMap, ArrowsOver.toInterval]
      rw [pullback.lift_snd, ← Category.assoc, whiskerRight_snd])
  have hmP₂_base : mP₂ ≫ qFun = curry (snd Y₃ (Δ[1] : SSet.{u + 1}) ≫ stdSimplex.δ (0 : Fin 3)) :=
    hbase_map _ _ (by
      simp only [Category.assoc, emb₀]
      rw [pullback.lift_snd, ← Category.assoc P₂.overMap]
      dsimp only [SlicePullback.overMap, ArrowsOver.toInterval]
      rw [pullback.lift_snd])
  have hmP₁_base : mP₁ ≫ qFun = curry (snd Y₃ (Δ[1] : SSet.{u + 1}) ≫ stdSimplex.δ (1 : Fin 3)) :=
    hbase_map _ _ (by
      simp only [Category.assoc, emb₁]
      rw [pullback.lift_snd, ← Category.assoc P₁.overMap]
      dsimp only [SlicePullback.overMap, ArrowsOver.toInterval]
      rw [pullback.lift_snd])
  have hmPb_eval (z : Y₃ _⦋0⦌) : mPb ≫ evalAtVertex z E =
      SSet.yonedaEquiv.symm (P_b.overEdge (P₂.functor.app (op ⦋0⦌) z)).edge ≫ emb₂ := by
    rw [P_b.yonedaEquiv_symm_overEdge]
    dsimp only [mPb]
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc, ← Category.assoc]
    congr 2
    rw [lift_whiskerRight, SSet.const_comp]
  have hmP₂_eval (z : Y₃ _⦋0⦌) : mP₂ ≫ evalAtVertex z E =
      SSet.yonedaEquiv.symm (P₂.overEdge z).edge ≫ emb₀ := by
    rw [P₂.yonedaEquiv_symm_overEdge]
    dsimp only [mP₂]
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
  have hmP₁_eval (z : Y₃ _⦋0⦌) : mP₁ ≫ evalAtVertex z E =
      SSet.yonedaEquiv.symm (P₁.overEdge z).edge ≫ emb₁ := by
    rw [P₁.yonedaEquiv_symm_overEdge]
    dsimp only [mP₁]
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
  have hm_endpoints :
      stdSimplex.δ (1 : Fin 2) ≫ mPb = curry (fst Y₃ (Δ[0] : SSet.{u + 1}) ≫ P₂.functor ≫ P_b.functor ≫ i₀) ∧
      stdSimplex.δ (0 : Fin 2) ≫ mPb = curry (fst Y₃ (Δ[0] : SSet.{u + 1}) ≫ P₂.functor ≫ i₁) ∧
      stdSimplex.δ (1 : Fin 2) ≫ mP₂ = curry (fst Y₃ (Δ[0] : SSet.{u + 1}) ≫ P₂.functor ≫ i₁) ∧
      stdSimplex.δ (0 : Fin 2) ≫ mP₂ = curry (fst Y₃ (Δ[0] : SSet.{u + 1}) ≫ i₂) ∧
      stdSimplex.δ (1 : Fin 2) ≫ mP₁ = curry (fst Y₃ (Δ[0] : SSet.{u + 1}) ≫ P₁.functor ≫ i₀) ∧
      stdSimplex.δ (0 : Fin 2) ≫ mP₁ = curry (fst Y₃ (Δ[0] : SSet.{u + 1}) ≫ i₂) := by
    have hι₀ (A : SSet.{u + 1}) : (A ◁ stdSimplex.δ (1 : Fin 2)) = fst A (Δ[0] : SSet.{u + 1}) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
    have hι₁ (A : SSet.{u + 1}) : (A ◁ stdSimplex.δ (0 : Fin 2)) = fst A (Δ[0] : SSet.{u + 1}) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry, hι₀, ← Category.assoc,
        ← Category.assoc]
      have h1 : fst Y₃ (Δ[0] : SSet.{u + 1}) ≫ SSet.ι₀ ≫ (P₂.functor ▷ (Δ[1] : SSet.{u + 1})) =
          fst Y₃ (Δ[0] : SSet.{u + 1}) ≫ P₂.functor ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
      rw [Category.assoc (fst Y₃ _), h1, Category.assoc, Category.assoc, Category.assoc P₂.functor,
        ← Category.assoc SSet.ι₀, P_b.ι₀_overMap, Category.assoc, hi₀_emb₂]
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry, hι₁, ← Category.assoc,
        ← Category.assoc]
      have h1 : fst Y₃ (Δ[0] : SSet.{u + 1}) ≫ SSet.ι₁ ≫ (P₂.functor ▷ (Δ[1] : SSet.{u + 1})) =
          fst Y₃ (Δ[0] : SSet.{u + 1}) ≫ P₂.functor ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
      rw [Category.assoc (fst Y₃ _), h1, Category.assoc, Category.assoc, Category.assoc P₂.functor,
        ← Category.assoc SSet.ι₁, P_b.ι₁_overMap, hi₁_emb₂]
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry, hι₀, Category.assoc,
        ← Category.assoc SSet.ι₀, P₂.ι₀_overMap, Category.assoc, hi₁_emb₀]
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry, hι₁, Category.assoc,
        ← Category.assoc SSet.ι₁, P₂.ι₁_overMap, hi₂_emb₀]
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry, hι₀, Category.assoc,
        ← Category.assoc SSet.ι₀, P₁.ι₀_overMap, Category.assoc, hi₀_emb₁]
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry, hι₁, Category.assoc,
        ← Category.assoc SSet.ι₁, P₁.ι₁_overMap, hi₂_emb₁]
  -- Compose `mPb` and `mP₂` in `Fun(Y₃, E)` over `curry (snd Y₃ Δ[2])`.
  obtain ⟨τ_comp, hτc₂, hτc₀, hτc_base⟩ := exists_triangle_of_innerFibration qFun
    (f := mPb) (g := mP₂) (hm_endpoints.2.1.trans hm_endpoints.2.2.1.symm)
    (curry (snd Y₃ (Δ[2] : SSet.{u + 1})))
    (by rw [← curry_natural_left, hmPb_base]; simp)
    (by rw [← curry_natural_left, hmP₂_base]; simp)
  -- `mPb`, `mP₂`, `mP₁` are `qFun`-Cartesian.
  have hmPb_cart : IsCartesianEdge qFun mPb := by
    refine (isCartesianEdge_ihom_map_iff hCartE Y₃ mPb).2 fun z ↦ ?_
    rw [hmPb_eval z]
    exact (hCartX.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint X 1) σ_base) _).2
      (by
        rw [Category.assoc, pullback.lift_fst]
        exact (hCartX.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback _ _)
          (SSet.yonedaEquiv.symm (P_b.overEdge (P₂.functor.app (op ⦋0⦌) z)).edge)).1
          (P_b.isCartesianEdge_overEdge _))
  have hmP₂_cart : IsCartesianEdge qFun mP₂ := by
    refine (isCartesianEdge_ihom_map_iff hCartE Y₃ mP₂).2 fun z ↦ ?_
    rw [hmP₂_eval z]
    exact (hCartX.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint X 1) σ_base) _).2
      (by
        rw [Category.assoc, pullback.lift_fst]
        exact (hCartX.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback _ _)
          (SSet.yonedaEquiv.symm (P₂.overEdge z).edge)).1 (P₂.isCartesianEdge_overEdge _))
  have hmP₁_cart : IsCartesianEdge qFun mP₁ := by
    refine (isCartesianEdge_ihom_map_iff hCartE Y₃ mP₁).2 fun z ↦ ?_
    rw [hmP₁_eval z]
    exact (hCartX.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint X 1) σ_base) _).2
      (by
        rw [Category.assoc, pullback.lift_fst]
        exact (hCartX.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback _ _)
          (SSet.yonedaEquiv.symm (P₁.overEdge z).edge)).1 (P₁.isCartesianEdge_overEdge _))
  let mComp := stdSimplex.δ (1 : Fin 3) ≫ τ_comp
  have hmComp_cart : IsCartesianEdge qFun mComp :=
    (hqFun.isCartesianEdge_first_iff_long τ_comp (hτc₀.symm ▸ hmP₂_cart)).1 (hτc₂.symm ▸ hmPb_cart)
  have hmComp_base : mComp ≫ qFun = mP₁ ≫ qFun := by
    dsimp only [mComp]
    rw [Category.assoc, hτc_base, ← curry_natural_left, hmP₁_base]
    simp
  have hmComp_tgt : stdSimplex.δ (0 : Fin 2) ≫ mComp = stdSimplex.δ (0 : Fin 2) ≫ mP₁ := by
    dsimp only [mComp]
    rw [← Category.assoc,
      show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from
        CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 0) le_rfl,
      Category.assoc, hτc₀, hm_endpoints.2.2.2.1, hm_endpoints.2.2.2.2.2]
  -- Factor `mComp` through `mP₁` to get `τ_fact : Δ[2] ⟶ Fun(Y₃, E)`.
  obtain ⟨τ_fact, hτf₀, hτf₁, hτf_base⟩ := exists_triangle_of_isCartesianEdge qFun hmP₁_cart
    (e := mComp) hmComp_tgt.symm hmComp_base.symm
  let mH := stdSimplex.δ (2 : Fin 3) ≫ τ_fact
  have hmH_cart : IsCartesianEdge qFun mH :=
    (hqFun.isCartesianEdge_first_iff_long τ_fact (hτf₀.symm ▸ hmP₁_cart)).2 (hτf₁.symm ▸ hmComp_cart)
  have hmH_base : mH ≫ qFun = curry (snd Y₃ (Δ[1] : SSet.{u + 1}) ≫
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3))) := by
    dsimp only [mH]
    rw [Category.assoc, hτf_base, ← Category.assoc,
      show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) from
        CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide),
      Category.assoc, hmComp_base, hmP₁_base, ← curry_natural_left, ← curry_natural_left]
    congr 1
    simp only [whiskerLeft_snd_assoc]
    have h01 : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; apply stdSimplex.obj₀Equiv.injective; rfl
    rw [h01,
      show stdSimplex.σ (0 : Fin 1) = stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) from
        stdSimplex.isTerminalObj₀.hom_ext _ _,
      SSet.comp_const]
  have hmH_src : stdSimplex.δ (1 : Fin 2) ≫ mH =
      curry (fst Y₃ (Δ[0] : SSet.{u + 1}) ≫ P₂.functor ≫ P_b.functor ≫ i₀) := by
    dsimp only [mH]
    rw [← Category.assoc,
      show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from
        (CosimplicialObject.δ_comp_δ stdSimplex (i := (1 : Fin 2)) (j := 1) le_rfl),
      Category.assoc, hτf₁]
    dsimp only [mComp]
    rw [← Category.assoc,
      show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) from
        (CosimplicialObject.δ_comp_δ stdSimplex (i := (1 : Fin 2)) (j := 1) le_rfl).symm,
      Category.assoc, hτc₂, hm_endpoints.1]
  have hmH_tgt : stdSimplex.δ (0 : Fin 2) ≫ mH =
      curry (fst Y₃ (Δ[0] : SSet.{u + 1}) ≫ P₁.functor ≫ i₀) := by
    dsimp only [mH]
    rw [← Category.assoc,
      show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from
        CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 1) (by decide),
      Category.assoc, hτf₀, hm_endpoints.2.2.2.2.1]
  -- Lift `uncurry mH : Y₃ ⊗ Δ[1] ⟶ E` into the strict fiber `E₀` and transpose to `H_arr : Y₃ ⟶ Fun(Δ¹, E₀)`.
  let H_tot : Y₃ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ E₀ :=
    pullback.lift (uncurry mH) (stdSimplex.isTerminalObj₀.from _)
      (by
        have h1 := congrArg uncurry hmH_base
        rw [uncurry_natural_right, uncurry_curry] at h1
        rw [h1, SSet.comp_const, SSet.comp_const])
  let H_arr : Y₃ ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj E₀ :=
    curry ((β_ (Δ[1] : SSet.{u + 1}) Y₃).hom ≫ H_tot)
  have hH_arr_0 : H_arr ≫ arrowEndpoint E₀ 0 = P₂.functor ≫ P_b.functor ≫ J₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc P₂.functor, Category.assoc P_b.functor, hJ₀_jE₀]
      dsimp only [H_arr]
      rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint, Category.assoc, Category.assoc,
        pullback.lift_fst]
      have h1 := congrArg uncurry hmH_src
      rw [uncurry_natural_left, uncurry_curry] at h1
      have h2 : LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 Y₃ ≫
          (β_ (Δ[1] : SSet.{u + 1}) Y₃).hom =
          lift (𝟙 Y₃) (stdSimplex.isTerminalObj₀.from Y₃) ≫ (Y₃ ◁ stdSimplex.δ (1 : Fin 2)) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, stdSimplex.δ_one_eq_const,
            SSet.comp_const]
      rw [← Category.assoc, h2, Category.assoc, h1, ← Category.assoc, lift_fst, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hH_arr_1 : H_arr ≫ arrowEndpoint E₀ 1 = P₁.functor ≫ J₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc P₁.functor, hJ₀_jE₀]
      dsimp only [H_arr]
      rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint, Category.assoc, Category.assoc,
        pullback.lift_fst]
      have h1 := congrArg uncurry hmH_tgt
      rw [uncurry_natural_left, uncurry_curry] at h1
      have h2 : LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 Y₃ ≫
          (β_ (Δ[1] : SSet.{u + 1}) Y₃).hom =
          lift (𝟙 Y₃) (stdSimplex.isTerminalObj₀.from Y₃) ≫ (Y₃ ◁ stdSimplex.δ (0 : Fin 2)) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, stdSimplex.δ_zero_eq_const,
            SSet.comp_const]
      rw [← Category.assoc, h2, Category.assoc, h1, ← Category.assoc, lift_fst, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  -- For every vertex `z : Y₃`, extract the edge `κ_E₀ z` in `E₀` and verify its equation in `hE`.
  have hH_edge (z : Y₃ _⦋0⦌) :
      SSet.yonedaEquiv.symm (arrowVertexEdge (H_arr.app (op ⦋0⦌) z)).edge ≫ jE₀ =
        mH ≫ evalAtVertex z E := by
    have h1 : arrowVertexEquiv E₀ (H_arr.app (op ⦋0⦌) z) =
        SSet.yonedaEquiv.symm (arrowVertexEdge (H_arr.app (op ⦋0⦌) z)).edge :=
      (Equiv.eq_symm_apply _).2 (arrowVertexEdge_edge_eq _).symm
    rw [← h1]
    have h2 : H_arr.app (op ⦋0⦌) z = SSet.yonedaEquiv (SSet.const z ≫ H_arr) := by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rw [h2]
    dsimp only [H_arr]
    rw [← curry_natural_left, arrowVertexEquiv_yonedaEquiv_curry, Category.assoc, Category.assoc,
      Category.assoc _ H_tot jE₀, pullback.lift_fst, comp_evalAtVertex, ← Category.assoc,
      ← Category.assoc]
    congr 1
  have hE_rel (z : Y₃ _⦋0⦌) :
      let eH : Edge (i₀.app (op ⦋0⦌) (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) z)))
          (i₀.app (op ⦋0⦌) (P₁.functor.app (op ⦋0⦌) z)) :=
        ((arrowVertexEdge (H_arr.app (op ⦋0⦌) z)).map jE₀).ofEq
          (by
            have h0 := ConcreteCategory.congr_hom (congr_app hH_arr_0 (op ⦋0⦌)) z
            change jE₀.app (op ⦋0⦌) ((H_arr ≫ arrowEndpoint E₀ 0).app (op ⦋0⦌) z) = _
            rw [h0]
            exact ConcreteCategory.congr_hom (congr_app hJ₀_jE₀ (op ⦋0⦌)) _)
          (by
            have h1 := ConcreteCategory.congr_hom (congr_app hH_arr_1 (op ⦋0⦌)) z
            change jE₀.app (op ⦋0⦌) ((H_arr ≫ arrowEndpoint E₀ 1).app (op ⦋0⦌) z) = _
            rw [h1]
            exact ConcreteCategory.congr_hom (congr_app hJ₀_jE₀ (op ⦋0⦌)) _)
      homMk eH ≫ homMk (((P₁.overEdge z).map emb₁).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₂_emb₁ (op ⦋0⦌)) _)) =
        homMk (((P_b.overEdge (P₂.functor.app (op ⦋0⦌) z)).map emb₂).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _)) ≫
        homMk (((P₂.overEdge z).map emb₀).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₀ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₂_emb₀ (op ⦋0⦌)) _)) := by
    intro eH
    have heH_yon : SSet.yonedaEquiv.symm eH.edge = mH ≫ evalAtVertex z E := by
      change SSet.yonedaEquiv.symm ((arrowVertexEdge (H_arr.app (op ⦋0⦌) z)).map jE₀).edge = _
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hH_edge z]
    let cE := Edge.mk' (SSet.yonedaEquiv (mComp ≫ evalAtVertex z E))
    have hcE_src : E.δ 1 cE.edge = i₀.app (op ⦋0⦌) (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) z)) := by
      change E.δ 1 (SSet.yonedaEquiv (mComp ≫ evalAtVertex z E)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ mComp = stdSimplex.δ (1 : Fin 2) ≫ mH := by
        dsimp only [mH]
        rw [← Category.assoc (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (2 : Fin 3)) τ_fact,
          show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from
            CosimplicialObject.δ_comp_δ stdSimplex (i := (1 : Fin 2)) (j := 1) le_rfl,
          Category.assoc, hτf₁]
      rw [h1, Category.assoc, ← heH_yon, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact eH.src_eq
    have hcE_tgt : E.δ 0 cE.edge = i₂.app (op ⦋0⦌) z := by
      change E.δ 0 (SSet.yonedaEquiv (mComp ≫ evalAtVertex z E)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hmComp_tgt, Category.assoc,
        hmP₁_eval z, ← Category.assoc, (P₁.overEdge z).δ_zero_yonedaEquiv_symm,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom (congr_app hi₂_emb₁ (op ⦋0⦌)) z
    let cE' : Edge (i₀.app (op ⦋0⦌) (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) z)))
        (i₂.app (op ⦋0⦌) z) := cE.ofEq hcE_src hcE_tgt
    have hL : homMk eH ≫ homMk (((P₁.overEdge z).map emb₁).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₂_emb₁ (op ⦋0⦌)) _)) = homMk cE' := by
      refine HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (SSet.yonedaEquiv (τ_fact ≫ evalAtVertex z E)) ?_ ?_ ?_)
      · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]; change SSet.yonedaEquiv (mH ≫ _) = _
        rw [← heH_yon, Equiv.apply_symm_apply]
      · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτf₀, hmP₁_eval z,
          SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτf₁]; rfl
    have hR : homMk (((P_b.overEdge (P₂.functor.app (op ⦋0⦌) z)).map emb₂).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _)) ≫
        homMk (((P₂.overEdge z).map emb₀).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₀ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₂_emb₀ (op ⦋0⦌)) _)) = homMk cE' := by
      refine HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (SSet.yonedaEquiv (τ_comp ≫ evalAtVertex z E)) ?_ ?_ ?_)
      · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτc₂, hmPb_eval z,
          SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτc₀, hmP₂_eval z,
          SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]; rfl
    exact hL.trans hR.symm
  -- Extract `κ : P_b (P₂ g₃) ≅ P₁ g₃` in `hY₁`.
  let eH_g₃ : Edge (i₀.app (op ⦋0⦌) (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) g₃)))
      (i₀.app (op ⦋0⦌) (P₁.functor.app (op ⦋0⦌) g₃)) :=
    ((arrowVertexEdge (H_arr.app (op ⦋0⦌) g₃)).map jE₀).ofEq
      (by
        have h0 := ConcreteCategory.congr_hom (congr_app hH_arr_0 (op ⦋0⦌)) g₃
        change jE₀.app (op ⦋0⦌) ((H_arr ≫ arrowEndpoint E₀ 0).app (op ⦋0⦌) g₃) = _
        rw [h0]; exact ConcreteCategory.congr_hom (congr_app hJ₀_jE₀ (op ⦋0⦌)) _)
      (by
        have h1 := ConcreteCategory.congr_hom (congr_app hH_arr_1 (op ⦋0⦌)) g₃
        change jE₀.app (op ⦋0⦌) ((H_arr ≫ arrowEndpoint E₀ 1).app (op ⦋0⦌) g₃) = _
        rw [h1]; exact ConcreteCategory.congr_hom (congr_app hJ₀_jE₀ (op ⦋0⦌)) _)
  obtain ⟨κ_hom, hκ_hom⟩ := (hbi_i₀ (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) g₃))
    (P₁.functor.app (op ⦋0⦌) g₃)).2 (homMk eH_g₃)
  have hκ_iso_E : IsIso (homMk eH_g₃) := by
    have hcart_g₃ : IsCartesianEdge toTri (SSet.yonedaEquiv.symm eH_g₃.edge) := by
      change IsCartesianEdge toTri (SSet.yonedaEquiv.symm ((arrowVertexEdge (H_arr.app (op ⦋0⦌) g₃)).map jE₀).edge)
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hH_edge g₃]
      exact (isCartesianEdge_ihom_map_iff hCartE Y₃ mH).1 hmH_cart g₃
    have hbase_g₃ : SSet.yonedaEquiv.symm eH_g₃.edge ≫ toTri =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
      change SSet.yonedaEquiv.symm ((arrowVertexEdge (H_arr.app (op ⦋0⦌) g₃)).map jE₀).edge ≫ toTri = _
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, pullback.condition,
        ← Category.assoc, SSet.comp_const]
    exact (isCartesianEdge_iff_isIso_of_const hCartE eH_g₃ _ hbase_g₃).1 hcart_g₃
  have hκ_iso : IsIso κ_hom := by
    have h1 : IsIso (homotopyCategoryMap i₀ κ_hom) := hκ_hom.symm ▸ hκ_iso_E
    obtain ⟨ψ_E, hψ₁, hψ₂⟩ := h1
    obtain ⟨ψ, hψ⟩ := (hbi_i₀ _ _).2 ψ_E
    refine ⟨⟨ψ, ?_, ?_⟩⟩
    · apply (hbi_i₀ _ _).1
      rw [homotopyCategoryMap_comp, hψ, hψ₁]
      exact ((SSet.mapHomotopyCategory i₀).map_id (HomotopyCategory.mk _)).symm
    · apply (hbi_i₀ _ _).1
      rw [homotopyCategoryMap_comp, hψ, hψ₂]
      exact ((SSet.mapHomotopyCategory i₀).map_id (HomotopyCategory.mk _)).symm
  refine ⟨asIso κ_hom, ?_, ?_⟩
  · -- Property 1: delegate to `sliceComparison_comp_property1`.
    let eP₁_E := ((P₁.overEdge g₃).map emb₁).ofEq
      (ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom (congr_app hi₂_emb₁ (op ⦋0⦌)) _)
    have heP₁_cart : IsCartesianEdge toTri (SSet.yonedaEquiv.symm eP₁_E.edge) := by
      have h1 : SSet.yonedaEquiv.symm eP₁_E.edge = mP₁ ≫ evalAtVertex g₃ E := by
        rw [hmP₁_eval g₃]; change SSet.yonedaEquiv.symm ((P₁.overEdge g₃).map emb₁).edge = _
        rw [Edge.map_edge, SSet.yonedaEquiv_symm_comp]
      rw [h1]
      exact (isCartesianEdge_ihom_map_iff hCartE Y₃ mP₁).1 hmP₁_cart g₃
    let σ_E : (Δ[2] : SSet.{u + 1}) ⟶ E := pullback.lift σ (𝟙 _) (Category.id_comp _).symm
    have hσE_tri :
        homMk (((overEdgeOfArrowEdge γ).map emb₂).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₀_emb₂ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₂ (op ⦋0⦌)) _)) ≫
        homMk (((overEdgeOfArrowEdge α₂).map emb₀).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₁_emb₀ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₂_emb₀ (op ⦋0⦌)) _)) =
        homMk (((overEdgeOfArrowEdge α₁).map emb₁).ofEq
          (ConcreteCategory.congr_hom (congr_app hi₀_emb₁ (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (congr_app hi₂_emb₁ (op ⦋0⦌)) _)) := by
      refine HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (SSet.yonedaEquiv σ_E) ?_ ?_ ?_)
      · rw [← stdSimplex.yonedaEquiv_δ_comp]
        apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
        change stdSimplex.δ (2 : Fin 3) ≫ σ_E = SSet.yonedaEquiv.symm ((overEdgeOfArrowEdge γ).map emb₂).edge
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, hγ, Category.assoc, pullback.lift_fst,
            yonedaEquiv_symm_overEdgeOfArrowEdge]
        · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc, pullback.lift_snd,
            ← Category.assoc, show SSet.yonedaEquiv.symm (overEdgeOfArrowEdge γ).edge ≫
              ArrowsOver.toInterval _ = 𝟙 _ by
              change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift _ _ _)) ≫ _ = _
              rw [Equiv.symm_apply_apply, pullback.lift_snd],
            Category.id_comp]
      · rw [← stdSimplex.yonedaEquiv_δ_comp]
        apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
        change stdSimplex.δ (0 : Fin 3) ≫ σ_E = SSet.yonedaEquiv.symm ((overEdgeOfArrowEdge α₂).map emb₀).edge
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, hα₂, Category.assoc, pullback.lift_fst,
            yonedaEquiv_symm_overEdgeOfArrowEdge]
        · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc, pullback.lift_snd,
            ← Category.assoc, show SSet.yonedaEquiv.symm (overEdgeOfArrowEdge α₂).edge ≫
              ArrowsOver.toInterval _ = 𝟙 _ by
              change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift _ _ _)) ≫ _ = _
              rw [Equiv.symm_apply_apply, pullback.lift_snd],
            Category.id_comp]
      · rw [← stdSimplex.yonedaEquiv_δ_comp]
        apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
        change stdSimplex.δ (1 : Fin 3) ≫ σ_E = SSet.yonedaEquiv.symm ((overEdgeOfArrowEdge α₁).map emb₁).edge
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, hα₁, Category.assoc, pullback.lift_fst,
            yonedaEquiv_symm_overEdgeOfArrowEdge]
        · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc, pullback.lift_snd,
            ← Category.assoc, show SSet.yonedaEquiv.symm (overEdgeOfArrowEdge α₁).edge ≫
              ArrowsOver.toInterval _ = 𝟙 _ by
              change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift _ _ _)) ≫ _ = _
              rw [Equiv.symm_apply_apply, pullback.lift_snd],
            Category.id_comp]
    exact sliceComparison_comp_property1 γ α₂ α₁ P_b P₂ P₁
      i₀ i₁ i₂ emb₀ emb₁ emb₂ hi₀_emb₁ hi₂_emb₁ hi₀_emb₂ hi₁_emb₂ hi₁_emb₀ hi₂_emb₀
      hbi_i₀ κ_hom eH_g₃ hκ_hom (hE_rel g₃) heP₁_cart hσE_tri
  · -- Property 2: delegate to the clean-context helper `sliceComparison_comp_property2`!
    intro n q₃ hq₃ hlim₃ _ _
    let srcE : E ⟶ X := toArr ≫ arrowEndpoint X 0
    have hJ₀_src : J₀ ≫ jE₀ ≫ srcE = simplicialOvercategoryProjection (SSet.const S₁) := by
      rw [← Category.assoc, hJ₀_jE₀]
      dsimp only [i₀, srcE, toArr]
      rw [pullback.lift_fst_assoc, overcategoryArrow_source]
    have hi₂_src : i₂ ≫ srcE = simplicialOvercategoryProjection (SSet.const S₃) := by
      dsimp only [i₂, srcE, toArr]; rw [pullback.lift_fst_assoc, overcategoryArrow_source]
    have hemb₁_src : emb₁ ≫ srcE = ArrowsOver.source (α₁.map (arrowEndpoint X 1)) := by
      dsimp only [emb₁, srcE, toArr, ArrowsOver.source]; rw [pullback.lift_fst_assoc]
    have hemb₂_src : emb₂ ≫ srcE = ArrowsOver.source (γ.map (arrowEndpoint X 1)) := by
      dsimp only [emb₂, srcE, toArr, ArrowsOver.source]; rw [pullback.lift_fst_assoc]
    have hemb₀_src : emb₀ ≫ srcE = ArrowsOver.source (α₂.map (arrowEndpoint X 1)) := by
      dsimp only [emb₀, srcE, toArr, ArrowsOver.source]; rw [pullback.lift_fst_assoc]
    exact sliceComparison_comp_property2 hX γ α₂ α₁ P_b P₂ P₁ J₀ hJ₀_cat jE₀ srcE
      i₀ i₁ i₂ hJ₀_jE₀ hJ₀_src hi₂_src hjE₀_bi emb₀ emb₁ emb₂
      hi₀_emb₁ hi₂_emb₁ hi₀_emb₂ hi₁_emb₂ hi₁_emb₀ hi₂_emb₀
      hemb₁_src hemb₂_src hemb₀_src H_arr hH_arr_0 hH_arr_1 κ_hom eH_g₃ rfl hκ_hom hE_rel
      hq₃ hlim₃

/-! ### Part 5c.3: Transferring `componentSubcomplex` contractibility across homotopy equivalences -/

/-- A simplicial homotopy equivalence `h : A ⟶ B` restricts to a simplicial homotopy equivalence
between `componentSubcomplex (R ∘ mapπ₀ h)` and `componentSubcomplex R`. -/
theorem hasSimplicialHomotopyInverse_componentSubcomplexMap {A B : SSet.{u}}
    {h : A ⟶ B} (hh : HasSimplicialHomotopyInverse h) (R : π₀ B → Prop) :
    HasSimplicialHomotopyInverse
      (componentSubcomplexMap h (fun c ↦ R (mapπ₀ h c)) R (fun _ hc ↦ hc)) := by
  obtain ⟨g, ⟨H_L⟩, ⟨H_R⟩⟩ := hh
  have hmapπ₀_homotopy {Z W : SSet.{u}} {f₁ f₂ : Z ⟶ W} (H : SSet.Homotopy f₁ f₂) (c : π₀ Z) :
      mapπ₀ f₁ c = mapπ₀ f₂ c := by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    rw [mapπ₀_mk, mapπ₀_mk]
    let edgeH : (Δ[1] : SSet.{u}) ⟶ W := lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h
    have h0 : W.δ 1 (SSet.yonedaEquiv edgeH) = f₁.app (op ⦋0⦌) x := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const]
      dsimp only [edgeH]
      have : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          lift (SSet.const x) (𝟙 _) = SSet.const x ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
      rw [← Category.assoc, this, Category.assoc, H.h₀, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    have h1 : W.δ 0 (SSet.yonedaEquiv edgeH) = f₂.app (op ⦋0⦌) x := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const]
      dsimp only [edgeH]
      have : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          lift (SSet.const x) (𝟙 _) = SSet.const x ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
      rw [← Category.assoc, this, Category.assoc, H.h₁, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rw [← h0, ← h1]
    exact SSet.π₀.sound (Edge.mk' (SSet.yonedaEquiv edgeH))
  have hpi_L : ∀ c, mapπ₀ g (mapπ₀ h c) = c := fun c ↦ by
    rw [← mapπ₀_comp_apply, hmapπ₀_homotopy H_L, mapπ₀_id_apply]
  have hpi_R : ∀ c, mapπ₀ h (mapπ₀ g c) = c := fun c ↦ by
    rw [← mapπ₀_comp_apply, hmapπ₀_homotopy H_R, mapπ₀_id_apply]
  let h' := componentSubcomplexMap h (fun c ↦ R (mapπ₀ h c)) R (fun _ hc ↦ hc)
  let g' := componentSubcomplexMap g R (fun c ↦ R (mapπ₀ h c))
    (fun c hc ↦ by rwa [hpi_R])
  have restrictHomotopy {Z : SSet.{u}} {f : Z ⟶ Z} (H : SSet.Homotopy f (𝟙 Z))
      (Q : π₀ Z → Prop)
      (f' : (LeanFormalizations.Quasicategories.componentSubcomplex Q : SSet.{u}) ⟶
        (LeanFormalizations.Quasicategories.componentSubcomplex Q : SSet.{u}))
      (hf' : f' ≫ (LeanFormalizations.Quasicategories.componentSubcomplex Q).ι =
        (LeanFormalizations.Quasicategories.componentSubcomplex Q).ι ≫ f) :
      Nonempty (SSet.Homotopy f' (𝟙 (LeanFormalizations.Quasicategories.componentSubcomplex Q : SSet.{u}))) := by
    let Hmap : (LeanFormalizations.Quasicategories.componentSubcomplex Q : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Z :=
      ((LeanFormalizations.Quasicategories.componentSubcomplex Q).ι ▷ (Δ[1] : SSet.{u})) ≫ H.h
    have hrange : Subcomplex.range Hmap ≤ LeanFormalizations.Quasicategories.componentSubcomplex Q := by
      intro ⟨k⟩ y hy
      rcases hy with ⟨⟨x, t⟩, rfl⟩
      rw [mem_componentSubcomplex_iff Q _ (SimplexCategory.const ⦋0⦌ k 0)]
      let x₀ : (LeanFormalizations.Quasicategories.componentSubcomplex Q : SSet.{u}) _⦋0⦌ :=
        (LeanFormalizations.Quasicategories.componentSubcomplex Q : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ k 0).op x
      let t₀ : (Δ[1] : SSet.{u}) _⦋0⦌ :=
        (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ k 0).op t
      have h0 : Z.map (SimplexCategory.const ⦋0⦌ k 0).op (Hmap.app (op k) (x, t)) =
          H.h.app (op ⦋0⦌) (x₀.val, t₀) := by
        have hnat := ConcreteCategory.congr_hom
          (Hmap.naturality (SimplexCategory.const ⦋0⦌ k 0).op)
          ((x, t) : ((LeanFormalizations.Quasicategories.componentSubcomplex Q : SSet.{u}) ⊗
            (Δ[1] : SSet.{u})).obj (op k))
        exact hnat.symm
      rw [h0]
      have hx₀ : Q (π₀.mk x₀.val) := (mem_componentSubcomplex_obj_zero Q x₀.val).1 x₀.property
      let edgeH : (Δ[1] : SSet.{u}) ⟶ Z :=
        lift (SSet.const x₀.val) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h
      have h1 : edgeH.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = x₀.val := by
        have h1' : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ edgeH =
            SSet.const x₀.val := by
          dsimp only [edgeH]
          have : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              lift (SSet.const x₀.val) (𝟙 _) = SSet.const x₀.val ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₁, SSet.comp_const]
            · simp [SSet.ι₁, SSet.comp_const]
          rw [← Category.assoc, this, Category.assoc, H.h₁, Category.comp_id]
        have := congrArg SSet.yonedaEquiv h1'
        simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using this
      have hedge_app (i : Fin 2) :
          edgeH.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
          H.h.app (op ⦋0⦌) (x₀.val, stdSimplex.obj₀Equiv.symm i) := by
        dsimp only [edgeH]
        change H.h.app (op ⦋0⦌)
          ((SSet.const x₀.val).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i),
            stdSimplex.obj₀Equiv.symm i) = _
        have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
        simp only [SSet.const_app, h0, op_id, CategoryTheory.Functor.map_id, types_id_apply,
          ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk]
      have hcomp_eq : π₀.mk (H.h.app (op ⦋0⦌) (x₀.val, t₀)) = π₀.mk x₀.val := by
        obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective t₀
        rw [← hj]
        fin_cases j
        · dsimp only [Fin.zero_eta]
          have hsrc : Z.δ 1 (SSet.yonedaEquiv edgeH) = H.h.app (op ⦋0⦌) (x₀.val, stdSimplex.obj₀Equiv.symm 0) := by
            rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
              SSet.yonedaEquiv_const]
            exact hedge_app 0
          have htgt : Z.δ 0 (SSet.yonedaEquiv edgeH) = x₀.val := by
            rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
              SSet.yonedaEquiv_const]; exact h1
          rw [← hsrc, ← htgt]
          exact SSet.π₀.sound (Edge.mk' (SSet.yonedaEquiv edgeH))
        · dsimp only [Fin.mk_one]
          rw [← hedge_app 1, h1]
      rwa [hcomp_eq]
    let H' : (LeanFormalizations.Quasicategories.componentSubcomplex Q : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
        (LeanFormalizations.Quasicategories.componentSubcomplex Q : SSet.{u}) :=
      Subcomplex.lift Hmap hrange
    exact ⟨{ h := H'
             h₀ := by
               apply (cancel_mono (LeanFormalizations.Quasicategories.componentSubcomplex Q).ι).1
               change SSet.ι₀ ≫ H' ≫ (LeanFormalizations.Quasicategories.componentSubcomplex Q).ι =
                 f' ≫ (LeanFormalizations.Quasicategories.componentSubcomplex Q).ι
               rw [Subcomplex.lift_ι, hf']
               dsimp only [Hmap]
               rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, H.h₀]
             h₁ := by
               apply (cancel_mono (LeanFormalizations.Quasicategories.componentSubcomplex Q).ι).1
               change SSet.ι₁ ≫ H' ≫ (LeanFormalizations.Quasicategories.componentSubcomplex Q).ι =
                 𝟙 _ ≫ (LeanFormalizations.Quasicategories.componentSubcomplex Q).ι
               rw [Subcomplex.lift_ι, Category.id_comp]
               dsimp only [Hmap]
               rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, H.h₁, Category.comp_id]
             rel := by
               ext ⟨n⟩ ⟨⟨x, hx⟩, _⟩
               exact hx.elim }⟩
  refine ⟨g', ?_, ?_⟩
  · exact restrictHomotopy H_L _ (h' ≫ g') (by
      rw [Category.assoc, componentSubcomplexMap_ι, ← Category.assoc, componentSubcomplexMap_ι,
        Category.assoc])
  · exact restrictHomotopy H_R _ (g' ≫ h') (by
      rw [Category.assoc, componentSubcomplexMap_ι, ← Category.assoc, componentSubcomplexMap_ι,
        Category.assoc])

/-! ### Part 5c.4: Sections of the décalage arrow at every degree `k` -/

set_option maxHeartbeats 600000 in
/-- At every vertex `k` of `N(Δ)ᵒᵖ`, the arrow `W.decalageTransformation(k) : W_{n+1} ⟶ W_n`
admits a canonical section `W_n ⟶ W_{n+1}` in `X_{/W_n}`, induced by `SimplexCategory.σ (Fin.last n)`. -/
theorem exists_section_decalage_vertex {X : SSet.{u + 1}} [X.Quasicategory]
    (W : AugmentedSimplicialObjectIn X) (k : (simplexCategoryNerve.{u + 1}).op _⦋0⦌) :
    let d := simplicialJoinInl (simplexCategoryNerve.{u + 1}).op (Δ[0] : SSet.{u + 1}) ≫
      simplicialObjectAugmentationIso.hom ≫ W.decalageTransformation
    let w := d.app (op ⦋0⦌) k
    let S := (arrowEndpoint X 1).app (op ⦋0⦌) w
    Nonempty (Edge (overcategoryVertex (Edge.id S)) (overcategoryVertex (arrowVertexEdge w))) := by
  intro d w S
  let a : (AsSmall.{u + 1} AugmentedSimplexCategory)ᵒᵖ :=
    (simplicialObjectAugmentationInclusion.app (op ⦋0⦌) k).obj 0
  have ha_of : ∃ m : ℕ, (AsSmall.down.obj a.unop) = WithInitial.of ⦋m⦌ :=
    ⟨(AsSmall.down.obj (k.obj 0)).len, rfl⟩
  obtain ⟨m, hm⟩ := ha_of
  let a_orig : AugmentedSimplexCategory := AsSmall.down.obj a.unop
  let proj_aug : a_orig ⟶ AugmentedSimplexCategory.shift.obj a_orig :=
    AugmentedSimplexCategory.shiftInclusionApp a_orig
  let σ_aug : AugmentedSimplexCategory.shift.obj (WithInitial.of ⦋m⦌) ⟶ WithInitial.of ⦋m⦌ :=
    SimplexCategory.σ (Fin.last m)
  let sec_aug : AugmentedSimplexCategory.shift.obj a_orig ⟶ a_orig :=
    eqToHom (congrArg AugmentedSimplexCategory.shift.obj hm) ≫ σ_aug ≫ eqToHom hm.symm
  have hcomp_aug : proj_aug ≫ sec_aug = 𝟙 a_orig := by
    dsimp only [proj_aug, sec_aug]
    have key : ∀ (x : AugmentedSimplexCategory) (hx : x = WithInitial.of ⦋m⦌),
        AugmentedSimplexCategory.shiftInclusionApp x ≫
          eqToHom (congrArg AugmentedSimplexCategory.shift.obj hx) ≫
          σ_aug ≫ eqToHom hx.symm = 𝟙 x := by
      rintro _ rfl
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      change Fin.predAbove (Fin.last m) i.castSucc = i
      by_cases hi : i = Fin.last m
      · subst hi; exact Fin.predAbove_castSucc_self (Fin.last m)
      · exact Fin.predAbove_of_lt_succ (Fin.last m) i.castSucc (by
          have := i.isLt; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
          omega)
    exact key a_orig hm
  let proj_op : augmentedShift.obj a ⟶ a := augmentedShiftProjection.app a
  let sec_op : a ⟶ augmentedShift.obj a := (AsSmall.up.map sec_aug).op
  have hcomp_op : sec_op ≫ proj_op = 𝟙 a := by
    apply Quiver.Hom.unop_inj; apply ULift.ext
    exact hcomp_aug
  let tri_s : augmentedSimplicialObjectIndex.{u + 1} _⦋2⦌ := ComposableArrows.mk₂ sec_op proj_op
  let tri : (Δ[2] : SSet.{u + 1}) ⟶ augmentedSimplicialObjectIndex.{u + 1} :=
    SSet.yonedaEquiv.symm tri_s
  let triX : (Δ[2] : SSet.{u + 1}) ⟶ X := tri ≫ W
  let a₀ : augmentedSimplicialObjectIndex.{u + 1} _⦋0⦌ := ComposableArrows.mk₀ a
  have ha_inc : simplicialObjectAugmentationInclusion.app (op ⦋0⦌) k = a₀ :=
    ComposableArrows.ext₀ rfl
  have hS_eq : S = W.app (op ⦋0⦌) a₀ := by
    have h1 := ConcreteCategory.congr_hom (congr_app
      (show simplicialJoinInl _ _ ≫ simplicialObjectAugmentationIso.hom ≫
        W.decalageTransformation ≫ arrowEndpoint X 1 =
        simplicialObjectAugmentationInclusion ≫ W by
        rw [W.decalageTransformation_comp_arrowEndpoint_one, ← Category.assoc,
          simplicialObjectAugmentationIso_inl]) (op ⦋0⦌)) k
    change S = W.app (op ⦋0⦌) (simplicialObjectAugmentationInclusion.app (op ⦋0⦌) k) at h1
    rw [h1, ha_inc]
  have htri_d0 : stdSimplex.δ (0 : Fin 3) ≫ triX = SSet.yonedaEquiv.symm (arrowVertexEdge w).edge := by
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ tri =
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const a₀) ≫
          augmentedShiftArrow.{u + 1} := by
      apply SSet.yonedaEquiv.injective
      dsimp only [tri]
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      refine ComposableArrows.ext₁ rfl rfl ?_
      rfl
    have hw_eq : SSet.yonedaEquiv.symm (arrowVertexEdge w).edge =
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const a₀) ≫
          augmentedShiftArrow.{u + 1} ≫ W := by
      have hw1 : w = SSet.yonedaEquiv (SSet.const a₀ ≫ W.decalageTransformation) := by
        dsimp only [w, d]
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
        have hinc := ConcreteCategory.congr_hom (congr_app simplicialObjectAugmentationIso_inl (op ⦋0⦌)) k
        change W.decalageTransformation.app (op ⦋0⦌)
          ((simplicialJoinInl _ _ ≫ simplicialObjectAugmentationIso.hom).app (op ⦋0⦌) k) = _
        rw [hinc, ha_inc]
      have hve : arrowVertexEquiv X w = SSet.yonedaEquiv.symm (arrowVertexEdge w).edge :=
        (Equiv.eq_symm_apply _).2 (arrowVertexEdge_edge_eq w).symm
      rw [← hve, hw1, AugmentedSimplicialObjectIn.decalageTransformation,
        ← curry_natural_left, arrowVertexEquiv_yonedaEquiv_curry, ← Category.assoc, ← Category.assoc,
        lift_whiskerLeft, SSet.comp_const, Category.assoc]
    dsimp only [triX]
    rw [← Category.assoc, h0, Category.assoc, ← hw_eq]
  have htri_d1 : stdSimplex.δ (1 : Fin 3) ≫ triX = SSet.yonedaEquiv.symm (Edge.id S).edge := by
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ tri = SSet.const a₀ := by
      apply SSet.yonedaEquiv.injective
      dsimp only [tri]
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      refine ComposableArrows.ext₁ rfl rfl ?_
      exact hcomp_op
    dsimp only [triX]
    rw [← Category.assoc, h1, SSet.const_comp, ← hS_eq]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op S = X.σ 0 S
    exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ X.map φ.op S)
      (Subsingleton.elim _ _)
  -- Convert `triX` into a 1-simplex of `simplicialOvercategory (SSet.const S)` via `simplicialJoinStdIso 1 0`.
  have htri_inr : simplicialJoinInr (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
      (simplicialJoinStdIso 1 0).hom ≫ triX = SSet.const S := by
    rw [← Category.assoc, simplicialJoinStdIso_inr]
    have h2 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      rw [CosimplicialObject.δ, CosimplicialObject.δ, ← Functor.map_comp]
      congr 1; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
    rw [h2, Category.assoc, htri_d0, (arrowVertexEdge w).δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero]
  let secMap : (Δ[1] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
    (simplicialOvercategoryHomEquiv (SSet.const S) (Δ[1] : SSet.{u + 1})).symm
      ⟨(simplicialJoinStdIso 1 0).hom ≫ triX, htri_inr⟩
  have hsec_end (i : Fin 2) {x : X _⦋0⦌} (e : Edge x S)
      (he : stdSimplex.δ (if i = 1 then (1 : Fin 3) else 0) ≫ triX = SSet.yonedaEquiv.symm e.edge) :
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).δ i (SSet.yonedaEquiv secMap) =
        overcategoryVertex e := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply (simplicialOvercategoryVertexEquiv (SSet.const S)).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply,
      simplicialOvercategoryHomEquiv_naturality]
    dsimp only [secMap]
    rw [Equiv.apply_symm_apply, ← Category.assoc]
    have hnat := HigherToposTheory.simplicialJoinStdIso_naturality.{u + 1}
      (SimplexCategory.δ i) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at hnat
    have hmap : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
        SimplexCategory.δ (if i = 1 then (1 : Fin 3) else 0) := by
      fin_cases i
      · apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl
      · apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl
    rw [hmap] at hnat
    change (simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ i) ×ₘ 𝟙 Δ[0]) ≫
      (simplicialJoinStdIso (0 + 1) 0).hom) ≫ triX = _
    rw [hnat, Category.assoc]
    change (simplicialJoinStdIso 0 0).hom ≫
      stdSimplex.δ (if i = 1 then (1 : Fin 3) else 0) ≫ triX = _
    rw [he]
    exact (simplicialOvercategoryVertexEquiv_overcategoryVertex e).symm
  exact ⟨Edge.mk (SSet.yonedaEquiv secMap)
    (hsec_end 1 (Edge.id S) htri_d1)
    (hsec_end 0 (arrowVertexEdge w) htri_d0)⟩

end CechDescentInfrastructure


section CechDescentSummand

set_option backward.isDefEq.respectTransparency false

/-- `inducedCotensorMap` changes by `eqToHom` when replacing `q₁` or `q₂` by an equal diagram. -/
private theorem inducedCotensorMap_congr_q {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {n : ℕ} {g₁ g₂ : Y _⦋0⦌}
    {q₁ q₁' q₂ q₂' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
    (h1 : q₁ = q₁') (h2 : q₂ = q₂')
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const g₁) (hlim₁ : IsLimitDiagram q₁)
    (hq₁' : simplicialJoinInr _ _ ≫ q₁' = SSet.const g₁) (hlim₁' : IsLimitDiagram q₁')
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const g₂) (hlim₂ : IsLimitDiagram q₂)
    (hq₂' : simplicialJoinInr _ _ ≫ q₂' = SSet.const g₂) (hlim₂' : IsLimitDiagram q₂')
    (f : HomotopyCategory.mk g₁ ⟶ HomotopyCategory.mk g₂) :
    BandedRelativeGerbe.inducedCotensorMap hY hq₁ hlim₁ hq₂ hlim₂ f =
      eqToHom (congrArg (fun q ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))) h1) ≫
      BandedRelativeGerbe.inducedCotensorMap hY hq₁' hlim₁' hq₂' hlim₂' f ≫
      eqToHom (congrArg (fun q ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))) h2.symm) := by
  subst h1 h2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Pullback along an effective epimorphism reflects isomorphisms in `h(X_{/S₂})`. -/
theorem isIso_of_isIso_slicePullback_effectiveEpimorphism {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {S₁ S₂ : X _⦋0⦌} {b : Edge S₁ S₂}
    (hb : IsEffectiveEpimorphism b)
    (P : SlicePullback (SSet.const S₁) (SSet.const S₂) (SSet.yonedaEquiv.symm b.edge))
    {y₁ y₂ : (simplicialOvercategory (SSet.const S₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (φ :
      let : (simplicialOvercategory (SSet.const S₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk y₁ ⟶ HomotopyCategory.mk y₂)
    (hφ :
      let : (simplicialOvercategory (SSet.const S₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      let : (simplicialOvercategory (SSet.const S₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      IsIso ((SSet.mapHomotopyCategory P.functor).map φ)) :
    let : (simplicialOvercategory (SSet.const S₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsIso φ := by
  let : (simplicialOvercategory (SSet.const S₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const S₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨σ0, hσ0⟩ := exists_edge_of_homotopyCategory_hom φ
  let σ : Edge y₁ y₂ := σ0.ofEq rfl rfl
  have hσ : homMk σ = φ := hσ0
  rw [← hσ] at hφ ⊢
  have hIso' : IsIso (homMk ((σ.map P.functor).map (simplicialOvercategoryProjection (SSet.const S₁)))) := by
    rw [← SSet.mapHomotopyCategory_map_homMk, ← SSet.mapHomotopyCategory_map_homMk]
    exact (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S₁))).map_isIso _
  have hTrunc' : IsTruncatedMorphism (-2)
      ((σ.map P.functor).map (simplicialOvercategoryProjection (SSet.const S₁))) :=
    (isTruncatedMorphism_neg_two_iff_isIso _).2 hIso'
  have hTrunc := isTruncatedMorphism_of_slicePullback hX.connectivityAmbient.hasUniversalColimitsOfShape
    hX.connectivityAmbient.exists_isInfinityColimit hb P (-2) σ hTrunc'
  have hIsoProj : IsIso (homMk (σ.map (simplicialOvercategoryProjection (SSet.const S₂)))) :=
    (isTruncatedMorphism_neg_two_iff_isIso _).1 hTrunc
  exact isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection _) σ hIsoProj

/-- Band-compatibility relation on an edge `α : w ⟶ p` in `Fun(Δ¹, X)` relative to a Cartesian
leg `leg : w ⟶ w_aug` and chosen `SlicePullback`s `P_u, P_h`. -/
@[expose] def bandCompatEq {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [(discreteObjectsInclusion X).Monoidal]
    {t : X _⦋0⦌} {ht : IsFinal X t} {m : ℕ}
    {A_obj : CommGrp (discreteObjectsCategory X)}
    {w_aug p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
    (B_x : BandedRelativeGerbe hX ht m A_obj ((arrowEndpoint X 1).app (op ⦋0⦌) w_aug)
      (overcategoryVertex (arrowVertexEdge w_aug)))
    (B_p : BandedRelativeGerbe hX ht m A_obj ((arrowEndpoint X 1).app (op ⦋0⦌) p)
      (overcategoryVertex (arrowVertexEdge p)))
    {w : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
    (leg : Edge w w_aug) (hleg : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm leg.edge))
    (α : Edge w p)
    (P_u : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w_aug))
      (SSet.yonedaEquiv.symm (leg.map (arrowEndpoint X 1)).edge))
    (P_h : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p))
      (SSet.yonedaEquiv.symm (α.map (arrowEndpoint X 1)).edge)) : Prop :=
  let S := (arrowEndpoint X 1).app (op ⦋0⦌) w
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  haveI : IsIso (sliceComparison leg P_u) :=
    (isIso_sliceComparison_iff hX.connectivityAmbient.isCartesianFibration leg P_u).2 hleg
  (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
    (BandedRelativeGerbe.inducedCotensorMap (isInfinityTopos_simplicialOvercategory hX S)
      (B_x.pullback P_u).hq (B_x.pullback P_u).hlim
      (B_p.pullback P_h).hq (B_p.pullback P_h).hlim
      (inv (sliceComparison leg P_u) ≫ sliceComparison α P_h)) ≫
    (B_p.pullback P_h).lam = (B_x.pullback P_u).lam

set_option maxHeartbeats 600000 in
/-- Pullback naturality of `inducedCotensorMap` directly on `B₁.pullback P` and `B₂.pullback P`. -/
private theorem inducedCotensorMap_pullback_gerbe {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [(discreteObjectsInclusion X).Monoidal]
    {t : X _⦋0⦌} {ht : IsFinal X t} {m : ℕ}
    {A_obj : CommGrp (discreteObjectsCategory X)}
    {S' S : X _⦋0⦌} {h : Edge S' S}
    (P : SlicePullback (SSet.const S') (SSet.const S) (SSet.yonedaEquiv.symm h.edge))
    {g₁ g₂ : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (B₁ : BandedRelativeGerbe hX ht m A_obj S g₁)
    (B₂ : BandedRelativeGerbe hX ht m A_obj S g₂)
    (f :
      let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk g₁ ⟶ HomotopyCategory.mk g₂) :
    let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (SSet.const S' : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S'))).map
      (BandedRelativeGerbe.inducedCotensorMap (isInfinityTopos_simplicialOvercategory hX S')
        (B₁.pullback P).hq (B₁.pullback P).hlim
        (B₂.pullback P).hq (B₂.pullback P).hlim
        ((SSet.mapHomotopyCategory P.functor).map f)) ≫
      (B₂.pullback P).lam =
    eqToHom (congrArg HomotopyCategory.mk
      (congrArg ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋0⦌))
        (by
          change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (B₁.pullback P).q) =
            P.functor.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B₁.q))
          rw [B₁.pullback_q P, ← Category.assoc, SSet.yonedaEquiv_comp]))) ≫
      homMk (P.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B₁.q))) ≫
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
        (BandedRelativeGerbe.inducedCotensorMap (isInfinityTopos_simplicialOvercategory hX S)
          B₁.hq B₁.hlim B₂.hq B₂.hlim f) ≫
      B₂.lam := by
  intro _ _
  have hq₁' : simplicialJoinInr _ _ ≫ (B₁.q ≫ P.functor) = SSet.const (P.functor.app (op ⦋0⦌) g₁) := by
    rw [← Category.assoc, B₁.hq, SSet.const_comp]
  have hq₂' : simplicialJoinInr _ _ ≫ (B₂.q ≫ P.functor) = SSet.const (P.functor.app (op ⦋0⦌) g₂) := by
    rw [← Category.assoc, B₂.hq, SSet.const_comp]
  rw [inducedCotensorMap_congr_q (isInfinityTopos_simplicialOvercategory hX S')
    (B₁.pullback_q P) (B₂.pullback_q P)
    (B₁.pullback P).hq (B₁.pullback P).hlim hq₁' (P.isLimitDiagram_comp_functor B₁.hlim)
    (B₂.pullback P).hq (B₂.pullback P).hlim hq₂' (P.isLimitDiagram_comp_functor B₂.hlim),
    B₂.lam_pullback P, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans_assoc]
  have hpb := inducedCotensorMap_pullback hX P B₁.hq B₁.hlim B₂.hq B₂.hlim f
  have hpb' := congrArg (· ≫ B₂.lam) hpb
  simp only [Category.assoc] at hpb'
  rw [hpb']
  simp only [eqToHom_trans_assoc]

set_option maxHeartbeats 600000 in
/-- Compatibility of `B.lam_pullback` with the comparison isomorphism `κ` from
`exists_sliceComparison_comp_triangle`: `π(inducedCotensorMap κ) ≫ (B.pullback P₁).lam = ((B.pullback P₂).pullback P_b).lam`. -/
theorem inducedCotensorMap_kappa_lam {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [(discreteObjectsInclusion X).Monoidal]
    {t : X _⦋0⦌} {ht : IsFinal X t} {m : ℕ}
    {A_obj : CommGrp (discreteObjectsCategory X)}
    {S₁ S₂ S₃ : X _⦋0⦌} {b : Edge S₁ S₂} {h₂ : Edge S₂ S₃} {h₁ : Edge S₁ S₃}
    (P_b : SlicePullback (SSet.const S₁) (SSet.const S₂) (SSet.yonedaEquiv.symm b.edge))
    (P₂ : SlicePullback (SSet.const S₂) (SSet.const S₃) (SSet.yonedaEquiv.symm h₂.edge))
    (P₁ : SlicePullback (SSet.const S₁) (SSet.const S₃) (SSet.yonedaEquiv.symm h₁.edge))
    {g₃ : (simplicialOvercategory (SSet.const S₃ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (B : BandedRelativeGerbe hX ht m A_obj S₃ g₃)
    (κ :
      let : (simplicialOvercategory (SSet.const S₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) g₃)) ⟶
        HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) g₃))
    (hκ :
      let : (simplicialOvercategory (SSet.const S₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      have hq₁₂ : simplicialJoinInr _ _ ≫ ((B.q ≫ P₂.functor) ≫ P_b.functor) =
          SSet.const (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) g₃)) := by
        rw [← Category.assoc, ← Category.assoc, B.hq, SSet.const_comp, SSet.const_comp]
      have hq₁ : simplicialJoinInr _ _ ≫ (B.q ≫ P₁.functor) =
          SSet.const (P₁.functor.app (op ⦋0⦌) g₃) := by
        rw [← Category.assoc, B.hq, SSet.const_comp]
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S₁))).map
        (BandedRelativeGerbe.inducedCotensorMap (isInfinityTopos_simplicialOvercategory hX S₁)
          hq₁₂ (P_b.isLimitDiagram_comp_functor (P₂.isLimitDiagram_comp_functor B.hlim))
          hq₁ (P₁.isLimitDiagram_comp_functor B.hlim) κ) ≫
        eqToHom (congrArg (fun z ↦ HomotopyCategory.mk
          ((simplicialOvercategoryProjection (SSet.const S₁)).app (op ⦋0⦌) z))
          (by rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl)) ≫
        homMk (P₁.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B.q))) =
      eqToHom (congrArg (fun z ↦ HomotopyCategory.mk
          ((simplicialOvercategoryProjection (SSet.const S₁)).app (op ⦋0⦌) z))
          (by rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]; rfl)) ≫
        homMk (P_b.edge (P₂.functor.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B.q)))) ≫
        homMk (P₂.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B.q)))) :
    let : (simplicialOvercategory (SSet.const S₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S₁))).map
      (BandedRelativeGerbe.inducedCotensorMap (isInfinityTopos_simplicialOvercategory hX S₁)
        ((B.pullback P₂).pullback P_b).hq ((B.pullback P₂).pullback P_b).hlim
        (B.pullback P₁).hq (B.pullback P₁).hlim κ) ≫
      (B.pullback P₁).lam =
    ((B.pullback P₂).pullback P_b).lam := by
  intro _
  have hq₁₂ : simplicialJoinInr _ _ ≫ ((B.q ≫ P₂.functor) ≫ P_b.functor) =
      SSet.const (P_b.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) g₃)) := by
    rw [← Category.assoc, ← Category.assoc, B.hq, SSet.const_comp, SSet.const_comp]
  have hq₁ : simplicialJoinInr _ _ ≫ (B.q ≫ P₁.functor) =
      SSet.const (P₁.functor.app (op ⦋0⦌) g₃) := by
    rw [← Category.assoc, B.hq, SSet.const_comp]
  have hq_lhs : ((B.pullback P₂).pullback P_b).q = (B.q ≫ P₂.functor) ≫ P_b.functor := by
    rw [(B.pullback P₂).pullback_q P_b, B.pullback_q P₂]
  rw [inducedCotensorMap_congr_q (isInfinityTopos_simplicialOvercategory hX S₁)
    hq_lhs (B.pullback_q P₁)
    ((B.pullback P₂).pullback P_b).hq ((B.pullback P₂).pullback P_b).hlim
    hq₁₂ (P_b.isLimitDiagram_comp_functor (P₂.isLimitDiagram_comp_functor B.hlim))
    (B.pullback P₁).hq (B.pullback P₁).hlim hq₁ (P₁.isLimitDiagram_comp_functor B.hlim),
    B.lam_pullback P₁, ((B.pullback P₂).lam_pullback P_b), B.lam_pullback P₂,
    Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans_assoc]
  have hκ' := congrArg (· ≫ B.lam) hκ
  simp only [Category.assoc] at hκ'
  rw [hκ']
  have hq₂ : SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (B.pullback P₂).q) =
      P₂.functor.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B.q)) := by
    rw [B.pullback_q P₂, ← Category.assoc, SSet.yonedaEquiv_comp]
  have hEdge : ∀ {x₁ x₂ : (simplicialOvercategory (SSet.const S₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
      (hx : x₁ = x₂),
      homMk (P_b.edge x₁) =
        eqToHom (congrArg (fun z ↦ HomotopyCategory.mk
          ((simplicialOvercategoryProjection (SSet.const S₁)).app (op ⦋0⦌) (P_b.functor.app (op ⦋0⦌) z))) hx) ≫
        homMk (P_b.edge x₂) ≫
        eqToHom (congrArg (fun z ↦ HomotopyCategory.mk
          ((simplicialOvercategoryProjection (SSet.const S₂)).app (op ⦋0⦌) z)) hx.symm) := by
    rintro x _ rfl; simp
  rw [hEdge hq₂]
  simp only [Category.assoc, eqToHom_trans_assoc]
  conv_rhs => simp only [eqToHom_refl, Category.id_comp]

set_option maxHeartbeats 600000 in
/-- **2-simplex invariance of Cartesianness + band-compatibility**:
Given two 2-simplices in `Fun(Δ¹, X)` sharing `d₂ = γ : w₁ ⟶ w₂` (with `γ` Cartesian and
`b := γ.map (arrowEndpoint X 1)` an effective epimorphism), `α₁` is Cartesian and band-compatible
iff `α₂` is Cartesian and band-compatible. This simultaneously proves:
1. Independence of `bandCompatEq` from the choice of `SlicePullback`s `P_u, P_h`;
2. Homotopy invariance of `PredEdge k α` in `α`;
3. Edge-invariance of `Pred` on `Q` (hence `IsComponentSummand`). -/
theorem bandCompat_iff_of_triangle {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [(discreteObjectsInclusion X).Monoidal]
    {t : X _⦋0⦌} {ht : IsFinal X t} {m : ℕ}
    {A_obj : CommGrp (discreteObjectsCategory X)}
    {w_aug p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
    (B_x : BandedRelativeGerbe hX ht m A_obj ((arrowEndpoint X 1).app (op ⦋0⦌) w_aug)
      (overcategoryVertex (arrowVertexEdge w_aug)))
    (B_p : BandedRelativeGerbe hX ht m A_obj ((arrowEndpoint X 1).app (op ⦋0⦌) p)
      (overcategoryVertex (arrowVertexEdge p)))
    {w₁ w₂ : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
    (γ : Edge w₁ w₂) (hγ_cart : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm γ.edge))
    (hb_eff : IsEffectiveEpimorphism (γ.map (arrowEndpoint X 1)))
    (leg₂ : Edge w₂ w_aug) (hleg₂ : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm leg₂.edge))
    (leg₁ : Edge w₁ w_aug) (hleg₁ : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm leg₁.edge))
    (τ_leg : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hτl₂ : stdSimplex.δ (2 : Fin 3) ≫ τ_leg = SSet.yonedaEquiv.symm γ.edge)
    (hτl₀ : stdSimplex.δ (0 : Fin 3) ≫ τ_leg = SSet.yonedaEquiv.symm leg₂.edge)
    (hτl₁ : stdSimplex.δ (1 : Fin 3) ≫ τ_leg = SSet.yonedaEquiv.symm leg₁.edge)
    (α₂ : Edge w₂ p) (α₁ : Edge w₁ p)
    (τ_p : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hτp₂ : stdSimplex.δ (2 : Fin 3) ≫ τ_p = SSet.yonedaEquiv.symm γ.edge)
    (hτp₀ : stdSimplex.δ (0 : Fin 3) ≫ τ_p = SSet.yonedaEquiv.symm α₂.edge)
    (hτp₁ : stdSimplex.δ (1 : Fin 3) ≫ τ_p = SSet.yonedaEquiv.symm α₁.edge)
    (P_u₂ : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₂))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w_aug))
      (SSet.yonedaEquiv.symm (leg₂.map (arrowEndpoint X 1)).edge))
    (P_u₁ : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w_aug))
      (SSet.yonedaEquiv.symm (leg₁.map (arrowEndpoint X 1)).edge))
    (P_h₂ : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₂))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p))
      (SSet.yonedaEquiv.symm (α₂.map (arrowEndpoint X 1)).edge))
    (P_h₁ : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p))
      (SSet.yonedaEquiv.symm (α₁.map (arrowEndpoint X 1)).edge)) :
    (IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm α₁.edge) ∧
      bandCompatEq B_x B_p leg₁ hleg₁ α₁ P_u₁ P_h₁) ↔
    (IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm α₂.edge) ∧
      bandCompatEq B_x B_p leg₂ hleg₂ α₂ P_u₂ P_h₂) := by
  have hCart := hX.connectivityAmbient.isCartesianFibration
  obtain ⟨P_b⟩ := nonempty_slicePullback hCart (γ.map (arrowEndpoint X 1))
  let S₁ := (arrowEndpoint X 1).app (op ⦋0⦌) w₁
  let S₂ := (arrowEndpoint X 1).app (op ⦋0⦌) w₂
  let : (simplicialOvercategory (SSet.const S₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const S₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨κ_u, hκ_u_eq, hκ_u_cot⟩ :=
    exists_sliceComparison_comp_triangle hX τ_leg γ leg₂ leg₁ hτl₂ hτl₀ hτl₁ P_b P_u₂ P_u₁
  obtain ⟨κ_h, hκ_h_eq, hκ_h_cot⟩ :=
    exists_sliceComparison_comp_triangle hX τ_p γ α₂ α₁ hτp₂ hτp₀ hτp₁ P_b P_h₂ P_h₁
  have : IsIso (sliceComparison γ P_b) := (isIso_sliceComparison_iff hCart γ P_b).2 hγ_cart
  have : IsIso (sliceComparison leg₂ P_u₂) := (isIso_sliceComparison_iff hCart leg₂ P_u₂).2 hleg₂
  have : IsIso (sliceComparison leg₁ P_u₁) := (isIso_sliceComparison_iff hCart leg₁ P_u₁).2 hleg₁
  -- First prove Cartesianness equivalence `IsCartesianEdge α₁ ↔ IsCartesianEdge α₂`.
  have hCart_iff : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm α₁.edge) ↔
      IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm α₂.edge) := by
    rw [← isIso_sliceComparison_iff hCart α₁ P_h₁, ← isIso_sliceComparison_iff hCart α₂ P_h₂]
    constructor
    · intro h1
      have h2 : IsIso (sliceComparison γ P_b ≫
          (SSet.mapHomotopyCategory P_b.functor).map (sliceComparison α₂ P_h₂) ≫ κ_h.hom) := by
        rw [hκ_h_eq]; exact h1
      have h3 : IsIso ((SSet.mapHomotopyCategory P_b.functor).map (sliceComparison α₂ P_h₂) ≫ κ_h.hom) :=
        IsIso.of_isIso_comp_left (sliceComparison γ P_b) _
      have h4 : IsIso ((SSet.mapHomotopyCategory P_b.functor).map (sliceComparison α₂ P_h₂)) :=
        IsIso.of_isIso_comp_right _ κ_h.hom
      exact isIso_of_isIso_slicePullback_effectiveEpimorphism hX hb_eff P_b _ h4
    · intro h2
      rw [← hκ_h_eq]
      infer_instance
  -- Second prove `bandCompatEq` equivalence!
  let φ₁ := inv (sliceComparison leg₁ P_u₁) ≫ sliceComparison α₁ P_h₁
  let φ₂ := inv (sliceComparison leg₂ P_u₂) ≫ sliceComparison α₂ P_h₂
  have hφ_rel : φ₁ = κ_u.inv ≫ (SSet.mapHomotopyCategory P_b.functor).map φ₂ ≫ κ_h.hom := by
    dsimp only [φ₁, φ₂]
    rw [Functor.map_comp, IsIso.inv_comp_eq, ← hκ_u_eq, ← hκ_h_eq]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Functor.map_comp_assoc, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hκu_lam := inducedCotensorMap_kappa_lam P_b P_u₂ P_u₁ B_x κ_u.hom (hκ_u_cot B_x.hq B_x.hlim)
  have hκh_lam := inducedCotensorMap_kappa_lam P_b P_h₂ P_h₁ B_p κ_h.hom (hκ_h_cot B_p.hq B_p.hlim)
  let hY₁ := isInfinityTopos_simplicialOvercategory hX S₁
  let hY₂ := isInfinityTopos_simplicialOvercategory hX S₂
  let π₁ := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S₁ : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let π₂ := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S₂ : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let iκu := π₁.map (BandedRelativeGerbe.inducedCotensorMap hY₁
    ((B_x.pullback P_u₂).pullback P_b).hq ((B_x.pullback P_u₂).pullback P_b).hlim
    (B_x.pullback P_u₁).hq (B_x.pullback P_u₁).hlim κ_u.hom)
  let iκu_inv := π₁.map (BandedRelativeGerbe.inducedCotensorMap hY₁
    (B_x.pullback P_u₁).hq (B_x.pullback P_u₁).hlim
    ((B_x.pullback P_u₂).pullback P_b).hq ((B_x.pullback P_u₂).pullback P_b).hlim κ_u.inv)
  have hiκu_comp : iκu ≫ iκu_inv = 𝟙 _ := by
    dsimp only [iκu, iκu_inv]
    rw [← Functor.map_comp, ← inducedCotensorMap_comp, Iso.hom_inv_id, inducedCotensorMap_id,
      CategoryTheory.Functor.map_id]
  have hiκu_inv_comp : iκu_inv ≫ iκu = 𝟙 _ := by
    dsimp only [iκu, iκu_inv]
    rw [← Functor.map_comp, ← inducedCotensorMap_comp, Iso.inv_hom_id, inducedCotensorMap_id,
      CategoryTheory.Functor.map_id]
  have hCompat_iff : bandCompatEq B_x B_p leg₁ hleg₁ α₁ P_u₁ P_h₁ ↔
      bandCompatEq B_x B_p leg₂ hleg₂ α₂ P_u₂ P_h₂ := by
    change π₁.map (BandedRelativeGerbe.inducedCotensorMap hY₁
        (B_x.pullback P_u₁).hq (B_x.pullback P_u₁).hlim
        (B_p.pullback P_h₁).hq (B_p.pullback P_h₁).hlim φ₁) ≫ (B_p.pullback P_h₁).lam =
        (B_x.pullback P_u₁).lam ↔
      π₂.map (BandedRelativeGerbe.inducedCotensorMap hY₂
        (B_x.pullback P_u₂).hq (B_x.pullback P_u₂).hlim
        (B_p.pullback P_h₂).hq (B_p.pullback P_h₂).hlim φ₂) ≫ (B_p.pullback P_h₂).lam =
        (B_x.pullback P_u₂).lam
    have hstep1 : π₁.map (BandedRelativeGerbe.inducedCotensorMap hY₁
          (B_x.pullback P_u₁).hq (B_x.pullback P_u₁).hlim
          (B_p.pullback P_h₁).hq (B_p.pullback P_h₁).hlim φ₁) ≫ (B_p.pullback P_h₁).lam =
        iκu_inv ≫ π₁.map (BandedRelativeGerbe.inducedCotensorMap hY₁
          ((B_x.pullback P_u₂).pullback P_b).hq ((B_x.pullback P_u₂).pullback P_b).hlim
          ((B_p.pullback P_h₂).pullback P_b).hq ((B_p.pullback P_h₂).pullback P_b).hlim
          ((SSet.mapHomotopyCategory P_b.functor).map φ₂)) ≫ ((B_p.pullback P_h₂).pullback P_b).lam := by
      rw [hφ_rel, inducedCotensorMap_comp hY₁ (B_x.pullback P_u₁).hq (B_x.pullback P_u₁).hlim
          ((B_x.pullback P_u₂).pullback P_b).hq ((B_x.pullback P_u₂).pullback P_b).hlim
          (B_p.pullback P_h₁).hq (B_p.pullback P_h₁).hlim,
        inducedCotensorMap_comp hY₁ ((B_x.pullback P_u₂).pullback P_b).hq
          ((B_x.pullback P_u₂).pullback P_b).hlim
          ((B_p.pullback P_h₂).pullback P_b).hq ((B_p.pullback P_h₂).pullback P_b).hlim
          (B_p.pullback P_h₁).hq (B_p.pullback P_h₁).hlim,
        Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hκh_lam]
    rw [hstep1]
    have hIso_iff : (iκu_inv ≫ π₁.map (BandedRelativeGerbe.inducedCotensorMap hY₁
          ((B_x.pullback P_u₂).pullback P_b).hq ((B_x.pullback P_u₂).pullback P_b).hlim
          ((B_p.pullback P_h₂).pullback P_b).hq ((B_p.pullback P_h₂).pullback P_b).hlim
          ((SSet.mapHomotopyCategory P_b.functor).map φ₂)) ≫ ((B_p.pullback P_h₂).pullback P_b).lam =
          (B_x.pullback P_u₁).lam) ↔
        (π₁.map (BandedRelativeGerbe.inducedCotensorMap hY₁
          ((B_x.pullback P_u₂).pullback P_b).hq ((B_x.pullback P_u₂).pullback P_b).hlim
          ((B_p.pullback P_h₂).pullback P_b).hq ((B_p.pullback P_h₂).pullback P_b).hlim
          ((SSet.mapHomotopyCategory P_b.functor).map φ₂)) ≫ ((B_p.pullback P_h₂).pullback P_b).lam =
          ((B_x.pullback P_u₂).pullback P_b).lam) := by
      constructor
      · intro h
        have h' := congrArg (iκu ≫ ·) h
        rw [← Category.assoc, hiκu_comp, Category.id_comp, hκu_lam] at h'
        exact h'
      · intro h
        have h' := congrArg (iκu_inv ≫ ·) h
        rw [← hκu_lam, ← Category.assoc iκu_inv iκu, hiκu_inv_comp, Category.id_comp] at h'
        exact h'
    rw [hIso_iff, inducedCotensorMap_pullback_gerbe P_b (B_x.pullback P_u₂) (B_p.pullback P_h₂) φ₂,
      (B_x.pullback P_u₂).lam_pullback P_b]
    have hpb_eff : IsEffectiveEpimorphism
        (P_b.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (B_x.pullback P_u₂).q))) :=
      P_b.isEffectiveEpimorphism_edge hX.connectivityAmbient.hasUniversalColimitsOfShape
        hX.connectivityAmbient.exists_isInfinityColimit hb_eff _
    have hA_trunc : IsTruncatedObject 0 (HomotopyCategory.objEquiv A_obj.X).val :=
      (mem_fullSubcategory_obj_zero _ _).1 (HomotopyCategory.objEquiv A_obj.X).property
    constructor
    · intro h
      exact hpb_eff.injective_homMk_comp hA_trunc ((cancel_epi (eqToHom _)).1 h)
    · intro h
      rw [h]
  exact and_congr hCart_iff hCompat_iff

/-- Every edge of the Čech nerve `W` of a morphism `f : x ⟶ t` from a `2`-connective object `x`
to a final object `t` is an effective epimorphism. -/
theorem isEffectiveEpimorphism_cechNerve_edge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {t x : X _⦋0⦌} (ht : IsFinal X t)
    {f : Edge x t} (hx : IsNConnectiveObject (((2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) x)
    {W : AugmentedSimplicialObjectIn X} (hW : IsCechNerveOf W f)
    (e : (simplexCategoryNerve.{u + 1}).op _⦋1⦌) :
    let d := simplicialJoinInl (simplexCategoryNerve.{u + 1}).op (Δ[0] : SSet.{u + 1}) ≫
      simplicialObjectAugmentationIso.hom ≫ W.decalageTransformation
    IsEffectiveEpimorphism ((Edge.mk' (d.app (op ⦋1⦌) e)).map (arrowEndpoint X 1)) := by
  intro d
  let b := (Edge.mk' (d.app (op ⦋1⦌) e)).map (arrowEndpoint X 1)
  have hv_eq (k : (simplexCategoryNerve.{u + 1}).op _⦋0⦌) :
      (arrowEndpoint X 1).app (op ⦋0⦌) (d.app (op ⦋0⦌) k) =
        W.app (op ⦋0⦌) (augmentedSimplexVertex (AsSmall.down.obj (k.obj 0)).len) := by
    have h1 := ConcreteCategory.congr_hom (congr_app
      (show d ≫ arrowEndpoint X 1 = simplicialObjectAugmentationInclusion ≫ W by
        dsimp only [d]; rw [Category.assoc, Category.assoc, W.decalageTransformation_comp_arrowEndpoint_one,
          ← Category.assoc, simplicialObjectAugmentationIso_inl]) (op ⦋0⦌)) k
    exact h1.trans (congrArg (W.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  let k₁ := (simplexCategoryNerve.{u + 1}).op.δ 1 e
  let k₂ := (simplexCategoryNerve.{u + 1}).op.δ 0 e
  have hb_src : (arrowEndpoint X 1).app (op ⦋0⦌) (((ihom (Δ[1] : SSet.{u + 1})).obj X).δ 1 (d.app (op ⦋1⦌) e)) =
      W.app (op ⦋0⦌) (augmentedSimplexVertex (AsSmall.down.obj (k₁.obj 0)).len) := by
    rw [← SSet.δ_naturality_apply d 1 e]; exact hv_eq k₁
  have hb_tgt : (arrowEndpoint X 1).app (op ⦋0⦌) (((ihom (Δ[1] : SSet.{u + 1})).obj X).δ 0 (d.app (op ⦋1⦌) e)) =
      W.app (op ⦋0⦌) (augmentedSimplexVertex (AsSmall.down.obj (k₂.obj 0)).len) := by
    rw [← SSet.δ_naturality_apply d 0 e]; exact hv_eq k₂
  let b' := b.ofEq hb_src hb_tgt
  have h1 := isNConnectiveObject_cechNerve_vertex hX ht hW 2 hx (AsSmall.down.obj (k₁.obj 0)).len
  have h2 := isNConnectiveObject_cechNerve_vertex hX ht hW 2 hx (AsSmall.down.obj (k₂.obj 0)).len
  exact (BandedRelativeGerbe.isEffectiveEpimorphism_iff_of_edge_eq (e₁ := b) (e₂ := b') rfl).2
    (isEffectiveEpimorphism_of_isNConnectiveObject_two hX ht h1 h2 b')

/-- The Yoneda-inverse of a degenerate identity edge `Edge.id S` is `SSet.const S`. -/
theorem yonedaEquiv_symm_edge_id {C : SSet.{u}} (S : C _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id S).edge = (SSet.const S : (Δ[1] : SSet.{u}) ⟶ C) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change C.σ 0 S = C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op S
  exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ C.map φ.op S) (Subsingleton.elim _ _)

/-- The identity `SlicePullback` along any edge `b : S ⟶ S` equal to `Edge.id S`. -/
private def slicePullbackId {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {S : X _⦋0⦌} {b : Edge S S} (hb : b.edge = (Edge.id S).edge) :
    SlicePullback (SSet.const S) (SSet.const S) (SSet.yonedaEquiv.symm b.edge) where
  functor := 𝟙 _
  square := fst _ _ ≫ overcategoryArrow (SSet.const S)
  square_target := by
    have htar : overcategoryArrow (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫ arrowEndpoint X 1 =
        SSet.const S := by
      dsimp only [overcategoryArrow]; rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
    have hb_const : SSet.yonedaEquiv.symm b.edge = (SSet.const S : (Δ[1] : SSet.{u + 1}) ⟶ X) := by
      rw [hb, yonedaEquiv_symm_edge_id]
    rw [Category.assoc, htar, hb_const, SSet.comp_const, SSet.comp_const]
  square_zero := by rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp]
  square_one := by rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp]
  isCartesianEdge_square x := by
    rw [← Category.assoc]
    have h1 : IntervalCorrespondence.intervalEdge x ≫ fst _ _ = SSet.const x := by
      dsimp only [IntervalCorrespondence.intervalEdge]; rw [lift_fst]
    rw [h1, SSet.const_comp]
    exact hX.connectivityAmbient.isCartesianFibration.isCartesianEdge_const _
  exists_leftAdjoint := by
    let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    exact ⟨𝟙 _, isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [Category.id_comp]; exact AreHomotopic.refl _)
      (by rw [Category.id_comp]; exact AreHomotopic.refl _)⟩

/-- On `slicePullbackId`, every `P.edge x` is the identity edge `Edge.id (π_S x)`. -/
private theorem slicePullbackId_edge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {S : X _⦋0⦌} {b : Edge S S} (hb : b.edge = (Edge.id S).edge)
    (x : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
    ((slicePullbackId hX hb).edge x).edge =
      (Edge.id ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) x)).edge := by
  dsimp only [SlicePullback.edge, slicePullbackId]
  have h1 : IntervalCorrespondence.intervalEdge x ≫ fst _ _ ≫ overcategoryArrow (SSet.const S) ≫
      arrowEndpoint X 0 = SSet.const ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) x) := by
    rw [overcategoryArrow_source, ← Category.assoc]
    have : IntervalCorrespondence.intervalEdge x ≫ fst _ _ = SSet.const x := by
      dsimp only [IntervalCorrespondence.intervalEdge]; rw [lift_fst]
    rw [this, SSet.const_comp]
  change SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge x ≫ fst _ _ ≫
    overcategoryArrow (SSet.const S) ≫ arrowEndpoint X 0) = _
  rw [h1]
  change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _ = X.σ 0 _
  exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ X.map φ.op _) (Subsingleton.elim _ _)

/-- `slicePullbackId` generalized to equal endpoints `hS : S₂ = S₁`. -/
noncomputable def slicePullbackEq {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {S₁ S₂ : X _⦋0⦌} (hS : S₂ = S₁)
    {b : Edge S₁ S₂} (hb : b.edge = (Edge.id S₁).edge) :
    SlicePullback (SSet.const S₁) (SSet.const S₂) (SSet.yonedaEquiv.symm b.edge) := by
  subst hS; exact slicePullbackId hX hb

theorem slicePullbackEq_functor {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {S₁ S₂ : X _⦋0⦌} (hS : S₂ = S₁)
    {b : Edge S₁ S₂} (hb : b.edge = (Edge.id S₁).edge) :
    (slicePullbackEq hX hS hb).functor =
      (eqToIso (congrArg (fun z ↦ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) hS)).hom := by
  subst hS; rfl

theorem slicePullbackEq_edge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {S₁ S₂ : X _⦋0⦌} (hS : S₂ = S₁)
    {b : Edge S₁ S₂} (hb : b.edge = (Edge.id S₁).edge)
    (x : (simplicialOvercategory (SSet.const S₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
    ((slicePullbackEq hX hS hb).edge x).edge =
      (Edge.id ((simplicialOvercategoryProjection (SSet.const S₂)).app (op ⦋0⦌) x)).edge := by
  subst hS; exact slicePullbackId_edge hX hb x

private theorem slicePullbackEq_overEdge_fst {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {S₁ S₂ : X _⦋0⦌} (hS : S₂ = S₁)
    {b : Edge S₁ S₂} (hb : b.edge = (Edge.id S₁).edge)
    (x : (simplicialOvercategory (SSet.const S₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
    SSet.yonedaEquiv.symm ((slicePullbackEq hX hS hb).overEdge x).edge ≫
        pullback.fst (arrowEndpoint X 1) (SSet.yonedaEquiv.symm b.edge) =
      SSet.const ((overcategoryArrow (SSet.const S₁)).app (op ⦋0⦌)
        ((eqToIso (congrArg (fun z ↦ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) hS)).hom.app (op ⦋0⦌) x)) := by
  subst hS
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _ = _
  rw [Equiv.symm_apply_apply]
  dsimp only [SlicePullback.overMap, slicePullbackEq, slicePullbackId]
  rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
  have h1 : IntervalCorrespondence.intervalEdge x ≫ fst _ _ = SSet.const x := by
    dsimp only [IntervalCorrespondence.intervalEdge]; rw [lift_fst]
  rw [h1, SSet.const_comp]
  rfl

private theorem slicePullbackEq_overEdge_snd {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {S₁ S₂ : X _⦋0⦌} (hS : S₂ = S₁)
    {b : Edge S₁ S₂} (hb : b.edge = (Edge.id S₁).edge)
    (x : (simplicialOvercategory (SSet.const S₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
    SSet.yonedaEquiv.symm ((slicePullbackEq hX hS hb).overEdge x).edge ≫
        pullback.snd (arrowEndpoint X 1) (SSet.yonedaEquiv.symm b.edge) = 𝟙 (Δ[1] : SSet.{u + 1}) := by
  subst hS
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _ = _
  rw [Equiv.symm_apply_apply]
  dsimp only [SlicePullback.overMap]
  rw [Category.assoc, pullback.lift_snd]
  dsimp only [IntervalCorrespondence.intervalEdge]
  rw [lift_snd]

set_option maxHeartbeats 600000 in
/-- For an edge `γ : w₁ ⟶ w₂` over `Edge.id S` in `Fun(Δ¹, X)` agreeing with
`e.map (overcategoryArrow (SSet.const S))` for an edge `e : g₁ ⟶ g₂` in `X_{/S}`,
`sliceComparison γ (slicePullbackEq hX hS hbase)` equals `homMk e` up to `hP`. -/
theorem sliceComparison_slicePullbackId {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {w₁ w₂ : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
    (γ : Edge w₁ w₂)
    (hS : (arrowEndpoint X 1).app (op ⦋0⦌) w₂ = (arrowEndpoint X 1).app (op ⦋0⦌) w₁)
    {e : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Edge (overcategoryVertex (arrowVertexEdge w₁))
      ((eqToIso (congrArg (fun z ↦ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) hS)).hom.app (op ⦋0⦌)
        (overcategoryVertex (arrowVertexEdge w₂)))}
    (hγ_eq : γ.edge = (e.map (overcategoryArrow (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁)))).edge) :
    let S := (arrowEndpoint X 1).app (op ⦋0⦌) w₁
    let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∃ P : SlicePullback (SSet.const S) (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₂))
        (SSet.yonedaEquiv.symm (γ.map (arrowEndpoint X 1)).edge),
      ∃ hP : P.functor = (eqToIso (congrArg (fun z ↦ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) hS)).hom,
      (∀ x, (P.edge x).edge = (Edge.id ((simplicialOvercategoryProjection _).app (op ⦋0⦌) x)).edge) ∧
      sliceComparison γ P = homMk e ≫ eqToHom (congrArg (fun F ↦ HomotopyCategory.mk
        (F.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w₂)))) hP.symm) := by
  intro S _
  have htar : overcategoryArrow (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫ arrowEndpoint X 1 =
      SSet.const S := by
    dsimp only [overcategoryArrow]; rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
  have hbase : (γ.map (arrowEndpoint X 1)).edge = (Edge.id S).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, hγ_eq, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      ← SSet.yonedaEquiv_symm_comp, Category.assoc, htar, SSet.comp_const, yonedaEquiv_symm_edge_id]
  let P := slicePullbackEq hX hS hbase
  have hP := slicePullbackEq_functor hX hS hbase
  refine ⟨P, hP, slicePullbackEq_edge hX hS hbase, ?_⟩
  symm
  apply sliceComparison_unique γ P
  dsimp only [homotopyCategoryMap]
  rw [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk, eqToHom_map]
  have hP_obj : P.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w₂)) =
      (eqToIso (congrArg (fun z ↦ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) hS)).hom.app (op ⦋0⦌)
        (overcategoryVertex (arrowVertexEdge w₂)) :=
    congrArg (fun F ↦ F.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w₂))) hP
  have hcomp_eq :
      homMk (e.map (ArrowsOver.ofSource (γ.map (arrowEndpoint X 1)))) ≫
        eqToHom (congrArg (fun z ↦ HomotopyCategory.mk ((ArrowsOver.ofSource (γ.map (arrowEndpoint X 1))).app (op ⦋0⦌) z)) hP_obj.symm) ≫
        homMk (P.overEdge (overcategoryVertex (arrowVertexEdge w₂))) =
      homMk (e.map (ArrowsOver.ofSource (γ.map (arrowEndpoint X 1)))) ≫
        homMk ((P.overEdge (overcategoryVertex (arrowVertexEdge w₂))).ofEq
          (congrArg ((ArrowsOver.ofSource (γ.map (arrowEndpoint X 1))).app (op ⦋0⦌)) hP_obj) rfl) := by
    rw [← homMk_ofEq _ (congrArg ((ArrowsOver.ofSource (γ.map (arrowEndpoint X 1))).app (op ⦋0⦌)) hP_obj) rfl]
    simp only [eqToHom_refl, Category.comp_id]
  rw [Category.assoc, hcomp_eq]
  have hb_const : SSet.yonedaEquiv.symm (γ.map (arrowEndpoint X 1)).edge =
      (SSet.const S : (Δ[1] : SSet.{u + 1}) ⟶ X) := by
    rw [hbase, yonedaEquiv_symm_edge_id]
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ ArrowsOver (γ.map (arrowEndpoint X 1)) :=
    pullback.lift (stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge ≫
        overcategoryArrow (SSet.const S))
      (stdSimplex.σ (0 : Fin 2))
      (by rw [Category.assoc, Category.assoc, htar, hb_const, SSet.comp_const, SSet.comp_const, SSet.comp_const])
  refine HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv σ) ?_ ?_ ?_)
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
    change stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (e.map (ArrowsOver.ofSource _)).edge
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      dsimp only [ArrowsOver.ofSource]
      rw [pullback.lift_fst]
      have hδσ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 1}) :=
        CosimplicialObject.δ_comp_σ_succ stdSimplex (i := (1 : Fin 2))
      rw [← Category.assoc, hδσ, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc]
      dsimp only [ArrowsOver.ofSource]
      rw [pullback.lift_snd, SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
      funext i; fin_cases i <;> rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
    change stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (P.overEdge _).edge
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      have hδσ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
        funext i; fin_cases i <;> rfl
      rw [← Category.assoc, hδσ, Category.assoc, ← Category.assoc (stdSimplex.δ (0 : Fin 2)),
        stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_zero,
        SSet.const_comp, SSet.comp_const, slicePullbackEq_overEdge_fst]
    · rw [Category.assoc, pullback.lift_snd, slicePullbackEq_overEdge_snd]
      exact CosimplicialObject.δ_comp_σ_self stdSimplex (i := (0 : Fin 2))
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
    change stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (overEdgeOfArrowEdge γ).edge
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
      change (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2)) ≫ _ =
        SSet.yonedaEquiv.symm (overEdgeOfArrowEdge γ).edge ≫ ArrowsOver.toArrow (γ.map (arrowEndpoint X 1))
      rw [yonedaEquiv_symm_overEdgeOfArrowEdge]
      have hδσ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 1}) :=
        CosimplicialObject.δ_comp_σ_self stdSimplex (i := (1 : Fin 2))
      rw [hδσ, Category.id_comp, hγ_eq, Edge.map_edge, SSet.yonedaEquiv_symm_comp]
    · rw [Category.assoc, pullback.lift_snd]
      change stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift _ (𝟙 (Δ[1] : SSet.{u + 1})) _)) ≫ pullback.snd _ _
      rw [Equiv.symm_apply_apply, pullback.lift_snd]
      exact CosimplicialObject.δ_comp_σ_succ stdSimplex (i := (0 : Fin 2))

end CechDescentSummand

end

end HigherToposTheory.GerbeObstructionConstruction
