module

public import HigherToposTheory.Chapter1.CWComplexHomotopyCategory
public import HigherToposTheory.Chapter1.EnrichedFinality
public import HigherToposTheory.Chapter1.EquivalenceChains
public import HigherToposTheory.Chapter5.EnrichedFilteredness
public import HigherToposTheory.Chapter5.FilteredTopologicalCategories
public import Mathlib.Topology.CWComplex.Classical.Finite
import HigherToposTheory.Chapter1.ClassicalCWAttachments
import all HigherToposTheory.Chapter1.ClassicalCWAttachments
import HigherToposTheory.Chapter1.ClassicalCWSkeleta
import all HigherToposTheory.Chapter1.CWComplexHomotopyCategory
import HigherToposTheory.Chapter1.DiskBoundaryQuotient
import HigherToposTheory.Chapter1.DiskHomotopyExtension
import HigherToposTheory.Chapter1.GeometricHomotopyPoints
import HigherToposTheory.Chapter1.RealizedSimplexBoundary
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import HigherToposTheory.Chapter1.TopologicalMorphismEquivalences
import HigherToposTheory.Chapter5.FilteredTopologicalCategoryComparison
import HigherToposTheory.Chapter5.ZeroSpherePostcomposition
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.Topology.CompactOpen

/-!
# CW-complex test and weak-equivalence invariance of filtered topological categories

[HTT Remarks 5.3.1.4 and 5.3.1.5, April 9, 2017, printed p. 382](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=400).

1. **Remark 5.3.1.5**: Filteredness of a topological category `C` depends only on its
   `H`-enriched homotopy category `hC`. Identifying `[Sⁿ, A]` naturally with
   `Hom_H(L(Sⁿ), L(A))` via Whitehead's theorem and CW approximation turns
   `TopologicalCategory.IsFiltered C` into `IsEnrichedFilteredFor` on
   `geometricHomotopyEnrichment C` for the localized spheres. Invariance under
   equivalences (`TopologicalCategory.IsGeometricEquivalence`) and chains of equivalences
   (`TopologicalCategory.AreEquivalent`) follows immediately from
   `isEnrichedFilteredFor_iff_of_equivalence`.
2. **Remark 5.3.1.4**: In Definition 5.3.1.1, clause `(2')` (maps from spheres `Sⁿ`
   become freely nullhomotopic after enriched postcomposition) may be replaced by
   clause `(2'')` (maps from arbitrary finite Hausdorff classical CW complexes `K` become
   freely nullhomotopic after enriched postcomposition). We prove both the full
   filteredness equivalence `isFiltered_iff_finiteCWTest` (including `K = ∅` via clause
   `(1')`) and the standalone equivalence `sphereTest_iff_nonemptyFiniteCWTest` for
   nonempty finite CW complexes without assuming `(1')`.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory CategoryTheory.Limits MonoidalCategory
open Metric Set Topology
open scoped ENat Simplicial TopCat unitInterval

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Part 1: HTT Remark 5.3.1.5 — Enriched homotopy-category characterization and invariance -/

/-- The Euclidean `n`-sphere lifted to universe `u` as a compactly generated weakly Hausdorff
space. -/
@[expose] def cgUnitSphere (n : ℕ) : CompactlyGeneratedWeakHausdorff.{u} :=
  ⟨CompactlyGenerated.of (ULift.{u} (TopologicalCategory.unitSphere n)), isWeakHausdorff_of_t2 _⟩

private abbrev sphereRealizationObj (n : ℕ) : CWComplexHomotopyCategory.HomotopyCategoryOfSpaces.{u} :=
  CWComplexHomotopyCategory.ofRealization (SSet.boundary.{u} (n + 1))

private def cgSphereHomeo (n : ℕ) :
    (sphereRealizationObj.{u} n).obj.obj ≃ₜ (cgUnitSphere.{u} n).obj :=
  RealizedSimplex.sphereHomeo.{u} (n + 1)

private def cgSphereIso (n : ℕ) :
    (sphereRealizationObj.{u} n).obj ≅ cgUnitSphere.{u} n where
  hom := cgHom (cgSphereHomeo.{u} n : C(_, _))
  inv := cgHom ((cgSphereHomeo.{u} n).symm : C(_, _))
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact (cgSphereHomeo.{u} n).symm_apply_apply x
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact (cgSphereHomeo.{u} n).apply_symm_apply x

private def cwLocalizedHomMap
    (K : CWComplexHomotopyCategory.HomotopyCategoryOfSpaces.{u})
    (A : CompactlyGeneratedWeakHausdorff.{u}) :
    Quotient (CWComplexHomotopyCategory.homotopicSetoid K.obj.obj A.obj) →
      (toGeometricHomotopyCategory.obj K.obj ⟶ toGeometricHomotopyCategory.obj A) :=
  Quotient.lift
    (fun f : C(K.obj.obj, A.obj) ↦ toGeometricHomotopyCategory.map (cgHom f))
    (fun _ _ h ↦ CWComplexHomotopyCategory.toGeometricHomotopyCategory_map_eq_of_homotopic h)

private theorem cwLocalizedHomMap_bijective
    (K : CWComplexHomotopyCategory.HomotopyCategoryOfSpaces.{u})
    (A : CompactlyGeneratedWeakHausdorff.{u}) :
    Function.Bijective (cwLocalizedHomMap K A) := by
  let S := CWComplexHomotopyCategory.ofRealization (cgSingular.obj A)
  let ε : S.obj ⟶ A := cgGeometricRealizationAdjunction.counit.app A
  have hε : cgWeakEquivalences ε := cgGeometricRealization_counit_weakEquivalence A
  have hLε : IsIso (toGeometricHomotopyCategory.map ε) :=
    Localization.inverts toGeometricHomotopyCategory cgWeakEquivalences _ hε
  obtain ⟨hTK, ⟨hCK⟩⟩ := K.property
  let postLeft :=
    Quotient.map
      (sa := CWComplexHomotopyCategory.homotopicSetoid K.obj.obj S.obj.obj)
      (sb := CWComplexHomotopyCategory.homotopicSetoid K.obj.obj A.obj)
      (fun g : C(K.obj.obj, S.obj.obj) ↦ (cgContinuousMap ε).comp g)
      (fun _ _ h ↦ (ContinuousMap.Homotopic.refl (cgContinuousMap ε)).comp h)
  have hPostLeft : Function.Bijective postLeft :=
    CWComplexHomotopyCategory.cw_postcomp_homotopyClasses_bijective K.obj.obj
      (TopCat.ofHom (cgContinuousMap ε)) ((cgWeakEquivalences_iff ε).1 hε)
  have hReal : Function.Bijective (cwLocalizedHomMap K S.obj) := by
    let e₁ : Quotient (CWComplexHomotopyCategory.homotopicSetoid K.obj.obj S.obj.obj) ≃ (K ⟶ S) :=
      (CWComplexHomotopyCategory.homEquivHomotopyClasses K S).symm
    let e₂ : (K ⟶ S) ≃ (toGeometricHomotopyCategory.obj K.obj ⟶ toGeometricHomotopyCategory.obj S.obj) :=
      CWComplexHomotopyCategory.homotopyCategoryOfSpacesEquivGeometric.fullyFaithfulFunctor.homEquiv
    have hEq : cwLocalizedHomMap K S.obj = e₂ ∘ e₁ := by
      funext q
      induction q using Quotient.ind with
      | _ f =>
        change toGeometricHomotopyCategory.map (cgHom f) =
          CWComplexHomotopyCategory.toGeometricHomotopyCategoryFunctor.map
            (CWComplexHomotopyCategory.homClass f)
        rw [CWComplexHomotopyCategory.toGeometricHomotopyCategoryFunctor_map]
    rw [hEq]
    exact e₂.bijective.comp e₁.bijective
  have hPostRight :
      Function.Bijective
        (fun m : (toGeometricHomotopyCategory.obj K.obj ⟶ toGeometricHomotopyCategory.obj S.obj) ↦
          m ≫ toGeometricHomotopyCategory.map ε) :=
    ⟨fun _ _ h ↦ (cancel_mono (toGeometricHomotopyCategory.map ε)).1 h,
     fun m ↦ ⟨m ≫ inv (toGeometricHomotopyCategory.map ε), by simp⟩⟩
  have hComm :
      cwLocalizedHomMap K A ∘ postLeft =
      (fun m ↦ m ≫ toGeometricHomotopyCategory.map ε) ∘ cwLocalizedHomMap K S.obj := by
    funext q
    induction q using Quotient.ind with
    | _ g =>
      change toGeometricHomotopyCategory.map (cgHom ((cgContinuousMap ε).comp g)) =
        toGeometricHomotopyCategory.map (cgHom g) ≫ toGeometricHomotopyCategory.map ε
      rw [← toGeometricHomotopyCategory.map_comp]
      congr 1
  have hComp : Function.Bijective (cwLocalizedHomMap K A ∘ postLeft) := by
    rw [hComm]
    exact hPostRight.comp hReal
  exact (Function.Bijective.of_comp_iff (cwLocalizedHomMap K A) hPostLeft).1 hComp

/-- Free homotopy classes of continuous maps from `Sⁿ` (lifted to universe `u`) into a CGWH space
`A` are canonically in bijection with morphisms `L(Sⁿ) ⟶ L(A)` in `GeometricHomotopyCategory`. -/
@[expose] def localizedSphereHomEquiv (n : ℕ) (A : CompactlyGeneratedWeakHausdorff.{u}) :
    Quotient (CWComplexHomotopyCategory.homotopicSetoid (cgUnitSphere.{u} n).obj A.obj) ≃
      (toGeometricHomotopyCategory.obj (cgUnitSphere.{u} n) ⟶ toGeometricHomotopyCategory.obj A) :=
  Equiv.ofBijective
    (Quotient.lift
      (fun f : C((cgUnitSphere.{u} n).obj, A.obj) ↦ toGeometricHomotopyCategory.map (cgHom f))
      (fun _ _ h ↦ CWComplexHomotopyCategory.toGeometricHomotopyCategory_map_eq_of_homotopic h))
    (by
      let K := sphereRealizationObj.{u} n
      let eHomeo := cgSphereHomeo.{u} n
      let eIso := cgSphereIso.{u} n
      let preQ :
          Quotient (CWComplexHomotopyCategory.homotopicSetoid (cgUnitSphere.{u} n).obj A.obj) ≃
            Quotient (CWComplexHomotopyCategory.homotopicSetoid K.obj.obj A.obj) :=
        { toFun := Quotient.map (fun f ↦ f.comp (eHomeo : C(_, _)))
            (fun _ _ h ↦ h.comp (ContinuousMap.Homotopic.refl _))
          invFun := Quotient.map (fun g ↦ g.comp (eHomeo.symm : C(_, _)))
            (fun _ _ h ↦ h.comp (ContinuousMap.Homotopic.refl _))
          left_inv := fun q ↦ by
            induction q using Quotient.ind with
            | _ f =>
              apply congrArg (Quotient.mk _)
              ext x
              exact congrArg f (eHomeo.apply_symm_apply x)
          right_inv := fun q ↦ by
            induction q using Quotient.ind with
            | _ g =>
              apply congrArg (Quotient.mk _)
              ext x
              exact congrArg g (eHomeo.symm_apply_apply x) }
      let preL :
          (toGeometricHomotopyCategory.obj (cgUnitSphere.{u} n) ⟶ toGeometricHomotopyCategory.obj A) ≃
            (toGeometricHomotopyCategory.obj K.obj ⟶ toGeometricHomotopyCategory.obj A) :=
        { toFun := fun m ↦ toGeometricHomotopyCategory.map eIso.hom ≫ m
          invFun := fun m ↦ toGeometricHomotopyCategory.map eIso.inv ≫ m
          left_inv := fun m ↦ by
            change toGeometricHomotopyCategory.map eIso.inv ≫
              (toGeometricHomotopyCategory.map eIso.hom ≫ m) = m
            rw [← Category.assoc, ← toGeometricHomotopyCategory.map_comp, eIso.inv_hom_id,
              toGeometricHomotopyCategory.map_id, Category.id_comp]
          right_inv := fun m ↦ by
            change toGeometricHomotopyCategory.map eIso.hom ≫
              (toGeometricHomotopyCategory.map eIso.inv ≫ m) = m
            rw [← Category.assoc, ← toGeometricHomotopyCategory.map_comp, eIso.hom_inv_id,
              toGeometricHomotopyCategory.map_id, Category.id_comp] }
      let baseMap :=
        Quotient.lift (s := CWComplexHomotopyCategory.homotopicSetoid (cgUnitSphere.{u} n).obj A.obj)
          (fun f : C((cgUnitSphere.{u} n).obj, A.obj) ↦ toGeometricHomotopyCategory.map (cgHom f))
          (fun _ _ h ↦ CWComplexHomotopyCategory.toGeometricHomotopyCategory_map_eq_of_homotopic h)
      have hEq : preL ∘ baseMap = cwLocalizedHomMap K A ∘ preQ := by
        funext q
        induction q using Quotient.ind with
        | _ f =>
          change toGeometricHomotopyCategory.map eIso.hom ≫ toGeometricHomotopyCategory.map (cgHom f) =
            toGeometricHomotopyCategory.map (cgHom (f.comp (eHomeo : C(_, _))))
          rw [← toGeometricHomotopyCategory.map_comp]
          congr 1
      have hBij : Function.Bijective (preL ∘ baseMap) := by
        rw [hEq]
        exact (cwLocalizedHomMap_bijective K A).comp preQ.bijective
      exact (Function.Bijective.of_comp_iff' preL.bijective baseMap).1 hBij)

@[simp]
theorem localizedSphereHomEquiv_mk (n : ℕ) (A : CompactlyGeneratedWeakHausdorff.{u})
    (f : C((cgUnitSphere.{u} n).obj, A.obj)) :
    localizedSphereHomEquiv n A (Quotient.mk _ f) = toGeometricHomotopyCategory.map (cgHom f) :=
  rfl

theorem localizedSphereHomEquiv_naturality (n : ℕ) {A B : CompactlyGeneratedWeakHausdorff.{u}}
    (u : A ⟶ B) (f : C((cgUnitSphere.{u} n).obj, A.obj)) :
    localizedSphereHomEquiv n B (Quotient.mk _ ((cgContinuousMap u).comp f)) =
      localizedSphereHomEquiv n A (Quotient.mk _ f) ≫ toGeometricHomotopyCategory.map u := by
  change toGeometricHomotopyCategory.map (cgHom ((cgContinuousMap u).comp f)) =
    toGeometricHomotopyCategory.map (cgHom f) ≫ toGeometricHomotopyCategory.map u
  rw [← toGeometricHomotopyCategory.map_comp]
  congr 1

namespace TopologicalCategory

private theorem cgPostcompose_eq_eHomWhiskerLeft {C : TopologicalCategory.{u, v}}
    (x : C) {y z : C} (g : homSpace y z) :
    cgHom (postcomposeHomSpace x g) =
      (ρ_ (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)).inv ≫
        (𝟙 (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) ⊗ₘ cgPointMap g) ≫
        eComp CompactlyGeneratedWeakHausdorff.{u} x y z := by
  have hPair :
      CartesianMonoidalCategory.lift
        (𝟙 (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y))
        (cgHom (ContinuousMap.const (homSpace x y) g)) =
      (ρ_ (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)).inv ≫
        (𝟙 (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) ⊗ₘ cgPointMap g) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Category.assoc,
        CartesianMonoidalCategory.tensorHom_fst, Category.comp_id,
        ← CartesianMonoidalCategory.rightUnitor_hom, Iso.inv_hom_id]
    · rw [CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.tensorHom_snd]
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro _
      rfl
  rw [← Category.assoc, ← hPair]
  rfl

private abbrev GeoForget (C : TopologicalCategory.{u, v}) : Type v :=
  ForgetEnrichment GeometricHomotopyCategory.{u} (geometricHomotopyEnrichment C)

private abbrev geoObj {C : TopologicalCategory.{u, v}} (x : C) : GeoForget C :=
  ForgetEnrichment.of GeometricHomotopyCategory.{u} (C := geometricHomotopyEnrichment C) x

private abbrev geoPointArrow {C : TopologicalCategory.{u, v}} {x y : C} (g : homSpace x y) :
    geoObj x ⟶ geoObj y :=
  (eHomEquiv GeometricHomotopyCategory.{u} (C := GeoForget C)
    (X := geoObj x) (Y := geoObj y)).symm
    (geometricUnitHomEquiv (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) (.mk g))

private theorem eHomEquiv_geoPointArrow {C : TopologicalCategory.{u, v}} {x y : C}
    (g : homSpace x y) :
    eHomEquiv GeometricHomotopyCategory.{u} (C := GeoForget C) (geoPointArrow g) =
      geometricUnitHomEquiv (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) (.mk g) :=
  Equiv.apply_symm_apply _ _

private theorem eHomWhiskerLeft_geometric_point {C : TopologicalCategory.{u, v}}
    (x : C) {y z : C} (g : homSpace y z) :
    eHomWhiskerLeft GeometricHomotopyCategory.{u} (C := GeoForget C)
        (geoObj x) (geoPointArrow g) =
      toGeometricHomotopyCategory.{u}.map (cgHom (postcomposeHomSpace x g)) := by
  let L := toGeometricHomotopyCategory.{u}
  let A : CompactlyGeneratedWeakHausdorff.{u} := x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y
  let B : CompactlyGeneratedWeakHausdorff.{u} := y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z
  have hq : eHomEquiv GeometricHomotopyCategory.{u} (C := GeoForget C)
      (geoPointArrow g) = Functor.LaxMonoidal.ε L ≫ L.map (cgPointMap g) := by
    rw [eHomEquiv_geoPointArrow]
    exact geometricUnitHomEquiv_apply (cgPointMap g)
  have hUnit :
      (ρ_ (L.obj A)).inv ≫ (𝟙 (L.obj A) ⊗ₘ Functor.LaxMonoidal.ε L) ≫
        Functor.LaxMonoidal.μ L A (𝟙_ CompactlyGeneratedWeakHausdorff.{u}) =
      L.map (ρ_ A).inv := by
    rw [← cancel_mono (L.map (ρ_ A).hom), Category.assoc, Category.assoc,
      MonoidalCategory.id_tensorHom,
      ← Functor.LaxMonoidal.right_unitality L A, Iso.inv_hom_id,
      ← L.map_comp, Iso.inv_hom_id, L.map_id]
  unfold eHomWhiskerLeft
  rw [← MonoidalCategory.id_tensorHom]
  change (ρ_ (L.obj A)).inv ≫
      (𝟙 (L.obj A) ⊗ₘ eHomEquiv GeometricHomotopyCategory.{u} (C := GeoForget C)
        (geoPointArrow g)) ≫
      (Functor.LaxMonoidal.μ L A B ≫ L.map (eComp CompactlyGeneratedWeakHausdorff.{u} x y z)) = _
  rw [hq]
  have hSplit :
      𝟙 (L.obj A) ⊗ₘ (Functor.LaxMonoidal.ε L ≫ L.map (cgPointMap g)) =
      (𝟙 (L.obj A) ⊗ₘ Functor.LaxMonoidal.ε L) ≫ (L.map (𝟙 A) ⊗ₘ L.map (cgPointMap g)) := by
    rw [L.map_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  have hCalc :
      (ρ_ (L.obj A)).inv ≫
        (𝟙 (L.obj A) ⊗ₘ (Functor.LaxMonoidal.ε L ≫ L.map (cgPointMap g))) ≫
        (Functor.LaxMonoidal.μ L A B ≫ L.map (eComp CompactlyGeneratedWeakHausdorff.{u} x y z)) =
      L.map (cgHom (postcomposeHomSpace x g)) := by
    calc
      (ρ_ (L.obj A)).inv ≫
          (𝟙 (L.obj A) ⊗ₘ (Functor.LaxMonoidal.ε L ≫ L.map (cgPointMap g))) ≫
          (Functor.LaxMonoidal.μ L A B ≫ L.map (eComp CompactlyGeneratedWeakHausdorff.{u} x y z))
        = ((ρ_ (L.obj A)).inv ≫ (𝟙 (L.obj A) ⊗ₘ Functor.LaxMonoidal.ε L) ≫
            Functor.LaxMonoidal.μ L A (𝟙_ CompactlyGeneratedWeakHausdorff.{u})) ≫
            L.map (𝟙 A ⊗ₘ cgPointMap g) ≫
            L.map (eComp CompactlyGeneratedWeakHausdorff.{u} x y z) := by
          rw [hSplit, Category.assoc, Category.assoc,
            Functor.LaxMonoidal.μ_natural_assoc L (𝟙 A) (cgPointMap g)]
          simp only [Category.assoc]
          rfl
      _ = L.map (ρ_ A).inv ≫ L.map (𝟙 A ⊗ₘ cgPointMap g) ≫
            L.map (eComp CompactlyGeneratedWeakHausdorff.{u} x y z) := by
          rw [hUnit]
      _ = L.map (cgHom (postcomposeHomSpace x g)) := by
          rw [← L.map_comp, ← L.map_comp, cgPostcompose_eq_eHomWhiskerLeft x g]
  exact hCalc

private theorem terminalFrom_comp_point {n : ℕ} {A : CompactlyGeneratedWeakHausdorff.{u}}
    (b : A.obj) :
    isTerminalGeometricUnit.from (toGeometricHomotopyCategory.{u}.obj (cgUnitSphere.{u} n)) ≫
        geometricUnitHomEquiv A (.mk b) =
      toGeometricHomotopyCategory.{u}.map
        (cgHom (ContinuousMap.const (cgUnitSphere.{u} n).obj b)) := by
  let L := toGeometricHomotopyCategory.{u}
  let constPt : cgUnitSphere.{u} n ⟶ cgPoint.{u} :=
    cgHom (ContinuousMap.const (cgUnitSphere.{u} n).obj PUnit.unit)
  have hFrom : isTerminalGeometricUnit.from (L.obj (cgUnitSphere.{u} n)) =
      L.map constPt ≫ (Functor.Monoidal.εIso L).inv :=
    isTerminalGeometricUnit.hom_ext _ _
  have hPt : geometricUnitHomEquiv A (.mk b) =
      Functor.LaxMonoidal.ε L ≫ L.map (cgPointMap b) :=
    geometricUnitHomEquiv_apply (cgPointMap b)
  rw [hFrom, hPt, Category.assoc]
  have hCancel : (Functor.Monoidal.εIso L).inv ≫ Functor.LaxMonoidal.ε L = 𝟙 _ :=
    (Functor.Monoidal.εIso L).inv_hom_id
  rw [← Category.assoc ((Functor.Monoidal.εIso L).inv), hCancel, Category.id_comp, ← L.map_comp]
  congr 1

private def uliftSphereContinuousEquiv (n : ℕ) (Y : Type u) [TopologicalSpace Y] :
    C(unitSphere n, Y) ≃ C((cgUnitSphere.{u} n).obj, Y) where
  toFun f := f.comp ⟨ULift.down, continuous_uliftDown⟩
  invFun g := g.comp ⟨ULift.up, continuous_uliftUp⟩
  left_inv f := by ext x; rfl
  right_inv g := by ext x; rfl

private theorem uliftSphereContinuousEquiv_homotopic_iff (n : ℕ) {Y : Type u} [TopologicalSpace Y]
    (f g : C(unitSphere n, Y)) :
    (uliftSphereContinuousEquiv.{u} n Y f).Homotopic (uliftSphereContinuousEquiv.{u} n Y g) ↔
      f.Homotopic g := by
  let upMap : C(unitSphere n, (cgUnitSphere.{u} n).obj) := ⟨ULift.up, continuous_uliftUp⟩
  constructor
  · intro h
    have h' := h.comp (ContinuousMap.Homotopic.refl upMap)
    have hf : (uliftSphereContinuousEquiv.{u} n Y f).comp upMap = f := by
      ext x; rfl
    have hg : (uliftSphereContinuousEquiv.{u} n Y g).comp upMap = g := by
      ext x; rfl
    rwa [hf, hg] at h'
  · intro h
    exact h.comp (ContinuousMap.Homotopic.refl ⟨ULift.down, continuous_uliftDown⟩)

/-- **HTT Remark 5.3.1.5**: a topological category `C` is filtered if and only if its
`H`-enriched homotopy category `geometricHomotopyEnrichment C` satisfies
`IsEnrichedFilteredFor` with respect to the localized spheres `L(Sⁿ)` and the terminal
monoidal unit of `GeometricHomotopyCategory`. -/
theorem isFiltered_iff_isEnrichedFilteredFor (C : TopologicalCategory.{u, v}) :
    C.IsFiltered ↔
      IsEnrichedFilteredFor
        (fun n ↦ toGeometricHomotopyCategory.{u}.obj (cgUnitSphere.{u} n))
        isTerminalGeometricUnit (geometricHomotopyEnrichment C) := by
  let L := toGeometricHomotopyCategory.{u}
  constructor
  · rintro ⟨hObj, hSph⟩
    constructor
    · intro n objects
      obtain ⟨z, hz⟩ := hObj n (fun i ↦
        ForgetEnrichment.to GeometricHomotopyCategory.{u} (C := geometricHomotopyEnrichment C)
          (objects i))
      refine ⟨geoObj z, fun i ↦ ?_⟩
      obtain ⟨g⟩ := hz i
      exact ⟨geoPointArrow g⟩
    · intro x y n f
      let x₀ : C := ForgetEnrichment.to GeometricHomotopyCategory.{u}
        (C := geometricHomotopyEnrichment C) x
      let y₀ : C := ForgetEnrichment.to GeometricHomotopyCategory.{u}
        (C := geometricHomotopyEnrichment C) y
      have hx : x = geoObj x₀ := rfl
      have hy : y = geoObj y₀ := rfl
      let f' : L.obj (cgUnitSphere.{u} n) ⟶
          L.obj (x₀ ⟶[CompactlyGeneratedWeakHausdorff.{u}] y₀) := f
      let qf := (localizedSphereHomEquiv n (x₀ ⟶[CompactlyGeneratedWeakHausdorff.{u}] y₀)).symm f'
      obtain ⟨aU, haU⟩ := Quotient.exists_rep qf
      have hf : f' = L.map (cgHom aU) := by
        have h1 : localizedSphereHomEquiv n _ qf = f' := Equiv.apply_symm_apply _ f'
        rw [← haU, localizedSphereHomEquiv_mk] at h1
        exact h1.symm
      let a : C(unitSphere n, homSpace x₀ y₀) := (uliftSphereContinuousEquiv.{u} n _).symm aU
      have haU_eq : aU = uliftSphereContinuousEquiv.{u} n _ a :=
        ((uliftSphereContinuousEquiv.{u} n _).apply_symm_apply aU).symm
      obtain ⟨z₀, g, b, hNull⟩ := hSph x₀ y₀ n a
      refine ⟨geoObj z₀, geoPointArrow g, geoPointArrow b, ?_⟩
      change f' ≫ eHomWhiskerLeft GeometricHomotopyCategory.{u} (C := GeoForget C)
          (geoObj x₀) (geoPointArrow g) =
        isTerminalGeometricUnit.from (L.obj (cgUnitSphere.{u} n)) ≫
          eHomEquiv GeometricHomotopyCategory.{u} (C := GeoForget C) (geoPointArrow b)
      erw [hf, eHomWhiskerLeft_geometric_point x₀ g, eHomEquiv_geoPointArrow b,
        terminalFrom_comp_point b, ← L.map_comp]
      have hCompEq : cgHom aU ≫ cgHom (postcomposeHomSpace x₀ g) =
          cgHom (uliftSphereContinuousEquiv.{u} n _ ((postcomposeHomSpace x₀ g).comp a)) := by
        rw [haU_eq]
        rfl
      rw [hCompEq]
      have hNullU :
          (uliftSphereContinuousEquiv.{u} n _ ((postcomposeHomSpace x₀ g).comp a)).Homotopic
            (ContinuousMap.const (cgUnitSphere.{u} n).obj b) :=
        (uliftSphereContinuousEquiv_homotopic_iff n _ (ContinuousMap.const _ b)).2 hNull
      exact CWComplexHomotopyCategory.toGeometricHomotopyCategory_map_eq_of_homotopic hNullU
  · rintro ⟨hObj, hSph⟩
    constructor
    · intro n objects
      obtain ⟨z, hz⟩ := hObj n (fun i ↦ geoObj (objects i))
      let z₀ : C := ForgetEnrichment.to GeometricHomotopyCategory.{u}
        (C := geometricHomotopyEnrichment C) z
      refine ⟨z₀, fun i ↦ ?_⟩
      obtain ⟨q⟩ := hz i
      obtain ⟨g, _⟩ := ZerothHomotopy.mk_surjective
        ((geometricUnitHomEquiv (objects i ⟶[CompactlyGeneratedWeakHausdorff.{u}] z₀)).symm
          (eHomEquiv GeometricHomotopyCategory.{u} q))
      exact ⟨g⟩
    · intro x y n a
      let aU : C((cgUnitSphere.{u} n).obj, homSpace x y) := uliftSphereContinuousEquiv.{u} n _ a
      let f : L.obj (cgUnitSphere.{u} n) ⟶
          L.obj (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) :=
        L.map (cgHom aU)
      obtain ⟨z, q, ab, hEq⟩ := hSph (geoObj x) (geoObj y) n f
      let z₀ : C := ForgetEnrichment.to GeometricHomotopyCategory.{u}
        (C := geometricHomotopyEnrichment C) z
      let q' : geoObj y ⟶ geoObj z₀ := q
      let ab' : geoObj x ⟶ geoObj z₀ := ab
      obtain ⟨g, hg⟩ := ZerothHomotopy.mk_surjective
        ((geometricUnitHomEquiv (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z₀)).symm
          (eHomEquiv GeometricHomotopyCategory.{u} q'))
      obtain ⟨b, hb⟩ := ZerothHomotopy.mk_surjective
        ((geometricUnitHomEquiv (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] z₀)).symm
          (eHomEquiv GeometricHomotopyCategory.{u} ab'))
      have hq : q' = geoPointArrow g := by
        apply (eHomEquiv GeometricHomotopyCategory.{u} (C := GeoForget C)).injective
        rw [eHomEquiv_geoPointArrow, hg]
        exact (Equiv.apply_symm_apply _ _).symm
      have hab : ab' = geoPointArrow b := by
        apply (eHomEquiv GeometricHomotopyCategory.{u} (C := GeoForget C)).injective
        rw [eHomEquiv_geoPointArrow, hb]
        exact (Equiv.apply_symm_apply _ _).symm
      have hEq' :
          f ≫ eHomWhiskerLeft GeometricHomotopyCategory.{u} (C := GeoForget C)
              (geoObj x) q' =
          isTerminalGeometricUnit.from (L.obj (cgUnitSphere.{u} n)) ≫
            eHomEquiv GeometricHomotopyCategory.{u} (C := GeoForget C) ab' := hEq
      erw [hq, hab, eHomWhiskerLeft_geometric_point x g, eHomEquiv_geoPointArrow b,
        terminalFrom_comp_point b] at hEq'
      have hL :
          localizedSphereHomEquiv n (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] z₀)
            (Quotient.mk _ (uliftSphereContinuousEquiv.{u} n _ ((postcomposeHomSpace x g).comp a))) =
          localizedSphereHomEquiv n (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] z₀)
            (Quotient.mk _ (ContinuousMap.const (cgUnitSphere.{u} n).obj b)) := by
        rw [localizedSphereHomEquiv_mk, localizedSphereHomEquiv_mk]
        have hComp :
            cgHom (uliftSphereContinuousEquiv.{u} n _ ((postcomposeHomSpace x g).comp a)) =
            cgHom aU ≫ cgHom (postcomposeHomSpace x g) := rfl
        rw [hComp, L.map_comp]
        exact hEq'
      have hNullU :
          (uliftSphereContinuousEquiv.{u} n _ ((postcomposeHomSpace x g).comp a)).Homotopic
            (ContinuousMap.const (cgUnitSphere.{u} n).obj b) :=
        Quotient.exact ((localizedSphereHomEquiv n _).injective hL)
      exact ⟨z₀, g, b, (uliftSphereContinuousEquiv_homotopic_iff n _ (ContinuousMap.const _ b)).1 hNullU⟩

/-- **HTT Remark 5.3.1.5**: if `F : C → D` is an equivalence of topological categories, then `C`
is filtered if and only if `D` is filtered. -/
theorem isFiltered_iff_of_isGeometricEquivalence
    {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}}
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D)
    (hF : IsGeometricEquivalence F) :
    C.IsFiltered ↔ D.IsFiltered := by
  rw [isFiltered_iff_isEnrichedFilteredFor C, isFiltered_iff_isEnrichedFilteredFor D]
  exact isEnrichedFilteredFor_iff_of_equivalence (geometricHomotopyFunctor F) hF

/-- **HTT Remark 5.3.1.5**: filteredness is invariant under equivalence chains of topological
categories (`TopologicalCategory.AreEquivalent`). -/
theorem isFiltered_iff_of_areEquivalent {C D : TopologicalCategory.{u, v}}
    (h : AreEquivalent C D) :
    C.IsFiltered ↔ D.IsFiltered := by
  obtain ⟨F, hF⟩ := h.homotopyEnrichment
  rw [isFiltered_iff_isEnrichedFilteredFor C, isFiltered_iff_isEnrichedFilteredFor D]
  exact isEnrichedFilteredFor_iff_of_equivalence F hF

/-! ### Part 2: HTT Remark 5.3.1.4 — Equivalence with the finite CW-complex test -/

/-- Clause `(2')` of HTT Definition 5.3.1.1: every continuous map from a sphere `Sⁿ` into a
mapping space becomes freely nullhomotopic after enriched postcomposition. -/
@[expose] def SatisfiesSphereTest (C : TopologicalCategory.{u, v}) : Prop :=
  ∀ (x y : C) (n : ℕ) (a : C(unitSphere n, homSpace x y)),
    ∃ (z : C) (g : homSpace y z) (b : homSpace x z),
      ((postcomposeHomSpace x g).comp a).Homotopic (ContinuousMap.const _ b)

/-- Clause `(2'')` of HTT Remark 5.3.1.4 (at universe `w`): every continuous map from a finite
Hausdorff classical CW complex `K : Type w` into a mapping space becomes freely nullhomotopic
after enriched postcomposition. -/
@[expose] def SatisfiesFiniteCWTest (C : TopologicalCategory.{u, v}) : Prop :=
  ∀ (x y : C) (K : Type w) [TopologicalSpace K] [T2Space K]
    [CWComplex (Set.univ : Set K)] [CWComplex.Finite (Set.univ : Set K)]
    (a : C(K, homSpace x y)),
    ∃ (z : C) (g : homSpace y z) (b : homSpace x z),
      ((postcomposeHomSpace x g).comp a).Homotopic (ContinuousMap.const _ b)

/-- The nonempty-complex restriction of clause `(2'')` of HTT Remark 5.3.1.4 (at universe `w`). -/
@[expose] def SatisfiesNonemptyFiniteCWTest (C : TopologicalCategory.{u, v}) : Prop :=
  ∀ (x y : C) (K : Type w) [TopologicalSpace K] [T2Space K]
    [CWComplex (Set.univ : Set K)] [CWComplex.Finite (Set.univ : Set K)] [Nonempty K]
    (a : C(K, homSpace x y)),
    ∃ (z : C) (g : homSpace y z) (b : homSpace x z),
      ((postcomposeHomSpace x g).comp a).Homotopic (ContinuousMap.const _ b)

private theorem postcomposeHomSpace_comp {C : TopologicalCategory.{u, v}}
    (x : C) {y z t : C} (g₁ : homSpace y z) (g₂ : homSpace z t) :
    (postcomposeHomSpace x g₂).comp (postcomposeHomSpace x g₁) =
      postcomposeHomSpace x (composePoints g₁ g₂) := by
  ext f
  simp only [ContinuousMap.comp_apply, postcomposeHomSpace_apply]
  exact congrArg (fun k ↦ cgContinuousMap k (f, g₁, g₂))
    (e_assoc CompactlyGeneratedWeakHausdorff.{u} x y z t)

private theorem postcomposeHomSpace_identityPoint {C : TopologicalCategory.{u, v}}
    (x y : C) :
    postcomposeHomSpace x (identityPoint y) = ContinuousMap.id (homSpace x y) := by
  ext f
  simp only [postcomposeHomSpace_apply, ContinuousMap.id_apply]
  exact congrArg (fun k ↦ cgContinuousMap k f)
    (e_comp_id CompactlyGeneratedWeakHausdorff.{u} x y)

/-! #### Quotient-map descent for a classical CW skeleton attachment -/

private structure Sierpinski : Type w where
  val : Bool

private instance : TopologicalSpace Sierpinski.{w} where
  IsOpen s := s = Set.univ ∨ Sierpinski.mk false ∉ s
  isOpen_univ := Or.inl rfl
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · simpa only [Set.univ_inter] using ht
    · exact Or.inr fun h ↦ hs h.1
  isOpen_sUnion S hS := by
    by_cases h : Sierpinski.mk false ∈ ⋃₀ S
    · obtain ⟨t, htS, hft⟩ := h
      rcases hS t htS with rfl | hnt
      · exact Or.inl (Set.eq_univ_of_subset (Set.subset_sUnion_of_mem htS) rfl)
      · exact (hnt hft).elim
    · exact Or.inr h

private theorem continuous_sierpinskiIndicator {X : Type w} [TopologicalSpace X] (U : Set X) :
    Continuous (fun x : X ↦ (Sierpinski.mk (by classical exact decide (x ∈ U)) : Sierpinski.{w})) ↔
      IsOpen U := by
  classical
  constructor
  · intro hc
    have hOpenTrue : IsOpen ({(Sierpinski.mk true : Sierpinski.{w})} : Set Sierpinski.{w}) :=
      Or.inr (by intro h; cases h)
    have hPre :
        (fun x : X ↦ (Sierpinski.mk (decide (x ∈ U)) : Sierpinski.{w})) ⁻¹'
          {Sierpinski.mk true} = U := by
      ext x
      simp
    rw [← hPre]
    exact hOpenTrue.preimage hc
  · intro hU
    rw [continuous_def]
    intro s hs
    rcases hs with rfl | hns
    · exact isOpen_univ
    · by_cases ht : (Sierpinski.mk true : Sierpinski.{w}) ∈ s
      · have hPre :
            (fun x : X ↦ (Sierpinski.mk (decide (x ∈ U)) : Sierpinski.{w})) ⁻¹' s = U := by
          ext x
          by_cases hx : x ∈ U
          · simp [hx, ht]
          · simp [hx, hns]
        rw [hPre]
        exact hU
      · have hPre :
            (fun x : X ↦ (Sierpinski.mk (decide (x ∈ U)) : Sierpinski.{w})) ⁻¹' s = ∅ := by
          ext x
          by_cases hx : x ∈ U
          · simp [hx, ht]
          · simp [hx, hns]
        rw [hPre]
        exact isOpen_empty

section AttachmentDescent

variable (K : Type w) [TopologicalSpace K] [T2Space K] [CWComplex (Set.univ : Set K)]

private abbrev sk (n : ℕ) : Set K := classicalCWSkeleton K n
private abbrev cells (n : ℕ) : Type w := RelCWComplex.cell (Set.univ : Set K) n
private abbrev disks (n : ℕ) : TopCat.{w} := classicalCWCellCoproduct K n (𝔻 n)
private abbrev boundaries (n : ℕ) : TopCat.{w} := classicalCWCellCoproduct K n (∂𝔻 n)

private abbrev attachmentCopair (n : ℕ) : sk K n ⊕ disks K n → sk K (n + 1) :=
  Sum.elim (classicalCWNextSkeletonInclusion K n).hom (classicalCWDisksToSkeleton K n).hom

private theorem attachmentCopair_surjective (n : ℕ) :
    Function.Surjective (attachmentCopair K n) := by
  intro x
  have hUnion : sk K n ∪ ⋃ (i : cells K n), CWComplex.closedCell n i = sk K (n + 1) := by
    change (CWComplex.skeletonLT (Set.univ : Set K) ((n : ℕ) : ℕ∞) : Set K) ∪
        ⋃ (i : cells K n), CWComplex.closedCell n i =
      (CWComplex.skeletonLT (Set.univ : Set K) (((n + 1 : ℕ) : ℕ∞)) : Set K)
    simpa only [Nat.cast_add, Nat.cast_one] using
      (CWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ (C := (Set.univ : Set K)) n)
  let xv : K := x.val
  have hx : xv ∈ sk K (n + 1) := x.property
  rw [← hUnion] at hx
  rcases hx with hx | hx
  · exact ⟨Sum.inl ⟨xv, hx⟩, Subtype.ext rfl⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨q, hq, hmap⟩ := hi
    let y : EuclideanSpace ℝ (Fin n) := (classicalCWDiskChart n).symm q
    have hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      have hmem : classicalCWDiskChart n y ∈ classicalCWDiskChart n '' closedBall 0 1 := by
        rw [classicalCWDiskChart_image_closedBall n, Homeomorph.apply_symm_apply]
        exact hq
      exact (classicalCWDiskChart n).injective.mem_set_image.1 hmem
    let p : (𝔻 n : TopCat.{w}) := ULift.up ⟨y, hy⟩
    refine ⟨Sum.inr ⟨i, p⟩, Subtype.ext ?_⟩
    dsimp only [attachmentCopair, Sum.elim]
    have hval := classicalCWAttachCells_cell_apply K n i p
    change (classicalCWDisksToSkeleton K n ⟨i, p⟩).val =
      RelCWComplex.map n i (classicalCWDiskChart n y) at hval
    rw [hval, Homeomorph.apply_symm_apply]
    exact hmap

private theorem isQuotientMap_attachmentCopair (n : ℕ) :
    IsQuotientMap (attachmentCopair K n) := by
  refine ⟨⟨?_⟩, attachmentCopair_surjective K n⟩
  ext U
  change IsOpen U ↔ IsOpen (attachmentCopair K n ⁻¹' U)
  constructor
  · intro hU
    exact hU.preimage ((classicalCWNextSkeletonInclusion K n).hom.continuous.sumElim
      (classicalCWDisksToSkeleton K n).hom.continuous)
  · intro hPre
    classical
    let χ : sk K (n + 1) → Sierpinski.{w} := fun x ↦ Sierpinski.mk (decide (x ∈ U))
    have hOld : IsOpen ((classicalCWNextSkeletonInclusion K n) ⁻¹' U) :=
      hPre.preimage continuous_inl
    have hDisks : IsOpen ((classicalCWDisksToSkeleton K n) ⁻¹' U) :=
      hPre.preimage continuous_inr
    let fOld : TopCat.of (sk K n) ⟶ TopCat.of Sierpinski.{w} :=
      TopCat.ofHom ⟨fun x ↦ χ (classicalCWNextSkeletonInclusion K n x),
        (continuous_sierpinskiIndicator _).2 hOld⟩
    let fDisks : disks K n ⟶ TopCat.of Sierpinski.{w} :=
      TopCat.ofHom ⟨fun p ↦ χ (classicalCWDisksToSkeleton K n p),
        (continuous_sierpinskiIndicator _).2 hDisks⟩
    have hSq : classicalCWBoundaryInclusion K n ≫ fDisks =
        classicalCWAttachBoundary K n ≫ fOld := by
      apply ConcreteCategory.hom_ext
      intro b
      change χ ((classicalCWBoundaryInclusion K n ≫ classicalCWDisksToSkeleton K n) b) =
        χ ((classicalCWAttachBoundary K n ≫ classicalCWNextSkeletonInclusion K n) b)
      rw [classicalCWAttachment_comm K n]
    let g : TopCat.of (sk K (n + 1)) ⟶ TopCat.of Sierpinski.{w} :=
      (classicalCWAttachment_isPushout K n).desc fDisks fOld hSq
    have hg : (g.hom : sk K (n + 1) → Sierpinski.{w}) = χ := by
      funext x
      obtain ⟨s, rfl⟩ := attachmentCopair_surjective K n x
      cases s with
      | inl y =>
        exact ConcreteCategory.congr_hom
          ((classicalCWAttachment_isPushout K n).inr_desc fDisks fOld hSq) y
      | inr p =>
        exact ConcreteCategory.congr_hom
          ((classicalCWAttachment_isPushout K n).inl_desc fDisks fOld hSq) p
    apply (continuous_sierpinskiIndicator U).1
    change Continuous χ
    rw [← hg]
    exact g.hom.continuous

private theorem disk_in_old_implies_sphere (n : ℕ) (i : cells K n) (p : (𝔻 n : TopCat.{w}))
    (h : (classicalCWDisksToSkeleton K n ⟨i, p⟩).val ∈ sk K n) :
    (show ULift (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) from p).down.val ∈
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  let v : EuclideanSpace ℝ (Fin n) :=
    (show ULift (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) from p).down.val
  have hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (show ULift (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) from p).down.property
  apply le_antisymm (mem_closedBall.1 hv)
  apply le_of_not_gt
  intro hlt
  have hBall : classicalCWDiskChart n v ∈ ball (0 : Fin n → ℝ) 1 := by
    rw [← classicalCWDiskChart_image_ball n]
    exact ⟨v, mem_ball.2 hlt, rfl⟩
  have hval := classicalCWAttachCells_cell_apply K n i p
  change (classicalCWDisksToSkeleton K n ⟨i, p⟩).val =
    RelCWComplex.map n i (classicalCWDiskChart n v) at hval
  have hOpen : (classicalCWDisksToSkeleton K n ⟨i, p⟩).val ∈ CWComplex.openCell n i :=
    ⟨classicalCWDiskChart n v, hBall, hval.symm⟩
  exact Set.disjoint_left.1
    (CWComplex.disjoint_skeletonLT_openCell (C := (Set.univ : Set K)) (j := i) le_rfl) h hOpen

private theorem attachment_factorsThrough {Y : Type u} (n : ℕ)
    (fOld : sk K n → Y) (fDisks : disks K n → Y)
    (hCompat : ∀ b : boundaries K n,
      fDisks (classicalCWBoundaryInclusion K n b) = fOld (classicalCWAttachBoundary K n b)) :
    Function.FactorsThrough (Sum.elim fOld fDisks) (attachmentCopair K n) := by
  intro a b hab
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      dsimp only [attachmentCopair, Sum.elim] at hab
      have hxy : x = y := Subtype.ext (congrArg (Subtype.val : sk K (n + 1) → K) hab)
      subst hxy
      rfl
    | inr p =>
      dsimp only [attachmentCopair, Sum.elim] at hab
      obtain ⟨i, q⟩ := p
      have hmem : (classicalCWDisksToSkeleton K n ⟨i, q⟩).val ∈ sk K n := by
        have hval := congrArg Subtype.val hab
        change x.val = (classicalCWDisksToSkeleton K n ⟨i, q⟩).val at hval
        rw [← hval]
        exact x.property
      have hsph := disk_in_old_implies_sphere K n i q hmem
      let bd : boundaries K n :=
        ⟨i, ULift.up ⟨(show ULift (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) from q).down.val, hsph⟩⟩
      have hbd1 : classicalCWBoundaryInclusion K n bd = ⟨i, q⟩ := rfl
      have hbd2 : classicalCWAttachBoundary K n bd = x := by
        apply Subtype.ext
        exact (congrArg Subtype.val hab).symm
      change fOld x = fDisks ⟨i, q⟩
      rw [← hbd2, ← hbd1]
      exact (hCompat bd).symm
  | inr p =>
    cases b with
    | inl y =>
      dsimp only [attachmentCopair, Sum.elim] at hab
      obtain ⟨i, q⟩ := p
      have hmem : (classicalCWDisksToSkeleton K n ⟨i, q⟩).val ∈ sk K n := by
        have hval := congrArg Subtype.val hab
        change (classicalCWDisksToSkeleton K n ⟨i, q⟩).val = y.val at hval
        rw [hval]
        exact y.property
      have hsph := disk_in_old_implies_sphere K n i q hmem
      let bd : boundaries K n :=
        ⟨i, ULift.up ⟨(show ULift (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) from q).down.val, hsph⟩⟩
      have hbd1 : classicalCWBoundaryInclusion K n bd = ⟨i, q⟩ := rfl
      have hbd2 : classicalCWAttachBoundary K n bd = y :=
        Subtype.ext (congrArg (Subtype.val : sk K (n + 1) → K) hab)
      change fDisks ⟨i, q⟩ = fOld y
      rw [← hbd2, ← hbd1]
      exact hCompat bd
    | inr p' =>
      dsimp only [attachmentCopair, Sum.elim] at hab
      obtain ⟨i, q⟩ := p
      obtain ⟨j, r⟩ := p'
      by_cases hmem : (classicalCWDisksToSkeleton K n ⟨i, q⟩).val ∈ sk K n
      · have hmem' : (classicalCWDisksToSkeleton K n ⟨j, r⟩).val ∈ sk K n := by
          have hval := congrArg Subtype.val hab
          change (classicalCWDisksToSkeleton K n ⟨i, q⟩).val =
            (classicalCWDisksToSkeleton K n ⟨j, r⟩).val at hval
          rwa [← hval]
        have hsph1 := disk_in_old_implies_sphere K n i q hmem
        have hsph2 := disk_in_old_implies_sphere K n j r hmem'
        let bd1 : boundaries K n :=
          ⟨i, ULift.up ⟨(show ULift (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) from q).down.val, hsph1⟩⟩
        let bd2 : boundaries K n :=
          ⟨j, ULift.up ⟨(show ULift (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) from r).down.val, hsph2⟩⟩
        have hAttach : classicalCWAttachBoundary K n bd1 = classicalCWAttachBoundary K n bd2 :=
          Subtype.ext (congrArg (Subtype.val : sk K (n + 1) → K) hab)
        change fDisks ⟨i, q⟩ = fDisks ⟨j, r⟩
        change fDisks (classicalCWBoundaryInclusion K n bd1) =
          fDisks (classicalCWBoundaryInclusion K n bd2)
        rw [hCompat bd1, hCompat bd2, hAttach]
      · have hval : (classicalCWDisksToSkeleton K n ⟨i, q⟩).val =
            (classicalCWDisksToSkeleton K n ⟨j, r⟩).val := congrArg Subtype.val hab
        let vq : EuclideanSpace ℝ (Fin n) :=
          (show ULift (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) from q).down.val
        let vr : EuclideanSpace ℝ (Fin n) :=
          (show ULift (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) from r).down.val
        have hqBall : classicalCWDiskChart n vq ∈ ball (0 : Fin n → ℝ) 1 := by
          rw [← classicalCWDiskChart_image_ball n]
          refine ⟨vq, mem_ball.2 ?_, rfl⟩
          exact lt_of_le_of_ne
            (mem_closedBall.1 (show ULift (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) from q).down.property)
            (fun heq ↦ hmem (by
              have hval1 := classicalCWAttachCells_cell_apply K n i q
              change (classicalCWDisksToSkeleton K n ⟨i, q⟩).val =
                RelCWComplex.map n i (classicalCWDiskChart n vq) at hval1
              rw [hval1]
              exact CWComplex.cellFrontier_subset_skeletonLT n i
                ⟨classicalCWDiskChart n vq, by
                  rw [← classicalCWDiskChart_image_sphere n]
                  exact ⟨vq, mem_sphere.2 heq, rfl⟩, rfl⟩))
        have hrBall : classicalCWDiskChart n vr ∈ ball (0 : Fin n → ℝ) 1 := by
          rw [← classicalCWDiskChart_image_ball n]
          refine ⟨vr, mem_ball.2 ?_, rfl⟩
          exact lt_of_le_of_ne
            (mem_closedBall.1 (show ULift (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) from r).down.property)
            (fun heq ↦ hmem (by
              rw [hval]
              have hval2 := classicalCWAttachCells_cell_apply K n j r
              change (classicalCWDisksToSkeleton K n ⟨j, r⟩).val =
                RelCWComplex.map n j (classicalCWDiskChart n vr) at hval2
              rw [hval2]
              exact CWComplex.cellFrontier_subset_skeletonLT n j
                ⟨classicalCWDiskChart n vr, by
                  rw [← classicalCWDiskChart_image_sphere n]
                  exact ⟨vr, mem_sphere.2 heq, rfl⟩, rfl⟩))
        have hval1 := classicalCWAttachCells_cell_apply K n i q
        have hval2 := classicalCWAttachCells_cell_apply K n j r
        change (classicalCWDisksToSkeleton K n ⟨i, q⟩).val =
          RelCWComplex.map n i (classicalCWDiskChart n vq) at hval1
        change (classicalCWDisksToSkeleton K n ⟨j, r⟩).val =
          RelCWComplex.map n j (classicalCWDiskChart n vr) at hval2
        have hmapEq : RelCWComplex.map n i (classicalCWDiskChart n vq) =
            RelCWComplex.map n j (classicalCWDiskChart n vr) := hval1.symm.trans (hval.trans hval2)
        have hij : i = j := by
          by_contra hne
          have hDisj := CWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set K))
            (n := n) (m := n) (i := i) (j := j)
            (fun heq ↦ hne (heq_iff_eq.1 (Sigma.mk.inj_iff.1 heq).2))
          exact Set.disjoint_left.1 hDisj
            ⟨classicalCWDiskChart n vq, hqBall, rfl⟩
            (hmapEq ▸ ⟨classicalCWDiskChart n vr, hrBall, rfl⟩)
        subst hij
        have hvEq : vq = vr :=
          (classicalCWDiskChart n).injective
            ((RelCWComplex.map n i).injOn
              (RelCWComplex.source_eq n i ▸ hqBall)
              (RelCWComplex.source_eq n i ▸ hrBall) hmapEq)
        have hqr : q = r := by
          apply ULift.down_injective
          exact Subtype.ext hvEq
        subst hqr
        rfl

/-- Glue a homotopy on `sk[K, n]` with homotopies on every `n`-disk agreeing along their
attaching maps into a continuous homotopy on `sk[K, n + 1]`. -/
private theorem glueSkeletonHomotopy {Y : Type u} [TopologicalSpace Y] (n : ℕ)
    (hOld : C(I × sk K n, Y))
    (hDisks : cells K n → C(I × DiskBoundaryQuotient.Disk n, Y))
    (hCompat : ∀ (t : I) (i : cells K n) (s : DiskBoundaryQuotient.Boundary n),
      hDisks i (t, DiskBoundaryQuotient.boundaryInclusion n s) =
        hOld (t, classicalCWAttachBoundary K n ⟨i, ULift.up s⟩)) :
    ∃ H : C(I × sk K (n + 1), Y),
      (∀ (t : I) (x : sk K n), H (t, classicalCWNextSkeletonInclusion K n x) = hOld (t, x)) ∧
      (∀ (t : I) (i : cells K n) (p : DiskBoundaryQuotient.Disk n),
        H (t, classicalCWDisksToSkeleton K n ⟨i, ULift.up p⟩) = hDisks i (t, p)) := by
  let q := attachmentCopair K n
  have hq : IsQuotientMap q := isQuotientMap_attachmentCopair K n
  let pairFun (t : I) : sk K n ⊕ disks K n → Y :=
    Sum.elim (fun x ↦ hOld (t, x))
      (fun p : disks K n ↦ hDisks p.1 (t,
        (show ULift (DiskBoundaryQuotient.Disk n) from p.2).down))
  have hFactors (t : I) : Function.FactorsThrough (pairFun t) q :=
    attachment_factorsThrough K n _ _ fun b ↦ hCompat t b.1
      (show ULift (DiskBoundaryQuotient.Boundary n) from b.2).down
  let step (t : I) (x : sk K (n + 1)) : Y :=
    pairFun t (hq.surjective x).choose
  have hstep_apply (t : I) (s : sk K n ⊕ disks K n) :
      step t (q s) = pairFun t s :=
    hFactors t (hq.surjective (q s)).choose_spec
  have hstep_old (t : I) (x : sk K n) :
      step t (classicalCWNextSkeletonInclusion K n x) = hOld (t, x) :=
    hstep_apply t (Sum.inl x)
  have hstep_disk (t : I) (i : cells K n) (p : DiskBoundaryQuotient.Disk n) :
      step t (classicalCWDisksToSkeleton K n ⟨i, ULift.up p⟩) = hDisks i (t, p) :=
    hstep_apply t (Sum.inr ⟨i, ULift.up p⟩)
  have hCont : Continuous (fun p : I × sk K (n + 1) ↦ step p.1 p.2) := by
    apply hq.continuous_lift_prod_right
    have hEq :
        (fun p : I × (sk K n ⊕ disks K n) ↦ step p.1 (q p.2)) =
        (fun p : I × (sk K n ⊕ disks K n) ↦ pairFun p.1 p.2) := by
      funext ⟨t, s⟩
      exact hstep_apply t s
    rw [hEq]
    let eSum : I × (sk K n ⊕ disks K n) ≃ₜ (I × sk K n) ⊕ (I × disks K n) :=
      Homeomorph.prodSumDistrib
    have hVia :
        (fun p : I × (sk K n ⊕ disks K n) ↦ pairFun p.1 p.2) =
        (Sum.elim (fun p : I × sk K n ↦ hOld p)
          (fun p : I × disks K n ↦ hDisks p.2.1 (p.1,
            (show ULift (DiskBoundaryQuotient.Disk n) from p.2.2).down))) ∘ eSum := by
      funext ⟨t, s⟩
      cases s <;> rfl
    rw [hVia]
    refine Continuous.comp (Continuous.sumElim hOld.continuous ?_) eSum.continuous
    let eSig : I × disks K n ≃ₜ Σ i : cells K n, (𝔻 n : TopCat.{w}) × I :=
      (Homeomorph.prodComm I (disks K n)).trans Homeomorph.sigmaProdDistrib
    have hSig :
        (fun p : I × disks K n ↦ hDisks p.2.1 (p.1,
          (show ULift (DiskBoundaryQuotient.Disk n) from p.2.2).down)) =
        (fun s : Σ i : cells K n, (𝔻 n : TopCat.{w}) × I ↦
          hDisks s.1 (s.2.2, (show ULift (DiskBoundaryQuotient.Disk n) from s.2.1).down)) ∘ eSig := by
      funext ⟨t, ⟨i, u⟩⟩
      rfl
    rw [hSig]
    refine Continuous.comp (continuous_sigma fun i ↦ ?_) eSig.continuous
    exact (hDisks i).continuous.comp (continuous_snd.prodMk (continuous_uliftDown.comp continuous_fst))
  exact ⟨⟨fun p ↦ step p.1 p.2, hCont⟩, hstep_old, hstep_disk⟩

/-! #### Inductive nullhomotopy across finite skeleta -/

private theorem zeroSkeleton_nullhomotopic_of_sphereTest
    {C : TopologicalCategory.{u, v}} (hSph : C.SatisfiesSphereTest)
    [CWComplex.Finite (Set.univ : Set K)]
    {x y : C} (hne : Nonempty (homSpace x y))
    (a : C(sk K 1, homSpace x y)) :
    ∃ (z : C) (g : homSpace y z) (b : homSpace x z),
      ((postcomposeHomSpace x g).comp a).Homotopic (ContinuousMap.const _ b) := by
  have : Finite (cells K 0) := CWComplex.FiniteType.finite_cell (C := (Set.univ : Set K)) 0
  let eval0 : cells K 0 → sk K 1 :=
    fun i ↦ classicalCWDisksToSkeleton K 0 ⟨i, ULift.up ⟨0, mem_closedBall_self zero_le_one⟩⟩
  have hSurj0 : Function.Surjective eval0 := by
    intro s
    obtain ⟨p, hp⟩ := attachmentCopair_surjective K 0 s
    cases p with
    | inl e =>
      have hempty : e.val ∈ (∅ : Set K) := by
        have h := e.property
        change e.val ∈ (CWComplex.skeletonLT (Set.univ : Set K) (0 : ℕ∞) : Set K) at h
        rwa [CWComplex.skeletonLT_zero_eq_empty] at h
      exact hempty.elim
    | inr d =>
      obtain ⟨i, u⟩ := d
      refine ⟨i, ?_⟩
      have hu : u = ULift.up ⟨0, mem_closedBall_self zero_le_one⟩ := by
        apply ULift.down_injective
        apply Subtype.ext
        exact Subsingleton.elim _ _
      change attachmentCopair K 0 (Sum.inr ⟨i, ULift.up ⟨0, mem_closedBall_self zero_le_one⟩⟩) = s
      simpa only [hu] using hp
  have : Finite (sk K 1) := Finite.of_surjective eval0 hSurj0
  have : DiscreteTopology (sk K 1) := Finite.instDiscreteTopology
  have hZero : ∀ (u v : C) (p q : homSpace u v),
      ∃ (w : C) (h : homSpace v w), Joined (composePoints p h) (composePoints q h) := by
    intro u v
    exact (zeroSpherePostcomposition_iff u v).1 fun f ↦ by
      obtain ⟨w, h, b, hb⟩ := hSph u v 0 f
      exact ⟨w, h, b, by simpa only [postcomposeHomSpace_eq_postcomposeHom] using hb⟩
  have hInd : ∀ (S : Finset (sk K 1)),
      ∃ (z : C) (g : homSpace y z) (b : homSpace x z),
        ∀ s ∈ S, Joined (composePoints (a s) g) b := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨y, identityPoint y, hne.some, fun _ hs ↦ (Finset.notMem_empty _ hs).elim⟩
    | @insert s₀ S _ ih =>
      obtain ⟨z₁, g₁, b₁, hS⟩ := ih
      obtain ⟨z₂, g₂, hJoin⟩ := hZero x z₁ (composePoints (a s₀) g₁) b₁
      refine ⟨z₂, composePoints g₁ g₂, composePoints b₁ g₂, fun s hs ↦ ?_⟩
      rcases Finset.mem_insert.1 hs with rfl | hs'
      · have hEq : composePoints (a s) (composePoints g₁ g₂) =
            composePoints (composePoints (a s) g₁) g₂ := by
          have h := DFunLike.congr_fun (postcomposeHomSpace_comp x g₁ g₂) (a s)
          simpa only [ContinuousMap.comp_apply, postcomposeHomSpace_apply] using h.symm
        rw [hEq]
        exact hJoin
      · have hEq : composePoints (a s) (composePoints g₁ g₂) =
            composePoints (composePoints (a s) g₁) g₂ := by
          have h := DFunLike.congr_fun (postcomposeHomSpace_comp x g₁ g₂) (a s)
          simpa only [ContinuousMap.comp_apply, postcomposeHomSpace_apply] using h.symm
        rw [hEq]
        obtain ⟨p⟩ := hS s hs'
        exact ⟨p.map (postcomposeHomSpace x g₂).continuous⟩
  classical
  let _ : Fintype (sk K 1) := Fintype.ofFinite (sk K 1)
  obtain ⟨z, g, b, hAll⟩ := hInd Finset.univ
  refine ⟨z, g, b, ⟨{
    toFun := fun p ↦ (hAll p.2 (Finset.mem_univ p.2)).somePath p.1
    continuous_toFun := by
      have hCont : Continuous (fun p : sk K 1 × I ↦ (hAll p.1 (Finset.mem_univ p.1)).somePath p.2) :=
        continuous_prod_of_discrete_left.2 fun s ↦ (hAll s (Finset.mem_univ s)).somePath.continuous
      exact hCont.comp continuous_swap
    map_zero_left := fun s ↦ (hAll s (Finset.mem_univ s)).somePath.source
    map_one_left := fun s ↦ (hAll s (Finset.mem_univ s)).somePath.target }⟩⟩

private theorem succSkeleton_nullhomotopic_step
    {C : TopologicalCategory.{u, v}} (hSph : C.SatisfiesSphereTest)
    [CWComplex.Finite (Set.univ : Set K)] (d : ℕ) {x y : C}
    (ih : ∀ (a : C(sk K (d + 1), homSpace x y)),
      ∃ (z : C) (g : homSpace y z) (b : homSpace x z),
        ((postcomposeHomSpace x g).comp a).Homotopic (ContinuousMap.const _ b))
    (a : C(sk K (d + 2), homSpace x y)) :
    ∃ (z : C) (g : homSpace y z) (b : homSpace x z),
      ((postcomposeHomSpace x g).comp a).Homotopic (ContinuousMap.const _ b) := by
  let n := d + 1
  -- Step 1: Nullhomotope `a` on `sk[K, d + 1]` and extend across all `(d + 1)`-cells.
  obtain ⟨z₁, g₁, b₁, ⟨H₁⟩⟩ :=
    ih (a.comp (classicalCWNextSkeletonInclusion K n).hom)
  have hExt : ∀ i : cells K n,
      ∃ G : C(I × DiskBoundaryQuotient.Disk n, homSpace x z₁),
        (∀ p, G (0, p) = postcomposeHomSpace x g₁
          (a (classicalCWDisksToSkeleton K n ⟨i, ULift.up p⟩))) ∧
        (∀ (t : I) (s : DiskBoundaryQuotient.Boundary n),
          G (t, DiskBoundaryQuotient.boundaryInclusion n s) =
            H₁ (t, classicalCWAttachBoundary K n ⟨i, ULift.up s⟩)) := by
    intro i
    let fDisk : C(DiskBoundaryQuotient.Disk n, homSpace x z₁) :=
      ((postcomposeHomSpace x g₁).comp a).comp
        ⟨fun p ↦ classicalCWDisksToSkeleton K n ⟨i, ULift.up p⟩,
          (classicalCWDisksToSkeleton K n).hom.continuous.comp
            (continuous_sigmaMk.comp continuous_uliftUp)⟩
    let hBdy : C(I × DiskBoundaryQuotient.Boundary n, homSpace x z₁) :=
      H₁.toContinuousMap.comp
        ⟨fun p ↦ (p.1, classicalCWAttachBoundary K n ⟨i, ULift.up p.2⟩),
          continuous_fst.prodMk
            ((classicalCWAttachBoundary K n).hom.continuous.comp
              (continuous_sigmaMk.comp (continuous_uliftUp.comp continuous_snd)))⟩
    refine closedBall_sphere_homotopyExtension fDisk hBdy fun s ↦ ?_
    change H₁ (0, classicalCWAttachBoundary K n ⟨i, ULift.up s⟩) =
      postcomposeHomSpace x g₁ (a (classicalCWDisksToSkeleton K n ⟨i, ULift.up
        (DiskBoundaryQuotient.boundaryInclusion n s)⟩))
    rw [H₁.apply_zero]
    have hComm := ConcreteCategory.congr_hom (classicalCWAttachment_comm K n) ⟨i, ULift.up s⟩
    exact congrArg (fun p ↦ postcomposeHomSpace x g₁ (a p)) hComm.symm
  choose G₁ hG₁_zero hG₁_bdy using hExt
  obtain ⟨H_sk, hH_sk_old, hH_sk_disk⟩ :=
    glueSkeletonHomotopy K n H₁.toContinuousMap G₁ (fun t i s ↦ hG₁_bdy i t s)
  let a₁ : C(sk K (n + 1), homSpace x z₁) :=
    ⟨fun p ↦ H_sk (1, p), H_sk.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hHom₁ : ((postcomposeHomSpace x g₁).comp a).Homotopic a₁ := ⟨{
    toContinuousMap := H_sk
    map_zero_left := fun s ↦ by
      obtain ⟨u, rfl⟩ := attachmentCopair_surjective K n s
      cases u with
      | inl w =>
        exact (hH_sk_old 0 w).trans (H₁.apply_zero w)
      | inr p =>
        obtain ⟨i, q⟩ := p
        exact (hH_sk_disk 0 i (show ULift (DiskBoundaryQuotient.Disk n) from q).down).trans
          (hG₁_zero i _)
    map_one_left := fun _ ↦ rfl }⟩
  have ha₁_old : ∀ w : sk K n, a₁ (classicalCWNextSkeletonInclusion K n w) = b₁ := fun w ↦
    (hH_sk_old 1 w).trans (H₁.apply_one w)
  -- Step 2: Induct over finite subsets `S` of `(d + 1)`-cells, killing one cell at a time.
  have : Finite (cells K n) := CWComplex.FiniteType.finite_cell (C := (Set.univ : Set K)) n
  classical
  let _ : Fintype (cells K n) := Fintype.ofFinite (cells K n)
  let bdyPt : DiskBoundaryQuotient.Boundary n :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let basePt : unitSphere n :=
    DiskBoundaryQuotient.collapse d (DiskBoundaryQuotient.boundaryInclusion n bdyPt)
  have hCollapse_bdy : ∀ s : DiskBoundaryQuotient.Boundary n,
      DiskBoundaryQuotient.collapse d (DiskBoundaryQuotient.boundaryInclusion n s) = basePt :=
    fun s ↦ (DiskBoundaryQuotient.collapse_eq_iff d _ _).2 (Or.inr ⟨s.property, bdyPt.property⟩)
  have hKill : ∀ (S : Finset (cells K n)),
      ∃ (z : C) (g : homSpace z₁ z) (b : homSpace x z) (a' : C(sk K (n + 1), homSpace x z)),
        ((postcomposeHomSpace x g).comp a₁).Homotopic a' ∧
        (∀ w : sk K n, a' (classicalCWNextSkeletonInclusion K n w) = b) ∧
        (∀ i ∈ S, ∀ p : DiskBoundaryQuotient.Disk n,
          a' (classicalCWDisksToSkeleton K n ⟨i, ULift.up p⟩) = b) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨z₁, identityPoint z₁, b₁, a₁, ?_, ha₁_old, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
      rw [postcomposeHomSpace_identityPoint, ContinuousMap.id_comp]
    | @insert i₀ S _ ihS =>
      obtain ⟨z, g, b, a', hHomS, ha'_old, ha'_S⟩ := ihS
      let cellMap : C(DiskBoundaryQuotient.Disk n, homSpace x z) :=
        a'.comp ⟨fun p ↦ classicalCWDisksToSkeleton K n ⟨i₀, ULift.up p⟩,
          (classicalCWDisksToSkeleton K n).hom.continuous.comp
            (continuous_sigmaMk.comp continuous_uliftUp)⟩
      have hCellConst : ∀ s₁ s₂ : DiskBoundaryQuotient.Boundary n,
          cellMap (DiskBoundaryQuotient.boundaryInclusion n s₁) =
            cellMap (DiskBoundaryQuotient.boundaryInclusion n s₂) := by
        intro s₁ s₂
        have h1 : cellMap (DiskBoundaryQuotient.boundaryInclusion n s₁) = b := by
          have hComm := ConcreteCategory.congr_hom (classicalCWAttachment_comm K n) ⟨i₀, ULift.up s₁⟩
          exact (congrArg a' hComm).trans (ha'_old _)
        have h2 : cellMap (DiskBoundaryQuotient.boundaryInclusion n s₂) = b := by
          have hComm := ConcreteCategory.congr_hom (classicalCWAttachment_comm K n) ⟨i₀, ULift.up s₂⟩
          exact (congrArg a' hComm).trans (ha'_old _)
        exact h1.trans h2.symm
      obtain ⟨sMap, hsMap_comp, _⟩ :=
        (DiskBoundaryQuotient.existsUnique_factor_through_collapse d cellMap).2 hCellConst
      have hsMap_base : sMap basePt = b := by
        have h1 : sMap basePt = cellMap (DiskBoundaryQuotient.boundaryInclusion n bdyPt) :=
          DFunLike.congr_fun hsMap_comp (DiskBoundaryQuotient.boundaryInclusion n bdyPt)
        have hComm := ConcreteCategory.congr_hom (classicalCWAttachment_comm K n) ⟨i₀, ULift.up bdyPt⟩
        exact h1.trans ((congrArg a' hComm).trans (ha'_old _))
      obtain ⟨z', g', b', ⟨K_sph⟩⟩ := hSph x z n sMap
      -- Extend the boundary path `t ↦ K_sph (t, basePt)` across every cell `j`.
      have hRem : ∀ j : cells K n,
          ∃ G : C(I × DiskBoundaryQuotient.Disk n, homSpace x z'),
            (∀ p, G (0, p) = postcomposeHomSpace x g'
              (a' (classicalCWDisksToSkeleton K n ⟨j, ULift.up p⟩))) ∧
            (∀ (t : I) (s : DiskBoundaryQuotient.Boundary n),
              G (t, DiskBoundaryQuotient.boundaryInclusion n s) = K_sph (t, basePt)) := by
        intro j
        let fDisk : C(DiskBoundaryQuotient.Disk n, homSpace x z') :=
          ((postcomposeHomSpace x g').comp a').comp
            ⟨fun p ↦ classicalCWDisksToSkeleton K n ⟨j, ULift.up p⟩,
              (classicalCWDisksToSkeleton K n).hom.continuous.comp
                (continuous_sigmaMk.comp continuous_uliftUp)⟩
        let hBdy : C(I × DiskBoundaryQuotient.Boundary n, homSpace x z') :=
          K_sph.toContinuousMap.comp ⟨fun p ↦ (p.1, basePt), continuous_fst.prodMk continuous_const⟩
        refine closedBall_sphere_homotopyExtension fDisk hBdy fun s ↦ ?_
        change K_sph (0, basePt) =
          postcomposeHomSpace x g' (a' (classicalCWDisksToSkeleton K n ⟨j, ULift.up
            (DiskBoundaryQuotient.boundaryInclusion n s)⟩))
        rw [K_sph.apply_zero]
        have hComm := ConcreteCategory.congr_hom (classicalCWAttachment_comm K n) ⟨j, ULift.up s⟩
        change postcomposeHomSpace x g' (sMap basePt) = _
        rw [hsMap_base, ← ha'_old (classicalCWAttachBoundary K n ⟨j, ULift.up s⟩)]
        exact congrArg (fun p ↦ postcomposeHomSpace x g' (a' p)) hComm.symm
      choose G_rem hG_rem_zero hG_rem_bdy using hRem
      let hOld_step : C(I × sk K n, homSpace x z') :=
        K_sph.toContinuousMap.comp ⟨fun p ↦ (p.1, basePt), continuous_fst.prodMk continuous_const⟩
      let hDisk_step (j : cells K n) : C(I × DiskBoundaryQuotient.Disk n, homSpace x z') :=
        if j = i₀ then
          K_sph.toContinuousMap.comp
            ⟨fun p ↦ (p.1, DiskBoundaryQuotient.collapse d p.2),
              continuous_fst.prodMk ((DiskBoundaryQuotient.collapse d).continuous.comp continuous_snd)⟩
        else if j ∈ S then
          K_sph.toContinuousMap.comp ⟨fun p ↦ (p.1, basePt), continuous_fst.prodMk continuous_const⟩
        else
          G_rem j
      have hCompat_step : ∀ (t : I) (j : cells K n) (s : DiskBoundaryQuotient.Boundary n),
          hDisk_step j (t, DiskBoundaryQuotient.boundaryInclusion n s) =
            hOld_step (t, classicalCWAttachBoundary K n ⟨j, ULift.up s⟩) := by
        intro t j s
        dsimp only [hDisk_step, hOld_step]
        split_ifs with h1 h2
        · exact congrArg K_sph (Prod.ext rfl (hCollapse_bdy s))
        · rfl
        · exact hG_rem_bdy j t s
      obtain ⟨H_step, hH_step_old, hH_step_disk⟩ :=
        glueSkeletonHomotopy K n hOld_step hDisk_step hCompat_step
      let a'' : C(sk K (n + 1), homSpace x z') :=
        ⟨fun p ↦ H_step (1, p), H_step.continuous.comp (continuous_const.prodMk continuous_id)⟩
      have hHomStep : ((postcomposeHomSpace x g').comp a').Homotopic a'' := ⟨{
        toContinuousMap := H_step
        map_zero_left := fun s ↦ by
          obtain ⟨u, rfl⟩ := attachmentCopair_surjective K n s
          cases u with
          | inl w =>
            refine (hH_step_old 0 w).trans ?_
            change K_sph (0, basePt) = postcomposeHomSpace x g' (a' (classicalCWNextSkeletonInclusion K n w))
            rw [K_sph.apply_zero, ha'_old w]
            change postcomposeHomSpace x g' (sMap basePt) = postcomposeHomSpace x g' b
            rw [hsMap_base]
          | inr p =>
            obtain ⟨j, q⟩ := p
            let q' : DiskBoundaryQuotient.Disk n := (show ULift (DiskBoundaryQuotient.Disk n) from q).down
            refine (hH_step_disk 0 j q').trans ?_
            dsimp only [hDisk_step]
            split_ifs with hj1 hj2
            · subst hj1
              change K_sph (0, DiskBoundaryQuotient.collapse d q') = _
              rw [K_sph.apply_zero]
              change postcomposeHomSpace x g' (sMap (DiskBoundaryQuotient.collapse d q')) = _
              exact congrArg (postcomposeHomSpace x g') (DFunLike.congr_fun hsMap_comp q')
            · change K_sph (0, basePt) = _
              rw [K_sph.apply_zero]
              change postcomposeHomSpace x g' (sMap basePt) =
                postcomposeHomSpace x g' (a' (classicalCWDisksToSkeleton K n ⟨j, ULift.up q'⟩))
              rw [hsMap_base, ha'_S j hj2 q']
            · exact hG_rem_zero j q'
        map_one_left := fun _ ↦ rfl }⟩
      refine ⟨z', composePoints g g', b', a'', ?_, ?_, ?_⟩
      · have hAssoc :
            (postcomposeHomSpace x (composePoints g g')).comp a₁ =
            (postcomposeHomSpace x g').comp ((postcomposeHomSpace x g).comp a₁) := by
          rw [← postcomposeHomSpace_comp x g g', ContinuousMap.comp_assoc]
        rw [hAssoc]
        exact ((ContinuousMap.Homotopic.refl _).comp hHomS).trans hHomStep
      · intro w
        exact (hH_step_old 1 w).trans (K_sph.apply_one basePt)
      · intro j hj p
        refine (hH_step_disk 1 j p).trans ?_
        dsimp only [hDisk_step]
        rcases Finset.mem_insert.1 hj with rfl | hjS
        · rw [ite_eq_left rfl]
          exact K_sph.apply_one _
        · split_ifs
          · exact K_sph.apply_one _
          · exact K_sph.apply_one _
  obtain ⟨z₂, g₂, b₂, a₂, hHom₂, ha₂_old, ha₂_all⟩ := hKill Finset.univ
  have ha₂_const : a₂ = ContinuousMap.const _ b₂ := by
    ext s
    obtain ⟨u, rfl⟩ := attachmentCopair_surjective K n s
    cases u with
    | inl w => exact ha₂_old w
    | inr p =>
      obtain ⟨i, q⟩ := p
      exact ha₂_all i (Finset.mem_univ i) (show ULift (DiskBoundaryQuotient.Disk n) from q).down
  refine ⟨z₂, composePoints g₁ g₂, b₂, ?_⟩
  have hAssoc :
      (postcomposeHomSpace x (composePoints g₁ g₂)).comp a =
      (postcomposeHomSpace x g₂).comp ((postcomposeHomSpace x g₁).comp a) := by
    rw [← postcomposeHomSpace_comp x g₁ g₂, ContinuousMap.comp_assoc]
  rw [hAssoc, ← ha₂_const]
  exact ((ContinuousMap.Homotopic.refl _).comp hHom₁).trans hHom₂

private theorem skeleton_nullhomotopic_of_sphereTest
    {C : TopologicalCategory.{u, v}} (hSph : C.SatisfiesSphereTest)
    [CWComplex.Finite (Set.univ : Set K)]
    (m : ℕ) {x y : C} (hne : Nonempty (homSpace x y))
    (a : C(sk K m, homSpace x y)) :
    ∃ (z : C) (g : homSpace y z) (b : homSpace x z),
      ((postcomposeHomSpace x g).comp a).Homotopic (ContinuousMap.const _ b) := by
  match m with
  | 0 =>
    refine ⟨y, identityPoint y, hne.some, ⟨{
      toFun := fun p ↦ by
        have h := p.2.property
        change p.2.val ∈ (CWComplex.skeletonLT (Set.univ : Set K) (0 : ℕ∞) : Set K) at h
        rw [CWComplex.skeletonLT_zero_eq_empty] at h
        exact h.elim
      continuous_toFun := by
        have : IsEmpty (I × sk K 0) :=
          ⟨fun p ↦ by
            have h := p.2.property
            change p.2.val ∈ (CWComplex.skeletonLT (Set.univ : Set K) (0 : ℕ∞) : Set K) at h
            rw [CWComplex.skeletonLT_zero_eq_empty] at h
            exact h⟩
        exact continuous_of_discreteTopology
      map_zero_left := fun s ↦ by
        have h := s.property
        change s.val ∈ (CWComplex.skeletonLT (Set.univ : Set K) (0 : ℕ∞) : Set K) at h
        rw [CWComplex.skeletonLT_zero_eq_empty] at h
        exact h.elim
      map_one_left := fun s ↦ by
        have h := s.property
        change s.val ∈ (CWComplex.skeletonLT (Set.univ : Set K) (0 : ℕ∞) : Set K) at h
        rw [CWComplex.skeletonLT_zero_eq_empty] at h
        exact h.elim }⟩⟩
  | 1 => exact zeroSkeleton_nullhomotopic_of_sphereTest K hSph hne a
  | d + 2 =>
    exact succSkeleton_nullhomotopic_step K hSph d
      (fun a' ↦ skeleton_nullhomotopic_of_sphereTest hSph (d + 1) hne a') a

end AttachmentDescent

/-! #### Sphere boundary as a finite classical CW complex in any universe `w` -/

private theorem finite_realizationBoundary (n : ℕ) :
    let _ := CWComplexHomotopyCategory.realizationClassicalCW (SSet.boundary.{w} (n + 1))
    CWComplex.Finite (Set.univ : Set |(SSet.boundary.{w} (n + 1) : SSet.{w})|) := by
  let _ := CWComplexHomotopyCategory.realizationClassicalCW (SSet.boundary.{w} (n + 1))
  apply CWComplex.finite_of_finite_cells
  let e : (Σ k, RelCWComplex.cell (Set.univ : Set |(SSet.boundary.{w} (n + 1) : SSet.{w})|) k) ≃
      (SSet.boundary.{w} (n + 1) : SSet.{w}).N :=
    { toFun := fun p ↦ SSet.N.mk p.2.val p.2.property
      invFun := fun s ↦ ⟨s.dim, ⟨s.simplex, s.nonDegenerate⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun s ↦ by cases s; rfl }
  exact Finite.of_equiv _ e.symm

private theorem finiteCW_eq_topSkeleton (K : Type w) [TopologicalSpace K] [T2Space K]
    [CWComplex (Set.univ : Set K)] [CWComplex.Finite (Set.univ : Set K)] :
    ∃ m : ℕ, sk K m = Set.univ := by
  have hEv := RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
    (C := (Set.univ : Set K)) (D := ∅)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨m, hm⟩ := hEv
  have hStep : ∀ k, m ≤ k → sk K (k + 1) = sk K k := by
    intro k hk
    have hUnion : sk K k ∪ ⋃ (i : cells K k), CWComplex.closedCell k i = sk K (k + 1) := by
      change (CWComplex.skeletonLT (Set.univ : Set K) ((k : ℕ) : ℕ∞) : Set K) ∪
          ⋃ (i : cells K k), CWComplex.closedCell k i =
        (CWComplex.skeletonLT (Set.univ : Set K) (((k + 1 : ℕ) : ℕ∞)) : Set K)
      simpa only [Nat.cast_add, Nat.cast_one] using
        (CWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ (C := (Set.univ : Set K)) k)
    have : IsEmpty (cells K k) := hm k hk
    rw [← hUnion, Set.iUnion_of_empty, Set.union_empty]
  have hGe : ∀ k, m ≤ k → sk K k = sk K m := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hStep k hk, ih]
  refine ⟨m, Set.eq_univ_of_forall fun x ↦ ?_⟩
  have hx : x ∈ ⋃ (k : ℕ), sk K k := by
    change x ∈ ⋃ (k : ℕ), (CWComplex.skeletonLT (Set.univ : Set K) ((k : ℕ) : ℕ∞) : Set K)
    rw [CWComplex.iUnion_skeletonLT_eq_complex]
    exact Set.mem_univ x
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
  rcases le_total k m with hkm | hmk
  · exact classicalCWSkeleton_mono K hkm hk
  · rwa [← hGe k hmk]

private theorem nullhomotopic_of_sphereTest_of_nonemptyHom
    {C : TopologicalCategory.{u, v}} (hSph : C.SatisfiesSphereTest)
    {x y : C} (hne : Nonempty (homSpace x y))
    (K : Type w) [TopologicalSpace K] [T2Space K]
    [CWComplex (Set.univ : Set K)] [CWComplex.Finite (Set.univ : Set K)]
    (a : C(K, homSpace x y)) :
    ∃ (z : C) (g : homSpace y z) (b : homSpace x z),
      ((postcomposeHomSpace x g).comp a).Homotopic (ContinuousMap.const _ b) := by
  obtain ⟨m, hm⟩ := finiteCW_eq_topSkeleton K
  let e : K ≃ₜ sk K m :=
    ((Homeomorph.setCongr hm).trans (Homeomorph.Set.univ K)).symm
  let eC : C(K, sk K m) := ⟨e, e.continuous⟩
  let eSymmC : C(sk K m, K) := ⟨e.symm, e.symm.continuous⟩
  obtain ⟨z, g, b, hNull⟩ :=
    skeleton_nullhomotopic_of_sphereTest K hSph m hne (a.comp eSymmC)
  refine ⟨z, g, b, ?_⟩
  have hComp :
      (((postcomposeHomSpace x g).comp (a.comp eSymmC)).comp eC) =
      (postcomposeHomSpace x g).comp a := by
    ext k
    exact congrArg (fun p ↦ postcomposeHomSpace x g (a p)) (e.symm_apply_apply k)
  rw [← hComp]
  exact hNull.comp (ContinuousMap.Homotopic.refl eC)

/-- Standalone equivalence for **HTT Remark 5.3.1.4** (nonempty finite CW complexes):
without assuming clause `(1')`, clause `(2')` holds if and only if clause `(2'')` holds for
all nonempty finite Hausdorff classical CW complexes `K : Type w`. -/
theorem sphereTest_iff_nonemptyFiniteCWTest (C : TopologicalCategory.{u, v}) :
    C.SatisfiesSphereTest ↔ C.SatisfiesNonemptyFiniteCWTest.{u, v, w} := by
  constructor
  · intro hSph x y K _ _ _ _ hK a
    exact nullhomotopic_of_sphereTest_of_nonemptyHom hSph ⟨a hK.some⟩ K a
  · intro hCW x y n a
    let K := |(SSet.boundary.{w} (n + 1) : SSet.{w})|
    have : T2Space K := t2Space_realization (SSet.boundary.{w} (n + 1))
    let _ : CWComplex (Set.univ : Set K) :=
      CWComplexHomotopyCategory.realizationClassicalCW (SSet.boundary.{w} (n + 1))
    have : CWComplex.Finite (Set.univ : Set K) := finite_realizationBoundary.{w} n
    let e : K ≃ₜ unitSphere n :=
      (RealizedSimplex.sphereHomeo.{w} (n + 1)).trans Homeomorph.ulift
    let eC : C(K, unitSphere n) := ⟨e, e.continuous⟩
    let eSymmC : C(unitSphere n, K) := ⟨e.symm, e.symm.continuous⟩
    have : Nonempty K :=
      ⟨e.symm ⟨EuclideanSpace.single 0 1, by simp⟩⟩
    obtain ⟨z, g, b, hNull⟩ := hCW x y K (a.comp eC)
    refine ⟨z, g, b, ?_⟩
    have hComp :
        (((postcomposeHomSpace x g).comp (a.comp eC)).comp eSymmC) =
        (postcomposeHomSpace x g).comp a := by
      ext s
      exact congrArg (fun p ↦ postcomposeHomSpace x g (a p)) (e.apply_symm_apply s)
    rw [← hComp]
    exact hNull.comp (ContinuousMap.Homotopic.refl eSymmC)

/-- **HTT Remark 5.3.1.4**: in Definition 5.3.1.1 (`TopologicalCategory.IsFiltered`), clause `(2')`
may be replaced by clause `(2'')` for all finite Hausdorff classical CW complexes `K : Type w`
(including the empty complex, using clause `(1')` to supply a common target). -/
theorem isFiltered_iff_finiteCWTest (C : TopologicalCategory.{u, v}) :
    C.IsFiltered ↔
      (∀ (n : ℕ) (objects : Fin n → C), ∃ z : C, ∀ i, Nonempty (homSpace (objects i) z)) ∧
        C.SatisfiesFiniteCWTest.{u, v, w} := by
  constructor
  · rintro ⟨hObj, hSph⟩
    refine ⟨hObj, fun x y K _ _ _ _ a ↦ ?_⟩
    by_cases hK : Nonempty K
    · exact nullhomotopic_of_sphereTest_of_nonemptyHom hSph ⟨a hK.some⟩ K a
    · have : IsEmpty K := not_nonempty_iff.1 hK
      obtain ⟨z, hz⟩ := hObj 2 ![x, y]
      obtain ⟨b⟩ := hz 0
      obtain ⟨g⟩ := hz 1
      refine ⟨z, g, b, ⟨{
        toFun := fun p ↦ isEmptyElim p.2
        continuous_toFun := continuous_of_discreteTopology
        map_zero_left := fun s ↦ isEmptyElim s
        map_one_left := fun s ↦ isEmptyElim s }⟩⟩
  · rintro ⟨hObj, hCW⟩
    refine ⟨hObj, (sphereTest_iff_nonemptyFiniteCWTest.{u, v, w} C).2 fun x y K _ _ _ _ _ a ↦
      hCW x y K a⟩

/-- Every continuous map from a finite Hausdorff classical CW complex into a mapping space of a
filtered topological category becomes freely nullhomotopic after enriched postcomposition. -/
theorem IsFiltered.nullhomotopic_of_finiteCW {C : TopologicalCategory.{u, v}}
    (h : C.IsFiltered) (x y : C) (K : Type w) [TopologicalSpace K] [T2Space K]
    [CWComplex (Set.univ : Set K)] [CWComplex.Finite (Set.univ : Set K)]
    (a : C(K, homSpace x y)) :
    ∃ (z : C) (g : homSpace y z) (b : homSpace x z),
      ((postcomposeHomSpace x g).comp a).Homotopic (ContinuousMap.const _ b) :=
  ((isFiltered_iff_finiteCWTest.{u, v, w} C).1 h).2 x y K a

end TopologicalCategory

end

end HigherToposTheory
