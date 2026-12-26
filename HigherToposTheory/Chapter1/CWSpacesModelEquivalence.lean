module

public import HigherToposTheory.Chapter1.ClassicalCWAttachments
public import HigherToposTheory.Chapter1.ClassicalCWSkeleta
public import HigherToposTheory.Chapter1.EnrichedExponentialComparison
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter1.MappingPathFactorization
public import HigherToposTheory.Chapter1.RealizationHausdorff
public import HigherToposTheory.Chapter1.RealizedCWComplexes
public import HigherToposTheory.Chapter1.RealizedOpenCells
public import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
public import HigherToposTheory.Chapter1.TopologicalEquivalences
public import HigherToposTheory.Chapter1.TopologicalHomotopyEquivalences
public import HigherToposTheory.Chapter1.TopologicalNerveQuasicategory
public import HigherToposTheory.Chapter4.MixedNerveInvariance

import all HigherToposTheory.Chapter1.ClassicalCWAttachments
import all HigherToposTheory.Chapter1.CompactlyGeneratedExponentials
import HigherToposTheory.Chapter1.GeometricEnrichedComparison
import HigherToposTheory.Chapter1.RealizedWhitehead
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Equivalence between the topological CW model and `N(Kan)`

This module completes the formalization of
[HTT Remark 1.2.16.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=70)
(April 9, 2017, printed p. 52): the topological nerve `cwSpaces = N(CW)` of the
topological category `cwTopologicalCategory` of CW complexes and continuous maps
(enriched via the compactly generated compact-open function spaces `cgFunctionSpace`)
is an ∞-category categorically equivalent to `spaces = N(Kan)`.

## Overview of the proof

1. **Classical CW complexes are categorical CW complexes** (`classicalCWComplex`):
   combining `ClassicalCWSkeleta` and `ClassicalCWAttachments`, every Hausdorff
   classical CW complex `X` carries a `TopCat.CWComplex (TopCat.of X)` structure.
2. **Whitehead's theorem for CW complexes** (`cwWhitehead`, `classicalCWWhitehead`,
   `cwSingularCounitHomotopyEquiv`):
   using `mappingPathEnd_hasLiftingProperty` together with relative homotopy lifting
   over the simplicial prism `Δ[1] ⊗ Δ[n]`, every weak homotopy equivalence between
   `TopCat.CWComplex`es is a continuous homotopy equivalence. In particular, for any
   classical CW complex `X`, the singular evaluation counit `|Sing X| ⟶ X` is a
   continuous homotopy equivalence.
3. **Simplicial realizations are classical CW complexes** (`realizationClassicalCW`,
   `realizationCWObj`):
   combining `RealizedOpenCells`, `RealizedSimplexBoundary`, `ClassicalCWAttachments`,
   and `RealizationHausdorff`, the geometric realization `|A|` of any simplicial set
   `A` admits a Hausdorff classical `CWComplex` structure whose `n`-cells are the
   nondegenerate `n`-simplices of `A`.
4. **Enriched comparison functors and categorical equivalences**:
   - `cwSingularToKan` maps `singularEnrichment cwTopologicalCategory` to `KanCat`
     via `cgSingular` on objects and `enrichedExpComparison cgSingular` on homs.
     Full faithfulness (`enrichedExpComparison_cgSingular_weakEquivalence`) follows
     from the adjoint isomorphism `isIso_enrichedExpComparison_adjoint`, homotopy
     invariance of `cgFunctionSpace` under the Whitehead homotopy equivalence
     `|Sing X| ≃ₕ X`, and `simplicialGeometricWeakEquivalences_pre_app`.
     Essential surjectivity follows from `realizationCWObj K.obj` and the unit
     weak equivalence `K ⟶ Sing |K|`.
   - `cwToSpaces : cwSpaces ⟶ spaces` is `SimplicialNerve.map cwSingularToKan`, and
     `SimplicialFunctor.isGeometricEquivalence_iff_simplicialNerve` yields
     `cwToSpaces_isCategoricalEquivalence`.
   - In the opposite direction, `kanToCW` and `kanToCWSingular` (via
     `cgGeometricRealization` and `enrichedExpComparison cgGeometricRealization`)
     induce a reverse categorical equivalence `spacesToCW : spaces ⟶ cwSpaces`
     (`spacesToCW_isCategoricalEquivalence`).

All declarations are scoped inside `HigherToposTheory.CWSpacesModelEquivalence`
with no global instances.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory CategoryTheory.Limits
  CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
  CategoryTheory.CartesianMonoidalCategory CategoryTheory.MorphismProperty
  HomotopicalAlgebra Opposite SSet Topology Metric Set Convexity
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial TopCat unitInterval Topology SSet.modelCategoryQuillen

universe u u₁ u₂ v

set_option autoImplicit false

namespace HigherToposTheory
namespace CWSpacesModelEquivalence

noncomputable section

/-! ### Section 1: Classical CW complexes as categorical `TopCat.CWComplex`es -/

section ClassicalToAbstract

variable (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]

private theorem classicalCWSkeleton_zero_eq_empty :
    classicalCWSkeleton X 0 = ∅ := by
  simpa [classicalCWSkeleton] using CWComplex.skeletonLT_zero_eq_empty (C := (Set.univ : Set X))

private def classicalCWSkeletonZeroIsInitial :
    IsInitial ((classicalCWSkeletonDiagram X).obj 0) := by
  have hempty : IsEmpty (classicalCWSkeleton X 0) :=
    ⟨fun x ↦ by
      have hx : x.val ∈ (∅ : Set X) := classicalCWSkeleton_zero_eq_empty X ▸ x.property
      exact hx⟩
  refine IsInitial.ofUniqueHom (fun Y ↦ TopCat.ofHom ⟨fun x ↦ (hempty.false x).elim,
    continuous_of_discreteTopology⟩) (fun Y f ↦ ?_)
  apply TopCat.ext
  intro x
  exact (hempty.false x).elim

/-- Every Hausdorff classical CW complex gives a categorical `TopCat.CWComplex`. -/
def classicalCWComplex : TopCat.CWComplex (TopCat.of X) where
  F := classicalCWSkeletonDiagram X
  isoBot := (classicalCWSkeletonZeroIsInitial X).uniqueUpToIso initialIsInitial
  isWellOrderContinuous := inferInstance
  incl := (classicalCWSkeletonCocone X).ι
  isColimit := classicalCWSkeletonIsColimit X
  fac := initialIsInitial.hom_ext _ _
  attachCells n _ := classicalCWAttachCells X n

theorem classicalCWComplex_filtration :
    (classicalCWComplex X).F = classicalCWSkeletonDiagram X := by
  rfl

end ClassicalToAbstract

/-! ### Section 2: Whitehead's theorem for CW complexes -/

section CWWhitehead

private theorem hasLiftingProperty_of_attachCells {α : Type*} {A B : α → TopCat.{u}}
    {g : ∀ a, A a ⟶ B a} {X₁ X₂ : TopCat.{u}} {f : X₁ ⟶ X₂}
    (c : HomotopicalAlgebra.AttachCells.{u} g f) {E Z : TopCat.{u}} (q : E ⟶ Z)
    (h : ∀ k : c.ι, HasLiftingProperty (g (c.π k)) q) : HasLiftingProperty f q := by
  let c' : HomotopicalAlgebra.AttachCells.{u} (fun k : c.ι ↦ g (c.π k)) f :=
    ⟨c.ι, id, c.cofan₁, c.cofan₂, c.isColimit₁, c.isColimit₂, c.m, c.hm, c.g₁, c.g₂, c.isPushout⟩
  let W : MorphismProperty TopCat.{u} := MorphismProperty.ofHoms fun _ : Unit ↦ q
  have hg : MorphismProperty.ofHoms (fun k : c.ι ↦ g (c.π k)) ≤ W.llp := by
    rintro _ _ _ ⟨k⟩ _ _ _ ⟨⟨⟩⟩
    exact h k
  exact MorphismProperty.pushouts_le_iff.2 (MorphismProperty.coproducts_le_iff.2 hg) _
    c'.pushouts_coproducts _ ⟨⟨⟩⟩

/-- Maps out of any `TopCat.CWComplex` lift against any map having the right lifting
property with respect to all disk boundary inclusions `∂𝔻 j ⟶ 𝔻 j`. -/
theorem hasLiftingProperty_of_cwComplex {K : TopCat.{u}} (c : TopCat.CWComplex K)
    {E Z : TopCat.{u}} (q : E ⟶ Z)
    (hq : ∀ j : ℕ, HasLiftingProperty (TopCat.diskBoundaryInclusion.{u} j) q) :
    HasLiftingProperty (initial.to K) q := by
  let W : MorphismProperty TopCat.{u} := MorphismProperty.ofHoms fun _ : Unit ↦ q
  have hW {A B : TopCat.{u}} (f : A ⟶ B) : W.llp f ↔ HasLiftingProperty f q := by
    refine ⟨fun h ↦ h _ ⟨⟨⟩⟩, ?_⟩
    rintro h _ _ _ ⟨⟨⟩⟩
    exact h
  have h : W.llp.TransfiniteCompositionOfShape ℕ (initial.to K) :=
    { c.toTransfiniteCompositionOfShape with
      map_mem j hj := (hW _).2 (hasLiftingProperty_of_attachCells (c.attachCells j hj) q
        fun _ ↦ hq j) }
  exact (hW _).1 (W.llp.transfiniteCompositionsOfShape_le _ _ h.mem)

private theorem mappingPathEnd_hasLiftingProperty_diskBoundary
    {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : IsWeakHomotopyEquivalence f.hom) (j : ℕ) :
    HasLiftingProperty (TopCat.diskBoundaryInclusion.{u} j) (mappingPathEnd f) := by
  have : HasLiftingProperty (toTop.map (SSet.boundary.{u} j).ι) (mappingPathEnd f) :=
    mappingPathEnd_hasLiftingProperty f hf (SSet.boundary.{u} j).ι
  exact HasLiftingProperty.of_arrow_iso_left (RealizedSimplex.boundaryArrowIso j) (mappingPathEnd f)

/-- A weak homotopy equivalence is surjective on continuous homotopy classes of maps
out of any categorical CW complex. -/
theorem cwHomotopic_postcomp_surjective {K X Y : TopCat.{u}} (c : TopCat.CWComplex K)
    (f : X ⟶ Y) (hf : IsWeakHomotopyEquivalence f.hom) (g : K ⟶ Y) :
    ∃ a : K ⟶ X, (f.hom.comp a.hom).Homotopic g.hom := by
  have : HasLiftingProperty (initial.to K) (mappingPathEnd f) :=
    hasLiftingProperty_of_cwComplex c (mappingPathEnd f)
      (mappingPathEnd_hasLiftingProperty_diskBoundary f hf)
  have sq : CommSq (initial.to _) (initial.to K) (mappingPathEnd f) g :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let l : K ⟶ mappingPathSpace f := sq.lift
  let e := mappingPathHomotopyEquiv f
  let r : mappingPathSpace f ⟶ X := TopCat.ofHom e.invFun
  refine ⟨l ≫ r, ?_⟩
  have hright : ((mappingPathIncl f).hom.comp e.invFun).Homotopic
      (ContinuousMap.id (mappingPathSpace f)) := by
    rw [← mappingPathHomotopyEquiv_toFun f]
    exact e.right_inv
  have h1 : (f.hom.comp (l ≫ r).hom).Homotopic
      ((mappingPathEnd f).hom.comp l.hom) := by
    have heq : f.hom.comp (l ≫ r).hom =
        (mappingPathEnd f).hom.comp (((mappingPathIncl f).hom.comp e.invFun).comp l.hom) := by
      ext x
      change f (e.invFun (l x)) = mappingPathEnd f (mappingPathIncl f (e.invFun (l x)))
      exact (ConcreteCategory.congr_hom (mappingPathIncl_end f) (e.invFun (l x))).symm
    rw [heq]
    have h2 : (((mappingPathIncl f).hom.comp e.invFun).comp l.hom).Homotopic l.hom := by
      simpa [ContinuousMap.id_comp] using hright.comp (ContinuousMap.Homotopic.refl l.hom)
    exact (ContinuousMap.Homotopic.refl (mappingPathEnd f).hom).comp h2
  have h3 : (mappingPathEnd f).hom.comp l.hom = g.hom := congrArg TopCat.Hom.hom sq.fac_right
  exact h3 ▸ h1

/-! #### Relative homotopy lifting for `mappingPathEnd` -/

private abbrev MappingPathHomotopyData {X Y : TopCat.{u}} (f : X ⟶ Y) : Type u :=
  { t : C(I, Y) × (mappingPathSpace f × mappingPathSpace f) //
    t.1 0 = mappingPathEnd f t.2.1 ∧ t.1 1 = mappingPathEnd f t.2.2 }

private abbrev mappingPathHomotopyTarget {X Y : TopCat.{u}} (f : X ⟶ Y) : TopCat.{u} :=
  TopCat.of (MappingPathHomotopyData f)

private def mappingPathHomotopyProj {X Y : TopCat.{u}} (f : X ⟶ Y) :
    TopCat.of C(I, mappingPathSpace f) ⟶ mappingPathHomotopyTarget f :=
  TopCat.ofHom
    ⟨fun γ ↦ ⟨((mappingPathEnd f).hom.comp γ, (γ 0, γ 1)), ⟨rfl, rfl⟩⟩,
      (((ContinuousMap.continuous_postcomp (mappingPathEnd f).hom).prodMk
        ((continuous_eval_const (0 : I)).prodMk (continuous_eval_const (1 : I)))).subtype_mk _)⟩

private def prismBoundarySubcomplex (j : ℕ) :
    ((Δ[1] : SSet.{u}) ⊗ (Δ[j] : SSet.{u})).Subcomplex :=
  Subcomplex.range (RealizedPrism.face (Δ[j] : SSet.{u}) false) ⊔
  Subcomplex.range (RealizedPrism.face (Δ[j] : SSet.{u}) true) ⊔
  Subcomplex.range ((Δ[1] : SSet.{u}) ◁ (SSet.boundary.{u} j).ι)

private theorem prismFace_app_eq (T : SSet.{u}) (right : Bool) (m : SimplexCategoryᵒᵖ)
    (x : T.obj m) :
    ((RealizedPrism.face T right).app m x : (Δ[1] : SSet.{u}).obj m × T.obj m) =
      (RealizedPrism.endpointSimplex right m, x) :=
  RealizedPrism.face_app (T := T) right m x

private theorem mem_prismBoundarySubcomplex_iff (j : ℕ) (m : SimplexCategoryᵒᵖ)
    (p : (Δ[1] : SSet.{u}).obj m × (Δ[j] : SSet.{u}).obj m) :
    (p : ((Δ[1] : SSet.{u}) ⊗ (Δ[j] : SSet.{u})).obj m) ∈
      (prismBoundarySubcomplex.{u} j).obj m ↔
      p.1 = RealizedPrism.endpointSimplex false m ∨
      p.1 = RealizedPrism.endpointSimplex true m ∨
      p.2 ∈ (SSet.boundary.{u} j).obj m := by
  change (p ∈ (Subcomplex.range (RealizedPrism.face (Δ[j] : SSet.{u}) false)).obj m ∨
      p ∈ (Subcomplex.range (RealizedPrism.face (Δ[j] : SSet.{u}) true)).obj m) ∨
      p ∈ (Subcomplex.range ((Δ[1] : SSet.{u}) ◁ (SSet.boundary.{u} j).ι)).obj m ↔ _
  constructor
  · rintro ((⟨x, hx⟩ | ⟨x, hx⟩) | ⟨⟨u, v⟩, h⟩)
    · left
      have hx' : ((RealizedPrism.face (Δ[j] : SSet.{u}) false).app m x :
          (Δ[1] : SSet.{u}).obj m × (Δ[j] : SSet.{u}).obj m) = p := hx
      rw [prismFace_app_eq] at hx'
      exact (congrArg Prod.fst hx').symm
    · right; left
      have hx' : ((RealizedPrism.face (Δ[j] : SSet.{u}) true).app m x :
          (Δ[1] : SSet.{u}).obj m × (Δ[j] : SSet.{u}).obj m) = p := hx
      rw [prismFace_app_eq] at hx'
      exact (congrArg Prod.fst hx').symm
    · right; right
      have hv : v.val = p.2 := congrArg Prod.snd h
      exact hv ▸ v.property
  · rintro (h0 | h1 | hb)
    · left; left
      refine ⟨p.2, ?_⟩
      show ((RealizedPrism.face (Δ[j] : SSet.{u}) false).app m p.2 :
        (Δ[1] : SSet.{u}).obj m × (Δ[j] : SSet.{u}).obj m) = p
      rw [prismFace_app_eq]
      exact Prod.ext h0.symm rfl
    · left; right
      refine ⟨p.2, ?_⟩
      show ((RealizedPrism.face (Δ[j] : SSet.{u}) true).app m p.2 :
        (Δ[1] : SSet.{u}).obj m × (Δ[j] : SSet.{u}).obj m) = p
      rw [prismFace_app_eq]
      exact Prod.ext h1.symm rfl
    · right
      exact ⟨(p.1, ⟨p.2, hb⟩), rfl⟩

private theorem endpointSimplex_naturality (right : Bool) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    (Δ[1] : SSet.{u}).map θ (RealizedPrism.endpointSimplex right m) =
      RealizedPrism.endpointSimplex right n := by
  apply stdSimplex.objEquiv.injective
  ext i
  rfl

private def prismBoundaryDesc (j : ℕ) {Z : SSet.{u}}
    (a₀ a₁ : (Δ[j] : SSet.{u}) ⟶ Z)
    (side : (Δ[1] : SSet.{u}) ⊗ (SSet.boundary.{u} j : SSet.{u}) ⟶ Z)
    (h0 : RealizedPrism.face (SSet.boundary.{u} j : SSet.{u}) false ≫ side =
      (SSet.boundary.{u} j).ι ≫ a₀)
    (h1 : RealizedPrism.face (SSet.boundary.{u} j : SSet.{u}) true ≫ side =
      (SSet.boundary.{u} j).ι ≫ a₁) :
    (prismBoundarySubcomplex.{u} j : SSet.{u}) ⟶ Z := by
  classical
  let A : SSet.{u} := (SSet.boundary.{u} j : SSet.{u})
  let B : SSet.{u} := (Δ[j] : SSet.{u})
  let S := prismBoundarySubcomplex.{u} j
  let gFun : ∀ (m : SimplexCategoryᵒᵖ), (S : SSet.{u}).obj m → Z.obj m :=
    fun m s ↦
      let p : (Δ[1] : SSet.{u}).obj m × B.obj m := s.val
      if h0' : p.1 = RealizedPrism.endpointSimplex false m then
        a₀.app m p.2
      else if h1' : p.1 = RealizedPrism.endpointSimplex true m then
        a₁.app m p.2
      else
        side.app m (p.1, ⟨p.2,
          ((mem_prismBoundarySubcomplex_iff j m p).1 s.property).resolve_left h0' |>.resolve_left h1'⟩)
  have hg_face0 (m : SimplexCategoryᵒᵖ) (s : (S : SSet.{u}).obj m)
      (hp : (s.val : (Δ[1] : SSet.{u}).obj m × B.obj m).1 = RealizedPrism.endpointSimplex false m) :
      gFun m s = a₀.app m (s.val : (Δ[1] : SSet.{u}).obj m × B.obj m).2 :=
    dite_eq_left hp
  have hg_face1 (m : SimplexCategoryᵒᵖ) (s : (S : SSet.{u}).obj m)
      (hp : (s.val : (Δ[1] : SSet.{u}).obj m × B.obj m).1 = RealizedPrism.endpointSimplex true m) :
      gFun m s = a₁.app m (s.val : (Δ[1] : SSet.{u}).obj m × B.obj m).2 := by
    have hne : (s.val : (Δ[1] : SSet.{u}).obj m × B.obj m).1 ≠ RealizedPrism.endpointSimplex false m :=
      hp ▸ (RealizedPrism.endpointSimplex_ne m).symm
    exact (dite_eq_right hne).trans (dite_eq_left hp)
  have hg_side (m : SimplexCategoryᵒᵖ) (u : (Δ[1] : SSet.{u}).obj m) (v : A.obj m)
      (hmem : ((u, v.val) : ((Δ[1] : SSet.{u}) ⊗ B).obj m) ∈ S.obj m) :
      gFun m ⟨(u, v.val), hmem⟩ = side.app m ((u, v) : ((Δ[1] : SSet.{u}) ⊗ A).obj m) := by
    dsimp only [gFun]
    split_ifs with hp0 hp1
    · subst hp0
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app h0 m) v
      have hf := prismFace_app_eq A false m v
      change side.app m ((RealizedPrism.face A false).app m v) = a₀.app m v.val at h
      rw [show ((RealizedPrism.face A false).app m v : (Δ[1] : SSet.{u}).obj m × A.obj m) =
        (RealizedPrism.endpointSimplex false m, v) from hf] at h
      exact h.symm
    · subst hp1
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app h1 m) v
      have hf := prismFace_app_eq A true m v
      change side.app m ((RealizedPrism.face A true).app m v) = a₁.app m v.val at h
      rw [show ((RealizedPrism.face A true).app m v : (Δ[1] : SSet.{u}).obj m × A.obj m) =
        (RealizedPrism.endpointSimplex true m, v) from hf] at h
      exact h.symm
    · rfl
  exact
    { app := fun m ↦ ↾gFun m
      naturality := fun {m n} θ ↦ by
        apply ConcreteCategory.hom_ext
        intro s
        let p : (Δ[1] : SSet.{u}).obj m × B.obj m := s.val
        let s' : (S : SSet.{u}).obj n := (S : SSet.{u}).map θ s
        change gFun n s' = Z.map θ (gFun m s)
        rcases (mem_prismBoundarySubcomplex_iff j m p).1 s.property with hp0 | hp1 | hb
        · have hp0' : (s'.val : (Δ[1] : SSet.{u}).obj n × B.obj n).1 =
              RealizedPrism.endpointSimplex false n := by
            change (Δ[1] : SSet.{u}).map θ p.1 = _
            rw [hp0, endpointSimplex_naturality]
          rw [hg_face0 n s' hp0', hg_face0 m s hp0]
          exact ConcreteCategory.congr_hom (a₀.naturality θ) p.2
        · have hp1' : (s'.val : (Δ[1] : SSet.{u}).obj n × B.obj n).1 =
              RealizedPrism.endpointSimplex true n := by
            change (Δ[1] : SSet.{u}).map θ p.1 = _
            rw [hp1, endpointSimplex_naturality]
          rw [hg_face1 n s' hp1', hg_face1 m s hp1]
          exact ConcreteCategory.congr_hom (a₁.naturality θ) p.2
        · let v : A.obj m := ⟨p.2, hb⟩
          let pair : ((Δ[1] : SSet.{u}) ⊗ A).obj m := (p.1, v)
          have hgs : gFun m s = side.app m pair := hg_side m p.1 v s.property
          have hgs' : gFun n s' = side.app n (((Δ[1] : SSet.{u}) ⊗ A).map θ pair) :=
            hg_side n ((Δ[1] : SSet.{u}).map θ p.1) (A.map θ v) s'.property
          rw [hgs', hgs]
          exact ConcreteCategory.congr_hom (side.naturality θ) pair }

private theorem prismBoundaryDesc_face0 (j : ℕ) {Z : SSet.{u}}
    (a₀ a₁ : (Δ[j] : SSet.{u}) ⟶ Z)
    (side : (Δ[1] : SSet.{u}) ⊗ (SSet.boundary.{u} j : SSet.{u}) ⟶ Z)
    (h0 : RealizedPrism.face (SSet.boundary.{u} j : SSet.{u}) false ≫ side =
      (SSet.boundary.{u} j).ι ≫ a₀)
    (h1 : RealizedPrism.face (SSet.boundary.{u} j : SSet.{u}) true ≫ side =
      (SSet.boundary.{u} j).ι ≫ a₁) :
    (Subcomplex.lift (RealizedPrism.face (Δ[j] : SSet.{u}) false)
        (le_sup_left.trans le_sup_left) :
        (Δ[j] : SSet.{u}) ⟶ (prismBoundarySubcomplex.{u} j : SSet.{u})) ≫
      prismBoundaryDesc j a₀ a₁ side h0 h1 = a₀ := by
  classical
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  have hf := prismFace_app_eq (Δ[j] : SSet.{u}) false m x
  change (if h0' : (((RealizedPrism.face (Δ[j] : SSet.{u}) false).app m x :
      (Δ[1] : SSet.{u}).obj m × (Δ[j] : SSet.{u}).obj m)).1 = RealizedPrism.endpointSimplex false m
    then a₀.app m (((RealizedPrism.face (Δ[j] : SSet.{u}) false).app m x :
      (Δ[1] : SSet.{u}).obj m × (Δ[j] : SSet.{u}).obj m)).2 else _) = a₀.app m x
  rw [dite_eq_left (congrArg Prod.fst hf)]
  exact congrArg (a₀.app m) (congrArg Prod.snd hf)

private theorem prismBoundaryDesc_face1 (j : ℕ) {Z : SSet.{u}}
    (a₀ a₁ : (Δ[j] : SSet.{u}) ⟶ Z)
    (side : (Δ[1] : SSet.{u}) ⊗ (SSet.boundary.{u} j : SSet.{u}) ⟶ Z)
    (h0 : RealizedPrism.face (SSet.boundary.{u} j : SSet.{u}) false ≫ side =
      (SSet.boundary.{u} j).ι ≫ a₀)
    (h1 : RealizedPrism.face (SSet.boundary.{u} j : SSet.{u}) true ≫ side =
      (SSet.boundary.{u} j).ι ≫ a₁) :
    (Subcomplex.lift (RealizedPrism.face (Δ[j] : SSet.{u}) true)
        (le_sup_right.trans le_sup_left) :
        (Δ[j] : SSet.{u}) ⟶ (prismBoundarySubcomplex.{u} j : SSet.{u})) ≫
      prismBoundaryDesc j a₀ a₁ side h0 h1 = a₁ := by
  classical
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  have hf := prismFace_app_eq (Δ[j] : SSet.{u}) true m x
  have hne : (((RealizedPrism.face (Δ[j] : SSet.{u}) true).app m x :
      (Δ[1] : SSet.{u}).obj m × (Δ[j] : SSet.{u}).obj m)).1 ≠
      RealizedPrism.endpointSimplex false m := by
    rw [congrArg Prod.fst hf]
    exact (RealizedPrism.endpointSimplex_ne m).symm
  change (if h0' : (((RealizedPrism.face (Δ[j] : SSet.{u}) true).app m x :
      (Δ[1] : SSet.{u}).obj m × (Δ[j] : SSet.{u}).obj m)).1 = RealizedPrism.endpointSimplex false m
    then _ else if h1' : (((RealizedPrism.face (Δ[j] : SSet.{u}) true).app m x :
      (Δ[1] : SSet.{u}).obj m × (Δ[j] : SSet.{u}).obj m)).1 = RealizedPrism.endpointSimplex true m
    then a₁.app m (((RealizedPrism.face (Δ[j] : SSet.{u}) true).app m x :
      (Δ[1] : SSet.{u}).obj m × (Δ[j] : SSet.{u}).obj m)).2 else _) = a₁.app m x
  rw [dite_eq_right hne, dite_eq_left (congrArg Prod.fst hf)]
  exact congrArg (a₁.app m) (congrArg Prod.snd hf)

private theorem prismBoundaryDesc_side (j : ℕ) {Z : SSet.{u}}
    (a₀ a₁ : (Δ[j] : SSet.{u}) ⟶ Z)
    (side : (Δ[1] : SSet.{u}) ⊗ (SSet.boundary.{u} j : SSet.{u}) ⟶ Z)
    (h0 : RealizedPrism.face (SSet.boundary.{u} j : SSet.{u}) false ≫ side =
      (SSet.boundary.{u} j).ι ≫ a₀)
    (h1 : RealizedPrism.face (SSet.boundary.{u} j : SSet.{u}) true ≫ side =
      (SSet.boundary.{u} j).ι ≫ a₁) :
    (Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ (SSet.boundary.{u} j).ι) le_sup_right :
        (Δ[1] : SSet.{u}) ⊗ (SSet.boundary.{u} j : SSet.{u}) ⟶
          (prismBoundarySubcomplex.{u} j : SSet.{u})) ≫
      prismBoundaryDesc j a₀ a₁ side h0 h1 = side := by
  classical
  let A : SSet.{u} := (SSet.boundary.{u} j : SSet.{u})
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro p
  let p' : (Δ[1] : SSet.{u}).obj m × A.obj m := p
  change (if hp0 : p'.1 = RealizedPrism.endpointSimplex false m then a₀.app m p'.2.val
    else if hp1 : p'.1 = RealizedPrism.endpointSimplex true m then a₁.app m p'.2.val
    else side.app m (p'.1, p'.2)) = side.app m p'
  split_ifs with hp0 hp1
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app h0 m) p'.2
    have hf := prismFace_app_eq A false m p'.2
    change side.app m ((RealizedPrism.face A false).app m p'.2) = a₀.app m p'.2.val at h
    rw [show ((RealizedPrism.face A false).app m p'.2 : (Δ[1] : SSet.{u}).obj m × A.obj m) =
      (RealizedPrism.endpointSimplex false m, p'.2) from hf] at h
    rw [← h]
    exact congrArg (side.app m) (Prod.ext hp0.symm rfl)
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app h1 m) p'.2
    have hf := prismFace_app_eq A true m p'.2
    change side.app m ((RealizedPrism.face A true).app m p'.2) = a₁.app m p'.2.val at h
    rw [show ((RealizedPrism.face A true).app m p'.2 : (Δ[1] : SSet.{u}).obj m × A.obj m) =
      (RealizedPrism.endpointSimplex true m, p'.2) from hf] at h
    rw [← h]
    exact congrArg (side.app m) (Prod.ext hp1.symm rfl)
  · rfl

private theorem prismBoundary_hom_ext (j : ℕ) {Z : SSet.{u}}
    {u v : (prismBoundarySubcomplex.{u} j : SSet.{u}) ⟶ Z}
    (h0 : (Subcomplex.lift (RealizedPrism.face (Δ[j] : SSet.{u}) false)
        (le_sup_left.trans le_sup_left) :
        (Δ[j] : SSet.{u}) ⟶ (prismBoundarySubcomplex.{u} j : SSet.{u})) ≫ u =
      (Subcomplex.lift (RealizedPrism.face (Δ[j] : SSet.{u}) false)
        (le_sup_left.trans le_sup_left) :
        (Δ[j] : SSet.{u}) ⟶ (prismBoundarySubcomplex.{u} j : SSet.{u})) ≫ v)
    (h1 : (Subcomplex.lift (RealizedPrism.face (Δ[j] : SSet.{u}) true)
        (le_sup_right.trans le_sup_left) :
        (Δ[j] : SSet.{u}) ⟶ (prismBoundarySubcomplex.{u} j : SSet.{u})) ≫ u =
      (Subcomplex.lift (RealizedPrism.face (Δ[j] : SSet.{u}) true)
        (le_sup_right.trans le_sup_left) :
        (Δ[j] : SSet.{u}) ⟶ (prismBoundarySubcomplex.{u} j : SSet.{u})) ≫ v)
    (hs : (Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ (SSet.boundary.{u} j).ι) le_sup_right :
        (Δ[1] : SSet.{u}) ⊗ (SSet.boundary.{u} j : SSet.{u}) ⟶
          (prismBoundarySubcomplex.{u} j : SSet.{u})) ≫ u =
      (Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ (SSet.boundary.{u} j).ι) le_sup_right :
        (Δ[1] : SSet.{u}) ⊗ (SSet.boundary.{u} j : SSet.{u}) ⟶
          (prismBoundarySubcomplex.{u} j : SSet.{u})) ≫ v) :
    u = v := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro s
  let p : (Δ[1] : SSet.{u}).obj m × (Δ[j] : SSet.{u}).obj m := s.val
  rcases (mem_prismBoundarySubcomplex_iff j m p).1 s.property with hp0 | hp1 | hb
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app h0 m) p.2
    let f0 : (Δ[j] : SSet.{u}) ⟶ (prismBoundarySubcomplex.{u} j : SSet.{u}) :=
      Subcomplex.lift (RealizedPrism.face (Δ[j] : SSet.{u}) false)
        (le_sup_left.trans le_sup_left)
    have hs_eq : f0.app m p.2 = s := by
      apply Subtype.ext
      show ((RealizedPrism.face (Δ[j] : SSet.{u}) false).app m p.2 :
        (Δ[1] : SSet.{u}).obj m × (Δ[j] : SSet.{u}).obj m) = p
      rw [prismFace_app_eq]
      exact Prod.ext hp0.symm rfl
    change u.app m (f0.app m p.2) = v.app m (f0.app m p.2) at h
    rwa [hs_eq] at h
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app h1 m) p.2
    let f1 : (Δ[j] : SSet.{u}) ⟶ (prismBoundarySubcomplex.{u} j : SSet.{u}) :=
      Subcomplex.lift (RealizedPrism.face (Δ[j] : SSet.{u}) true)
        (le_sup_right.trans le_sup_left)
    have hs_eq : f1.app m p.2 = s := by
      apply Subtype.ext
      show ((RealizedPrism.face (Δ[j] : SSet.{u}) true).app m p.2 :
        (Δ[1] : SSet.{u}).obj m × (Δ[j] : SSet.{u}).obj m) = p
      rw [prismFace_app_eq]
      exact Prod.ext hp1.symm rfl
    change u.app m (f1.app m p.2) = v.app m (f1.app m p.2) at h
    rwa [hs_eq] at h
  · let pair : ((Δ[1] : SSet.{u}) ⊗ (SSet.boundary.{u} j : SSet.{u})).obj m := (p.1, ⟨p.2, hb⟩)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hs m) pair
    let fs : (Δ[1] : SSet.{u}) ⊗ (SSet.boundary.{u} j : SSet.{u}) ⟶
        (prismBoundarySubcomplex.{u} j : SSet.{u}) :=
      Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ (SSet.boundary.{u} j).ι) le_sup_right
    have hs_eq : fs.app m pair = s := Subtype.ext rfl
    change u.app m (fs.app m pair) = v.app m (fs.app m pair) at h
    rwa [hs_eq] at h

private theorem mappingPathHomotopyProj_hasLiftingProperty_realizedBoundary
    {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : IsWeakHomotopyEquivalence f.hom) (j : ℕ) :
    HasLiftingProperty (toTop.map (SSet.boundary.{u} j).ι) (mappingPathHomotopyProj f) := by
  constructor
  intro top bot sq
  let A : SSet.{u} := (SSet.boundary.{u} j : SSet.{u})
  let B : SSet.{u} := (Δ[j] : SSet.{u})
  let ι : A ⟶ B := (SSet.boundary.{u} j).ι
  let E : TopCat.{u} := mappingPathSpace f
  let q : E ⟶ Y := mappingPathEnd f
  have hbotVal : Continuous (fun x : |B| ↦ (bot x).val) :=
    continuous_subtype_val.comp (show Continuous (bot : |B| → MappingPathHomotopyData f) from
      bot.hom.continuous)
  let a' : |B| ⟶ E := TopCat.ofHom ⟨fun x ↦ (bot x).val.2.1, hbotVal.snd.fst⟩
  let b' : |B| ⟶ E := TopCat.ofHom ⟨fun x ↦ (bot x).val.2.2, hbotVal.snd.snd⟩
  let H : C(I × |B|, Y) :=
    ⟨fun p ↦ (bot p.2).val.1 p.1,
      (hbotVal.fst.comp continuous_snd).eval continuous_fst⟩
  let side : C(I × |A|, E) :=
    ⟨fun p ↦ top p.2 p.1,
      (top.hom.continuous.comp continuous_snd).eval continuous_fst⟩
  have hsq (z : |A|) :
      ((q.hom.comp (top z), (top z 0, top z 1)) : C(I, Y) × (E × E)) =
        (bot (toTop.map ι z)).val := by
    have h := ConcreteCategory.congr_hom sq.w z
    exact congrArg Subtype.val h
  have hside0 (z : |A|) : side (0, z) = a' (toTop.map ι z) :=
    congrArg (fun p : C(I, Y) × (E × E) ↦ p.2.1) (hsq z)
  have hside1 (z : |A|) : side (1, z) = b' (toTop.map ι z) :=
    congrArg (fun p : C(I, Y) × (E × E) ↦ p.2.2) (hsq z)
  have hsideq (t : I) (z : |A|) : q (side (t, z)) = H (t, toTop.map ι z) :=
    congrArg (fun p : C(I, Y) × (E × E) ↦ p.1 t) (hsq z)
  let a'_s : B ⟶ TopCat.toSSet.obj E := sSetTopAdj.homEquiv B E a'
  let b'_s : B ⟶ TopCat.toSSet.obj E := sSetTopAdj.homEquiv B E b'
  let sidePrism : |(Δ[1] : SSet.{u}) ⊗ A| ⟶ E := TopCat.ofHom (side.comp (RealizedPrism.homeo A))
  let side_s : (Δ[1] : SSet.{u}) ⊗ A ⟶ TopCat.toSSet.obj E := sSetTopAdj.homEquiv _ E sidePrism
  let hPrism : |(Δ[1] : SSet.{u}) ⊗ B| ⟶ Y := TopCat.ofHom (H.comp (RealizedPrism.homeo B))
  let h_s : (Δ[1] : SSet.{u}) ⊗ B ⟶ TopCat.toSSet.obj Y := sSetTopAdj.homEquiv _ Y hPrism
  have hside_face0 : RealizedPrism.face A false ≫ side_s = ι ≫ a'_s := by
    rw [← sSetTopAdj.homEquiv_naturality_left, ← sSetTopAdj.homEquiv_naturality_left]
    apply congrArg (sSetTopAdj.homEquiv A E)
    apply TopCat.ext
    intro z
    change side (RealizedPrism.homeo A (toTop.map (RealizedPrism.face A false) z)) =
      a' (toTop.map ι z)
    rw [RealizedPrism.homeo_face]
    exact hside0 z
  have hside_face1 : RealizedPrism.face A true ≫ side_s = ι ≫ b'_s := by
    rw [← sSetTopAdj.homEquiv_naturality_left, ← sSetTopAdj.homEquiv_naturality_left]
    apply congrArg (sSetTopAdj.homEquiv A E)
    apply TopCat.ext
    intro z
    change side (RealizedPrism.homeo A (toTop.map (RealizedPrism.face A true) z)) =
      b' (toTop.map ι z)
    rw [RealizedPrism.homeo_face]
    exact hside1 z
  let S := prismBoundarySubcomplex.{u} j
  let g_s : (S : SSet.{u}) ⟶ TopCat.toSSet.obj E :=
    prismBoundaryDesc j a'_s b'_s side_s hside_face0 hside_face1
  have ha'_q : a'_s ≫ TopCat.toSSet.map q = RealizedPrism.face B false ≫ h_s := by
    rw [← sSetTopAdj.homEquiv_naturality_right, ← sSetTopAdj.homEquiv_naturality_left]
    apply congrArg (sSetTopAdj.homEquiv B Y)
    apply TopCat.ext
    intro x
    change q (a' x) = H (RealizedPrism.homeo B (toTop.map (RealizedPrism.face B false) x))
    rw [RealizedPrism.homeo_face]
    exact (bot x).property.1.symm
  have hb'_q : b'_s ≫ TopCat.toSSet.map q = RealizedPrism.face B true ≫ h_s := by
    rw [← sSetTopAdj.homEquiv_naturality_right, ← sSetTopAdj.homEquiv_naturality_left]
    apply congrArg (sSetTopAdj.homEquiv B Y)
    apply TopCat.ext
    intro x
    change q (b' x) = H (RealizedPrism.homeo B (toTop.map (RealizedPrism.face B true) x))
    rw [RealizedPrism.homeo_face]
    exact (bot x).property.2.symm
  have hside_q : side_s ≫ TopCat.toSSet.map q = ((Δ[1] : SSet.{u}) ◁ ι) ≫ h_s := by
    rw [← sSetTopAdj.homEquiv_naturality_right, ← sSetTopAdj.homEquiv_naturality_left]
    apply congrArg (sSetTopAdj.homEquiv ((Δ[1] : SSet.{u}) ⊗ A) Y)
    apply TopCat.ext
    intro t
    change q (side (RealizedPrism.homeo A t)) =
      H (RealizedPrism.homeo B (toTop.map (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ι) t))
    rw [RealizedPrism.homeo_naturality]
    exact hsideq _ _
  have hcomm_s : g_s ≫ TopCat.toSSet.map q = S.ι ≫ h_s := by
    apply prismBoundary_hom_ext j
    · dsimp only [S, g_s]
      rw [← Category.assoc, prismBoundaryDesc_face0, ha'_q, ← Category.assoc]
      rfl
    · dsimp only [S, g_s]
      rw [← Category.assoc, prismBoundaryDesc_face1, hb'_q, ← Category.assoc]
      rfl
    · dsimp only [S, g_s]
      rw [← Category.assoc, prismBoundaryDesc_side, hside_q, ← Category.assoc]
      rfl
  let g_top : |(S : SSet.{u})| ⟶ E := (sSetTopAdj.homEquiv (S : SSet.{u}) E).symm g_s
  have hcomm_top : g_top ≫ q = toTop.map S.ι ≫ hPrism := by
    apply (sSetTopAdj.homEquiv (S : SSet.{u}) Y).injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
      Equiv.apply_symm_apply]
    exact hcomm_s
  have : HasLiftingProperty (toTop.map S.ι) q := mappingPathEnd_hasLiftingProperty f hf S.ι
  have sqPrism : CommSq g_top (toTop.map S.ι) q hPrism := ⟨hcomm_top⟩
  let L_prism : |(Δ[1] : SSet.{u}) ⊗ B| ⟶ E := sqPrism.lift
  let L_cont : C(I × |B|, E) := L_prism.hom.comp ((RealizedPrism.homeo B).symm : C(I × |B|, _))
  let liftMap : |B| ⟶ TopCat.of C(I, E) :=
    TopCat.ofHom (ContinuousMap.curry ⟨fun p : |B| × I ↦ L_cont (p.2, p.1),
      L_cont.continuous.comp (continuous_snd.prodMk continuous_fst)⟩)
  have hL_face0 : toTop.map (RealizedPrism.face B false) ≫ L_prism = a' := by
    let fac : B ⟶ (S : SSet.{u}) :=
      Subcomplex.lift (RealizedPrism.face B false) (le_sup_left.trans le_sup_left)
    have hfac : fac ≫ S.ι = RealizedPrism.face B false := rfl
    rw [← hfac, Functor.map_comp, Category.assoc, sqPrism.fac_left]
    apply (sSetTopAdj.homEquiv B E).injective
    rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
    exact prismBoundaryDesc_face0 j a'_s b'_s side_s hside_face0 hside_face1
  have hL_face1 : toTop.map (RealizedPrism.face B true) ≫ L_prism = b' := by
    let fac : B ⟶ (S : SSet.{u}) :=
      Subcomplex.lift (RealizedPrism.face B true) (le_sup_right.trans le_sup_left)
    have hfac : fac ≫ S.ι = RealizedPrism.face B true := rfl
    rw [← hfac, Functor.map_comp, Category.assoc, sqPrism.fac_left]
    apply (sSetTopAdj.homEquiv B E).injective
    rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
    exact prismBoundaryDesc_face1 j a'_s b'_s side_s hside_face0 hside_face1
  have hL_side : toTop.map ((Δ[1] : SSet.{u}) ◁ ι) ≫ L_prism = sidePrism := by
    let fac : (Δ[1] : SSet.{u}) ⊗ A ⟶ (S : SSet.{u}) :=
      Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ ι) le_sup_right
    have hfac : fac ≫ S.ι = (Δ[1] : SSet.{u}) ◁ ι := rfl
    rw [← hfac, Functor.map_comp, Category.assoc, sqPrism.fac_left]
    apply (sSetTopAdj.homEquiv ((Δ[1] : SSet.{u}) ⊗ A) E).injective
    rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
    exact prismBoundaryDesc_side j a'_s b'_s side_s hside_face0 hside_face1
  refine ⟨⟨liftMap, ?_, ?_⟩⟩
  · apply TopCat.ext
    intro z
    apply ContinuousMap.ext
    intro t
    change L_prism ((RealizedPrism.homeo B).symm (t, toTop.map ι z)) = top z t
    let w := (RealizedPrism.homeo A).symm (t, z)
    have hw : (RealizedPrism.homeo B).symm (t, toTop.map ι z) =
        toTop.map ((Δ[1] : SSet.{u}) ◁ ι) w := by
      apply (RealizedPrism.homeo B).injective
      rw [Homeomorph.apply_symm_apply]
      change (t, toTop.map ι z) =
        RealizedPrism.homeo B (toTop.map (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ι) w)
      rw [RealizedPrism.homeo_naturality]
      simp [w]
    rw [hw]
    have h := ConcreteCategory.congr_hom hL_side w
    change L_prism (toTop.map ((Δ[1] : SSet.{u}) ◁ ι) w) = side (RealizedPrism.homeo A w) at h
    rw [h]
    simp [w, side]
  · apply TopCat.ext
    intro x
    apply Subtype.ext
    refine Prod.ext (ContinuousMap.ext fun t ↦ ?_) (Prod.ext ?_ ?_)
    · change q (L_prism ((RealizedPrism.homeo B).symm (t, x))) = (bot x).val.1 t
      have h := ConcreteCategory.congr_hom sqPrism.fac_right ((RealizedPrism.homeo B).symm (t, x))
      change q (L_prism ((RealizedPrism.homeo B).symm (t, x))) =
        H (RealizedPrism.homeo B ((RealizedPrism.homeo B).symm (t, x))) at h
      rw [h, Homeomorph.apply_symm_apply]
      rfl
    · change L_prism ((RealizedPrism.homeo B).symm (0, x)) = a' x
      have h0 : (RealizedPrism.homeo B).symm (0, x) = toTop.map (RealizedPrism.face B false) x := by
        apply (RealizedPrism.homeo B).injective
        rw [Homeomorph.apply_symm_apply, RealizedPrism.homeo_face]
        rfl
      rw [h0]
      exact ConcreteCategory.congr_hom hL_face0 x
    · change L_prism ((RealizedPrism.homeo B).symm (1, x)) = b' x
      have h1 : (RealizedPrism.homeo B).symm (1, x) = toTop.map (RealizedPrism.face B true) x := by
        apply (RealizedPrism.homeo B).injective
        rw [Homeomorph.apply_symm_apply, RealizedPrism.homeo_face]
        rfl
      rw [h1]
      exact ConcreteCategory.congr_hom hL_face1 x

private theorem mappingPathHomotopyProj_hasLiftingProperty_diskBoundary
    {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : IsWeakHomotopyEquivalence f.hom) (j : ℕ) :
    HasLiftingProperty (TopCat.diskBoundaryInclusion.{u} j) (mappingPathHomotopyProj f) := by
  have := mappingPathHomotopyProj_hasLiftingProperty_realizedBoundary f hf j
  exact HasLiftingProperty.of_arrow_iso_left (RealizedSimplex.boundaryArrowIso j)
    (mappingPathHomotopyProj f)

/-- Postcomposition with a weak homotopy equivalence is injective on continuous
homotopy classes of maps out of any categorical CW complex. -/
theorem cwHomotopic_postcomp_injective {K X Y : TopCat.{u}} (c : TopCat.CWComplex K)
    (f : X ⟶ Y) (hf : IsWeakHomotopyEquivalence f.hom) (a b : K ⟶ X)
    (h : (f.hom.comp a.hom).Homotopic (f.hom.comp b.hom)) :
    a.hom.Homotopic b.hom := by
  obtain ⟨H⟩ := h
  let a' : K ⟶ mappingPathSpace f := a ≫ mappingPathIncl f
  let b' : K ⟶ mappingPathSpace f := b ≫ mappingPathIncl f
  let bot : K ⟶ mappingPathHomotopyTarget f :=
    TopCat.ofHom
      ⟨fun x ↦ ⟨(H.toContinuousMap.comp (ContinuousMap.id I |>.prodMk (ContinuousMap.const I x)),
          (a' x, b' x)),
        ⟨by
          change H (0, x) = mappingPathEnd f (mappingPathIncl f (a x))
          have h0 : H (0, x) = f (a x) := H.map_zero_left x
          rw [h0]
          exact (ConcreteCategory.congr_hom (mappingPathIncl_end f) (a x)).symm,
         by
          change H (1, x) = mappingPathEnd f (mappingPathIncl f (b x))
          have h1 : H (1, x) = f (b x) := H.map_one_left x
          rw [h1]
          exact (ConcreteCategory.congr_hom (mappingPathIncl_end f) (b x)).symm⟩⟩,
        by
          have h1 : Continuous (fun x : K ↦
              H.toContinuousMap.comp (ContinuousMap.id I |>.prodMk (ContinuousMap.const I x))) := by
            apply ContinuousMap.continuous_of_continuous_uncurry
            exact H.continuous.comp (continuous_snd.prodMk continuous_fst)
          exact (h1.prodMk (a'.hom.continuous.prodMk b'.hom.continuous)).subtype_mk _⟩
  have : HasLiftingProperty (initial.to K) (mappingPathHomotopyProj f) :=
    hasLiftingProperty_of_cwComplex c (mappingPathHomotopyProj f)
      (mappingPathHomotopyProj_hasLiftingProperty_diskBoundary f hf)
  have sq : CommSq (initial.to _) (initial.to K) (mappingPathHomotopyProj f) bot :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let l : K ⟶ TopCat.of C(I, mappingPathSpace f) := sq.lift
  let e := mappingPathHomotopyEquiv f
  have hleft : (e.invFun.comp (mappingPathIncl f).hom).Homotopic (ContinuousMap.id X) := by
    rw [← mappingPathHomotopyEquiv_toFun f]
    exact e.left_inv
  have hmid : (e.invFun.comp a'.hom).Homotopic (e.invFun.comp b'.hom) :=
    ⟨{
      toFun := fun p ↦ e.invFun (l p.2 p.1)
      continuous_toFun := e.invFun.continuous.comp
        ((l.hom.continuous.comp continuous_snd).eval continuous_fst)
      map_zero_left := fun x ↦ by
        have h0 : l x 0 = a' x :=
          congrArg (fun t : MappingPathHomotopyData f ↦ t.val.2.1)
            (ConcreteCategory.congr_hom sq.fac_right x)
        exact congrArg e.invFun h0
      map_one_left := fun x ↦ by
        have h1 : l x 1 = b' x :=
          congrArg (fun t : MappingPathHomotopyData f ↦ t.val.2.2)
            (ConcreteCategory.congr_hom sq.fac_right x)
        exact congrArg e.invFun h1 }⟩
  have ha : (e.invFun.comp a'.hom).Homotopic a.hom := by
    simpa [a', ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
      hleft.comp (ContinuousMap.Homotopic.refl a.hom)
  have hb : (e.invFun.comp b'.hom).Homotopic b.hom := by
    simpa [b', ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
      hleft.comp (ContinuousMap.Homotopic.refl b.hom)
  exact ha.symm.trans (hmid.trans hb)

/-- **Whitehead's theorem for categorical CW complexes**: every weak homotopy
equivalence between spaces admitting `TopCat.CWComplex` structures is a
continuous homotopy equivalence. -/
def cwWhitehead {K L : TopCat.{u}} (cK : TopCat.CWComplex K) (cL : TopCat.CWComplex L)
    (f : K ⟶ L) (hf : IsWeakHomotopyEquivalence f.hom) :
    ContinuousMap.HomotopyEquiv K L := by
  let h := cwHomotopic_postcomp_surjective cL f hf (𝟙 L)
  let g : L ⟶ K := h.choose
  have hfg : (f.hom.comp g.hom).Homotopic (ContinuousMap.id L) := h.choose_spec
  refine ⟨f.hom, g.hom, ?_, hfg⟩
  apply cwHomotopic_postcomp_injective cK f hf (f ≫ g) (𝟙 K)
  simpa only [TopCat.hom_comp, TopCat.hom_id, ContinuousMap.comp_assoc,
    ContinuousMap.id_comp, ContinuousMap.comp_id] using
    hfg.comp (ContinuousMap.Homotopic.refl f.hom)

theorem cwWhitehead_toFun {K L : TopCat.{u}} (cK : TopCat.CWComplex K) (cL : TopCat.CWComplex L)
    (f : K ⟶ L) (hf : IsWeakHomotopyEquivalence f.hom) :
    (cwWhitehead cK cL f hf).toFun = f.hom := by
  rfl

/-- **Whitehead's theorem for Hausdorff classical CW complexes**. -/
def classicalCWWhitehead {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] [TopologicalSpace Y] [T2Space Y]
    [CWComplex (Set.univ : Set Y)] (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f) :
    ContinuousMap.HomotopyEquiv X Y :=
  cwWhitehead (classicalCWComplex X) (classicalCWComplex Y) (TopCat.ofHom f) hf

theorem classicalCWWhitehead_toFun {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] [TopologicalSpace Y] [T2Space Y]
    [CWComplex (Set.univ : Set Y)] (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f) :
    (classicalCWWhitehead f hf).toFun = f := by
  rfl

/-- For every object `X` of `cwTopologicalCategory`, the CG singular evaluation
counit `|Sing X| ⟶ X` is a continuous homotopy equivalence. -/
def cwSingularCounitHomotopyEquiv (X : cwTopologicalCategory.{u}) :
    ContinuousMap.HomotopyEquiv
      (cgGeometricRealization.obj (cgSingular.obj X.obj)).obj X.obj.obj := by
  have hT2 : T2Space X.obj.obj := X.property.1
  let hCW : CWComplex (Set.univ : Set X.obj.obj) := X.property.2.some
  let ε : (cgGeometricRealization.obj (cgSingular.obj X.obj)) ⟶ X.obj :=
    cgGeometricRealizationAdjunction.counit.app X.obj
  have hε : IsWeakHomotopyEquivalence (cgForgetToTop.map ε).hom :=
    (cgWeakEquivalences_iff ε).1 (cgGeometricRealization_counit_weakEquivalence X.obj)
  exact cwWhitehead (realizationCW (cgSingular.obj X.obj))
    (classicalCWComplex X.obj.obj) (cgForgetToTop.map ε) hε

theorem cwSingularCounitHomotopyEquiv_toFun (X : cwTopologicalCategory.{u}) :
    (cwSingularCounitHomotopyEquiv X).toFun =
      cgContinuousMap (cgGeometricRealizationAdjunction.counit.app X.obj) := by
  rfl

/-- The ordinary singular evaluation map is a homotopy equivalence whenever its target is
homotopy dominated by a categorical CW complex. This is the singular-counit case of
Palais, [*Homotopy theory of infinite dimensional manifolds*](https://doi.org/10.1016/0040-9383(66)90002-4),
Lemma 6.6. -/
theorem exists_singularCounitHomotopyEquiv_of_cwDomination {K X : TopCat.{u}}
    (cK : TopCat.CWComplex K) (i : C(X, K)) (r : C(K, X))
    (h : (r.comp i).Homotopic (ContinuousMap.id X)) :
    ∃ e : ContinuousMap.HomotopyEquiv |TopCat.toSSet.obj X| X,
      e.toFun = (sSetTopAdj.counit.app X).hom := by
  let ε := sSetTopAdj.counit.app X
  have hε := singularEvaluationCounit_isWeakHomotopyEquivalence X
  obtain ⟨lift, hlift⟩ := cwHomotopic_postcomp_surjective cK ε hε (TopCat.ofHom r)
  let g := lift.hom.comp i
  have hright : (ε.hom.comp g).Homotopic (ContinuousMap.id X) := by
    rw [show ε.hom.comp g = (ε.hom.comp lift.hom).comp i from
      (ContinuousMap.comp_assoc _ _ _).symm]
    exact (hlift.comp (ContinuousMap.Homotopic.refl i)).trans h
  refine ⟨⟨ε.hom, g, ?_, hright⟩, rfl⟩
  apply realizedHomotopic_postcomp_injective (TopCat.toSSet.obj X) ε hε
    (ε ≫ TopCat.ofHom g) (𝟙 _)
  simpa only [TopCat.hom_comp, TopCat.hom_id, TopCat.hom_ofHom, ContinuousMap.comp_assoc,
    ContinuousMap.id_comp, ContinuousMap.comp_id] using
    hright.comp (ContinuousMap.Homotopic.refl ε.hom)

end CWWhitehead

/-! ### Section 3: Every simplicial realization is a classical CW complex -/

section RealizationClassicalCW

private def maxBallToEuclideanDisk (n : ℕ) :
    closedBall (0 : Fin n → ℝ) 1 ≃ₜ (𝔻 n : TopCat.{u}) :=
  let e1 : closedBall (0 : Fin n → ℝ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (Homeomorph.setCongr (classicalCWDiskChart_image_closedBall n).symm).trans
      ((classicalCWDiskChart n).image (closedBall 0 1)).symm
  e1.trans Homeomorph.ulift.symm

private theorem maxBallToEuclideanDisk_mem_sphere (n : ℕ) (x : closedBall (0 : Fin n → ℝ) 1) :
    (maxBallToEuclideanDisk.{u} n x).down.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↔
      x.val ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
  change (classicalCWDiskChart n).symm x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↔
    x.val ∈ Metric.sphere (0 : Fin n → ℝ) 1
  rw [← classicalCWDiskChart_image_sphere n]
  constructor
  · intro h
    exact ⟨(classicalCWDiskChart n).symm x.val, h, (classicalCWDiskChart n).apply_symm_apply x.val⟩
  · rintro ⟨y, hy, hyx⟩
    have : (classicalCWDiskChart n).symm x.val = y := by
      rw [← hyx, (classicalCWDiskChart n).symm_apply_apply]
    rwa [this]

/-- The closed unit ball for the maximum norm is homeomorphic to the standard simplex. -/
def maxClosedBallToStdSimplex (n : ℕ) :
    closedBall (0 : Fin n → ℝ) 1 ≃ₜ StdSimplex ℝ (Fin (n + 1)) :=
  (maxBallToEuclideanDisk.{u} n).trans
    ((RealizedSimplex.diskHomeo.{u} n).symm.trans ⦋n⦌.toTopHomeo.{u})

private theorem maxClosedBallToStdSimplex_mem_boundary (n : ℕ) (x : closedBall (0 : Fin n → ℝ) 1) :
    maxClosedBallToStdSimplex.{u} n x ∈ RealizedSimplex.boundaryPoints n ↔
      x.val ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
  let z : |(Δ[n] : SSet.{u})| := (RealizedSimplex.diskHomeo.{u} n).symm (maxBallToEuclideanDisk.{u} n x)
  have hz : maxClosedBallToStdSimplex.{u} n x = ⦋n⦌.toTopHomeo.{u} z := rfl
  rw [hz, ← Set.mem_preimage, ← RealizedSimplex.range_boundary.{u} n]
  rw [← maxBallToEuclideanDisk_mem_sphere.{u} n x]
  constructor
  · rintro ⟨y, hy⟩
    have hsq := ConcreteCategory.congr_hom (RealizedSimplex.boundary_disk_square.{u} n) y
    have hdisk : RealizedSimplex.diskHomeo.{u} n z = maxBallToEuclideanDisk.{u} n x :=
      (RealizedSimplex.diskHomeo.{u} n).apply_symm_apply _
    rw [← hy] at hdisk
    have hEq : maxBallToEuclideanDisk.{u} n x =
        TopCat.diskBoundaryInclusion.{u} n (RealizedSimplex.sphereHomeo.{u} n y) :=
      hdisk.symm.trans hsq
    rw [hEq]
    exact (RealizedSimplex.sphereHomeo.{u} n y).down.property
  · intro hsp
    let pt : (∂𝔻 n : TopCat.{u}) := ULift.up ⟨(maxBallToEuclideanDisk.{u} n x).down.val, hsp⟩
    let y : |(SSet.boundary.{u} n : SSet)| := (RealizedSimplex.sphereHomeo.{u} n).symm pt
    refine ⟨y, (RealizedSimplex.diskHomeo.{u} n).injective ?_⟩
    have hsq := ConcreteCategory.congr_hom (RealizedSimplex.boundary_disk_square.{u} n) y
    change RealizedSimplex.diskHomeo.{u} n (toTop.map (SSet.boundary.{u} n).ι y) =
      TopCat.diskBoundaryInclusion.{u} n (RealizedSimplex.sphereHomeo.{u} n y) at hsq
    have hy : RealizedSimplex.sphereHomeo.{u} n y = pt :=
      (RealizedSimplex.sphereHomeo.{u} n).apply_symm_apply pt
    rw [hsq, hy]
    change TopCat.diskBoundaryInclusion.{u} n pt = RealizedSimplex.diskHomeo.{u} n z
    rw [(RealizedSimplex.diskHomeo.{u} n).apply_symm_apply]
    rfl

/-- The chart sends the open ball to the points with strictly positive barycentric weights. -/
theorem maxClosedBallToStdSimplex_positive_iff (n : ℕ) (x : closedBall (0 : Fin n → ℝ) 1) :
    (∀ j, 0 < (maxClosedBallToStdSimplex.{u} n x).weights j) ↔
      x.val ∈ Metric.ball (0 : Fin n → ℝ) 1 := by
  have hneg : (∃ j, (maxClosedBallToStdSimplex.{u} n x).weights j = 0) ↔
      x.val ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    rw [← RealizedSimplex.mem_boundaryPoints]
    exact maxClosedBallToStdSimplex_mem_boundary.{u} n x
  have hsplit : x.val ∈ Metric.ball (0 : Fin n → ℝ) 1 ↔
      x.val ∉ Metric.sphere (0 : Fin n → ℝ) 1 := by
    have hmem : x.val ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := x.property
    rw [Metric.mem_closedBall] at hmem
    rw [Metric.mem_ball, Metric.mem_sphere]
    exact ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne hmem hne⟩
  rw [hsplit, ← hneg]
  push Not
  exact ⟨fun h j ↦ ne_of_gt (h j),
    fun h j ↦ lt_of_le_of_ne ((maxClosedBallToStdSimplex.{u} n x).nonneg j) (h j).symm⟩

private theorem exists_face_weights_simplex {n : ℕ} (w : StdSimplex ℝ (Fin (n + 2)))
    (j : Fin (n + 2)) (hj : w.weights j = 0) :
    ∃ v : StdSimplex ℝ (Fin (n + 1)), v.map (SimplexCategory.δ j).toOrderHom = w := by
  have hi := (Fin.strictMono_succAbove j).injective
  obtain ⟨v, hv⟩ := (Finsupp.mem_range_mapDomain_iff j.succAbove hi w.weights).2 (by
    intro i h
    have : i = j := by
      by_contra hne
      exact h (Fin.exists_succAbove_eq hne)
    simpa [this] using hj)
  let v' : StdSimplex ℝ (Fin (n + 1)) :=
    { weights := v
      nonneg i := by
        rw [← Finsupp.mapDomain_apply_of_injective hi v i, hv]
        exact w.nonneg _
      total := by
        rw [← w.total, ← hv, Finsupp.sum_mapDomain_index] <;> simp }
  exact ⟨v', StdSimplex.ext hv⟩

private def openBallToPositive (n : ℕ) :
    Metric.ball (0 : Fin n → ℝ) 1 ≃ₜ PositiveBarycentric n := by
  let f : Metric.ball (0 : Fin n → ℝ) 1 → PositiveBarycentric n :=
    fun x ↦ ⟨maxClosedBallToStdSimplex.{u} n ⟨x.val, Metric.ball_subset_closedBall x.property⟩,
      (maxClosedBallToStdSimplex_positive_iff.{u} n _).2 x.property⟩
  let g : PositiveBarycentric n → Metric.ball (0 : Fin n → ℝ) 1 :=
    fun w ↦ ⟨((maxClosedBallToStdSimplex.{u} n).symm w.val).val, by
      have hp := (maxClosedBallToStdSimplex_positive_iff.{u} n
        ((maxClosedBallToStdSimplex.{u} n).symm w.val)).1 (by
          rw [(maxClosedBallToStdSimplex.{u} n).apply_symm_apply]
          exact w.property)
      exact hp⟩
  exact
    { toFun := f
      invFun := g
      left_inv := fun x ↦ Subtype.ext (by
        dsimp only [f, g]
        exact congrArg Subtype.val
          ((maxClosedBallToStdSimplex.{u} n).symm_apply_apply
            ⟨x.val, Metric.ball_subset_closedBall x.property⟩))
      right_inv := fun w ↦ Subtype.ext ((maxClosedBallToStdSimplex.{u} n).apply_symm_apply w.val)
      continuous_toFun := ((maxClosedBallToStdSimplex.{u} n).continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp
        ((maxClosedBallToStdSimplex.{u} n).symm.continuous.comp continuous_subtype_val)).subtype_mk _ }

private def openCellHomeo (X : SSet.{u}) (n : ℕ) (i : X.nonDegenerate n) :
    Metric.ball (0 : Fin n → ℝ) 1 ≃ₜ
      Set.range (fun w : PositiveBarycentric n ↦ realizationPoint i.val w.val) := by
  let toOpen : PositiveBarycentric n → |X| := fun w ↦ realizationPoint i.val w.val
  have hemb : IsEmbedding toOpen := isEmbedding_positive_realizationPoint i
  have hind : IsInducing (Equiv.ofInjective toOpen hemb.injective) :=
    (IsInducing.subtypeVal.of_comp_iff).mp hemb.isInducing
  exact (openBallToPositive.{u} n).trans
    ((Equiv.ofInjective toOpen hemb.injective).toHomeomorphOfIsInducing hind)

private theorem openCellHomeo_apply (X : SSet.{u}) (n : ℕ) (i : X.nonDegenerate n)
    (x : Metric.ball (0 : Fin n → ℝ) 1) :
    (openCellHomeo X n i x).val =
      realizationPoint i.val
        (maxClosedBallToStdSimplex.{u} n ⟨x.val, Metric.ball_subset_closedBall x.property⟩) :=
  rfl

private def realizationCellMap (X : SSet.{u}) (n : ℕ) (i : X.nonDegenerate n) :
    PartialEquiv (Fin n → ℝ) |X| := by
  classical
  let toOpen : PositiveBarycentric n → |X| := fun w ↦ realizationPoint i.val w.val
  let openHomeo := openCellHomeo X n i
  let defaultPt : |X| := realizationPoint i.val
    (maxClosedBallToStdSimplex.{u} n ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  exact
    { toFun := fun x ↦ if hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) 1 then
        realizationPoint i.val (maxClosedBallToStdSimplex.{u} n ⟨x, hx⟩)
      else defaultPt
      invFun := fun z ↦ if hz : z ∈ Set.range toOpen then (openHomeo.symm ⟨z, hz⟩).val else 0
      source := Metric.ball (0 : Fin n → ℝ) 1
      target := Set.range toOpen
      map_source' := fun x hx ↦ by
        simp only [Metric.ball_subset_closedBall hx, ↓reduceDIte]
        exact ⟨openBallToPositive.{u} n ⟨x, hx⟩, openCellHomeo_apply X n i ⟨x, hx⟩⟩
      map_target' := fun z hz ↦ by
        simp only [hz, ↓reduceDIte]
        exact (openHomeo.symm ⟨z, hz⟩).property
      left_inv' := fun x hx ↦ by
        have hmem : realizationPoint i.val
            (maxClosedBallToStdSimplex.{u} n ⟨x, Metric.ball_subset_closedBall hx⟩) ∈
            Set.range toOpen := ⟨openBallToPositive.{u} n ⟨x, hx⟩, openCellHomeo_apply X n i ⟨x, hx⟩⟩
        rw [dite_eq_left (Metric.ball_subset_closedBall hx), dite_eq_left hmem]
        have hEq : (⟨realizationPoint i.val
            (maxClosedBallToStdSimplex.{u} n ⟨x, Metric.ball_subset_closedBall hx⟩), hmem⟩ :
            Set.range toOpen) = openHomeo ⟨x, hx⟩ :=
          Subtype.ext (openCellHomeo_apply X n i ⟨x, hx⟩).symm
        rw [hEq, openHomeo.symm_apply_apply]
      right_inv' := fun z hz ↦ by
        rw [dite_eq_left hz]
        let y := openHomeo.symm ⟨z, hz⟩
        have hball : y.val ∈ Metric.ball (0 : Fin n → ℝ) 1 := y.property
        rw [dite_eq_left (Metric.ball_subset_closedBall hball), ← openCellHomeo_apply X n i y]
        exact congrArg Subtype.val (openHomeo.apply_symm_apply ⟨z, hz⟩) }

private theorem realizationCellMap_image_closedBall (X : SSet.{u}) (n : ℕ)
    (i : X.nonDegenerate n) :
    realizationCellMap X n i '' Metric.closedBall 0 1 =
      Set.range (realizationPoint i.val) := by
  classical
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (if h : x ∈ Metric.closedBall (0 : Fin n → ℝ) 1 then
      realizationPoint i.val (maxClosedBallToStdSimplex.{u} n ⟨x, h⟩) else _) ∈ _
    simp only [hx, ↓reduceDIte]
    exact ⟨_, rfl⟩
  · rintro ⟨w, rfl⟩
    let p := (maxClosedBallToStdSimplex.{u} n).symm w
    refine ⟨p.val, p.property, ?_⟩
    change (if h : p.val ∈ Metric.closedBall (0 : Fin n → ℝ) 1 then
      realizationPoint i.val (maxClosedBallToStdSimplex.{u} n ⟨p.val, h⟩) else _) = _
    simp only [p.property, ↓reduceDIte]
    exact congrArg (realizationPoint i.val) ((maxClosedBallToStdSimplex.{u} n).apply_symm_apply w)

private theorem realizationCellMap_image_ball (X : SSet.{u}) (n : ℕ)
    (i : X.nonDegenerate n) :
    realizationCellMap X n i '' Metric.ball 0 1 =
      Set.range (fun w : PositiveBarycentric n ↦ realizationPoint i.val w.val) :=
  (realizationCellMap X n i).image_source_eq_target

set_option warn.classDefReducibility false in
/-- Every geometric realization `|X|` of a simplicial set `X` carries a classical
Mathlib `CWComplex` structure whose `n`-cells are the nondegenerate `n`-simplices
of `X`. -/
def realizationClassicalCW (X : SSet.{u}) : CWComplex (Set.univ : Set |X|) where
  cell n := X.nonDegenerate n
  map n i := realizationCellMap X n i
  source_eq _ _ := rfl
  continuousOn n i := by
    classical
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Metric.closedBall (0 : Fin n → ℝ) 1).domRestrict (realizationCellMap X n i) =
        fun x : Metric.closedBall (0 : Fin n → ℝ) 1 ↦
          realizationPoint i.val (maxClosedBallToStdSimplex.{u} n x) := by
      funext x
      change (if h : x.val ∈ Metric.closedBall (0 : Fin n → ℝ) 1 then
        realizationPoint i.val (maxClosedBallToStdSimplex.{u} n ⟨x.val, h⟩) else _) = _
      simp only [x.property, ↓reduceDIte]
    rw [heq]
    exact (continuous_realizationPoint i.val).comp (maxClosedBallToStdSimplex.{u} n).continuous
  continuousOn_symm n i := by
    classical
    let toOpen : PositiveBarycentric n → |X| := fun w ↦ realizationPoint i.val w.val
    let openHomeo := openCellHomeo X n i
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous ((Set.range toOpen).domRestrict (realizationCellMap X n i).symm)
    have heq : (Set.range toOpen).domRestrict (realizationCellMap X n i).symm =
        fun z : Set.range toOpen ↦ (openHomeo.symm z).val := by
      funext z
      change (if hz : z.val ∈ Set.range toOpen then (openHomeo.symm ⟨z.val, hz⟩).val else 0) = _
      rw [dite_eq_left z.property]
    rw [heq]
    exact continuous_subtype_val.comp openHomeo.symm.continuous
  pairwiseDisjoint' := by
    rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
    rw [Function.onFun, realizationCellMap_image_ball, realizationCellMap_image_ball,
      Set.disjoint_left]
    rintro z ⟨a, rfl⟩ ⟨b, hb⟩
    have hbij := (bijective_positive_realizationPoint X).1
      (a₁ := (⟨SSet.N.mk i.val i.property, a⟩ : Σ s : X.N, PositiveBarycentric s.dim))
      (a₂ := (⟨SSet.N.mk j.val j.property, b⟩ : Σ s : X.N, PositiveBarycentric s.dim))
      hb.symm
    have hN : SSet.N.mk i.val i.property = SSet.N.mk j.val j.property := congrArg Sigma.fst hbij
    have hdim : n = m := congrArg (fun s : X.N ↦ s.dim) hN
    subst hdim
    have hsim : i.val = j.val := by
      have hheq : HEq (SSet.N.mk i.val i.property).simplex (SSet.N.mk j.val j.property).simplex := by
        rw [hN]
      exact eq_of_heq hheq
    exact hne (congrArg (Sigma.mk n) (Subtype.ext hsim))
  mapsTo' n i := by
    classical
    cases n with
    | zero =>
      refine ⟨fun _ ↦ ∅, ?_⟩
      rw [Metric.sphere_eq_empty_of_subsingleton one_ne_zero]
      exact Set.mapsTo_empty _ _
    | succ k =>
      let faceData (j : Fin (k + 2)) :=
        X.exists_nonDegenerate (X.map (SimplexCategory.δ j).op i.val)
      let faceDim (j : Fin (k + 2)) : ℕ := (faceData j).choose
      let faceEpi (j : Fin (k + 2)) : ⦋k⦌ ⟶ ⦋faceDim j⦌ := (faceData j).choose_spec.choose
      have hEpi (j : Fin (k + 2)) : Epi (faceEpi j) :=
        (faceData j).choose_spec.choose_spec.choose
      let faceCell (j : Fin (k + 2)) : X.nonDegenerate (faceDim j) :=
        (faceData j).choose_spec.choose_spec.choose_spec.choose
      have hFaceEq (j : Fin (k + 2)) :
          X.map (faceEpi j).op (faceCell j).val = X.map (SimplexCategory.δ j).op i.val :=
        (faceData j).choose_spec.choose_spec.choose_spec.choose_spec.symm
      have hDimLt (j : Fin (k + 2)) : faceDim j < k + 1 := by
        have hsurj : Function.Surjective (faceEpi j).toOrderHom :=
          SimplexCategory.epi_iff_surjective.1 (hEpi j)
        have hle := Fintype.card_le_of_surjective _ hsurj
        simp only [Fintype.card_fin] at hle
        omega
      let cellSet : ∀ m : ℕ, Finset (X.nonDegenerate m) := fun m ↦
        Finset.univ.biUnion fun j : Fin (k + 2) ↦
          if h : faceDim j = m then
            {cast (congrArg (fun d ↦ (X.nonDegenerate d : Type u)) h) (faceCell j)}
          else ∅
      refine ⟨cellSet, fun x hx ↦ ?_⟩
      have hx_closed : x ∈ Metric.closedBall (0 : Fin (k + 1) → ℝ) 1 :=
        Metric.sphere_subset_closedBall hx
      let w := maxClosedBallToStdSimplex.{u} (k + 1) ⟨x, hx_closed⟩
      have hw : w ∈ RealizedSimplex.boundaryPoints (k + 1) :=
        (maxClosedBallToStdSimplex_mem_boundary.{u} (k + 1) ⟨x, hx_closed⟩).2 hx
      rw [RealizedSimplex.mem_boundaryPoints] at hw
      obtain ⟨j, hj⟩ := hw
      obtain ⟨v, hv⟩ := exists_face_weights_simplex w j hj
      refine Set.mem_iUnion₂.2 ⟨faceDim j, hDimLt j, Set.mem_iUnion₂.2 ⟨faceCell j, ?_, ?_⟩⟩
      · simp only [cellSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨j, by simp⟩
      · rw [realizationCellMap_image_closedBall]
        refine ⟨v.map (faceEpi j).toOrderHom, ?_⟩
        change realizationPoint (faceCell j).val (v.map (faceEpi j).toOrderHom) =
          if h : x ∈ Metric.closedBall (0 : Fin (k + 1) → ℝ) 1 then
            realizationPoint i.val (maxClosedBallToStdSimplex.{u} (k + 1) ⟨x, h⟩) else _
        simp only [hx_closed, ↓reduceDIte]
        rw [← realizationPoint_map (faceEpi j), hFaceEq j, realizationPoint_map (SimplexCategory.δ j), hv]
  closed' A _ hA := by
    apply (TopCat.isClosed_iff_of_isColimit _
      (isColimitOfPreserves toTop (denseAtUliftYoneda X)) A).mpr
    intro j
    let x : X _⦋j.left.len⦌ := SSet.yonedaEquiv j.hom
    obtain ⟨d, φ, _, s, hs⟩ := X.exists_nonDegenerate x
    have hj_eq : j.hom = SSet.stdSimplex.map φ ≫ SSet.yonedaEquiv.symm s.val := by
      apply SSet.yonedaEquiv.injective
      change x = SSet.yonedaEquiv (SSet.stdSimplex.map φ ≫ SSet.yonedaEquiv.symm s.val)
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact hs
    have hrange : Set.range (toTop.map j.hom) ⊆ realizationCellMap X d s '' Metric.closedBall 0 1 := by
      rw [realizationCellMap_image_closedBall]
      rintro _ ⟨z, rfl⟩
      obtain ⟨r, u, w, rfl⟩ := exists_realizationPoint z
      rw [realizationPoint_naturality]
      let ψ : ⦋r⦌ ⟶ ⦋d⦌ := SSet.stdSimplex.objEquiv u ≫ φ
      have hsim : j.hom.app (op ⦋r⦌) u = X.map ψ.op s.val := by
        rw [hj_eq]
        change (SSet.yonedaEquiv.symm s.val).app (op ⦋r⦌) ((SSet.stdSimplex.map φ).app (op ⦋r⦌) u) = _
        rw [SSet.yonedaEquiv_symm_app]
        rfl
      rw [hsim, realizationPoint_map ψ]
      exact ⟨w.map ψ.toOrderHom, rfl⟩
    have hpre : (toTop.map j.hom) ⁻¹' A =
        (toTop.map j.hom) ⁻¹' (A ∩ realizationCellMap X d s '' Metric.closedBall 0 1) := by
      ext z
      exact ⟨fun hz ↦ ⟨hz, hrange ⟨z, rfl⟩⟩, fun hz ↦ hz.1⟩
    change IsClosed ((toTop.map j.hom) ⁻¹' A)
    rw [hpre]
    exact (hA d s).preimage (toTop.map j.hom).hom.continuous
  union' := by
    refine Set.eq_univ_of_forall fun z ↦ ?_
    obtain ⟨s, w, rfl⟩ := exists_positive_realizationPoint X z
    refine Set.mem_iUnion₂.2 ⟨s.dim, ⟨s.simplex, s.nonDegenerate⟩, ?_⟩
    rw [realizationCellMap_image_closedBall]
    exact ⟨w.val, rfl⟩

/-- The geometric realization of any simplicial set `X`, viewed as an object of
`cwTopologicalCategory`. Its underlying CG space is definitionally
`cgGeometricRealization.obj X`. -/
@[expose]
def realizationCWObj (X : SSet.{u}) : cwTopologicalCategory.{u} :=
  ⟨cgGeometricRealization.obj X, ⟨t2Space_realization X, ⟨realizationClassicalCW X⟩⟩⟩

theorem realizationCWObj_obj (X : SSet.{u}) :
    (realizationCWObj X).obj = cgGeometricRealization.obj X :=
  rfl

end RealizationClassicalCW

/-! ### Section 4: Homotopy invariance of CG function spaces and hom comparison -/

section HomComparison

private def cgUnitInterval : CompactlyGeneratedWeakHausdorff.{u} :=
  ⟨CompactlyGenerated.of (ULift.{u} I), isWeakHausdorff_of_t2 _⟩

private theorem cgContinuousMap_cgHom {X Y : CompactlyGeneratedWeakHausdorff.{u}}
    (f : C(X.obj, Y.obj)) : cgContinuousMap (cgHom f) = f :=
  rfl

private theorem cgContinuousMap_comp {X Y Z : CompactlyGeneratedWeakHausdorff.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    cgContinuousMap (f ≫ g) = (cgContinuousMap g).comp (cgContinuousMap f) :=
  rfl

private theorem cgContinuousMap_id (X : CompactlyGeneratedWeakHausdorff.{u}) :
    cgContinuousMap (𝟙 X) = ContinuousMap.id X.obj :=
  rfl

private theorem cgFunction_pre_apply {A B Y : CompactlyGeneratedWeakHausdorff.{u}}
    (f : A ⟶ B) (φ : (cgFunctionSpace B Y).obj) (a : A.obj) :
    cgFunction A Y (cgContinuousMap ((MonoidalClosed.pre f).app Y) φ) a =
      cgFunction B Y φ (cgContinuousMap f a) := by
  rfl

/-- Precomposition in `CG` sends continuously homotopic maps to continuously
homotopic maps between the compactly generated function spaces. -/
theorem cgFunctionSpace_pre_homotopic {A B Y : CompactlyGeneratedWeakHausdorff.{u}}
    {f g : A ⟶ B} (h : (cgContinuousMap f).Homotopic (cgContinuousMap g)) :
    (cgContinuousMap ((MonoidalClosed.pre f).app Y)).Homotopic
      (cgContinuousMap ((MonoidalClosed.pre g).app Y)) := by
  obtain ⟨H⟩ := h
  let H_prod : C(A.obj × ULift.{u} I, B.obj) :=
    ⟨fun p ↦ H (p.2.down, p.1),
      H.continuous.comp ((continuous_uliftDown.comp continuous_snd).prodMk continuous_fst)⟩
  let H_cg : A ⊗ cgUnitInterval.{u} ⟶ B :=
    cgHom ⟨H_prod,
      continuous_le_dom (compactGeneration_refines (A.obj × ULift.{u} I)) H_prod.continuous⟩
  let evalH : A ⊗ (cgUnitInterval.{u} ⊗ cgFunctionSpace B Y) ⟶ Y :=
    (α_ A cgUnitInterval.{u} (cgFunctionSpace B Y)).inv ≫
      (H_cg ▷ cgFunctionSpace B Y) ≫ cgEvaluate B Y
  let K_cg : cgUnitInterval.{u} ⊗ cgFunctionSpace B Y ⟶ cgFunctionSpace A Y :=
    cgCurry evalH
  let _ : UCompactlyGeneratedSpace.{u} (ULift.{u} I × (cgFunctionSpace B Y).obj) :=
    compactlyGenerated_prod_of_compactHausdorff (ULift.{u} I) (cgFunctionSpace B Y).obj
  let embed1 : C(ULift.{u} I × (cgFunctionSpace B Y).obj,
      (cgUnitInterval.{u} ⊗ cgFunctionSpace B Y).obj) :=
    ⟨id, continuous_into_compactGeneration (ContinuousMap.id _)⟩
  let embed : C(I × (cgFunctionSpace B Y).obj, (cgUnitInterval.{u} ⊗ cgFunctionSpace B Y).obj) :=
    embed1.comp ⟨fun p ↦ (ULift.up p.1, p.2),
      (continuous_uliftUp.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨{
    toContinuousMap := (cgContinuousMap K_cg).comp embed
    map_zero_left := fun φ ↦ by
      apply ContinuousMap.ext
      intro a
      exact congrArg (cgFunction B Y (show (cgFunctionSpace B Y).obj from φ)) (H.map_zero_left a)
    map_one_left := fun φ ↦ by
      apply ContinuousMap.ext
      intro a
      exact congrArg (cgFunction B Y (show (cgFunctionSpace B Y).obj from φ)) (H.map_one_left a) }⟩

/-- Precomposition with a continuous homotopy equivalence in `CG` is a CG weak
homotopy equivalence on compactly generated function spaces. -/
theorem cgWeakEquivalences_pre_of_homotopyEquiv {A B Y : CompactlyGeneratedWeakHausdorff.{u}}
    (f : A ⟶ B) (e : ContinuousMap.HomotopyEquiv A.obj B.obj) (he : e.toFun = cgContinuousMap f) :
    cgWeakEquivalences ((MonoidalClosed.pre f).app Y) := by
  let g : B ⟶ A := cgHom e.invFun
  have hfg : (cgContinuousMap (g ≫ f)).Homotopic (cgContinuousMap (𝟙 B)) := by
    rw [cgContinuousMap_comp, cgContinuousMap_cgHom, cgContinuousMap_id, ← he]
    exact e.right_inv
  have hgf : (cgContinuousMap (f ≫ g)).Homotopic (cgContinuousMap (𝟙 A)) := by
    rw [cgContinuousMap_comp, cgContinuousMap_cgHom, cgContinuousMap_id, ← he]
    exact e.left_inv
  have hleft : (cgContinuousMap ((MonoidalClosed.pre g).app Y)).comp
      (cgContinuousMap ((MonoidalClosed.pre f).app Y)) |>.Homotopic (ContinuousMap.id _) := by
    have h1 := cgFunctionSpace_pre_homotopic (Y := Y) hfg
    rw [MonoidalClosed.pre_map, MonoidalClosed.pre_id] at h1
    simpa only [NatTrans.comp_app, NatTrans.id_app, cgContinuousMap_comp, cgContinuousMap_id] using h1
  have hright : (cgContinuousMap ((MonoidalClosed.pre f).app Y)).comp
      (cgContinuousMap ((MonoidalClosed.pre g).app Y)) |>.Homotopic (ContinuousMap.id _) := by
    have h1 := cgFunctionSpace_pre_homotopic (Y := Y) hgf
    rw [MonoidalClosed.pre_map, MonoidalClosed.pre_id] at h1
    simpa only [NatTrans.comp_app, NatTrans.id_app, cgContinuousMap_comp, cgContinuousMap_id] using h1
  rw [cgWeakEquivalences_iff]
  exact isWeakHomotopyEquivalence_of_homotopyInverse
    (cgContinuousMap ((MonoidalClosed.pre f).app Y))
    (cgContinuousMap ((MonoidalClosed.pre g).app Y))
    hleft.some hright.some

/-- Precomposition naturality of `enrichedExpComparison` in the source variable. -/
theorem enrichedExpComparison_pre_naturality
    {C : Type u₁} {D : Type u₂}
    [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    [Category.{v} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
    (F : C ⥤ D) [F.Monoidal] {A B : C} (f : A ⟶ B) (Y : C) :
    F.map ((MonoidalClosed.pre f).app Y) ≫ enrichedExpComparison F A Y =
      enrichedExpComparison F B Y ≫ (MonoidalClosed.pre (F.map f)).app (F.obj Y) := by
  apply uncurry_injective
  rw [uncurry_map_enrichedExpComparison]
  have h1 : uncurry ((MonoidalClosed.pre f).app Y) =
      (f ▷ ((ihom B).obj Y)) ≫ (ihom.ev B).app Y := by
    rw [← Category.id_comp ((MonoidalClosed.pre f).app Y), uncurry_pre_app, uncurry_id_eq_ev]
  rw [h1, Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_left_assoc,
    ← uncurry_enrichedExpComparison, uncurry_pre_app]

/-- The CG singular complex of any CG space is a Kan complex. -/
theorem cgSingular_kanComplex (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    (cgSingular.obj Y).KanComplex := by
  let e := cgSingularIso.app Y
  have he : Fibration e.hom := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  exact @isFibrant_of_fibration _ _ _ _ _ _ _ e.hom he
    (singularSet_kanComplex (cgForgetToTop.obj Y))

/-- At any realized source, `enrichedExpComparison cgSingular` is a simplicial
geometric weak equivalence. -/
theorem enrichedExpComparison_cgSingular_realized_weakEquivalence
    (A : SSet.{u}) (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    simplicialGeometricWeakEquivalences
      (enrichedExpComparison cgSingular (cgGeometricRealization.obj A) Y) := by
  have : (cgSingular.obj Y).KanComplex := cgSingular_kanComplex Y
  have hIso : IsIso (enrichedExpComparison cgSingular (cgGeometricRealization.obj A) Y ≫
      (MonoidalClosed.pre (cgGeometricRealizationAdjunction.unit.app A)).app (cgSingular.obj Y)) :=
    isIso_enrichedExpComparison_adjoint cgGeometricRealizationAdjunction A Y
  have hPre : simplicialGeometricWeakEquivalences
      ((MonoidalClosed.pre (cgGeometricRealizationAdjunction.unit.app A)).app (cgSingular.obj Y)) :=
    simplicialGeometricWeakEquivalences_pre_app (cgSingular.obj Y)
      (cgGeometricRealization_unit_weakEquivalence A)
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hPre ⊢
  have hComp : IsIso (toKanHomotopyCategory.map
      (enrichedExpComparison cgSingular (cgGeometricRealization.obj A) Y) ≫
      toKanHomotopyCategory.map
        ((MonoidalClosed.pre (cgGeometricRealizationAdjunction.unit.app A)).app (cgSingular.obj Y))) := by
    rw [← Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (toKanHomotopyCategory.map
      ((MonoidalClosed.pre (cgGeometricRealizationAdjunction.unit.app A)).app (cgSingular.obj Y)))

/-- **Key mapping-space comparison**: for every classical CW complex `X` and every
CG space `Y`, the canonical exponential comparison
`Sing(Map_CG(X, Y)) ⟶ (Sing Y)^(Sing X)` is a simplicial geometric weak equivalence. -/
theorem enrichedExpComparison_cgSingular_weakEquivalence
    (X : cwTopologicalCategory.{u}) (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    simplicialGeometricWeakEquivalences (enrichedExpComparison cgSingular X.obj Y) := by
  have : (cgSingular.obj Y).KanComplex := cgSingular_kanComplex Y
  let ε : cgGeometricRealization.obj (cgSingular.obj X.obj) ⟶ X.obj :=
    cgGeometricRealizationAdjunction.counit.app X.obj
  have hSq := enrichedExpComparison_pre_naturality cgSingular ε Y
  have hBot : simplicialGeometricWeakEquivalences
      (enrichedExpComparison cgSingular (cgGeometricRealization.obj (cgSingular.obj X.obj)) Y) :=
    enrichedExpComparison_cgSingular_realized_weakEquivalence (cgSingular.obj X.obj) Y
  have hRight : simplicialGeometricWeakEquivalences
      ((MonoidalClosed.pre (cgSingular.map ε)).app (cgSingular.obj Y)) :=
    simplicialGeometricWeakEquivalences_pre_app (cgSingular.obj Y)
      ((cgSingular_weakEquivalence_iff ε).2 (cgGeometricRealization_counit_weakEquivalence X.obj))
  have hLeft : simplicialGeometricWeakEquivalences (cgSingular.map ((MonoidalClosed.pre ε).app Y)) :=
    (cgSingular_weakEquivalence_iff ((MonoidalClosed.pre ε).app Y)).2
      (cgWeakEquivalences_pre_of_homotopyEquiv ε (cwSingularCounitHomotopyEquiv X)
        (cwSingularCounitHomotopyEquiv_toFun X))
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hBot hRight hLeft ⊢
  have hLHS : IsIso (toKanHomotopyCategory.map (enrichedExpComparison cgSingular X.obj Y) ≫
      toKanHomotopyCategory.map ((MonoidalClosed.pre (cgSingular.map ε)).app (cgSingular.obj Y))) := by
    rw [← Functor.map_comp, ← hSq, Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (toKanHomotopyCategory.map ((MonoidalClosed.pre (cgSingular.map ε)).app (cgSingular.obj Y)))

end HomComparison

/-! ### Section 5: Enriched comparison functors and HTT Remark 1.2.16.3 -/

section ComparisonFunctors

private theorem eId_sSet_eq_monoidalClosed_id (X : SSet.{u}) :
    eId SSet.{u} X = MonoidalClosed.id X := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro a
  apply CategoryTheory.Functor.functorHom_ext
  intro n f
  rfl

private theorem eComp_sSet_eq_monoidalClosed_comp (X Y Z : SSet.{u}) :
    eComp SSet.{u} X Y Z = MonoidalClosed.comp X Y Z := by
  apply uncurry_injective
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨x, ⟨f, g⟩⟩
  rfl

/-- The topological nerve `N(CW)` of the topological category of CW complexes
(HTT Remark 1.2.16.3). -/
abbrev cwSpaces : SSet.{u + 1} :=
  topologicalNerve cwTopologicalCategory.{u}

/-- `N(CW)` is an ∞-category (quasicategory). -/
theorem cwSpaces_quasicategory : cwSpaces.{u}.Quasicategory :=
  topologicalNerve_quasicategory cwTopologicalCategory.{u}

/-- The simplicial functor `Sing(CW) ⟶ KanCat` sending a CW complex `X` to
`Sing(X)` and acting on mapping spaces by the canonical exponential comparison
`Sing(Map_CG(X, Y)) ⟶ (Sing Y)^(Sing X)`. -/
@[expose]
def cwSingularToKan :
    EnrichedFunctor SSet.{u}
      (ForgetEnrichment SSet.{u} (singularEnrichment cwTopologicalCategory.{u}))
      KanCat.{u} where
  obj X := ⟨cgSingular.obj X.obj, cgSingular_kanComplex X.obj⟩
  map X Y := enrichedExpComparison cgSingular X.obj Y.obj
  map_id X := by
    change (Functor.LaxMonoidal.ε cgSingular ≫ cgSingular.map (MonoidalClosed.id X.obj)) ≫
      enrichedExpComparison cgSingular X.obj X.obj = eId SSet.{u} (cgSingular.obj X.obj)
    rw [eId_sSet_eq_monoidalClosed_id, Category.assoc, ← MonoidalClosed.curry'_id X.obj,
      enrichedExpComparison_curry', cgSingular.map_id, MonoidalClosed.curry'_id]
  map_comp X Y Z := by
    change (Functor.LaxMonoidal.μ cgSingular ((ihom X.obj).obj Y.obj) ((ihom Y.obj).obj Z.obj) ≫
        cgSingular.map (MonoidalClosed.comp X.obj Y.obj Z.obj)) ≫
      enrichedExpComparison cgSingular X.obj Z.obj =
      (enrichedExpComparison cgSingular X.obj Y.obj ⊗ₘ
        enrichedExpComparison cgSingular Y.obj Z.obj) ≫
      eComp SSet.{u} (cgSingular.obj X.obj) (cgSingular.obj Y.obj) (cgSingular.obj Z.obj)
    rw [eComp_sSet_eq_monoidalClosed_comp]
    exact enrichedExpComparison_comp cgSingular X.obj Y.obj Z.obj

@[simp]
theorem cwSingularToKan_obj (X : cwTopologicalCategory.{u}) :
    (cwSingularToKan.obj X).obj = cgSingular.obj X.obj :=
  rfl

@[simp]
theorem cwSingularToKan_map (X Y : cwTopologicalCategory.{u}) :
    cwSingularToKan.map X Y = enrichedExpComparison cgSingular X.obj Y.obj :=
  rfl

/-- `cwSingularToKan` is fully faithful in the sense of HTT Definition 1.2.10.1. -/
theorem cwSingularToKan_isFullyFaithful :
    SimplicialFunctor.IsFullyFaithful cwSingularToKan.{u} := by
  rw [SimplicialFunctor.isFullyFaithful_iff_weakEquivalence]
  intro X Y
  exact enrichedExpComparison_cgSingular_weakEquivalence X Y.obj

private def kanHomVertex {K L : KanCat.{u}} (f : K.obj ⟶ L.obj) :
    (K ⟶[SSet.{u}] L) _⦋0⦌ :=
  (eHomEquiv SSet.{u} (ObjectProperty.homMk f : K ⟶ L)).app (op ⦋0⦌) PUnit.unit

private theorem kanHomVertex_eq_yoneda {K L : KanCat.{u}} (f : K.obj ⟶ L.obj) :
    kanHomVertex (K := K) (L := L) f =
      SSet.yonedaEquiv (MonoidalClosed.curry (fst K.obj (Δ[0] : SSet.{u}) ≫ f)) := by
  apply CategoryTheory.Functor.functorHom_ext
  intro n φ
  rfl

private theorem kanHomVertex_pi0_eq_of_homotopy {K L : KanCat.{u}} {f g : K.obj ⟶ L.obj}
    (H : SSet.Homotopy f g) :
    π₀.mk (kanHomVertex (K := K) (L := L) f) = π₀.mk (kanHomVertex (K := K) (L := L) g) := by
  let e : (Δ[1] : SSet.{u}) ⟶ (ihom K.obj).obj L.obj := MonoidalClosed.curry H.h
  let edge : ((ihom K.obj).obj L.obj) _⦋1⦌ := SSet.yonedaEquiv e
  have h0 : ((ihom K.obj).obj L.obj).map (SimplexCategory.δ 1).op edge =
      kanHomVertex (K := K) (L := L) f := by
    rw [kanHomVertex_eq_yoneda]
    change ((ihom K.obj).obj L.obj).map (SimplexCategory.δ 1).op (SSet.yonedaEquiv e) = _
    rw [SSet.yonedaEquiv_naturality]
    apply congrArg SSet.yonedaEquiv
    rw [← curry_natural_left]
    apply congrArg MonoidalClosed.curry
    have hι : (K.obj ◁ SSet.stdSimplex.map (SimplexCategory.δ (n := 0) 1)) =
        fst K.obj (Δ[0] : SSet.{u}) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · simp only [whiskerLeft_snd, Category.assoc, SSet.ι₀, lift_snd]
        change snd K.obj Δ[0] ≫ SSet.stdSimplex.δ (n := 0) 1 = _
        rw [stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const]
    rw [hι, Category.assoc, H.h₀]
  have h1 : ((ihom K.obj).obj L.obj).map (SimplexCategory.δ 0).op edge =
      kanHomVertex (K := K) (L := L) g := by
    rw [kanHomVertex_eq_yoneda]
    change ((ihom K.obj).obj L.obj).map (SimplexCategory.δ 0).op (SSet.yonedaEquiv e) = _
    rw [SSet.yonedaEquiv_naturality]
    apply congrArg SSet.yonedaEquiv
    rw [← curry_natural_left]
    apply congrArg MonoidalClosed.curry
    have hι : (K.obj ◁ SSet.stdSimplex.map (SimplexCategory.δ (n := 0) 0)) =
        fst K.obj (Δ[0] : SSet.{u}) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp only [whiskerLeft_snd, Category.assoc, SSet.ι₁, lift_snd]
        change snd K.obj Δ[0] ≫ SSet.stdSimplex.δ (n := 0) 0 = _
        rw [stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const]
    rw [hι, Category.assoc, H.h₁]
  exact SSet.π₀.sound ⟨edge, h0, h1⟩

private theorem kanComponent_iso_of_weakEquivalence {K L : KanCat.{u}} (f : K.obj ⟶ L.obj)
    (hf : simplicialGeometricWeakEquivalences f) :
    Nonempty ((SimplicialComponents.of (C := KanCat.{u}) K) ≅
      (SimplicialComponents.of (C := KanCat.{u}) L)) := by
  have : K.obj.KanComplex := K.property
  have : L.obj.KanComplex := L.property
  obtain ⟨g, ⟨Hfg⟩, ⟨Hgf⟩⟩ :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf)
  let mf : K ⟶ L := ObjectProperty.homMk f
  let mg : L ⟶ K := ObjectProperty.homMk g
  have hcomp {A B C : KanCat.{u}} (u : A ⟶ B) (v : B ⟶ C) :
      SimplicialComponents.homMk (C := KanCat.{u}) (kanHomVertex u.hom) ≫
        SimplicialComponents.homMk (C := KanCat.{u}) (kanHomVertex v.hom) =
      SimplicialComponents.homMk (C := KanCat.{u}) (kanHomVertex (u.hom ≫ v.hom)) := by
    rw [SimplicialComponents.homMk_comp]
    have hc := eHomEquiv_comp SSet.{u} u v
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋0⦌)) PUnit.unit
    exact congrArg SimplicialComponents.homMk hpt.symm
  have hid (A : KanCat.{u}) :
      SimplicialComponents.homMk (C := KanCat.{u}) (kanHomVertex (𝟙 A.obj)) =
        𝟙 (SimplicialComponents.of (C := KanCat.{u}) A) := by
    rw [← SimplicialComponents.homMk_id]
    have hi := eHomEquiv_id SSet.{u} A
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋0⦌)) PUnit.unit
    exact congrArg SimplicialComponents.homMk hpt
  refine ⟨{
    hom := SimplicialComponents.homMk (C := KanCat.{u}) (kanHomVertex mf.hom)
    inv := SimplicialComponents.homMk (C := KanCat.{u}) (kanHomVertex mg.hom)
    hom_inv_id := by
      rw [hcomp mf mg, ← hid K]
      exact (SimplicialComponents.homEquiv K K).injective (kanHomVertex_pi0_eq_of_homotopy Hfg)
    inv_hom_id := by
      rw [hcomp mg mf, ← hid L]
      exact (SimplicialComponents.homEquiv L L).injective (kanHomVertex_pi0_eq_of_homotopy Hgf) }⟩

/-- `cwSingularToKan` is essentially surjective: every Kan complex `K` is weakly
equivalent to `Sing |K|`, where `|K|` is a classical CW complex. -/
theorem cwSingularToKan_isEssentiallySurjective :
    SimplicialFunctor.IsEssentiallySurjective cwSingularToKan.{u} := by
  constructor
  intro y
  let K : KanCat.{u} := y
  let X : cwTopologicalCategory.{u} := realizationCWObj K.obj
  obtain ⟨e⟩ := kanComponent_iso_of_weakEquivalence (K := K) (L := cwSingularToKan.obj X)
    (cgGeometricRealizationAdjunction.unit.app K.obj)
    (cgGeometricRealization_unit_weakEquivalence K.obj)
  exact ⟨SimplicialComponents.of (C := ForgetEnrichment SSet.{u}
    (singularEnrichment cwTopologicalCategory.{u})) X, ⟨e.symm⟩⟩

/-- `cwSingularToKan` is an equivalence of simplicial categories
(HTT Definition 1.1.4.4). -/
theorem cwSingularToKan_isGeometricEquivalence :
    SimplicialFunctor.IsGeometricEquivalence cwSingularToKan.{u} :=
  (SimplicialFunctor.isGeometricEquivalence_iff cwSingularToKan.{u}).2
    ⟨cwSingularToKan_isFullyFaithful, cwSingularToKan_isEssentiallySurjective⟩

/-- The comparison map `N(CW) ⟶ N(Kan)` of HTT Remark 1.2.16.3, induced by
`cwSingularToKan` on simplicial nerves. -/
@[expose]
def cwToSpaces : cwSpaces.{u} ⟶ spaces.{u} :=
  SimplicialNerve.map cwSingularToKan.{u}

/-- **HTT Remark 1.2.16.3**: the canonical comparison `cwToSpaces : N(CW) ⟶ S = N(Kan)`
is a categorical equivalence of ∞-categories. -/
theorem cwToSpaces_isCategoricalEquivalence :
    SimplicialMap.IsCategoricalEquivalence cwToSpaces.{u} := by
  have : ∀ a b : ForgetEnrichment SSet.{u} (singularEnrichment cwTopologicalCategory.{u}),
      (a ⟶[SSet.{u}] b).KanComplex := fun a b ↦
    singularEnrichmentHom_kanComplex cwTopologicalCategory.{u} a b
  exact (SimplicialFunctor.isGeometricEquivalence_iff_simplicialNerve cwSingularToKan.{u}).1
    cwSingularToKan_isGeometricEquivalence

theorem cwToSpaces_isFullyFaithful :
    SimplicialMap.IsFullyFaithful cwToSpaces.{u} := by
  have : ∀ a b : ForgetEnrichment SSet.{u} (singularEnrichment cwTopologicalCategory.{u}),
      (a ⟶[SSet.{u}] b).KanComplex := fun a b ↦
    singularEnrichmentHom_kanComplex cwTopologicalCategory.{u} a b
  exact (SimplicialFunctor.isFullyFaithful_iff_simplicialNerve cwSingularToKan.{u}).1
    cwSingularToKan_isFullyFaithful

theorem cwToSpaces_isEssentiallySurjective :
    SimplicialMap.IsEssentiallySurjective cwToSpaces.{u} :=
  (SimplicialFunctor.isEssentiallySurjective_iff_simplicialNerve cwSingularToKan.{u}).1
    cwSingularToKan_isEssentiallySurjective

/-- On vertices, `cwToSpaces` sends a CW complex `X` to the Kan complex `Sing(X)`. -/
theorem spaces_vertexEquiv_cwToSpaces_app (X : cwTopologicalCategory.{u}) :
    (spaces.vertexEquiv
      (cwToSpaces.{u}.app (op ⦋0⦌) ((simplicialNerveVertexEquiv _).symm X))).obj =
      cgSingular.obj X.obj :=
  rfl

/-! ### Section 6: The reverse realization comparison `S = N(Kan) ⟶ N(CW)` -/

/-- The topological functor `|KanCat| ⟶ cwTopologicalCategory` sending a Kan complex
`K` to its geometric realization `|K|` (with its classical CW structure) and acting
on mapping spaces by `enrichedExpComparison cgGeometricRealization`. -/
@[expose]
def kanToCW :
    EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u}
      (cgRealizationEnrichment KanCat.{u}) cwTopologicalCategory.{u} where
  obj K := realizationCWObj K.obj
  map K L := enrichedExpComparison cgGeometricRealization K.obj L.obj
  map_id K := by
    let k : KanCat.{u} := K
    have h1 : (Functor.LaxMonoidal.ε cgGeometricRealization ≫
        cgGeometricRealization.map (MonoidalClosed.id k.obj)) ≫
      enrichedExpComparison cgGeometricRealization k.obj k.obj =
      MonoidalClosed.id (cgGeometricRealization.obj k.obj) := by
      rw [Category.assoc, ← MonoidalClosed.curry'_id k.obj, enrichedExpComparison_curry',
        cgGeometricRealization.map_id, MonoidalClosed.curry'_id]
    change (Functor.LaxMonoidal.ε cgGeometricRealization ≫
        cgGeometricRealization.map (eId SSet.{u} k.obj)) ≫
      enrichedExpComparison cgGeometricRealization k.obj k.obj =
      MonoidalClosed.id (cgGeometricRealization.obj k.obj)
    rw [eId_sSet_eq_monoidalClosed_id k.obj]
    exact h1
  map_comp K L M := by
    let k : KanCat.{u} := K
    let l : KanCat.{u} := L
    let m : KanCat.{u} := M
    change (Functor.LaxMonoidal.μ cgGeometricRealization ((ihom k.obj).obj l.obj)
          ((ihom l.obj).obj m.obj) ≫
        cgGeometricRealization.map (eComp SSet.{u} k.obj l.obj m.obj)) ≫
      enrichedExpComparison cgGeometricRealization k.obj m.obj =
      (enrichedExpComparison cgGeometricRealization k.obj l.obj ⊗ₘ
        enrichedExpComparison cgGeometricRealization l.obj m.obj) ≫
      MonoidalClosed.comp (cgGeometricRealization.obj k.obj)
        (cgGeometricRealization.obj l.obj) (cgGeometricRealization.obj m.obj)
    rw [eComp_sSet_eq_monoidalClosed_comp]
    exact enrichedExpComparison_comp cgGeometricRealization k.obj l.obj m.obj

private def toForgetEnrichment (C : Type v) [EnrichedCategory SSet.{u} C] :
    EnrichedFunctor SSet.{u} C (ForgetEnrichment SSet.{u} C) where
  obj x := x
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} x y z ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} x y z
    rw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]

private theorem toForgetEnrichment_isGeometricEquivalence
    (C : Type v) [EnrichedCategory SSet.{u} C] :
    SimplicialFunctor.IsGeometricEquivalence (toForgetEnrichment.{u, v} C) := by
  apply (EnrichedEquivalence.isEquivalence_iff _).mpr
  refine ⟨fun x y ↦ ?_, ⟨fun y ↦ ⟨ForgetEnrichment.of _ (show C from y), ⟨Iso.refl y⟩⟩⟩⟩
  change IsIso (toSimplicialGeometricHomotopyCategory.map (𝟙 _))
  exact inferInstance

/-- The simplicial functor `KanCat ⟶ Sing(CW)` obtained by composing the realization
unit `KanCat ⟶ Sing(|KanCat|)` with `Sing(kanToCW)`. -/
@[expose]
def kanToCWSingular :
    EnrichedFunctor SSet.{u} KanCat.{u}
      (ForgetEnrichment SSet.{u} (singularEnrichment cwTopologicalCategory.{u})) where
  obj K := realizationCWObj K.obj
  map K L := cgGeometricRealizationAdjunction.unit.app ((ihom K.obj).obj L.obj) ≫
    cgSingular.map (enrichedExpComparison cgGeometricRealization K.obj L.obj)
  map_id K := by
    have h := ((cgEnrichmentUnit KanCat.{u}).comp SSet.{u}
      (enrichedFunctorTransport cgSingular kanToCW.{u})).map_id K
    exact h
  map_comp K L M := by
    have h := ((cgEnrichmentUnit KanCat.{u}).comp SSet.{u}
      (enrichedFunctorTransport cgSingular kanToCW.{u})).map_comp K L M
    exact h

private theorem kanToCWSingular_eq_comp :
    kanToCWSingular.{u} =
      ((cgEnrichmentUnit KanCat.{u}).comp SSet.{u}
        (enrichedFunctorTransport cgSingular kanToCW.{u})).comp SSet.{u}
        (toForgetEnrichment _) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun K L ↦ ?_)
  change kanToCWSingular.map K L ≫ 𝟙 _ = ((_ ≫ _) ≫ 𝟙 _) ≫ 𝟙 _
  simp only [Category.comp_id]
  rfl

@[simp]
theorem kanToCWSingular_obj (K : KanCat.{u}) :
    kanToCWSingular.obj K = realizationCWObj K.obj :=
  rfl

/-- `kanToCWSingular` composed with `cwSingularToKan` induces a weak equivalence on
every hom object. -/
theorem kanToCWSingular_comp_cwSingularToKan_map_weakEquivalence (K L : KanCat.{u}) :
    simplicialGeometricWeakEquivalences
      ((kanToCWSingular.comp SSet.{u} cwSingularToKan.{u}).map K L) := by
  have : K.obj.KanComplex := K.property
  have : L.obj.KanComplex := L.property
  have : (cgSingular.obj (cgGeometricRealization.obj L.obj)).KanComplex :=
    cgSingular_kanComplex _
  let η := cgGeometricRealizationAdjunction.unit
  have hmap : (kanToCWSingular.comp SSet.{u} cwSingularToKan.{u}).map K L =
      η.app ((ihom K.obj).obj L.obj) ≫
        enrichedExpComparison (cgGeometricRealization ⋙ cgSingular) K.obj L.obj := by
    change (η.app ((ihom K.obj).obj L.obj) ≫
        cgSingular.map (enrichedExpComparison cgGeometricRealization K.obj L.obj)) ≫
      enrichedExpComparison cgSingular (cgGeometricRealization.obj K.obj)
        (cgGeometricRealization.obj L.obj) = _
    rw [Category.assoc,
      ← enrichedExpComparison_functor_comp cgGeometricRealization cgSingular]
  have hnat : (ihom K.obj).map (η.app L.obj) =
      η.app ((ihom K.obj).obj L.obj) ≫
        enrichedExpComparison (cgGeometricRealization ⋙ cgSingular) K.obj L.obj ≫
        (MonoidalClosed.pre (η.app K.obj)).app
          (cgSingular.obj (cgGeometricRealization.obj L.obj)) := by
    have h := enrichedExpComparison_naturality η K.obj L.obj
    rw [enrichedExpComparison_id] at h
    exact (Category.id_comp _).symm.trans h
  have hLHS : simplicialGeometricWeakEquivalences ((ihom K.obj).map (η.app L.obj)) :=
    simplicialGeometricWeakEquivalences_ihom_map_cgRealizationUnit K.obj L.obj
  have hPre : simplicialGeometricWeakEquivalences
      ((MonoidalClosed.pre (η.app K.obj)).app
        (cgSingular.obj (cgGeometricRealization.obj L.obj))) :=
    simplicialGeometricWeakEquivalences_pre_app _ (cgGeometricRealization_unit_weakEquivalence K.obj)
  have hTarget : simplicialGeometricWeakEquivalences
      (η.app ((ihom K.obj).obj L.obj) ≫
        enrichedExpComparison (cgGeometricRealization ⋙ cgSingular) K.obj L.obj) := by
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hLHS hPre ⊢
    have hComp : IsIso (toKanHomotopyCategory.map
        (η.app ((ihom K.obj).obj L.obj) ≫
          enrichedExpComparison (cgGeometricRealization ⋙ cgSingular) K.obj L.obj) ≫
        toKanHomotopyCategory.map
          ((MonoidalClosed.pre (η.app K.obj)).app
            (cgSingular.obj (cgGeometricRealization.obj L.obj)))) := by
      rw [← Functor.map_comp, Category.assoc, ← hnat]
      exact hLHS
    exact IsIso.of_isIso_comp_right _
      (toKanHomotopyCategory.map
        ((MonoidalClosed.pre (η.app K.obj)).app
          (cgSingular.obj (cgGeometricRealization.obj L.obj))))
  rw [hmap]
  exact hTarget

/-- `kanToCWSingular` is fully faithful. -/
theorem kanToCWSingular_isFullyFaithful :
    SimplicialFunctor.IsFullyFaithful kanToCWSingular.{u} := by
  rw [SimplicialFunctor.isFullyFaithful_iff_weakEquivalence]
  intro K L
  have hComp := kanToCWSingular_comp_cwSingularToKan_map_weakEquivalence K L
  have hRight : simplicialGeometricWeakEquivalences
      (cwSingularToKan.map (kanToCWSingular.obj K) (kanToCWSingular.obj L)) := by
    rw [kanToCWSingular_obj, kanToCWSingular_obj, cwSingularToKan_map]
    exact enrichedExpComparison_cgSingular_weakEquivalence (realizationCWObj K.obj)
      (cgGeometricRealization.obj L.obj)
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hComp hRight ⊢
  have hIso : IsIso (toKanHomotopyCategory.map (kanToCWSingular.map K L) ≫
      toKanHomotopyCategory.map
        (cwSingularToKan.map (kanToCWSingular.obj K) (kanToCWSingular.obj L))) := by
    rw [← Functor.map_comp]
    exact hComp
  exact IsIso.of_isIso_comp_right _
    (toKanHomotopyCategory.map
      (cwSingularToKan.map (kanToCWSingular.obj K) (kanToCWSingular.obj L)))

/-- `kanToCWSingular` is essentially surjective: every classical CW complex `X` is
homotopy equivalent to `|Sing X| = kanToCWSingular (Sing X)`. -/
theorem kanToCWSingular_isEssentiallySurjective :
    SimplicialFunctor.IsEssentiallySurjective kanToCWSingular.{u} := by
  have hTop : TopologicalCategory.IsEssentiallySurjective kanToCW.{u} := by
    constructor
    intro y
    let X : cwTopologicalCategory.{u} := y
    let K : KanCat.{u} := cwSingularToKan.obj X
    have hIso : Nonempty (TopologicalCategory.toHo (kanToCW.obj K) ≅
        TopologicalCategory.toHo X) :=
      (cwTopologicalCategory.nonempty_iso_iff_homotopyEquiv (kanToCW.obj K) X).2
        ⟨cwSingularCounitHomotopyEquiv X⟩
    obtain ⟨e⟩ := hIso
    exact ⟨TopologicalCategory.toHo (C := cgRealizationEnrichment KanCat.{u}) K, ⟨e⟩⟩
  have hSing : SimplicialFunctor.IsEssentiallySurjective
      (enrichedFunctorTransport cgSingular kanToCW.{u}) :=
    (TopologicalCategory.isEssentiallySurjective_iff_singular kanToCW.{u}).1 hTop
  have hMid : SimplicialFunctor.IsEssentiallySurjective
      ((cgEnrichmentUnit KanCat.{u}).comp SSet.{u}
        (enrichedFunctorTransport cgSingular kanToCW.{u})) :=
    (SimplicialFunctor.precomp_geometricEquivalence_iff (cgEnrichmentUnit KanCat.{u})
      (enrichedFunctorTransport cgSingular kanToCW.{u})
      (cgEnrichmentUnit_isGeometricEquivalence KanCat.{u})).2.2 hSing
  rw [kanToCWSingular_eq_comp]
  exact (SimplicialFunctor.postcomp_geometricEquivalence_iff _
    (toForgetEnrichment (singularEnrichment cwTopologicalCategory.{u}))
    (toForgetEnrichment_isGeometricEquivalence _)).2.2 hMid

/-- `kanToCWSingular` is an equivalence of simplicial categories. -/
theorem kanToCWSingular_isGeometricEquivalence :
    SimplicialFunctor.IsGeometricEquivalence kanToCWSingular.{u} :=
  (SimplicialFunctor.isGeometricEquivalence_iff kanToCWSingular.{u}).2
    ⟨kanToCWSingular_isFullyFaithful, kanToCWSingular_isEssentiallySurjective⟩

/-- The reverse comparison map `S = N(Kan) ⟶ N(CW)` induced by geometric realization. -/
@[expose]
def spacesToCW : spaces.{u} ⟶ cwSpaces.{u} :=
  SimplicialNerve.map kanToCWSingular.{u}

/-- **HTT Remark 1.2.16.3 (reverse direction)**: the realization comparison
`spacesToCW : S = N(Kan) ⟶ N(CW)` is a categorical equivalence of ∞-categories. -/
theorem spacesToCW_isCategoricalEquivalence :
    SimplicialMap.IsCategoricalEquivalence spacesToCW.{u} := by
  have : ∀ a b : ForgetEnrichment SSet.{u} (singularEnrichment cwTopologicalCategory.{u}),
      (a ⟶[SSet.{u}] b).KanComplex := fun a b ↦
    singularEnrichmentHom_kanComplex cwTopologicalCategory.{u} a b
  exact (SimplicialFunctor.isGeometricEquivalence_iff_simplicialNerve kanToCWSingular.{u}).1
    kanToCWSingular_isGeometricEquivalence

/-- On vertices, `spacesToCW` sends a Kan complex `K` to its realized CW complex `|K|`. -/
theorem cwSpaces_vertexEquiv_spacesToCW_app (K : KanCat.{u}) :
    (simplicialNerveVertexEquiv _)
      (spacesToCW.{u}.app (op ⦋0⦌) (spaces.ofKan K)) =
      realizationCWObj K.obj := by
  rfl

/-- `kanToCW` is an equivalence of topological categories from `|KanCat|` to
`cwTopologicalCategory`. -/
theorem kanToCW_isGeometricEquivalence :
    TopologicalCategory.IsGeometricEquivalence kanToCW.{u} := by
  change EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor kanToCW.{u})
  rw [TopologicalCategory.isGeometricEquivalence_iff_singular]
  have hComp : SimplicialFunctor.IsGeometricEquivalence kanToCWSingular.{u} :=
    kanToCWSingular_isGeometricEquivalence
  rw [kanToCWSingular_eq_comp] at hComp
  have hMidFF : SimplicialFunctor.IsFullyFaithful
      ((cgEnrichmentUnit KanCat.{u}).comp SSet.{u}
        (enrichedFunctorTransport cgSingular kanToCW.{u})) :=
    (SimplicialFunctor.postcomp_geometricEquivalence_iff _
      (toForgetEnrichment (singularEnrichment cwTopologicalCategory.{u}))
      (toForgetEnrichment_isGeometricEquivalence _)).1.1
        ((SimplicialFunctor.isGeometricEquivalence_iff _).1 hComp).1
  have hMidES : SimplicialFunctor.IsEssentiallySurjective
      ((cgEnrichmentUnit KanCat.{u}).comp SSet.{u}
        (enrichedFunctorTransport cgSingular kanToCW.{u})) :=
    (SimplicialFunctor.postcomp_geometricEquivalence_iff _
      (toForgetEnrichment (singularEnrichment cwTopologicalCategory.{u}))
      (toForgetEnrichment_isGeometricEquivalence _)).2.1
        ((SimplicialFunctor.isGeometricEquivalence_iff _).1 hComp).2
  exact (SimplicialFunctor.isGeometricEquivalence_iff _).2
    ⟨(SimplicialFunctor.precomp_geometricEquivalence_iff (cgEnrichmentUnit KanCat.{u})
      (enrichedFunctorTransport cgSingular kanToCW.{u})
      (cgEnrichmentUnit_isGeometricEquivalence KanCat.{u})).1.1 hMidFF,
     (SimplicialFunctor.precomp_geometricEquivalence_iff (cgEnrichmentUnit KanCat.{u})
      (enrichedFunctorTransport cgSingular kanToCW.{u})
      (cgEnrichmentUnit_isGeometricEquivalence KanCat.{u})).2.1 hMidES⟩

end ComparisonFunctors

end
end CWSpacesModelEquivalence
end HigherToposTheory
