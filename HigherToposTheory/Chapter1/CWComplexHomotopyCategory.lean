module

public import HigherToposTheory.Chapter1.TopologicalHomotopyEquivalences
public import HigherToposTheory.Chapter1.GeometricHomotopyComparison
public import HigherToposTheory.Chapter1.ClassicalCWSkeleta
public import HigherToposTheory.Chapter1.ClassicalCWAttachments
public import HigherToposTheory.Chapter1.RealizationHausdorff
public import Mathlib.CategoryTheory.Localization.Predicate

import all HigherToposTheory.Chapter1.ClassicalCWAttachments
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.RealizedStandardProducts
import all HigherToposTheory.Chapter1.TopologicalCategories
import HigherToposTheory.Chapter1.GeometricHomotopyPoints
import HigherToposTheory.Chapter1.MappingPathFactorization
import HigherToposTheory.Chapter1.RealizedLiftingTests
import HigherToposTheory.Chapter1.RealizedOpenCells
import HigherToposTheory.Chapter1.RealizedSimplexBoundary
import HigherToposTheory.Chapter1.RealizedWhitehead
import HigherToposTheory.Chapter1.TopologicalEquivalences
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import Mathlib.CategoryTheory.LiftingProperties.Basic
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.Topology.CompactOpen

/-!
# The topological category of CW complexes and the homotopy category of spaces

[HTT Example 1.1.3.3, April 9, 2017, printed p. 16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=34),
together with the comparison to the localization construction of `H` and Whitehead's theorem in
[§1.1.3–§1.1.4, printed pp. 16–19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=34).

* `CWTopCat` is the topological category of classical CW complexes (`cwTopologicalCategory`),
  whose mapping spaces carry the compactly generated compact-open topology `cgFunctionSpace`.
* `HomotopyCategoryOfSpaces` is its homotopy category `h(CWTopCat)` (Definition 1.1.3.2), denoted
  `H` in HTT Example 1.1.3.3. Its morphisms are canonically identified with homotopy classes of
  continuous maps (`homEquivHomotopyClasses`).
* `classicalCWToAbstract` converts any classical Hausdorff CW complex to Mathlib's categorical
  `TopCat.CWComplex` via `ClassicalCWSkeleta` and `ClassicalCWAttachments`.
* `realizationClassicalCW` equips the geometric realization `|S|` of every simplicial set `S` with
  a classical CW complex structure whose `n`-cells are the nondegenerate `n`-simplices.
* `cwWhitehead` proves Whitehead's theorem for arbitrary classical CW complexes: postcomposition
  with any weak homotopy equivalence induces a bijection on homotopy classes out of any classical
  CW complex (`cw_postcomp_homotopyClasses_bijective`), and every weak homotopy equivalence between
  classical CW complexes admits a continuous homotopy inverse.
* `homotopyCategoryOfSpacesEquivGeometric` proves that `H = h(CWTopCat)` is equivalent to the
  localization `GeometricHomotopyCategory` of `CG` at weak homotopy equivalences (and hence also to
  `SimplicialGeometricHomotopyCategory` via `homotopyCategoryOfSpacesEquivSimplicial`), and
  `cwApproximationFunctor_isLocalization` verifies that CW approximation `X ↦ |Sing X|` exhibits
  `H` as the localization of `CG` at weak homotopy equivalences.
-/

public section

open CategoryTheory Limits MonoidalCategory EnrichedCategory HomotopicalAlgebra
open Convexity Metric Opposite Set SSet Topology
open scoped MonoidalCategory Simplicial TopCat Topology ContinuousMap unitInterval

universe u

set_option autoImplicit false

namespace HigherToposTheory.CWComplexHomotopyCategory

noncomputable section

/-! ### Part 1: The topological category of CW complexes and its homotopy category `H` -/

/-- The topological category of CW complexes of HTT Example 1.1.3.3: objects are Hausdorff spaces
admitting a classical CW structure, and mapping spaces carry the compactly generated version of
the compact-open topology. Directly reuses `cwTopologicalCategory`. -/
abbrev CWTopCat : TopologicalCategory.{u, u + 1} :=
  cwTopologicalCategory.{u}

/-- **HTT Example 1.1.3.3**: the homotopy category of spaces `H`, defined as the homotopy category
`h(CWTopCat)` of the topological category of CW complexes (Definition 1.1.3.2). -/
abbrev HomotopyCategoryOfSpaces : Type (u + 1) :=
  TopologicalCategory.HomotopyCategory CWTopCat.{u}

/-- The setoid of homotopy equivalence of continuous maps `C(X, Y)`. -/
@[expose] def homotopicSetoid (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    Setoid C(X, Y) :=
  ⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩

/-- A Hausdorff space with a classical CW structure regarded as an object of `H`. -/
@[expose] def ofCW (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)] :
    HomotopyCategoryOfSpaces.{u} :=
  TopologicalCategory.toHo (cwTopologicalCategory.of X)

/-- The morphism in `H` represented by a continuous map between CW complexes. -/
@[expose] def homClass {X Y : HomotopyCategoryOfSpaces.{u}} (f : C(X.obj.obj, Y.obj.obj)) :
    X ⟶ Y :=
  TopologicalCategory.classOf (C := CWTopCat.{u}) f

/-- Two continuous maps between CW complexes represent the same morphism in `H` if and only if
they are homotopic. -/
theorem homClass_eq_iff {X Y : HomotopyCategoryOfSpaces.{u}}
    (f g : C(X.obj.obj, Y.obj.obj)) :
    homClass f = homClass g ↔ f.Homotopic g :=
  (TopologicalCategory.classOf_eq_iff (C := CWTopCat.{u}) f g).trans
    (cgFunctionSpace_joined_iff_homotopic f g)

/-- The identity continuous map represents the identity morphism in `H`. -/
@[simp] theorem homClass_id (X : HomotopyCategoryOfSpaces.{u}) :
    homClass (ContinuousMap.id X.obj.obj) = 𝟙 X :=
  (congrArg (TopologicalCategory.classOf (C := CWTopCat.{u}))
    (cgTopologicalSubcategory.cgFunction_identityPoint (P := IsClassicalCWSpace.{u}) X).symm).trans
    (TopologicalCategory.classOf_identityPoint (C := CWTopCat.{u}) X)

/-- Composition of continuous maps represents composition in `H`. -/
@[simp] theorem homClass_comp {X Y Z : HomotopyCategoryOfSpaces.{u}}
    (f : C(X.obj.obj, Y.obj.obj)) (g : C(Y.obj.obj, Z.obj.obj)) :
    homClass (g.comp f) = homClass f ≫ homClass g :=
  (congrArg (TopologicalCategory.classOf (C := CWTopCat.{u}))
    (cgTopologicalSubcategory.cgFunction_composePoints (P := IsClassicalCWSpace.{u}) f g).symm).trans
    (TopologicalCategory.classOf_composePoints (C := CWTopCat.{u}) f g)

/-- Morphisms in `H` are canonically in bijection with homotopy classes of continuous maps
between the underlying CW complexes. -/
@[expose] def homEquivHomotopyClasses (X Y : HomotopyCategoryOfSpaces.{u}) :
    (X ⟶ Y) ≃ Quotient (homotopicSetoid X.obj.obj Y.obj.obj) where
  toFun := ZerothHomotopy.lift
    (fun f ↦ Quotient.mk (homotopicSetoid X.obj.obj Y.obj.obj) (cgFunction X.obj Y.obj f))
    fun f g p ↦ Quotient.sound ((cgFunctionSpace_joined_iff_homotopic f g).1 ⟨p⟩)
  invFun := Quotient.lift (s := homotopicSetoid X.obj.obj Y.obj.obj)
    (fun f : C(X.obj.obj, Y.obj.obj) ↦ homClass f)
    fun f g h ↦ (homClass_eq_iff f g).2 h
  left_inv a := by
    obtain ⟨f, rfl⟩ := ZerothHomotopy.mk_surjective a
    rfl
  right_inv a := by
    induction a using Quotient.ind with
    | _ f => rfl

@[simp] theorem homEquivHomotopyClasses_homClass {X Y : HomotopyCategoryOfSpaces.{u}}
    (f : C(X.obj.obj, Y.obj.obj)) :
    homEquivHomotopyClasses X Y (homClass f) =
      Quotient.mk (homotopicSetoid X.obj.obj Y.obj.obj) f :=
  rfl

@[simp] theorem homEquivHomotopyClasses_symm_mk {X Y : HomotopyCategoryOfSpaces.{u}}
    (f : C(X.obj.obj, Y.obj.obj)) :
    (homEquivHomotopyClasses X Y).symm (Quotient.mk (homotopicSetoid X.obj.obj Y.obj.obj) f) =
      homClass f :=
  rfl

@[simp] theorem homEquivHomotopyClasses_id (X : HomotopyCategoryOfSpaces.{u}) :
    homEquivHomotopyClasses X X (𝟙 X) =
      Quotient.mk (homotopicSetoid X.obj.obj X.obj.obj) (ContinuousMap.id X.obj.obj) := by
  rw [← homClass_id, homEquivHomotopyClasses_homClass]

theorem homEquivHomotopyClasses_comp {X Y Z : HomotopyCategoryOfSpaces.{u}}
    (f : C(X.obj.obj, Y.obj.obj)) (g : C(Y.obj.obj, Z.obj.obj)) :
    homEquivHomotopyClasses X Z (homClass f ≫ homClass g) =
      Quotient.mk (homotopicSetoid X.obj.obj Z.obj.obj) (g.comp f) := by
  rw [← homClass_comp, homEquivHomotopyClasses_homClass]

/-- A continuous map between CW complexes represents an isomorphism in `H` if and only if it is
a homotopy equivalence. -/
theorem isIso_homClass_iff_homotopyEquiv {X Y : HomotopyCategoryOfSpaces.{u}}
    (f : C(X.obj.obj, Y.obj.obj)) :
    IsIso (homClass f) ↔ ∃ e : X.obj.obj ≃ₕ Y.obj.obj, e.toFun = f :=
  cgTopologicalSubcategory.isIso_classOf_iff_homotopyEquiv (P := IsClassicalCWSpace.{u}) f

/-! ### Part 2: Classical CW complexes as categorical CW complexes -/

private def isInitialOfIsEmpty (X : TopCat.{u}) [IsEmpty X] : IsInitial X :=
  IsInitial.ofUniqueHom
    (fun _ ↦ TopCat.ofHom ⟨isEmptyElim, continuous_of_discreteTopology⟩)
    fun _ _ ↦ TopCat.ext fun x ↦ isEmptyElim x

/-- Every Hausdorff space equipped with a classical CW complex structure is a categorical
CW complex in Mathlib's sense (`TopCat.CWComplex`), via the skeletal filtration and disk
attachments of `ClassicalCWSkeleta` and `ClassicalCWAttachments`. -/
def classicalCWToAbstract (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] : TopCat.CWComplex (TopCat.of X) where
  F := classicalCWSkeletonDiagram X
  isoBot := by
    have hempty : IsEmpty (classicalCWSkeleton X 0) :=
      ⟨fun x ↦ by
        have h := x.property
        change x.val ∈ (CWComplex.skeletonLT (Set.univ : Set X) (0 : ℕ∞) : Set X) at h
        rw [CWComplex.skeletonLT_zero_eq_empty] at h
        exact h⟩
    exact (isInitialOfIsEmpty (TopCat.of (classicalCWSkeleton X 0))).uniqueUpToIso initialIsInitial
  incl := (classicalCWSkeletonCocone X).ι
  isColimit := classicalCWSkeletonIsColimit X
  fac := initialIsInitial.hom_ext _ _
  attachCells n _ := classicalCWAttachCells X n

/-! ### Part 3: Whitehead's theorem for classical CW complexes -/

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

private theorem hasLiftingProperty_of_cw {K : TopCat.{u}} (c : TopCat.CWComplex K)
    {E Z : TopCat.{u}} (q : E ⟶ Z)
    (hq : ∀ n : ℕ, HasLiftingProperty (TopCat.diskBoundaryInclusion.{u} n) q) :
    HasLiftingProperty (initial.to K) q := by
  let W : MorphismProperty TopCat.{u} := MorphismProperty.ofHoms fun _ : Unit ↦ q
  have hW {A B : TopCat.{u}} (f : A ⟶ B) : W.llp f ↔ HasLiftingProperty f q := by
    refine ⟨fun h ↦ h _ ⟨⟨⟩⟩, ?_⟩
    rintro h _ _ _ ⟨⟨⟩⟩
    exact h
  have h : W.llp.TransfiniteCompositionOfShape ℕ (initial.to K) :=
    { c.toTransfiniteCompositionOfShape with
      map_mem n hn := (hW _).2 (hasLiftingProperty_of_attachCells (c.attachCells n hn) q
        fun _ ↦ hq n) }
  exact (hW _).1 (W.llp.transfiniteCompositionsOfShape_le _ _ h.mem)

private theorem hasLiftingProperty_diskBoundary_mappingPathEnd {A B : TopCat.{u}}
    (f : A ⟶ B) (hf : IsWeakHomotopyEquivalence f.hom) (n : ℕ) :
    HasLiftingProperty (TopCat.diskBoundaryInclusion.{u} n) (mappingPathEnd f) := by
  let e := RealizedSimplex.boundaryArrowIso.{u} n
  have h1 : HasLiftingProperty (toTop.map (SSet.boundary.{u} n).ι) (mappingPathEnd f) :=
    mappingPathEnd_hasLiftingProperty f hf (SSet.boundary.{u} n).ι
  exact HasLiftingProperty.of_arrow_iso_left e (mappingPathEnd f)

/-- Surjectivity half of Whitehead's theorem: postcomposition by any weak homotopy equivalence
is surjective on homotopy classes of maps out of any classical CW complex. -/
theorem cw_postcomp_homotopic_surjective (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] {A B : TopCat.{u}} (f : A ⟶ B)
    (hf : IsWeakHomotopyEquivalence f.hom) (g : C(X, B)) :
    ∃ a : C(X, A), (f.hom.comp a).Homotopic g := by
  have : HasLiftingProperty (initial.to (TopCat.of X)) (mappingPathEnd f) :=
    hasLiftingProperty_of_cw (classicalCWToAbstract X) (mappingPathEnd f)
      (hasLiftingProperty_diskBoundary_mappingPathEnd f hf)
  let sq : CommSq (initial.to (mappingPathSpace f)) (initial.to (TopCat.of X))
      (mappingPathEnd f) (TopCat.ofHom g) := ⟨initialIsInitial.hom_ext _ _⟩
  let l : TopCat.of X ⟶ mappingPathSpace f := sq.lift
  let e := mappingPathHomotopyEquiv f
  refine ⟨e.invFun.comp l.hom, ?_⟩
  have hcomp : f.hom.comp (e.invFun.comp l.hom) =
      (mappingPathEnd f).hom.comp ((e.toFun.comp e.invFun).comp l.hom) := by
    ext x
    change f.hom (e.invFun (l.hom x)) = (mappingPathEnd f).hom (e.toFun (e.invFun (l.hom x)))
    rw [mappingPathHomotopyEquiv_toFun]
    exact (ConcreteCategory.congr_hom (mappingPathIncl_end f) (e.invFun (l.hom x))).symm
  rw [hcomp]
  have h1 : ((mappingPathEnd f).hom.comp ((e.toFun.comp e.invFun).comp l.hom)).Homotopic
      ((mappingPathEnd f).hom.comp ((ContinuousMap.id _).comp l.hom)) :=
    (ContinuousMap.Homotopic.refl (mappingPathEnd f).hom).comp
      (e.right_inv.comp (ContinuousMap.Homotopic.refl l.hom))
  have h2 : (mappingPathEnd f).hom.comp ((ContinuousMap.id _).comp l.hom) = g := by
    ext x
    exact ConcreteCategory.congr_hom sq.fac_right x
  rwa [h2] at h1

private def pathPullbackTarget {E B : TopCat.{u}} (q : E ⟶ B) : TopCat.{u} :=
  TopCat.of {p : (E × E) × C(I, B) // q p.1.1 = p.2 0 ∧ q p.1.2 = p.2 1}

private def pathPullbackMap {E B : TopCat.{u}} (q : E ⟶ B) :
    TopCat.of C(I, E) ⟶ pathPullbackTarget q :=
  TopCat.ofHom ⟨fun α ↦ ⟨((α 0, α 1), q.hom.comp α), ⟨rfl, rfl⟩⟩,
    (((continuous_eval_const 0).prodMk (continuous_eval_const 1)).prodMk
      (ContinuousMap.continuous_postcomp q.hom)).subtype_mk _⟩

private theorem hasLiftingProperty_diskBoundary_pathPullback {A B : TopCat.{u}}
    (f : A ⟶ B) (hf : IsWeakHomotopyEquivalence f.hom) (n : ℕ) :
    HasLiftingProperty (TopCat.diskBoundaryInclusion.{u} n)
      (pathPullbackMap (mappingPathEnd f)) := by
  let q := mappingPathEnd f
  have : HasLiftingProperty (toTop.map (Subcomplex.unionProd (boundary 1) (SSet.boundary.{u} n)).ι) q :=
    mappingPathEnd_hasLiftingProperty f hf _
  constructor
  intro u v sq
  let hD := RealizedSimplex.diskHomeo.{u} n
  let hS := RealizedSimplex.sphereHomeo.{u} n
  let f₀ : C(|(Δ[n] : SSet.{u})|, mappingPathSpace f) :=
    ⟨fun z ↦ (v (hD z)).val.1.1, continuous_subtype_val.fst.fst.comp (v.hom.continuous.comp hD.continuous)⟩
  let f₁ : C(|(Δ[n] : SSet.{u})|, mappingPathSpace f) :=
    ⟨fun z ↦ (v (hD z)).val.1.2, continuous_subtype_val.fst.snd.comp (v.hom.continuous.comp hD.continuous)⟩
  let uS : C(|(SSet.boundary.{u} n : SSet.{u})|, C(I, mappingPathSpace f)) := u.hom.comp hS
  let h : C(I × |(SSet.boundary.{u} n : SSet.{u})|, mappingPathSpace f) :=
    uS.uncurry.comp (Homeomorph.prodComm I |(SSet.boundary.{u} n : SSet.{u})|)
  let vD : C(|(Δ[n] : SSet.{u})|, C(I, B)) :=
    ⟨fun z ↦ (v (hD z)).val.2, continuous_subtype_val.snd.comp (v.hom.continuous.comp hD.continuous)⟩
  let H : C(I × |(Δ[n] : SSet.{u})|, B) :=
    vD.uncurry.comp (Homeomorph.prodComm I |(Δ[n] : SSet.{u})|)
  have hsq : ∀ a : |(SSet.boundary.{u} n : SSet.{u})|,
      hD (toTop.map (SSet.boundary.{u} n).ι a) = TopCat.diskBoundaryInclusion n (hS a) :=
    fun a ↦ ConcreteCategory.congr_hom (RealizedSimplex.boundary_disk_square.{u} n) a
  have hcomm : ∀ a : |(SSet.boundary.{u} n : SSet.{u})|,
      pathPullbackMap q (u (hS a)) = v (hD (toTop.map (SSet.boundary.{u} n).ι a)) := by
    intro a
    rw [hsq a]
    exact ConcreteCategory.congr_hom sq.w (hS a)
  have h₀ : ∀ a, h (0, a) = f₀ (toTop.map (SSet.boundary.{u} n).ι a) := by
    intro a
    exact congrArg (fun p : pathPullbackTarget q ↦ p.val.1.1) (hcomm a)
  have h₁ : ∀ a, h (1, a) = f₁ (toTop.map (SSet.boundary.{u} n).ι a) := by
    intro a
    exact congrArg (fun p : pathPullbackTarget q ↦ p.val.1.2) (hcomm a)
  have H₀ : ∀ b, H (0, b) = q (f₀ b) := fun b ↦ (v (hD b)).property.1.symm
  have H₁ : ∀ b, H (1, b) = q (f₁ b) := fun b ↦ (v (hD b)).property.2.symm
  have hSide : ∀ (t : I) (a : |(SSet.boundary.{u} n : SSet.{u})|),
      H (t, toTop.map (SSet.boundary.{u} n).ι a) = q (h (t, a)) := by
    intro t a
    exact (DFunLike.congr_fun (congrArg (fun p : pathPullbackTarget q ↦ p.val.2) (hcomm a)) t).symm
  obtain ⟨G, hG₀, hG₁, hGSide, hGq⟩ :=
    liftRealizedPrism (SSet.boundary.{u} n) q f₀ f₁ h H h₀ h₁ H₀ H₁ hSide
  let G' : C((𝔻 n : TopCat.{u}) × I, mappingPathSpace f) :=
    (G.comp ((Homeomorph.refl I).prodCongr hD.symm : C(I × (𝔻 n : TopCat.{u}), I × |(Δ[n] : SSet.{u})|))).comp
      (Homeomorph.prodComm (𝔻 n : TopCat.{u}) I : C((𝔻 n : TopCat.{u}) × I, I × (𝔻 n : TopCat.{u})))
  let l : (𝔻 n : TopCat.{u}) ⟶ TopCat.of C(I, mappingPathSpace f) :=
    TopCat.ofHom G'.curry
  refine CommSq.HasLift.mk' { l := l, fac_left := ?_, fac_right := ?_ }
  · apply TopCat.ext
    intro x
    apply ContinuousMap.ext
    intro t
    change G (t, hD.symm (TopCat.diskBoundaryInclusion n x)) = u x t
    have hx : hD.symm (TopCat.diskBoundaryInclusion n x) =
        toTop.map (SSet.boundary.{u} n).ι (hS.symm x) := by
      apply hD.injective
      rw [Homeomorph.apply_symm_apply, hsq, Homeomorph.apply_symm_apply]
    rw [hx, hGSide]
    change u (hS (hS.symm x)) t = u x t
    rw [Homeomorph.apply_symm_apply]
  · apply TopCat.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · change G (0, hD.symm x) = (v x).val.1.1
        rw [hG₀]
        change (v (hD (hD.symm x))).val.1.1 = (v x).val.1.1
        rw [Homeomorph.apply_symm_apply]
      · change G (1, hD.symm x) = (v x).val.1.2
        rw [hG₁]
        change (v (hD (hD.symm x))).val.1.2 = (v x).val.1.2
        rw [Homeomorph.apply_symm_apply]
    · apply ContinuousMap.ext
      intro t
      change q (G (t, hD.symm x)) = (v x).val.2 t
      rw [hGq]
      change (v (hD (hD.symm x))).val.2 t = (v x).val.2 t
      rw [Homeomorph.apply_symm_apply]

/-- Injectivity half of Whitehead's theorem: postcomposition by any weak homotopy equivalence
is injective on homotopy classes of maps out of any classical CW complex. -/
theorem cw_postcomp_homotopic_injective (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] {A B : TopCat.{u}} (f : A ⟶ B)
    (hf : IsWeakHomotopyEquivalence f.hom) (a b : C(X, A))
    (h : (f.hom.comp a).Homotopic (f.hom.comp b)) : a.Homotopic b := by
  let q := mappingPathEnd f
  have : HasLiftingProperty (initial.to (TopCat.of X)) (pathPullbackMap q) :=
    hasLiftingProperty_of_cw (classicalCWToAbstract X) (pathPullbackMap q)
      (hasLiftingProperty_diskBoundary_pathPullback f hf)
  obtain ⟨H⟩ := h
  let b₀ : C(X, mappingPathSpace f) := (mappingPathIncl f).hom.comp a
  let b₁ : C(X, mappingPathSpace f) := (mappingPathIncl f).hom.comp b
  let hCurry : C(X, C(I, B)) :=
    (H.toContinuousMap.comp (Homeomorph.prodComm X I)).curry
  let v : TopCat.of X ⟶ pathPullbackTarget q :=
    TopCat.ofHom ⟨fun x ↦ ⟨((b₀ x, b₁ x), hCurry x),
      ⟨(ConcreteCategory.congr_hom (mappingPathIncl_end f) (a x)).trans (H.map_zero_left x).symm,
       (ConcreteCategory.congr_hom (mappingPathIncl_end f) (b x)).trans (H.map_one_left x).symm⟩⟩,
      ((b₀.continuous.prodMk b₁.continuous).prodMk hCurry.continuous).subtype_mk _⟩
  let sq : CommSq (initial.to (TopCat.of C(I, mappingPathSpace f))) (initial.to (TopCat.of X))
      (pathPullbackMap q) v := ⟨initialIsInitial.hom_ext _ _⟩
  let l : C(X, C(I, mappingPathSpace f)) := sq.lift.hom
  let G : C(I × X, mappingPathSpace f) := l.uncurry.comp (Homeomorph.prodComm I X)
  let e := mappingPathHomotopyEquiv f
  have hmid : (e.invFun.comp b₀).Homotopic (e.invFun.comp b₁) := ⟨{
    toContinuousMap := e.invFun.comp G
    map_zero_left x := by
      have h0 := congrArg (fun p : pathPullbackTarget q ↦ p.val.1.1)
        (ConcreteCategory.congr_hom sq.fac_right x)
      change e.invFun (l x 0) = e.invFun (b₀ x)
      rw [show l x 0 = b₀ x from h0]
    map_one_left x := by
      have h1 := congrArg (fun p : pathPullbackTarget q ↦ p.val.1.2)
        (ConcreteCategory.congr_hom sq.fac_right x)
      change e.invFun (l x 1) = e.invFun (b₁ x)
      rw [show l x 1 = b₁ x from h1] }⟩
  have ha : (e.invFun.comp b₀).Homotopic a := by
    have h1 : ((e.invFun.comp e.toFun).comp a).Homotopic ((ContinuousMap.id A).comp a) :=
      e.left_inv.comp (ContinuousMap.Homotopic.refl a)
    simpa only [ContinuousMap.id_comp, ContinuousMap.comp_assoc, b₀, e,
      mappingPathHomotopyEquiv_toFun] using h1
  have hb : (e.invFun.comp b₁).Homotopic b := by
    have h1 : ((e.invFun.comp e.toFun).comp b).Homotopic ((ContinuousMap.id A).comp b) :=
      e.left_inv.comp (ContinuousMap.Homotopic.refl b)
    simpa only [ContinuousMap.id_comp, ContinuousMap.comp_assoc, b₁, e,
      mappingPathHomotopyEquiv_toFun] using h1
  exact ha.symm.trans (hmid.trans hb)

/-- For any classical CW complex `X` and any weak homotopy equivalence `f : A ⟶ B`, postcomposition
by `f` induces a bijection on homotopy classes of continuous maps `[X, A] → [X, B]`. -/
theorem cw_postcomp_homotopyClasses_bijective (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] {A B : TopCat.{u}} (f : A ⟶ B)
    (hf : IsWeakHomotopyEquivalence f.hom) :
    Function.Bijective
      (Quotient.map (sa := homotopicSetoid X A) (sb := homotopicSetoid X B)
        (fun g : C(X, A) ↦ f.hom.comp g)
        (fun _ _ h ↦ (ContinuousMap.Homotopic.refl f.hom).comp h)) := by
  constructor
  · intro u v huv
    induction u using Quotient.ind with
    | _ a =>
      induction v using Quotient.ind with
      | _ b =>
        exact Quotient.sound (cw_postcomp_homotopic_injective X f hf a b (Quotient.exact huv))
  · intro u
    induction u using Quotient.ind with
    | _ g =>
      obtain ⟨a, ha⟩ := cw_postcomp_homotopic_surjective X f hf g
      exact ⟨Quotient.mk (homotopicSetoid X A) a, Quotient.sound ha⟩

/-- **Whitehead's theorem for classical CW complexes** (HTT §1.1.3, p. 16): every weak homotopy
equivalence between classical CW complexes admits a continuous homotopy inverse. -/
def cwWhitehead {X Y : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [CWComplex (Set.univ : Set Y)]
    (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f) : X ≃ₕ Y :=
  let hg := cw_postcomp_homotopic_surjective Y (TopCat.ofHom f) hf (ContinuousMap.id Y)
  { toFun := f
    invFun := hg.choose
    left_inv := by
      apply cw_postcomp_homotopic_injective X (TopCat.ofHom f) hf
        (hg.choose.comp f) (ContinuousMap.id X)
      have hfg : (f.comp hg.choose).Homotopic (ContinuousMap.id Y) := hg.choose_spec
      change (f.comp (hg.choose.comp f)).Homotopic (f.comp (ContinuousMap.id X))
      simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp, ContinuousMap.comp_id] using
        hfg.comp (ContinuousMap.Homotopic.refl f)
    right_inv := hg.choose_spec }

@[simp] theorem cwWhitehead_toFun {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] [TopologicalSpace Y] [T2Space Y] [CWComplex (Set.univ : Set Y)]
    (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f) :
    (cwWhitehead f hf).toFun = f := by
  rfl

/-- A continuous map between CW complexes represents an isomorphism in `H` if and only if it is
a weak homotopy equivalence. -/
theorem isIso_homClass_iff_weakHomotopyEquivalence {X Y : HomotopyCategoryOfSpaces.{u}}
    (f : C(X.obj.obj, Y.obj.obj)) :
    IsIso (homClass f) ↔ IsWeakHomotopyEquivalence f := by
  rw [isIso_homClass_iff_homotopyEquiv]
  constructor
  · rintro ⟨e, rfl⟩
    exact isWeakHomotopyEquivalence_of_homotopyInverse e.toFun e.invFun
      e.left_inv.some e.right_inv.some
  · intro hf
    obtain ⟨hTX, ⟨hCX⟩⟩ := X.property
    obtain ⟨hTY, ⟨hCY⟩⟩ := Y.property
    exact ⟨cwWhitehead f hf, cwWhitehead_toFun f hf⟩

/-! ### Part 4: Every geometric realization is a classical CW complex -/

private def classicalBallToEuclidean (n : ℕ) :
    closedBall (0 : Fin n → ℝ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ((classicalCWDiskChart n).symm.image (closedBall (0 : Fin n → ℝ) 1)).trans
    (Homeomorph.setCongr (by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← classicalCWDiskChart_image_closedBall n] at hx
        obtain ⟨e, he, hxe⟩ := hx
        rw [← hxe, Homeomorph.symm_apply_apply]
        exact he
      · intro hy
        refine ⟨classicalCWDiskChart n y, ?_, Homeomorph.symm_apply_apply _ _⟩
        rw [← classicalCWDiskChart_image_closedBall n]
        exact ⟨y, hy, rfl⟩))

private theorem classicalBallToEuclidean_apply (n : ℕ) (x : closedBall (0 : Fin n → ℝ) 1) :
    (classicalBallToEuclidean n x).val = (classicalCWDiskChart n).symm x.val :=
  rfl

private def classicalBallToSimplex (n : ℕ) :
    closedBall (0 : Fin n → ℝ) 1 ≃ₜ StdSimplex ℝ (Fin (n + 1)) :=
  (classicalBallToEuclidean n).trans
    (Homeomorph.ulift.{0}.symm.trans
      ((RealizedSimplex.diskHomeo.{0} n).symm.trans ⦋n⦌.toTopHomeo.{0}))

private theorem classicalBallToSimplex_mem_boundaryPoints_iff (n : ℕ)
    (x : closedBall (0 : Fin n → ℝ) 1) :
    classicalBallToSimplex n x ∈ RealizedSimplex.boundaryPoints n ↔
      x.val ∈ sphere (0 : Fin n → ℝ) 1 := by
  let d : (𝔻 n : TopCat.{0}) := ULift.up (classicalBallToEuclidean n x)
  let z : |(Δ[n] : SSet.{0})| := (RealizedSimplex.diskHomeo.{0} n).symm d
  have hz : ⦋n⦌.toTopHomeo.{0} z = classicalBallToSimplex n x := rfl
  rw [← hz]
  change z ∈ ⦋n⦌.toTopHomeo.{0} ⁻¹' RealizedSimplex.boundaryPoints n ↔ _
  rw [← RealizedSimplex.range_boundary.{0} n]
  constructor
  · rintro ⟨y, hy⟩
    have hsq := ConcreteCategory.congr_hom (RealizedSimplex.boundary_disk_square.{0} n) y
    change RealizedSimplex.diskHomeo.{0} n (toTop.map (SSet.boundary.{0} n).ι y) =
      TopCat.diskBoundaryInclusion.{0} n (RealizedSimplex.sphereHomeo.{0} n y) at hsq
    rw [hy] at hsq
    have hdz : RealizedSimplex.diskHomeo.{0} n z = d :=
      (RealizedSimplex.diskHomeo.{0} n).apply_symm_apply d
    rw [hdz] at hsq
    have hmem : (classicalBallToEuclidean n x).val ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      have hval := congrArg (fun p : (𝔻 n : TopCat.{0}) ↦ p.down.val) hsq
      change (classicalBallToEuclidean n x).val =
        ((RealizedSimplex.sphereHomeo.{0} n y).down : sphere (0 : EuclideanSpace ℝ (Fin n)) 1).val at hval
      rw [hval]
      exact (RealizedSimplex.sphereHomeo.{0} n y).down.property
    rw [← classicalCWDiskChart_image_sphere n]
    refine ⟨(classicalBallToEuclidean n x).val, hmem, ?_⟩
    rw [classicalBallToEuclidean_apply, Homeomorph.apply_symm_apply]
  · intro hx
    have hmem : (classicalBallToEuclidean n x).val ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [← classicalCWDiskChart_image_sphere n] at hx
      obtain ⟨e, he, hxe⟩ := hx
      rw [classicalBallToEuclidean_apply, ← hxe, Homeomorph.symm_apply_apply]
      exact he
    let s : (∂𝔻 n : TopCat.{0}) := ULift.up ⟨(classicalBallToEuclidean n x).val, hmem⟩
    let y : |(SSet.boundary.{0} n : SSet.{0})| := (RealizedSimplex.sphereHomeo.{0} n).symm s
    refine ⟨y, (RealizedSimplex.diskHomeo.{0} n).injective ?_⟩
    have hsq := ConcreteCategory.congr_hom (RealizedSimplex.boundary_disk_square.{0} n) y
    change RealizedSimplex.diskHomeo.{0} n (toTop.map (SSet.boundary.{0} n).ι y) =
      TopCat.diskBoundaryInclusion.{0} n (RealizedSimplex.sphereHomeo.{0} n y) at hsq
    have hdz : RealizedSimplex.diskHomeo.{0} n z = d :=
      (RealizedSimplex.diskHomeo.{0} n).apply_symm_apply d
    have hsy : RealizedSimplex.sphereHomeo.{0} n y = s :=
      (RealizedSimplex.sphereHomeo.{0} n).apply_symm_apply s
    rw [hsq, hsy, hdz]
    rfl

private theorem classicalBallToSimplex_pos_iff (n : ℕ) (x : closedBall (0 : Fin n → ℝ) 1) :
    (∀ j, 0 < (classicalBallToSimplex n x).weights j) ↔ x.val ∈ ball (0 : Fin n → ℝ) 1 := by
  have h1 : (∀ j, 0 < (classicalBallToSimplex n x).weights j) ↔
      classicalBallToSimplex n x ∉ RealizedSimplex.boundaryPoints n := by
    rw [RealizedSimplex.mem_boundaryPoints]
    constructor
    · rintro h ⟨j, hj⟩
      exact (ne_of_gt (h j)) hj
    · intro h j
      exact lt_of_le_of_ne ((classicalBallToSimplex n x).nonneg j) fun hj ↦ h ⟨j, hj.symm⟩
  rw [h1, classicalBallToSimplex_mem_boundaryPoints_iff, ← closedBall_sdiff_ball, mem_sdiff,
    not_and_or, not_not]
  exact ⟨fun h ↦ h.resolve_left (not_not.2 x.property), fun h ↦ Or.inr h⟩

private def classicalBallToPositive (n : ℕ) :
    ball (0 : Fin n → ℝ) 1 ≃ₜ PositiveBarycentric n := by
  let f : ball (0 : Fin n → ℝ) 1 → PositiveBarycentric n :=
    fun x ↦ ⟨classicalBallToSimplex n ⟨x.val, ball_subset_closedBall x.property⟩,
      (classicalBallToSimplex_pos_iff n ⟨x.val, ball_subset_closedBall x.property⟩).2 x.property⟩
  let g : PositiveBarycentric n → ball (0 : Fin n → ℝ) 1 :=
    fun w ↦ ⟨((classicalBallToSimplex n).symm w.val).val,
      (classicalBallToSimplex_pos_iff n ((classicalBallToSimplex n).symm w.val)).1
        (by simpa using w.property)⟩
  exact {
    toFun := f
    invFun := g
    left_inv x := by
      dsimp only [f, g]
      exact Subtype.ext
        (congrArg (Subtype.val : closedBall (0 : Fin n → ℝ) 1 → Fin n → ℝ)
          ((classicalBallToSimplex n).symm_apply_apply
            ⟨x.val, ball_subset_closedBall x.property⟩))
    right_inv w := Subtype.ext ((classicalBallToSimplex n).apply_symm_apply w.val)
    continuous_toFun := ((classicalBallToSimplex n).continuous.comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp
      ((classicalBallToSimplex n).symm.continuous.comp continuous_subtype_val)).subtype_mk _ }

private def realizationCellMap (S : SSet.{u}) (n : ℕ) (i : S.nonDegenerate n) :
    PartialEquiv (Fin n → ℝ) |S| := by
  classical
  let openMap : ball (0 : Fin n → ℝ) 1 → |S| :=
    fun x ↦ realizationPoint i.val (classicalBallToPositive n x).val
  have hEmb : IsEmbedding openMap :=
    (isEmbedding_positive_realizationPoint i).comp (classicalBallToPositive n).isEmbedding
  let toFun : (Fin n → ℝ) → |S| := fun x ↦
    if hx : x ∈ closedBall 0 1 then realizationPoint i.val (classicalBallToSimplex n ⟨x, hx⟩)
    else realizationPoint i.val (classicalBallToSimplex n ⟨0, mem_closedBall_self zero_le_one⟩)
  let targetSet : Set |S| := Set.range openMap
  let invFun : |S| → (Fin n → ℝ) := fun z ↦
    if hz : z ∈ targetSet then (hz.choose : ball (0 : Fin n → ℝ) 1).val else 0
  exact {
    toFun := toFun
    invFun := invFun
    source := ball 0 1
    target := targetSet
    map_source' x hx := by
      refine ⟨⟨x, hx⟩, ?_⟩
      simp only [toFun, openMap, classicalBallToPositive, dite_eq_left (ball_subset_closedBall hx)]
      rfl
    map_target' z hz := by
      simp only [invFun, dite_eq_left hz]
      exact hz.choose.property
    left_inv' x hx := by
      have hz : toFun x ∈ targetSet := by
        refine ⟨⟨x, hx⟩, ?_⟩
        simp only [toFun, openMap, classicalBallToPositive, dite_eq_left (ball_subset_closedBall hx)]
        rfl
      simp only [invFun, dite_eq_left hz]
      have hEq : openMap hz.choose = openMap ⟨x, hx⟩ := by
        rw [hz.choose_spec]
        simp only [toFun, openMap, classicalBallToPositive, dite_eq_left (ball_subset_closedBall hx)]
        rfl
      exact congrArg Subtype.val (hEmb.injective hEq)
    right_inv' z hz := by
      have hmem : invFun z ∈ ball (0 : Fin n → ℝ) 1 := by
        simp only [invFun, dite_eq_left hz]
        exact hz.choose.property
      simp only [toFun, dite_eq_left (ball_subset_closedBall hmem)]
      have hval : (⟨invFun z, ball_subset_closedBall hmem⟩ : closedBall (0 : Fin n → ℝ) 1) =
          ⟨hz.choose.val, ball_subset_closedBall hz.choose.property⟩ := by
        apply Subtype.ext
        simp only [invFun, dite_eq_left hz]
      rw [hval]
      exact hz.choose_spec }

private theorem realizationCellMap_apply_of_mem (S : SSet.{u}) (n : ℕ) (i : S.nonDegenerate n)
    {x : Fin n → ℝ} (hx : x ∈ closedBall 0 1) :
    realizationCellMap S n i x = realizationPoint i.val (classicalBallToSimplex n ⟨x, hx⟩) := by
  classical
  change (if h : x ∈ closedBall 0 1 then _ else _) = _
  exact dite_eq_left hx

private theorem realizationCellMap_image_ball (S : SSet.{u}) (n : ℕ) (i : S.nonDegenerate n) :
    realizationCellMap S n i '' ball 0 1 =
      Set.range (fun w : PositiveBarycentric n ↦ realizationPoint i.val w.val) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [realizationCellMap_apply_of_mem S n i (ball_subset_closedBall hx)]
    exact ⟨classicalBallToPositive n ⟨x, hx⟩, rfl⟩
  · rintro ⟨w, rfl⟩
    let x := (classicalBallToPositive n).symm w
    refine ⟨x.val, x.property, ?_⟩
    rw [realizationCellMap_apply_of_mem S n i (ball_subset_closedBall x.property)]
    exact congrArg (realizationPoint i.val)
      (congrArg Subtype.val ((classicalBallToPositive n).apply_symm_apply w))

private theorem realizationCellMap_image_closedBall (S : SSet.{u}) (n : ℕ) (i : S.nonDegenerate n) :
    realizationCellMap S n i '' closedBall 0 1 = Set.range (realizationPoint i.val) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [realizationCellMap_apply_of_mem S n i hx]
    exact ⟨classicalBallToSimplex n ⟨x, hx⟩, rfl⟩
  · rintro ⟨w, rfl⟩
    let x := (classicalBallToSimplex n).symm w
    refine ⟨x.val, x.property, ?_⟩
    rw [realizationCellMap_apply_of_mem S n i x.property, Homeomorph.apply_symm_apply]

private theorem exists_face_weights_of_zero {n : ℕ} (w : StdSimplex ℝ (Fin (n + 2)))
    (j : Fin (n + 2)) (hj : w.weights j = 0) :
    ∃ v : StdSimplex ℝ (Fin (n + 1)), v.map (SimplexCategory.δ j).toOrderHom = w := by
  have hi := Fin.strictMono_succAbove j |>.injective
  obtain ⟨v, hv⟩ := (Finsupp.mem_range_mapDomain_iff j.succAbove hi w.weights).2 fun i h ↦ by
    have : i = j := by
      by_contra hne
      exact h (Fin.exists_succAbove_eq hne)
    simpa [this] using hj
  refine ⟨{
    weights := v
    nonneg i := by
      rw [← Finsupp.mapDomain_apply_of_injective hi v i, hv]
      exact w.nonneg _
    total := by
      rw [← w.total, ← hv, Finsupp.sum_mapDomain_index] <;> simp }, StdSimplex.ext hv⟩

/-- Every geometric realization `|S|` of a simplicial set `S` carries a classical CW complex
structure whose `n`-cells are the nondegenerate `n`-simplices of `S`. -/
@[instance_reducible]
def realizationClassicalCW (S : SSet.{u}) : CWComplex (Set.univ : Set |S|) where
  cell n := S.nonDegenerate n
  map := realizationCellMap S
  source_eq _ _ := rfl
  continuousOn n i := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_realizationPoint i.val).comp (classicalBallToSimplex n).continuous).congr
      fun x ↦ (realizationCellMap_apply_of_mem S n i x.property).symm
  continuousOn_symm n i := by
    let openMap : ball (0 : Fin n → ℝ) 1 → |S| :=
      fun x ↦ realizationPoint i.val (classicalBallToPositive n x).val
    have hEmb : IsEmbedding openMap :=
      (isEmbedding_positive_realizationPoint i).comp (classicalBallToPositive n).isEmbedding
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp hEmb.toHomeomorph.symm.continuous).congr fun z ↦ ?_
    change (hEmb.toHomeomorph.symm z).val = (realizationCellMap S n i).symm z.val
    have htarget : z.val ∈ (realizationCellMap S n i).target := z.property
    have hmem : (realizationCellMap S n i).symm z.val ∈ ball (0 : Fin n → ℝ) 1 :=
      (realizationCellMap S n i).map_target htarget
    have h1 : openMap (hEmb.toHomeomorph.symm z) = z.val :=
      congrArg Subtype.val (hEmb.toHomeomorph.apply_symm_apply z)
    have h2 : openMap ⟨(realizationCellMap S n i).symm z.val, hmem⟩ = z.val := by
      have hr := (realizationCellMap S n i).right_inv htarget
      rw [realizationCellMap_apply_of_mem S n i (ball_subset_closedBall hmem)] at hr
      exact hr
    exact congrArg (Subtype.val : ball (0 : Fin n → ℝ) 1 → Fin n → ℝ)
      (hEmb.injective (h1.trans h2.symm))
  pairwiseDisjoint' := by
    rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
    change Disjoint (realizationCellMap S n i '' ball 0 1) (realizationCellMap S m j '' ball 0 1)
    rw [realizationCellMap_image_ball, realizationCellMap_image_ball]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨w₁, rfl⟩ ⟨w₂, hEq⟩
    let p₁ : Σ s : S.N, PositiveBarycentric s.dim := ⟨SSet.N.mk i.val i.property, w₁⟩
    let p₂ : Σ s : S.N, PositiveBarycentric s.dim := ⟨SSet.N.mk j.val j.property, w₂⟩
    have hbij : p₁ = p₂ := (bijective_positive_realizationPoint S).1 hEq.symm
    have hN : SSet.N.mk i.val i.property = SSet.N.mk j.val j.property := congrArg Sigma.fst hbij
    have hSig : (⟨n, i.val⟩ : Σ d, S _⦋d⦌) = ⟨m, j.val⟩ :=
      congrArg (fun s : S.N ↦ (⟨s.dim, s.simplex⟩ : Σ d, S _⦋d⦌)) hN
    have hdim : n = m := congrArg Sigma.fst hSig
    subst hdim
    apply hne
    have hsimp : i.val = j.val := eq_of_heq (Sigma.mk.inj hSig).2
    exact congrArg (Sigma.mk n) (Subtype.ext hsimp)
  mapsTo' n i := by
    classical
    cases n with
    | zero =>
      refine ⟨fun _ ↦ ∅, ?_⟩
      rw [sphere_eq_empty_of_subsingleton one_ne_zero]
      exact mapsTo_empty _ _
    | succ k =>
      let faceDecomp (j : Fin (k + 2)) := S.exists_nonDegenerate (S.map (SimplexCategory.δ j).op i.val)
      let faceDim (j : Fin (k + 2)) : ℕ := (faceDecomp j).choose
      let faceMap (j : Fin (k + 2)) : ⦋k⦌ ⟶ ⦋faceDim j⦌ := (faceDecomp j).choose_spec.choose
      have faceEpi (j : Fin (k + 2)) : Epi (faceMap j) := (faceDecomp j).choose_spec.choose_spec.1
      let faceCell (j : Fin (k + 2)) : S.nonDegenerate (faceDim j) :=
        (faceDecomp j).choose_spec.choose_spec.2.choose
      have faceEq (j : Fin (k + 2)) :
          S.map (faceMap j).op (faceCell j).val = S.map (SimplexCategory.δ j).op i.val :=
        (faceDecomp j).choose_spec.choose_spec.2.choose_spec.symm
      have faceDim_le (j : Fin (k + 2)) : faceDim j ≤ k :=
        SimplexCategory.len_le_of_epi (faceMap j)
      let cellSet : (m : ℕ) → Finset (S.nonDegenerate m) := fun m ↦
        (Finset.univ : Finset (Fin (k + 2))).biUnion fun j ↦
          if h : faceDim j = m then {h ▸ faceCell j} else ∅
      refine ⟨cellSet, fun x hx ↦ ?_⟩
      have hxb : x ∈ closedBall (0 : Fin (k + 1) → ℝ) 1 := sphere_subset_closedBall hx
      rw [realizationCellMap_apply_of_mem S (k + 1) i hxb]
      let w := classicalBallToSimplex (k + 1) ⟨x, hxb⟩
      have hw : w ∈ RealizedSimplex.boundaryPoints (k + 1) :=
        (classicalBallToSimplex_mem_boundaryPoints_iff (k + 1) ⟨x, hxb⟩).2 hx
      rw [RealizedSimplex.mem_boundaryPoints] at hw
      obtain ⟨j, hj⟩ := hw
      obtain ⟨v, hv⟩ := exists_face_weights_of_zero w j hj
      refine mem_iUnion₂.2 ⟨faceDim j, Nat.lt_succ_of_le (faceDim_le j), ?_⟩
      refine mem_iUnion₂.2 ⟨faceCell j, ?_, ?_⟩
      · refine Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, ?_⟩
        rw [dite_eq_left rfl]
        exact Finset.mem_singleton_self _
      · rw [realizationCellMap_image_closedBall]
        refine ⟨v.map (faceMap j).toOrderHom, ?_⟩
        rw [← realizationPoint_map (faceMap j), faceEq j, realizationPoint_map (SimplexCategory.δ j), hv]
  closed' A _ hA := by
    apply (TopCat.isClosed_iff_of_isColimit _ (isColimitOfPreserves toTop (denseAtUliftYoneda S)) A).2
    rintro ⟨⟨m⟩, ⟨⟩, f⟩
    let f' : (Δ[m] : SSet.{u}) ⟶ S := f
    change IsClosed ((toTop.map f') ⁻¹' A)
    let x : S _⦋m⦌ := SSet.yonedaEquiv f'
    obtain ⟨d, φ, _, y, hy⟩ := S.exists_nonDegenerate x
    have hEq : f' = SSet.stdSimplex.map φ ≫ SSet.yonedaEquiv.symm y.val := by
      rw [SSet.yonedaEquiv_symm_naturality_left, ← hy]
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv f').symm
    have hEqTop : toTop.map f' =
        toTop.map (SSet.stdSimplex.map φ) ≫ toTop.map (SSet.yonedaEquiv.symm y.val) := by
      rw [hEq, Functor.map_comp]
    have hpre : (toTop.map f') ⁻¹' A =
        (toTop.map (SSet.stdSimplex.map φ)) ⁻¹'
          ((toTop.map (SSet.yonedaEquiv.symm y.val)) ⁻¹'
            (A ∩ realizationCellMap S d y '' closedBall 0 1)) := by
      rw [hEqTop]
      ext z
      rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, Set.mem_inter_iff]
      change toTop.map (SSet.yonedaEquiv.symm y.val) (toTop.map (SSet.stdSimplex.map φ) z) ∈ A ↔ _
      refine ⟨fun hz ↦ ⟨hz, ?_⟩, fun hz ↦ hz.1⟩
      rw [realizationCellMap_image_closedBall]
      refine ⟨⦋d⦌.toTopHomeo (toTop.map (SSet.stdSimplex.map φ) z), ?_⟩
      change toTop.map (SSet.yonedaEquiv.symm y.val) (⦋d⦌.toTopHomeo.symm _) = _
      rw [Homeomorph.symm_apply_apply]
    rw [hpre]
    exact ((hA d y).preimage (toTop.map (SSet.yonedaEquiv.symm y.val)).hom.continuous).preimage
      (toTop.map (SSet.stdSimplex.map φ)).hom.continuous
  union' := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨s, w, hw⟩ := exists_positive_realizationPoint S z
    refine mem_iUnion₂.2 ⟨s.dim, ⟨s.simplex, s.nonDegenerate⟩, ?_⟩
    rw [realizationCellMap_image_closedBall]
    exact ⟨w.val, hw⟩

/-- The geometric realization of any simplicial set as an object of `H`. Its underlying CG space
is definitionally `cgGeometricRealization.obj S`. -/
@[expose] def ofRealization (S : SSet.{u}) : HomotopyCategoryOfSpaces.{u} :=
  ⟨cgGeometricRealization.obj S, ⟨t2Space_realization S, ⟨realizationClassicalCW S⟩⟩⟩

theorem ofRealization_obj (S : SSet.{u}) :
    (ofRealization S).obj = cgGeometricRealization.obj S :=
  rfl

/-! ### Part 5: Equivalence of `H` with the localization of `CG` at weak homotopy equivalences -/

private abbrev cgUnitInterval : CompactlyGeneratedWeakHausdorff.{u} :=
  ⟨CompactlyGenerated.of (ULift.{u} I), isWeakHausdorff_of_t2 _⟩

/-- Homotopic continuous maps between CGWH spaces become equal after localization at weak
homotopy equivalences. -/
theorem toGeometricHomotopyCategory_map_eq_of_homotopic
    {X Y : CompactlyGeneratedWeakHausdorff.{u}} {f g : C(X.obj, Y.obj)} (h : f.Homotopic g) :
    toGeometricHomotopyCategory.map (cgHom f) = toGeometricHomotopyCategory.map (cgHom g) := by
  obtain ⟨H⟩ := h
  let L := toGeometricHomotopyCategory.{u}
  let Hcg : cgUnitInterval.{u} ⊗ X ⟶ Y :=
    cgHom (@ContinuousMap.mk (cgUnitInterval.{u} ⊗ X).obj Y.obj _ _
      (fun p ↦ H (p.1.down, p.2))
      (@continuous_le_dom _ _ (fun p : cgUnitInterval.{u}.obj × X.obj ↦ H (p.1.down, p.2))
        instTopologicalSpaceProd (cgUnitInterval.{u} ⊗ X).obj.toTop.str _
        (compactGeneration_refines _)
        (H.continuous.comp (continuous_uliftDown.prodMap continuous_id))))
  let i₀ : cgPoint.{u} ⟶ cgUnitInterval.{u} := cgPointMap (X := cgUnitInterval.{u}) (ULift.up 0)
  let i₁ : cgPoint.{u} ⟶ cgUnitInterval.{u} := cgPointMap (X := cgUnitInterval.{u}) (ULift.up 1)
  have h01 : L.map i₀ = L.map i₁ := by
    refine (localizedPoint_eq_iff (X := cgUnitInterval.{u}) L (ULift.up 0) (ULift.up 1)).2 ⟨{
      toFun t := ULift.up t
      continuous_toFun := continuous_uliftUp
      source' := rfl
      target' := rfl }⟩
  have hlift (t : I) : (λ_ X).inv ≫ (cgPointMap (X := cgUnitInterval.{u}) (ULift.up t) ⊗ₘ 𝟙 X) =
      CartesianMonoidalCategory.lift (cgHom (ContinuousMap.const X.obj (ULift.up t))) (𝟙 X) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.lift_fst]
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro _
      rfl
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.lift_snd, Category.comp_id,
        ← CartesianMonoidalCategory.leftUnitor_hom X, Iso.inv_hom_id]
  have hf : (λ_ X).inv ≫ (i₀ ⊗ₘ 𝟙 X) ≫ Hcg = cgHom f := by
    rw [← Category.assoc, hlift 0]
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact H.map_zero_left x
  have hg : (λ_ X).inv ≫ (i₁ ⊗ₘ 𝟙 X) ≫ Hcg = cgHom g := by
    rw [← Category.assoc, hlift 1]
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact H.map_one_left x
  have hten : L.map (i₀ ⊗ₘ 𝟙 X) = L.map (i₁ ⊗ₘ 𝟙 X) := by
    have h0 := Functor.LaxMonoidal.μ_natural L i₀ (𝟙 X)
    have h1 := Functor.LaxMonoidal.μ_natural L i₁ (𝟙 X)
    rw [h01] at h0
    exact (cancel_epi (Functor.LaxMonoidal.μ L cgPoint.{u} X)).1 (h0.symm.trans h1)
  rw [← hf, ← hg, L.map_comp, L.map_comp, L.map_comp, L.map_comp, hten]

/-- The canonical comparison functor from `H = h(CWTopCat)` to `GeometricHomotopyCategory`, the
localization of `CG` at weak homotopy equivalences. -/
@[expose] def toGeometricHomotopyCategoryFunctor :
    HomotopyCategoryOfSpaces.{u} ⥤ GeometricHomotopyCategory.{u} where
  obj X := toGeometricHomotopyCategory.obj X.obj
  map {X Y} := ZerothHomotopy.lift
    (fun f ↦ toGeometricHomotopyCategory.map (cgHom (cgFunction X.obj Y.obj f)))
    fun f g p ↦ toGeometricHomotopyCategory_map_eq_of_homotopic
      ((cgFunctionSpace_joined_iff_homotopic f g).1 ⟨p⟩)
  map_id X := by
    rw [← homClass_id]
    exact toGeometricHomotopyCategory.map_id X.obj
  map_comp {X Y Z} a b := by
    obtain ⟨f, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨g, rfl⟩ := ZerothHomotopy.mk_surjective b
    change toGeometricHomotopyCategory.map (cgHom (cgFunction X.obj Z.obj
        (TopologicalCategory.composePoints (C := CWTopCat.{u}) f g))) = _
    rw [cgTopologicalSubcategory.cgFunction_composePoints (P := IsClassicalCWSpace.{u}) f g]
    exact toGeometricHomotopyCategory.map_comp (cgHom (cgFunction X.obj Y.obj f))
      (cgHom (cgFunction Y.obj Z.obj g))

@[simp] theorem toGeometricHomotopyCategoryFunctor_obj (X : HomotopyCategoryOfSpaces.{u}) :
    toGeometricHomotopyCategoryFunctor.obj X = toGeometricHomotopyCategory.obj X.obj :=
  rfl

@[simp] theorem toGeometricHomotopyCategoryFunctor_map {X Y : HomotopyCategoryOfSpaces.{u}}
    (f : C(X.obj.obj, Y.obj.obj)) :
    toGeometricHomotopyCategoryFunctor.map (homClass f) =
      toGeometricHomotopyCategory.map (cgHom f) :=
  rfl

/-- The CW approximation functor `θ : CG ⥤ H` of HTT §1.1.3 (p. 16), sending a CGWH space `X`
to the CW complex `|Sing X|` in `H`. -/
@[expose] def cwApproximationFunctor :
    CompactlyGeneratedWeakHausdorff.{u} ⥤ HomotopyCategoryOfSpaces.{u} where
  obj X := ofRealization (cgSingular.obj X)
  map {X Y} f :=
    homClass (X := ofRealization (cgSingular.obj X)) (Y := ofRealization (cgSingular.obj Y))
      (cgContinuousMap (cgGeometricRealization.map (cgSingular.map f)))
  map_id X := by
    have h : cgContinuousMap (cgGeometricRealization.map (cgSingular.map (𝟙 X))) =
        ContinuousMap.id (cgGeometricRealization.obj (cgSingular.obj X)).obj := by
      rw [cgSingular.map_id, cgGeometricRealization.map_id]
      rfl
    exact (congrArg (homClass (X := ofRealization (cgSingular.obj X))
      (Y := ofRealization (cgSingular.obj X))) h).trans (homClass_id _)
  map_comp {X Y Z} f g := by
    let f' : C((ofRealization (cgSingular.obj X)).obj.obj, (ofRealization (cgSingular.obj Y)).obj.obj) :=
      cgContinuousMap (cgGeometricRealization.map (cgSingular.map f))
    let g' : C((ofRealization (cgSingular.obj Y)).obj.obj, (ofRealization (cgSingular.obj Z)).obj.obj) :=
      cgContinuousMap (cgGeometricRealization.map (cgSingular.map g))
    have h : cgContinuousMap (cgGeometricRealization.map (cgSingular.map (f ≫ g))) = g'.comp f' := by
      rw [cgSingular.map_comp, cgGeometricRealization.map_comp]
      rfl
    exact (congrArg (homClass (X := ofRealization (cgSingular.obj X))
      (Y := ofRealization (cgSingular.obj Z))) h).trans
      (homClass_comp (X := ofRealization (cgSingular.obj X))
        (Y := ofRealization (cgSingular.obj Y))
        (Z := ofRealization (cgSingular.obj Z)) f' g')

/-- CW approximation `θ : CG ⥤ H` carries every weak homotopy equivalence in `CG` to an
isomorphism in `H`. -/
theorem cgWeakEquivalences_isInvertedBy_cwApproximationFunctor :
    cgWeakEquivalences.{u}.IsInvertedBy cwApproximationFunctor := by
  intro X Y f hf
  have h1 : simplicialGeometricWeakEquivalences (cgSingular.map f) :=
    (cgSingular_weakEquivalence_iff f).2 hf
  have h2 : cgWeakEquivalences (cgGeometricRealization.map (cgSingular.map f)) :=
    (cgGeometricRealization_weakEquivalence_iff _).2 h1
  exact (isIso_homClass_iff_weakHomotopyEquivalence
    (X := ofRealization (cgSingular.obj X)) (Y := ofRealization (cgSingular.obj Y))
    (cgContinuousMap (cgGeometricRealization.map (cgSingular.map f)))).2
    ((cgWeakEquivalences_iff _).1 h2)

/-- The functor from `GeometricHomotopyCategory` to `H = h(CWTopCat)` induced by CW approximation
via the universal property of localization. -/
@[expose] def fromGeometricHomotopyCategoryFunctor :
    GeometricHomotopyCategory.{u} ⥤ HomotopyCategoryOfSpaces.{u} :=
  Localization.lift cwApproximationFunctor.{u}
    cgWeakEquivalences_isInvertedBy_cwApproximationFunctor toGeometricHomotopyCategory

private instance : Localization.Lifting toGeometricHomotopyCategory.{u} cgWeakEquivalences.{u}
    cwApproximationFunctor.{u} fromGeometricHomotopyCategoryFunctor.{u} :=
  Localization.liftingLift _ _ _

/-- The natural isomorphism identifying `toGeometricHomotopyCategory ⋙ fromGeometricHomotopyCategoryFunctor`
with CW approximation `θ : CG ⥤ H`. -/
def fromGeometricHomotopyCategoryFunctorIso :
    toGeometricHomotopyCategory.{u} ⋙ fromGeometricHomotopyCategoryFunctor.{u} ≅
      cwApproximationFunctor.{u} :=
  Localization.Lifting.iso toGeometricHomotopyCategory cgWeakEquivalences _ _

/-- The natural isomorphism `toGeometricHomotopyCategoryFunctor ⋙ fromGeometricHomotopyCategoryFunctor ≅ 𝟭 H`,
induced by the CW approximation counit `|Sing X| ⟶ X` (which is an isomorphism in `H` by
Whitehead's theorem). -/
def cwCounitNatIso :
    toGeometricHomotopyCategoryFunctor.{u} ⋙ fromGeometricHomotopyCategoryFunctor.{u} ≅
      𝟭 HomotopyCategoryOfSpaces.{u} :=
  NatIso.ofComponents (fun X ↦
    let e1 : fromGeometricHomotopyCategoryFunctor.obj (toGeometricHomotopyCategory.obj X.obj) ≅
        cwApproximationFunctor.obj X.obj :=
      fromGeometricHomotopyCategoryFunctorIso.app X.obj
    let ε : cwApproximationFunctor.obj X.obj ⟶ X :=
      homClass (X := ofRealization (cgSingular.obj X.obj)) (Y := X)
        (cgContinuousMap (cgGeometricRealizationAdjunction.counit.app X.obj))
    have hε : IsIso ε :=
      (isIso_homClass_iff_weakHomotopyEquivalence
        (X := ofRealization (cgSingular.obj X.obj)) (Y := X)
        (cgContinuousMap (cgGeometricRealizationAdjunction.counit.app X.obj))).2
        ((cgWeakEquivalences_iff _).1 (cgGeometricRealization_counit_weakEquivalence X.obj))
    e1 ≪≫ @asIso _ _ _ _ ε hε) fun {X Y} a ↦ by
      obtain ⟨f, rfl⟩ := ZerothHomotopy.mk_surjective a
      dsimp only [Functor.comp_map, Functor.id_map, Iso.trans_hom, asIso_hom]
      change fromGeometricHomotopyCategoryFunctor.map (toGeometricHomotopyCategory.map (cgHom f)) ≫
          (fromGeometricHomotopyCategoryFunctorIso.hom.app Y.obj ≫
            homClass (X := ofRealization (cgSingular.obj Y.obj)) (Y := Y)
              (cgContinuousMap (cgGeometricRealizationAdjunction.counit.app Y.obj))) =
        (fromGeometricHomotopyCategoryFunctorIso.hom.app X.obj ≫
          homClass (X := ofRealization (cgSingular.obj X.obj)) (Y := X)
            (cgContinuousMap (cgGeometricRealizationAdjunction.counit.app X.obj))) ≫
          homClass f
      have hnat := fromGeometricHomotopyCategoryFunctorIso.hom.naturality (cgHom f)
      dsimp at hnat
      calc
        fromGeometricHomotopyCategoryFunctor.map (toGeometricHomotopyCategory.map (cgHom f)) ≫
            (fromGeometricHomotopyCategoryFunctorIso.hom.app Y.obj ≫
              homClass (X := ofRealization (cgSingular.obj Y.obj)) (Y := Y)
                (cgContinuousMap (cgGeometricRealizationAdjunction.counit.app Y.obj)))
          = (fromGeometricHomotopyCategoryFunctor.map (toGeometricHomotopyCategory.map (cgHom f)) ≫
              fromGeometricHomotopyCategoryFunctorIso.hom.app Y.obj) ≫
              homClass (X := ofRealization (cgSingular.obj Y.obj)) (Y := Y)
                (cgContinuousMap (cgGeometricRealizationAdjunction.counit.app Y.obj)) :=
            (Category.assoc _ _ _).symm
        _ = (fromGeometricHomotopyCategoryFunctorIso.hom.app X.obj ≫
              cwApproximationFunctor.map (cgHom f)) ≫
              homClass (X := ofRealization (cgSingular.obj Y.obj)) (Y := Y)
                (cgContinuousMap (cgGeometricRealizationAdjunction.counit.app Y.obj)) :=
            congrArg (· ≫ _) hnat
        _ = fromGeometricHomotopyCategoryFunctorIso.hom.app X.obj ≫
              (cwApproximationFunctor.map (cgHom f) ≫
                homClass (X := ofRealization (cgSingular.obj Y.obj)) (Y := Y)
                  (cgContinuousMap (cgGeometricRealizationAdjunction.counit.app Y.obj))) :=
            Category.assoc _ _ _
        _ = fromGeometricHomotopyCategoryFunctorIso.hom.app X.obj ≫
              (homClass (X := ofRealization (cgSingular.obj X.obj)) (Y := X)
                (cgContinuousMap (cgGeometricRealizationAdjunction.counit.app X.obj)) ≫
                homClass f) := by
            congr 1
            let m₁ : C((ofRealization (cgSingular.obj X.obj)).obj.obj,
                (ofRealization (cgSingular.obj Y.obj)).obj.obj) :=
              cgContinuousMap (cgGeometricRealization.map (cgSingular.map (cgHom f)))
            let m₂ : C((ofRealization (cgSingular.obj Y.obj)).obj.obj, Y.obj.obj) :=
              cgContinuousMap (cgGeometricRealizationAdjunction.counit.app Y.obj)
            let m₃ : C((ofRealization (cgSingular.obj X.obj)).obj.obj, X.obj.obj) :=
              cgContinuousMap (cgGeometricRealizationAdjunction.counit.app X.obj)
            let m₄ : C(X.obj.obj, Y.obj.obj) := cgFunction X.obj Y.obj f
            have hcn : m₂.comp m₁ = m₄.comp m₃ :=
              congrArg cgContinuousMap (cgGeometricRealizationAdjunction.counit.naturality (cgHom f))
            exact (homClass_comp (X := ofRealization (cgSingular.obj X.obj))
              (Y := ofRealization (cgSingular.obj Y.obj)) (Z := Y) m₁ m₂).symm.trans
              ((congrArg (homClass (X := ofRealization (cgSingular.obj X.obj)) (Y := Y)) hcn).trans
                (homClass_comp (X := ofRealization (cgSingular.obj X.obj))
                  (Y := X) (Z := Y) m₃ m₄))
        _ = (fromGeometricHomotopyCategoryFunctorIso.hom.app X.obj ≫
              homClass (X := ofRealization (cgSingular.obj X.obj)) (Y := X)
                (cgContinuousMap (cgGeometricRealizationAdjunction.counit.app X.obj))) ≫
              homClass f :=
            (Category.assoc _ _ _).symm

/-- The natural isomorphism `fromGeometricHomotopyCategoryFunctor ⋙ toGeometricHomotopyCategoryFunctor ≅ 𝟭`,
obtained by descending the CW approximation counit along localization. -/
def geometricCounitNatIso :
    fromGeometricHomotopyCategoryFunctor.{u} ⋙ toGeometricHomotopyCategoryFunctor.{u} ≅
      𝟭 GeometricHomotopyCategory.{u} := by
  let L := toGeometricHomotopyCategory.{u}
  let α : cwApproximationFunctor.{u} ⋙ toGeometricHomotopyCategoryFunctor.{u} ≅ L :=
    NatIso.ofComponents (fun X ↦
      @asIso _ _ _ _ (L.map (cgGeometricRealizationAdjunction.counit.app X))
        (Localization.inverts L cgWeakEquivalences _ (cgGeometricRealization_counit_weakEquivalence X)))
      fun {X Y} f ↦ by
        change L.map (cgGeometricRealization.map (cgSingular.map f)) ≫
            L.map (cgGeometricRealizationAdjunction.counit.app Y) =
          L.map (cgGeometricRealizationAdjunction.counit.app X) ≫ L.map f
        rw [← L.map_comp, ← L.map_comp]
        exact congrArg L.map (cgGeometricRealizationAdjunction.counit.naturality f)
  let e : L ⋙ (fromGeometricHomotopyCategoryFunctor.{u} ⋙ toGeometricHomotopyCategoryFunctor.{u}) ≅
      L ⋙ 𝟭 GeometricHomotopyCategory.{u} :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight fromGeometricHomotopyCategoryFunctorIso toGeometricHomotopyCategoryFunctor ≪≫
      α ≪≫ L.rightUnitor.symm
  exact Localization.liftNatIso L cgWeakEquivalences
    (L ⋙ (fromGeometricHomotopyCategoryFunctor.{u} ⋙ toGeometricHomotopyCategoryFunctor.{u}))
    (L ⋙ 𝟭 GeometricHomotopyCategory.{u}) _ _ e

/-- **HTT Example 1.1.3.3 & §1.1.3 (p. 16)**: the homotopy category `H = h(CWTopCat)` of CW
complexes is canonically equivalent to `GeometricHomotopyCategory`, the localization of `CG` at
weak homotopy equivalences. -/
@[expose] def homotopyCategoryOfSpacesEquivGeometric :
    HomotopyCategoryOfSpaces.{u} ≌ GeometricHomotopyCategory.{u} :=
  CategoryTheory.Equivalence.mk toGeometricHomotopyCategoryFunctor.{u}
    fromGeometricHomotopyCategoryFunctor.{u}
    cwCounitNatIso.symm
    geometricCounitNatIso

/-- `H = h(CWTopCat)` is also canonically equivalent to `SimplicialGeometricHomotopyCategory`,
the localization of `SSet` at geometric weak equivalences (HTT §1.1.4, p. 19). -/
@[expose] def homotopyCategoryOfSpacesEquivSimplicial :
    HomotopyCategoryOfSpaces.{u} ≌ SimplicialGeometricHomotopyCategory.{u} :=
  homotopyCategoryOfSpacesEquivGeometric.{u}.trans geometricHomotopyCategoryEquivalence.{u}.symm

/-- **HTT §1.1.3 (p. 16)**: CW approximation `θ : CG ⥤ H` exhibits `H = h(CWTopCat)` as the
localization of `CG` at weak homotopy equivalences. -/
theorem cwApproximationFunctor_isLocalization :
    cwApproximationFunctor.{u}.IsLocalization cgWeakEquivalences.{u} :=
  Functor.IsLocalization.of_equivalence_target toGeometricHomotopyCategory.{u}
    cgWeakEquivalences.{u} cwApproximationFunctor.{u}
    homotopyCategoryOfSpacesEquivGeometric.{u}.symm
    fromGeometricHomotopyCategoryFunctorIso.{u}

end

end HigherToposTheory.CWComplexHomotopyCategory
