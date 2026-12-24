module

public import HigherToposTheory.Chapter2.HomotopySubcategories
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter6.NTopoi
public import HigherToposTheory.Chapter7.ClosedComplementSubtopos
public import Mathlib.Data.ENat.Basic

import HigherToposTheory.Chapter1.EquivalenceCore
import HigherToposTheory.Chapter3.CatInfinityTriangles
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Geometric morphisms of `n`-topoi, `Fun_*(X, Y)`, and `Top^R_n`

Formalization of
[HTT Definition 6.4.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=672)
(April 9, 2017, printed p. 654, PDF p. 672) uniformly for all ranks `0 ≤ n ≤ ∞` (`n : ENat`).

## Summary

- `IsTopos n X`: uniform `n`-topos predicate for `n : ENat`, unifying `IsNTopos k X` for finite
  `k : ℕ` (HTT Definition 6.4.1.1) and `IsInfinityTopos X` for `n = ⊤` (HTT Definition 6.1.0.4),
  together with invariance under categorical equivalence (`IsTopos.of_categoricalEquivalences`) and
  existence of finite limits (`IsTopos.admitsFiniteColimits_op`).
- `IsGeometricMorphism` and `funGeometric` (`Fun_*(X, Y)`): directly reuse
  `ClosedComplementSubtopos.IsGeometricMorphism` and `ClosedComplementSubtopos.geometricMorphisms`,
  together with the bundled structure `NToposGeometricMorphism` (matching `GeometricMorphism` at
  `n = ⊤`), closure under identities, composition, categorical equivalences, and homotopy, and
  full-subcategory / quasicategory / HTT §1.2.11 pullback characterizations of `Fun_*(X, Y)`.
- `topR n` (`Top^R_n ⊆ Cat_∞`): the subcategory of `largeCatInfinity` (`Cat_∞` in the large
  universe, HTT Remark 3.0.0.5) constructed via `homotopySubcategory` (HTT §1.2.11) whose objects
  are `n`-topoi and whose morphisms are geometric morphisms, together with its quasicategory
  structure, pullback identification (`topR_isoPullback`), decomposition
  `topR n = fullSubcategory ⊓ wideHomotopySubcategory` (`topR_eq_inf`), and exact vertex and edge
  characterizations (`mem_topR_obj_zero_iff`, `edge_mem_topR_iff`).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
  (exists_edge_of_homotopyCategory_hom edge_mem_equivalenceCore_iff_isIso_homMk)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial

universe u v w

namespace HigherToposTheory.NToposGeometricMorphisms

noncomputable section

/-! ### Section 1: Uniform `n`-topoi for `0 ≤ n ≤ ∞` -/

set_option linter.checkUnivs false in
/-- An `n`-topos for `0 ≤ n ≤ ∞` (`n : ENat`), unifying `IsNTopos k X` for finite `k : ℕ`
(HTT Definition 6.4.1.1) and `IsInfinityTopos X` for `n = ∞` (`⊤`, HTT Definition 6.1.0.4). -/
@[expose] def IsTopos (n : ENat) (X : SSet.{max (u + 1) v}) : Prop :=
  match n with
  | (k : ℕ) => IsNTopos.{u, v} k X
  | ⊤ => IsInfinityTopos.{u, v} X

@[simp]
theorem isTopos_coe_iff (k : ℕ) (X : SSet.{max (u + 1) v}) :
    IsTopos.{u, v} (k : ENat) X ↔ IsNTopos.{u, v} k X :=
  Iff.rfl

@[simp]
theorem isTopos_top_iff (X : SSet.{max (u + 1) v}) :
    IsTopos.{u, v} ⊤ X ↔ IsInfinityTopos.{u, v} X :=
  Iff.rfl

/-- Every `n`-topos (`0 ≤ n ≤ ∞`) is an ∞-category (quasicategory). -/
theorem IsTopos.quasicategory {n : ENat} {X : SSet.{max (u + 1) v}}
    (h : IsTopos.{u, v} n X) : X.Quasicategory := by
  cases n with
  | top => exact IsInfinityTopos.quasicategory_ambient h
  | coe k => exact IsNTopos.quasicategory h

/-- Every `n`-topos (`0 ≤ n ≤ ∞`) admits finite limits. -/
theorem IsTopos.admitsFiniteColimits_op {n : ENat} {X : SSet.{max (u + 1) v}}
    (h : IsTopos.{u, v} n X) : AdmitsFiniteColimits X.op := by
  cases n with
  | top => exact IsInfinityTopos.admitsFiniteColimits_op h
  | coe k => exact IsNTopos.admitsFiniteColimits_op h

/-- Invariance of being an `n`-topos (`0 ≤ n ≤ ∞`) under categorical equivalence. -/
theorem IsTopos.of_categoricalEquivalences {n : ENat} {X Y : SSet.{max (u + 1) v}}
    [Y.Quasicategory] (h : IsTopos.{u, v} n X) {e : X ⟶ Y} (he : categoricalEquivalences e) :
    IsTopos.{u, v} n Y := by
  cases n with
  | top => exact IsInfinityTopos.of_categoricalEquivalences h he
  | coe k => exact IsNTopos.of_categoricalEquivalences h he

/-- Equivalent ∞-categories are `n`-topoi together, for every `0 ≤ n ≤ ∞`. -/
theorem isTopos_iff_of_categoricalEquivalences {n : ENat} {X Y : SSet.{max (u + 1) v}}
    [X.Quasicategory] [Y.Quasicategory] {e : X ⟶ Y} (he : categoricalEquivalences e) :
    IsTopos.{u, v} n X ↔ IsTopos.{u, v} n Y := by
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hs : categoricalEquivalences s := (categoricalEquivalences_iff_exists_inverse s).2 ⟨e, h₂, h₁⟩
  exact ⟨fun h ↦ h.of_categoricalEquivalences he, fun h ↦ h.of_categoricalEquivalences hs⟩

/-! ### Section 2: Geometric morphisms and `Fun_*(X, Y)` -/

/-- **HTT Definition 6.4.5.1 (geometric morphism predicate)**: a functor `f_* : X ⟶ Y` is a
geometric morphism if it admits a left exact left adjoint `f^* : Y ⟶ X`. Reuses
`ClosedComplementSubtopos.IsGeometricMorphism` directly. -/
abbrev IsGeometricMorphism {X Y : SSet.{w}} (f : X ⟶ Y) : Prop :=
  ClosedComplementSubtopos.IsGeometricMorphism f

/-- **HTT Definition 6.4.5.1 (`Fun_*(X, Y)`)**: the full subcategory of `Fun(X, Y) = (ihom X).obj Y`
spanned by the geometric morphisms. Reuses `ClosedComplementSubtopos.geometricMorphisms` directly. -/
abbrev funGeometric (X Y : SSet.{w}) : ((ihom X).obj Y).Subcomplex :=
  ClosedComplementSubtopos.geometricMorphisms X Y

/-- `funGeometric` is definitionally `ClosedComplementSubtopos.geometricMorphisms`. -/
theorem funGeometric_eq_closedComplementSubtopos (X Y : SSet.{w}) :
    funGeometric X Y = ClosedComplementSubtopos.geometricMorphisms X Y :=
  rfl

set_option linter.checkUnivs false in
/-- Bundled geometric morphism between `n`-topoi (`0 ≤ n ≤ ∞`), carrying the pushforward `f_*`
together with a specified left exact left adjoint `f^*`. At `n = ⊤` this matches
`HigherToposTheory.GeometricMorphism`. -/
structure NToposGeometricMorphism (n : ENat) (X Y : SSet.{max (u + 1) v}) where
  /-- The source is an `n`-topos. -/
  sourceTopos : IsTopos.{u, v} n X
  /-- The target is an `n`-topos. -/
  targetTopos : IsTopos.{u, v} n Y
  /-- The pushforward (direct image) functor `f_* : X ⟶ Y`. -/
  pushforward : X ⟶ Y
  /-- The specified inverse image functor `f^* : Y ⟶ X`. -/
  inverseImage : Y ⟶ X
  /-- The inverse image is left adjoint to the pushforward. -/
  adjunction : IsQuasicategoryLeftAdjoint inverseImage pushforward
  /-- The inverse image is left exact. -/
  leftExact : IsLeftExact inverseImage

/-- The underlying pushforward of an `NToposGeometricMorphism` satisfies `IsGeometricMorphism`. -/
theorem NToposGeometricMorphism.isGeometricMorphism {n : ENat} {X Y : SSet.{max (u + 1) v}}
    (φ : NToposGeometricMorphism.{u, v} n X Y) : IsGeometricMorphism φ.pushforward :=
  ⟨φ.inverseImage, φ.adjunction, φ.leftExact⟩

/-- Between `n`-topoi, a functor `f : X ⟶ Y` is the pushforward of an `NToposGeometricMorphism`
if and only if `IsGeometricMorphism f` holds. -/
theorem exists_nToposGeometricMorphism_iff {n : ENat} {X Y : SSet.{max (u + 1) v}}
    (hX : IsTopos.{u, v} n X) (hY : IsTopos.{u, v} n Y) (f : X ⟶ Y) :
    (∃ φ : NToposGeometricMorphism.{u, v} n X Y, φ.pushforward = f) ↔
      IsGeometricMorphism f := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact φ.isGeometricMorphism
  · rintro ⟨f', hadj, hlex⟩
    exact ⟨⟨hX, hY, f, f', hadj, hlex⟩, rfl⟩

/-- At `n = ∞` (`⊤`), `NToposGeometricMorphism` converts to `GeometricMorphism`. -/
@[expose] def NToposGeometricMorphism.toGeometricMorphism {X Y : SSet.{max (u + 1) v}}
    (φ : NToposGeometricMorphism.{u, v} ⊤ X Y) : GeometricMorphism.{u, v} X Y where
  sourceTopos := φ.sourceTopos
  targetTopos := φ.targetTopos
  pushforward := φ.pushforward
  inverseImage := φ.inverseImage
  adjunction := φ.adjunction
  leftExact := φ.leftExact

/-- Any `GeometricMorphism` of ∞-topoi is an `NToposGeometricMorphism` at rank `n = ∞` (`⊤`). -/
@[expose] def NToposGeometricMorphism.ofGeometricMorphism {X Y : SSet.{max (u + 1) v}}
    (φ : GeometricMorphism.{u, v} X Y) : NToposGeometricMorphism.{u, v} ⊤ X Y where
  sourceTopos := φ.sourceTopos
  targetTopos := φ.targetTopos
  pushforward := φ.pushforward
  inverseImage := φ.inverseImage
  adjunction := φ.adjunction
  leftExact := φ.leftExact

private theorem isLeftExact_of_categoricalEquivalences' {A B : SSet.{w}} [A.Quasicategory]
    [B.Quasicategory] {e : A ⟶ B} (he : categoricalEquivalences e) : IsLeftExact e := by
  have : A.op.Quasicategory := quasicategory_op
  have : B.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op e _).2 (isKappaRightExact_of_isCategoricalEquivalence
    Cardinal.isRegular_aleph0
    (.of_categoricalEquivalences _ ((SSet.categoricalEquivalences_op_iff e).2 he)))

/-- The identity functor on any quasicategory is a geometric morphism. -/
theorem isGeometricMorphism_id (X : SSet.{w}) [X.Quasicategory] :
    IsGeometricMorphism (𝟙 X) := by
  refine ⟨𝟙 X, isQuasicategoryLeftAdjoint_of_areHomotopic_id ?_ ?_, isLeftExact_of_isIso (𝟙 X)⟩
  · simpa only [Category.comp_id] using AreHomotopic.refl (𝟙 X)
  · simpa only [Category.comp_id] using AreHomotopic.refl (𝟙 X)

/-- Geometric morphisms are closed under composition. -/
theorem IsGeometricMorphism.comp {X Y Z : SSet.{w}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsGeometricMorphism f) (hg : IsGeometricMorphism g) :
    IsGeometricMorphism (f ≫ g) := by
  rcases hf with ⟨f', hfAdj, hfLex⟩
  rcases hg with ⟨g', hgAdj, hgLex⟩
  exact ⟨g' ≫ f', isQuasicategoryLeftAdjoint_comp _ _ _ _ hgAdj hfAdj, hgLex.comp hfLex⟩

/-- Every categorical equivalence between quasicategories is a geometric morphism. -/
theorem isGeometricMorphism_of_categoricalEquivalences {X Y : SSet.{w}} [X.Quasicategory]
    [Y.Quasicategory] {e : X ⟶ Y} (he : categoricalEquivalences e) :
    IsGeometricMorphism e := by
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hs : categoricalEquivalences s := (categoricalEquivalences_iff_exists_inverse s).2 ⟨e, h₂, h₁⟩
  exact ⟨s, isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁),
    isLeftExact_of_categoricalEquivalences' hs⟩

/-- Being a geometric morphism is invariant under homotopy of functors. -/
theorem isGeometricMorphism_iff_of_areHomotopic {X Y : SSet.{w}} [X.Quasicategory]
    [Y.Quasicategory] {f g : X ⟶ Y} (h : AreHomotopic f g) :
    IsGeometricMorphism f ↔ IsGeometricMorphism g := by
  constructor
  · rintro ⟨f', hadj, hlex⟩
    exact ⟨f', (h.isQuasicategoryLeftAdjoint_iff_right f').1 hadj, hlex⟩
  · rintro ⟨g', hadj, hlex⟩
    exact ⟨g', (h.isQuasicategoryLeftAdjoint_iff_right g').2 hadj, hlex⟩

/-- If a functor `g : X ⟶ Y` has a left adjoint `f : Y ⟶ X` that is not left exact, then `g` is
not a geometric morphism (since all left adjoints of `g` are homotopic and hence left exact
together). -/
theorem not_isGeometricMorphism_of_not_isLeftExact {X Y : SSet.{w}} {f : Y ⟶ X} {g : X ⟶ Y}
    (hadj : IsQuasicategoryLeftAdjoint f g) (hnlex : ¬ IsLeftExact f) :
    ¬ IsGeometricMorphism g := by
  rintro ⟨f', hadj', hlex'⟩
  exact hnlex (hlex'.of_commonRightAdjoint hadj' hadj)

/-- Identity geometric morphism of an `n`-topos (`0 ≤ n ≤ ∞`). -/
@[expose] def NToposGeometricMorphism.id {n : ENat} {X : SSet.{max (u + 1) v}}
    (hX : IsTopos.{u, v} n X) : NToposGeometricMorphism.{u, v} n X X where
  sourceTopos := hX
  targetTopos := hX
  pushforward := 𝟙 X
  inverseImage := 𝟙 X
  adjunction := by
    have : X.Quasicategory := hX.quasicategory
    exact isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by simpa only [Category.comp_id] using AreHomotopic.refl (𝟙 X))
      (by simpa only [Category.comp_id] using AreHomotopic.refl (𝟙 X))
  leftExact := by
    have : X.Quasicategory := hX.quasicategory
    exact isLeftExact_of_isIso (𝟙 X)

/-- Composition of geometric morphisms of `n`-topoi (`0 ≤ n ≤ ∞`). -/
@[expose] def NToposGeometricMorphism.comp {n : ENat} {X Y Z : SSet.{max (u + 1) v}}
    (φ : NToposGeometricMorphism.{u, v} n X Y) (ψ : NToposGeometricMorphism.{u, v} n Y Z) :
    NToposGeometricMorphism.{u, v} n X Z where
  sourceTopos := φ.sourceTopos
  targetTopos := ψ.targetTopos
  pushforward := φ.pushforward ≫ ψ.pushforward
  inverseImage := ψ.inverseImage ≫ φ.inverseImage
  adjunction := isQuasicategoryLeftAdjoint_comp _ _ _ _ ψ.adjunction φ.adjunction
  leftExact := ψ.leftExact.comp φ.leftExact

/-! ### Properties of `Fun_*(X, Y)` -/

/-- `ClosedComplementSubtopos.functorOfVertex` is inverse to `SSet.functionSpaceVertexEquiv`. -/
theorem functorOfVertex_functionSpaceVertexEquiv {X Y : SSet.{w}} (f : X ⟶ Y) :
    ClosedComplementSubtopos.functorOfVertex (SSet.functionSpaceVertexEquiv X Y f) = f := by
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    stdSimplex.isTerminalObj₀.{w}
  change lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) ≫
    uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e.inv ≫ curry' f))) = f
  rw [Equiv.symm_apply_apply, uncurry_natural_left]
  dsimp only [curry']
  rw [uncurry_curry, ← Category.assoc]
  have h1 : lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) ≫ (X ◁ e.inv) = (ρ_ X).inv := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.rightUnitor_inv_fst]
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  rw [h1, Iso.inv_hom_id_assoc]

/-- `SSet.functionSpaceVertexEquiv` is inverse to `ClosedComplementSubtopos.functorOfVertex`. -/
theorem functionSpaceVertexEquiv_functorOfVertex {X Y : SSet.{w}} (v : ((ihom X).obj Y) _⦋0⦌) :
    SSet.functionSpaceVertexEquiv X Y (ClosedComplementSubtopos.functorOfVertex v) = v := by
  let f := (SSet.functionSpaceVertexEquiv X Y).symm v
  have hv : SSet.functionSpaceVertexEquiv X Y f = v :=
    (SSet.functionSpaceVertexEquiv X Y).apply_symm_apply v
  rw [← hv, functorOfVertex_functionSpaceVertexEquiv]

/-- Membership of a vertex in `Fun_*(X, Y)`. -/
theorem mem_funGeometric_obj_zero_iff {X Y : SSet.{w}} (v : ((ihom X).obj Y) _⦋0⦌) :
    v ∈ (funGeometric X Y).obj (op ⦋0⦌) ↔
      IsGeometricMorphism (ClosedComplementSubtopos.functorOfVertex v) := by
  rw [funGeometric, ClosedComplementSubtopos.geometricMorphisms, mem_fullSubcategory_obj_zero]
  change IsGeometricMorphism (ClosedComplementSubtopos.functorOfVertex
    (HomotopyCategory.objEquiv (HomotopyCategory.objEquiv.symm v))) ↔ _
  rw [Equiv.apply_symm_apply]

/-- A functor `f : X ⟶ Y` belongs to `Fun_*(X, Y)` (as a vertex of `Fun(X, Y)`) if and only if it
is a geometric morphism. -/
theorem functionSpaceVertexEquiv_mem_funGeometric_iff {X Y : SSet.{w}} (f : X ⟶ Y) :
    SSet.functionSpaceVertexEquiv X Y f ∈ (funGeometric X Y).obj (op ⦋0⦌) ↔
      IsGeometricMorphism f := by
  rw [mem_funGeometric_obj_zero_iff, functorOfVertex_functionSpaceVertexEquiv]

/-- `Fun_*(X, Y)` is an ∞-category (quasicategory) whenever `Y` is an ∞-category. -/
theorem funGeometric_quasicategory {X Y : SSet.{w}} [Y.Quasicategory] :
    (funGeometric X Y : SSet.{w}).Quasicategory :=
  fullSubcategory_quasicategory _

/-- The inclusion `Fun_*(X, Y) ↪ Fun(X, Y)` is fully faithful. -/
theorem funGeometric_ι_isFullyFaithful {X Y : SSet.{w}} [Y.Quasicategory] :
    SimplicialMap.IsFullyFaithful (funGeometric X Y).ι :=
  isFullyFaithful_fullSubcategory_ι _

/-- `Fun_*(X, Y)` is canonically isomorphic to the HTT §1.2.11 full subcategory pullback. -/
def funGeometric_pullbackIso (X Y : SSet.{w}) :
    (funGeometric X Y : SSet.{w}) ≅
      fullSubcategoryPullback ((ihom X).obj Y)
        (fun f ↦ IsGeometricMorphism (ClosedComplementSubtopos.functorOfVertex
          (HomotopyCategory.objEquiv f))) :=
  fullSubcategoryPullbackIso ((ihom X).obj Y) _

/-- The predicate defining `Fun_*(X, Y)` is closed under isomorphisms in `hFun(X, Y)`. -/
theorem isClosedUnderIsomorphisms_funGeometric_property (X Y : SSet.{w})
    [X.Quasicategory] [Y.Quasicategory] :
    ObjectProperty.IsClosedUnderIsomorphisms
      (fun f : ((ihom X).obj Y).HomotopyCategory ↦
        IsGeometricMorphism (ClosedComplementSubtopos.functorOfVertex
          (HomotopyCategory.objEquiv f))) := by
  constructor
  intro x y e hx
  let f := ClosedComplementSubtopos.functorOfVertex (HomotopyCategory.objEquiv x)
  let g := ClosedComplementSubtopos.functorOfVertex (HomotopyCategory.objEquiv y)
  have hfg : AreHomotopic f g := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    have hx' : SSet.functionSpaceVertexEquiv X Y f = HomotopyCategory.objEquiv x :=
      functionSpaceVertexEquiv_functorOfVertex _
    have hy' : SSet.functionSpaceVertexEquiv X Y g = HomotopyCategory.objEquiv y :=
      functionSpaceVertexEquiv_functorOfVertex _
    rw [hx', hy']
    exact ⟨eqToIso (HomotopyCategory.objEquiv.symm_apply_apply x) ≪≫ e ≪≫
      eqToIso (HomotopyCategory.objEquiv.symm_apply_apply y).symm⟩
  exact (isGeometricMorphism_iff_of_areHomotopic hfg).1 hx

/-! ### Section 3: Edges, composition, and homotopy in `Cat_∞` -/

/-- An edge `e : x ⟶ y` of `catInfinity` as a `CoherentNerveEdge` between the corresponding
quasicategories. -/
@[expose] def edgeToCoherentNerveEdge {x y : catInfinity.{w} _⦋0⦌}
    (e : catInfinity.{w}.Edge x y) :
    CoherentNerveEdge (show catInfinitySimplicial.{w} from catInfinity.vertexEquiv x)
      (catInfinity.vertexEquiv y) :=
  ⟨SSet.yonedaEquiv.symm e.edge,
    by
      change coherentNerveVertexEquiv catInfinitySimplicial.{w}
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge)) =
        catInfinity.vertexEquiv x
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.src_eq]
      rfl,
    by
      change coherentNerveVertexEquiv catInfinitySimplicial.{w}
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge)) =
        catInfinity.vertexEquiv y
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.tgt_eq]
      rfl⟩

/-- A `CoherentNerveEdge` between `vertexEquiv x` and `vertexEquiv y` as an `SSet.Edge x y`. -/
@[expose] def coherentNerveEdgeToEdge {x y : catInfinity.{w} _⦋0⦌}
    (e : CoherentNerveEdge (show catInfinitySimplicial.{w} from catInfinity.vertexEquiv x)
      (catInfinity.vertexEquiv y)) :
    catInfinity.{w}.Edge x y :=
  Edge.mk (SSet.yonedaEquiv e.val)
    (catInfinity.vertexEquiv.injective (by
      have h := e.property.1
      rwa [← SSet.yonedaEquiv_naturality] at h))
    (catInfinity.vertexEquiv.injective (by
      have h := e.property.2
      rwa [← SSet.yonedaEquiv_naturality] at h))

/-- Equivalence between edges of `catInfinity` from `x` to `y` and simplicial maps between their
underlying quasicategories. -/
@[expose] def catEdgeEquiv (x y : catInfinity.{w} _⦋0⦌) :
    catInfinity.{w}.Edge x y ≃ ((catInfinity.vertexEquiv x).1 ⟶ (catInfinity.vertexEquiv y).1) :=
  Equiv.trans
    { toFun := edgeToCoherentNerveEdge
      invFun := coherentNerveEdgeToEdge
      left_inv := fun e ↦ Edge.ext (Equiv.apply_symm_apply SSet.yonedaEquiv e.edge)
      right_inv := fun e ↦ Subtype.ext (Equiv.symm_apply_apply SSet.yonedaEquiv e.val) }
    (catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y))

/-- The functor `(catInfinity.vertexEquiv x).1 ⟶ (catInfinity.vertexEquiv y).1` represented by an
edge `e : catInfinity.Edge x y`. -/
abbrev edgeFunctor {x y : catInfinity.{w} _⦋0⦌} (e : catInfinity.{w}.Edge x y) :
    (catInfinity.vertexEquiv x).1 ⟶ (catInfinity.vertexEquiv y).1 :=
  catEdgeEquiv x y e

@[simp]
theorem edgeFunctor_symm {x y : catInfinity.{w} _⦋0⦌}
    (f : (catInfinity.vertexEquiv x).1 ⟶ (catInfinity.vertexEquiv y).1) :
    edgeFunctor ((catEdgeEquiv x y).symm f) = f :=
  (catEdgeEquiv x y).apply_symm_apply f

private theorem edgeToCoherentNerveEdge_eq_symm_edgeFunctor {x y : catInfinity.{w} _⦋0⦌}
    (e : catInfinity.{w}.Edge x y) :
    (edgeToCoherentNerveEdge e).val =
      ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y)).symm
        (edgeFunctor e)).val :=
  congrArg Subtype.val
    ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y)).symm_apply_apply
      (edgeToCoherentNerveEdge e)).symm

private theorem isIso_homMk_ofEq {C : SSet.{w}} {a b a' b' : C _⦋0⦌}
    (e : C.Edge a b) (ha : a = a') (hb : b = b') (he : IsIso (HomotopyCategory.homMk e)) :
    IsIso (HomotopyCategory.homMk (e.ofEq ha hb)) := by
  subst ha; subst hb; exact he

private theorem unitHomEquiv_curry'_eq_functionSpaceVertexEquiv {A B : SSet.{w}} (f : A ⟶ B) :
    SSet.unitHomEquiv ((ihom A).obj B) (curry' f) = SSet.functionSpaceVertexEquiv A B f :=
  rfl

private theorem areHomotopic_of_lifted_iso_edge {C D : SmallQuasicategory.{w}}
    {h k : C.1 ⟶ D.1}
    (e : Edge
      (SSet.unitHomEquiv (catInfinity.funSpace C D)
        (curry' ((SSet.uliftFunctor.{w + 1, w}).map h)))
      (SSet.unitHomEquiv (catInfinity.funSpace C D)
        (curry' ((SSet.uliftFunctor.{w + 1, w}).map k))))
    (he : IsIso (HomotopyCategory.homMk e)) :
    AreHomotopic h k := by
  have : IsIso (simplicialULiftExpComparison.{w, w + 1} C.1 D.1) :=
    isIso_simplicialULiftExpComparison.{w, w + 1} C.1 D.1
  let φ : (SSet.uliftFunctor.{w + 1, w}).obj ((ihom C.1).obj D.1) ≅ catInfinity.funSpace C D :=
    asIso (simplicialULiftExpComparison.{w, w + 1} C.1 D.1)
  have hvh : φ.inv.app (op ⦋0⦌) (SSet.unitHomEquiv (catInfinity.funSpace C D)
      (curry' ((SSet.uliftFunctor.{w + 1, w}).map h))) =
      ULift.up (SSet.functionSpaceVertexEquiv C.1 D.1 h) := by
    rw [unitHomEquiv_curry'_eq_functionSpaceVertexEquiv, ← simplicialULiftExpComparison_vertex h]
    exact congrArg (fun g : (SSet.uliftFunctor.{w + 1, w}).obj ((ihom C.1).obj D.1) ⟶ _ ↦
      g.app (op ⦋0⦌) (ULift.up (SSet.functionSpaceVertexEquiv C.1 D.1 h))) φ.hom_inv_id
  have hvk : φ.inv.app (op ⦋0⦌) (SSet.unitHomEquiv (catInfinity.funSpace C D)
      (curry' ((SSet.uliftFunctor.{w + 1, w}).map k))) =
      ULift.up (SSet.functionSpaceVertexEquiv C.1 D.1 k) := by
    rw [unitHomEquiv_curry'_eq_functionSpaceVertexEquiv, ← simplicialULiftExpComparison_vertex k]
    exact congrArg (fun g : (SSet.uliftFunctor.{w + 1, w}).obj ((ihom C.1).obj D.1) ⟶ _ ↦
      g.app (op ⦋0⦌) (ULift.up (SSet.functionSpaceVertexEquiv C.1 D.1 k))) φ.hom_inv_id
  let eU : Edge (ULift.up (SSet.functionSpaceVertexEquiv C.1 D.1 h) :
      ((SSet.uliftFunctor.{w + 1, w}).obj ((ihom C.1).obj D.1)) _⦋0⦌)
      (ULift.up (SSet.functionSpaceVertexEquiv C.1 D.1 k)) :=
    (e.map φ.inv).ofEq hvh hvk
  have heU : IsIso (HomotopyCategory.homMk eU) := by
    have hmap : IsIso (HomotopyCategory.homMk (e.map φ.inv)) := by
      have : HomotopyCategory.homMk (e.map φ.inv) =
          (SSet.mapHomotopyCategory φ.inv).map (HomotopyCategory.homMk e) := rfl
      rw [this]
      exact CategoryTheory.Functor.map_isIso (SSet.mapHomotopyCategory φ.inv)
        (HomotopyCategory.homMk e)
    exact isIso_homMk_ofEq (e.map φ.inv) hvh hvk hmap
  let eSmall : Edge (SSet.functionSpaceVertexEquiv C.1 D.1 h)
      (SSet.functionSpaceVertexEquiv C.1 D.1 k) :=
    Edge.mk (ULift.down eU.edge) (congrArg ULift.down eU.src_eq) (congrArg ULift.down eU.tgt_eq)
  have : D.1.Quasicategory := D.2
  have : ((ihom C.1).obj D.1).Quasicategory := quasicategory_ihom C.1 D.1
  have : ((SSet.uliftFunctor.{w + 1, w}).obj ((ihom C.1).obj D.1)).Quasicategory := by
    let : InnerFibration φ.hom := (isCartesianFibration_of_isIso φ.hom).innerFibration
    exact SSet.quasicategory_of_innerFibration φ.hom
  have heSmall : IsIso (HomotopyCategory.homMk eSmall) := by
    have : eU.edge = ULift.up eSmall.edge := rfl
    rw [← edge_mem_equivalenceCore_iff_isIso_homMk eSmall,
      ← mem_equivalenceCore_uliftFunctor_iff.{w + 1, w} eSmall.edge,
      ← this, edge_mem_equivalenceCore_iff_isIso_homMk eU]
    exact heU
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨@asIso _ _ _ _ (HomotopyCategory.homMk eSmall) heSmall⟩

/-- If `homMk a ≫ homMk b = homMk c` in `catInfinity.HomotopyCategory`, then the functor of `c`
is homotopic to the composite `edgeFunctor a ≫ edgeFunctor b`. -/
theorem areHomotopic_edgeFunctor_comp {x y z : catInfinity.{w} _⦋0⦌}
    {a : catInfinity.{w}.Edge x y} {b : catInfinity.{w}.Edge y z} {c : catInfinity.{w}.Edge x z}
    (h : HomotopyCategory.homMk a ≫ HomotopyCategory.homMk b = HomotopyCategory.homMk c) :
    AreHomotopic (edgeFunctor c) (edgeFunctor a ≫ edgeFunctor b) := by
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq h
  let σ : (Δ[2] : SSet.{w + 1}) ⟶ catInfinity.{w} := SSet.yonedaEquiv.symm t.simplex
  let bd : (∂Δ[2] : SSet.{w + 1}) ⟶ catInfinity.{w} := (boundary 2).ι ≫ σ
  have hface (i : Fin 3) : boundary.ι i ≫ bd =
      SSet.yonedaEquiv.symm (catInfinity.{w}.δ i t.simplex) := by
    change boundary.ι i ≫ (boundary 2).ι ≫ σ = _
    rw [← Category.assoc, boundary.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm]
  have hf : boundary.ι 2 ≫ bd =
      ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y)).symm
        (edgeFunctor a)).val := by
    rw [hface 2, t.d₂]
    exact edgeToCoherentNerveEdge_eq_symm_edgeFunctor a
  have hg : boundary.ι 0 ≫ bd =
      ((catInfinity.edgeEquiv (catInfinity.vertexEquiv y) (catInfinity.vertexEquiv z)).symm
        (edgeFunctor b)).val := by
    rw [hface 0, t.d₀]
    exact edgeToCoherentNerveEdge_eq_symm_edgeFunctor b
  have hh : boundary.ι 1 ≫ bd =
      ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv z)).symm
        (edgeFunctor c)).val := by
    rw [hface 1, t.d₁]
    exact edgeToCoherentNerveEdge_eq_symm_edgeFunctor c
  obtain ⟨e, he⟩ := (catInfinity.exists_twoSimplex_iff bd hf hg hh).1 ⟨σ, rfl⟩
  exact areHomotopic_of_lifted_iso_edge e he

private theorem coherentNerveEdge_sigma_point {D : SmallSimplicialCategory.{w}}
    (F : cosimplicialThickening.{w}.obj ⦋0⦌ ⟶ D)
    (G : cosimplicialThickening.{w}.obj ⦋1⦌ ⟶ D)
    (hG : G = cosimplicialThickening.{w}.map (SimplexCategory.σ (0 : Fin 1)) ≫ F)
    (c : D) (h0 : G.obj coherentIntervalSource = c) (h1 : G.obj coherentIntervalTarget = c) :
    coherentIntervalPathIso.hom ≫
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap G h0 h1 =
      eId SSet.{w} c := by
  subst hG
  cases h0
  have hEndo : coherentIntervalPathIso.hom ≫
      (cosimplicialThickening.{w}.map (SimplexCategory.σ (0 : Fin 1))).map
        coherentIntervalSource coherentIntervalTarget =
      eId SSet.{w} (SimplicialThickening.mk (ULift.up (0 : Fin 1)) :
        cosimplicialThickening.{w}.obj ⦋0⦌) := by
    let : Subsingleton (SimplicialThickening.Path
        ((cosimplicialThickening.{w}.map (SimplexCategory.σ (0 : Fin 1))).obj
          coherentIntervalSource).as
        ((cosimplicialThickening.{w}.map (SimplexCategory.σ (0 : Fin 1))).obj
          coherentIntervalTarget).as) :=
      SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨i⟩ h₀ h₁ ↦ by
        exact (show ∀ i : Fin 1, 0 < i → ¬ i < 0 by decide) i h₀ h₁
    exact SimplicialThickening.hom_ext_of_subsingleton _ _
  change coherentIntervalPathIso.hom ≫
    (((cosimplicialThickening.{w}.map (SimplexCategory.σ (0 : Fin 1))).map
        coherentIntervalSource coherentIntervalTarget ≫
      F.map (SimplicialThickening.mk (ULift.up (0 : Fin 1)))
        (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) ≫ 𝟙 _) = eId SSet.{w} _
  exact (congrArg (coherentIntervalPathIso.hom ≫ ·) (Category.comp_id _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hEndo).trans (F.map_id _)))

/-- The functor represented by the degenerate identity edge `Edge.id x` in `catInfinity` is the
identity functor `𝟙 (catInfinity.vertexEquiv x).1`. -/
theorem edgeFunctor_id (x : catInfinity.{w} _⦋0⦌) :
    edgeFunctor (Edge.id x) = 𝟙 (catInfinity.vertexEquiv x).1 := by
  let C : catInfinitySimplicial.{w} := catInfinity.vertexEquiv x
  have hnat : SSet.yonedaEquiv (edgeToCoherentNerveEdge (Edge.id x)).val =
      cosimplicialThickening.map (SimplexCategory.σ (0 : Fin 1)) ≫ x := by
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (catInfinity.{w}.σ (0 : Fin 1) x)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  change catInfinity.homVertexEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv x)
    (coherentNerveEdgeEquiv C C (edgeToCoherentNerveEdge (Edge.id x))) = 𝟙 _
  rw [coherentNerveEdgeEquiv_apply, coherentNerveEdge_sigma_point x _ hnat C]
  let D : SmallQuasicategory.{w} := catInfinity.vertexEquiv x
  change (catInfinity.homPointEquiv D D).symm
    ((SSet.unitHomEquiv (D ⟶[SSet.{w + 1}] D)).symm
      (SSet.unitHomEquiv (D ⟶[SSet.{w + 1}] D) (eId SSet.{w + 1} D))) = 𝟙 D.1
  rw [Equiv.symm_apply_apply, ← catInfinity.homPointEquiv_id D, Equiv.symm_apply_apply]

/-- The functor represented by the degenerate identity edge `Edge.id x` in `catInfinity` is
homotopic to the identity functor `𝟙 (catInfinity.vertexEquiv x).1`. -/
theorem areHomotopic_edgeFunctor_id (x : catInfinity.{w} _⦋0⦌) :
    AreHomotopic (edgeFunctor (Edge.id x)) (𝟙 (catInfinity.vertexEquiv x).1) := by
  rw [edgeFunctor_id]
  exact AreHomotopic.refl _

/-- Edges representing the same morphism in `catInfinity.HomotopyCategory` have homotopic
underlying functors. -/
theorem areHomotopic_edgeFunctor_of_homMk_eq {x y : catInfinity.{w} _⦋0⦌}
    {a b : catInfinity.{w}.Edge x y}
    (h : HomotopyCategory.homMk a = HomotopyCategory.homMk b) :
    AreHomotopic (edgeFunctor a) (edgeFunctor b) := by
  have hcomp : HomotopyCategory.homMk b ≫ HomotopyCategory.homMk (Edge.id y) =
      HomotopyCategory.homMk a := by
    rw [HomotopyCategory.homMk_id, Category.comp_id, h]
  have h1 := areHomotopic_edgeFunctor_comp hcomp
  have h2 := (areHomotopic_edgeFunctor_id y).comp_left (edgeFunctor b)
  rw [Category.comp_id] at h2
  exact h1.trans h2

private theorem exists_homMk_eq {X : SSet.{w}} [X.Quasicategory] {x y : X _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ∃ e : Edge x y, HomotopyCategory.homMk e = φ :=
  exists_edge_of_homotopyCategory_hom φ

/-- An isomorphism in `catInfinity.HomotopyCategory` is represented by a categorical equivalence of
quasicategories. -/
theorem categoricalEquivalences_edgeFunctor_of_isIso {x y : catInfinity.{w} _⦋0⦌}
    (e : catInfinity.{w}.Edge x y) [IsIso (HomotopyCategory.homMk e)] :
    categoricalEquivalences (edgeFunctor e) := by
  obtain ⟨e', he'⟩ := exists_homMk_eq (inv (HomotopyCategory.homMk e))
  have h1 : HomotopyCategory.homMk e ≫ HomotopyCategory.homMk e' =
      HomotopyCategory.homMk (Edge.id x) := by
    rw [he', IsIso.hom_inv_id, HomotopyCategory.homMk_id]
  have h2 : HomotopyCategory.homMk e' ≫ HomotopyCategory.homMk e =
      HomotopyCategory.homMk (Edge.id y) := by
    rw [he', IsIso.inv_hom_id, HomotopyCategory.homMk_id]
  have ha1 : AreHomotopic (edgeFunctor e ≫ edgeFunctor e') (𝟙 (catInfinity.vertexEquiv x).1) :=
    (areHomotopic_edgeFunctor_comp h1).symm.trans (areHomotopic_edgeFunctor_id x)
  have ha2 : AreHomotopic (edgeFunctor e' ≫ edgeFunctor e) (𝟙 (catInfinity.vertexEquiv y).1) :=
    (areHomotopic_edgeFunctor_comp h2).symm.trans (areHomotopic_edgeFunctor_id y)
  have : (catInfinity.vertexEquiv x).1.Quasicategory := (catInfinity.vertexEquiv x).2
  have : (catInfinity.vertexEquiv y).1.Quasicategory := (catInfinity.vertexEquiv y).2
  exact (categoricalEquivalences_iff_exists_inverse (edgeFunctor e)).2
    ⟨edgeFunctor e',
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ha1,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ha2⟩

/-! ### Section 4: The subcategory `Top^R_n ⊆ Cat_∞` -/

/-- Object property on `largeCatInfinity.HomotopyCategory` selecting the `n`-topoi (`0 ≤ n ≤ ∞`). -/
@[expose] def isToposObject (n : ENat) : ObjectProperty largeCatInfinity.{u}.HomotopyCategory :=
  fun x ↦ IsTopos.{u, u + 1} n (catInfinity.vertexEquiv x.as.as).1

/-- Being an `n`-topos is closed under isomorphism in `largeCatInfinity.HomotopyCategory`. -/
theorem isClosedUnderIsomorphisms_isToposObject (n : ENat) :
    (isToposObject.{u} n).IsClosedUnderIsomorphisms := by
  constructor
  intro x y e hx
  induction x using HomotopyCategory.rec with | mk x =>
  induction y using HomotopyCategory.rec with | mk y =>
  obtain ⟨edge, hedge⟩ := exists_homMk_eq e.hom
  have : IsIso (HomotopyCategory.homMk edge) := hedge.symm ▸ (inferInstance : IsIso e.hom)
  have heq : categoricalEquivalences (edgeFunctor edge) :=
    categoricalEquivalences_edgeFunctor_of_isIso edge
  have : (catInfinity.vertexEquiv (HomotopyCategory.mk y).as.as).1.Quasicategory :=
    (catInfinity.vertexEquiv y).2
  exact IsTopos.of_categoricalEquivalences hx heq

/-- Morphism property on `largeCatInfinity.HomotopyCategory` selecting the geometric morphisms. -/
@[expose] def isGeometricHom : MorphismProperty largeCatInfinity.{u}.HomotopyCategory :=
  fun x y φ ↦ ∃ e : largeCatInfinity.{u}.Edge x.as.as y.as.as,
    HomotopyCategory.homMk e = φ ∧ IsGeometricMorphism (edgeFunctor e)

/-- Being a geometric morphism depends only on the morphism class in
`largeCatInfinity.HomotopyCategory`. -/
theorem isGeometricHom_homMk_iff {x y : largeCatInfinity.{u} _⦋0⦌}
    (e : largeCatInfinity.{u}.Edge x y) :
    isGeometricHom.{u} (HomotopyCategory.homMk e) ↔ IsGeometricMorphism (edgeFunctor e) := by
  constructor
  · rintro ⟨e', he', hgeom⟩
    have : (catInfinity.vertexEquiv (HomotopyCategory.mk x).as.as).1.Quasicategory :=
      (catInfinity.vertexEquiv x).2
    have : (catInfinity.vertexEquiv (HomotopyCategory.mk y).as.as).1.Quasicategory :=
      (catInfinity.vertexEquiv y).2
    exact (isGeometricMorphism_iff_of_areHomotopic
      (areHomotopic_edgeFunctor_of_homMk_eq he')).1 hgeom
  · intro hgeom
    exact ⟨e, rfl, hgeom⟩

/-- `isGeometricHom` contains identities and is closed under composition in
`largeCatInfinity.HomotopyCategory`. -/
instance isMultiplicative_isGeometricHom : isGeometricHom.{u}.IsMultiplicative where
  id_mem x := by
    induction x using HomotopyCategory.rec with | mk x =>
    rw [← HomotopyCategory.homMk_id, isGeometricHom_homMk_iff]
    have : (catInfinity.vertexEquiv x).1.Quasicategory := (catInfinity.vertexEquiv x).2
    exact (isGeometricMorphism_iff_of_areHomotopic (areHomotopic_edgeFunctor_id x)).2
      (isGeometricMorphism_id _)
  comp_mem {x y z} φ ψ hφ hψ := by
    induction x using HomotopyCategory.rec with | mk x =>
    induction y using HomotopyCategory.rec with | mk y =>
    induction z using HomotopyCategory.rec with | mk z =>
    obtain ⟨a, rfl⟩ := exists_homMk_eq φ
    obtain ⟨b, rfl⟩ := exists_homMk_eq ψ
    obtain ⟨c, hc⟩ := exists_homMk_eq
      (HomotopyCategory.homMk a ≫ HomotopyCategory.homMk b)
    rw [← hc, isGeometricHom_homMk_iff]
    have ha := (isGeometricHom_homMk_iff a).1 hφ
    have hb := (isGeometricHom_homMk_iff b).1 hψ
    have : (catInfinity.vertexEquiv x).1.Quasicategory := (catInfinity.vertexEquiv x).2
    have : (catInfinity.vertexEquiv z).1.Quasicategory := (catInfinity.vertexEquiv z).2
    exact (isGeometricMorphism_iff_of_areHomotopic
      (areHomotopic_edgeFunctor_comp hc.symm)).2 (ha.comp hb)

/-- Every isomorphism in `largeCatInfinity.HomotopyCategory` is a geometric morphism. -/
theorem isGeometricHom_of_isIso {x y : largeCatInfinity.{u}.HomotopyCategory}
    (φ : x ⟶ y) [IsIso φ] : isGeometricHom.{u} φ := by
  induction x using HomotopyCategory.rec with | mk x =>
  induction y using HomotopyCategory.rec with | mk y =>
  obtain ⟨e, rfl⟩ := exists_homMk_eq φ
  rw [isGeometricHom_homMk_iff]
  have : (catInfinity.vertexEquiv x).1.Quasicategory := (catInfinity.vertexEquiv x).2
  have : (catInfinity.vertexEquiv y).1.Quasicategory := (catInfinity.vertexEquiv y).2
  exact isGeometricMorphism_of_categoricalEquivalences
    (categoricalEquivalences_edgeFunctor_of_isIso e)

/-- The geometric morphisms restricted to the full subcategory of `n`-topoi in
`largeCatInfinity.HomotopyCategory`. -/
abbrev topRMorphismProperty (n : ENat) :
    MorphismProperty (isToposObject.{u} n).FullSubcategory :=
  isGeometricHom.{u}.inverseImage (isToposObject.{u} n).ι

instance topRMorphismProperty_isMultiplicative (n : ENat) :
    (topRMorphismProperty.{u} n).IsMultiplicative where
  id_mem x := by
    change isGeometricHom.{u} ((isToposObject.{u} n).ι.map (𝟙 x))
    rw [CategoryTheory.Functor.map_id]
    exact isGeometricHom.{u}.id_mem _
  comp_mem f g hf hg := by
    change isGeometricHom.{u} ((isToposObject.{u} n).ι.map (f ≫ g))
    rw [CategoryTheory.Functor.map_comp]
    exact isGeometricHom.{u}.comp_mem _ _ hf hg

/-- Inclusion of the ordinary subcategory of `n`-topoi and geometric morphisms into
`largeCatInfinity.HomotopyCategory`. -/
@[expose] def topRHomotopyInclusion (n : ENat) :
    WideSubcategory (topRMorphismProperty.{u} n) ⥤ largeCatInfinity.{u}.HomotopyCategory :=
  wideSubcategoryInclusion (topRMorphismProperty.{u} n) ⋙ (isToposObject.{u} n).ι

instance topRHomotopyInclusion_faithful (n : ENat) : (topRHomotopyInclusion.{u} n).Faithful :=
  Functor.Faithful.comp _ _

theorem topRHomotopyInclusion_obj_injective (n : ENat) :
    Function.Injective (topRHomotopyInclusion.{u} n).obj := by
  intro x y h
  apply WideSubcategory.ext
  exact ObjectProperty.FullSubcategory.ext h

/-- **HTT Definition 6.4.5.1 (`Top^R_n ⊆ Cat_∞`)**: for `0 ≤ n ≤ ∞` (`n : ENat`), the subcategory
of `largeCatInfinity` (`Cat_∞` of not-necessarily-small ∞-categories) whose objects are `n`-topoi
and whose morphisms are geometric morphisms. Constructed via the HTT §1.2.11 homotopy-category
pullback (`homotopySubcategory`). -/
@[expose] def topR (n : ENat) : largeCatInfinity.{u}.Subcomplex :=
  homotopySubcategory (topRHomotopyInclusion.{u} n)

/-- `Top^R_n` is an ∞-category (quasicategory). -/
instance topR_quasicategory (n : ENat) : (topR.{u} n : SSet.{u + 2}).Quasicategory :=
  quasicategory_homotopySubcategory (topRHomotopyInclusion.{u} n)
    (topRHomotopyInclusion_obj_injective n)

/-- The subcategory inclusion `Top^R_n ↪ Cat_∞` is an inner fibration. -/
theorem topR_innerFibration_ι (n : ENat) : InnerFibration (topR.{u} n).ι :=
  innerFibration_homotopySubcategory_ι (topRHomotopyInclusion.{u} n)
    (topRHomotopyInclusion_obj_injective n)

/-- `Top^R_n` is canonically isomorphic over `largeCatInfinity` to the literal HTT §1.2.11 pullback
of `N(hTop^R_n) ⟶ N(hCat_∞)` along the nerve adjunction unit. -/
def topR_isoPullback (n : ENat) :
    (topR.{u} n : SSet.{u + 2}) ≅ homotopySubcategoryPullback (topRHomotopyInclusion.{u} n) :=
  homotopySubcategoryIsoPullback (topRHomotopyInclusion.{u} n)
    (topRHomotopyInclusion_obj_injective n)

/-- A simplex lies in `Top^R_n` if and only if it lies in both the full subcategory on `n`-topoi
and the wide subcategory on geometric morphisms. -/
theorem topR_eq_inf (n : ENat) :
    topR.{u} n =
      fullSubcategory largeCatInfinity.{u} (isToposObject.{u} n) ⊓
        wideHomotopySubcategory largeCatInfinity.{u} isGeometricHom.{u} := by
  ext d σ
  change (nerveAdjunction.unit.app largeCatInfinity.{u}).app d σ ∈
      (Subcomplex.range (nerveMap (topRHomotopyInclusion.{u} n))).obj d ↔
    σ ∈ (fullSubcategory largeCatInfinity.{u} (isToposObject.{u} n)).obj d ∧
      σ ∈ (wideHomotopySubcategory largeCatInfinity.{u} isGeometricHom.{u}).obj d
  rw [← homotopySubcategory_fullInclusion (isToposObject.{u} n),
    mem_wideHomotopySubcategory_iff_nerve]
  change _ ↔
    (nerveAdjunction.unit.app largeCatInfinity.{u}).app d σ ∈
      (Subcomplex.range (nerveMap (isToposObject.{u} n).ι)).obj d ∧ _
  let F : ComposableArrows largeCatInfinity.{u}.HomotopyCategory d.unop.len :=
    (nerveAdjunction.unit.app largeCatInfinity.{u}).app d σ
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨⟨r ⋙ wideSubcategoryInclusion (topRMorphismProperty.{u} n), ?_⟩, ?_⟩
    · change (r ⋙ wideSubcategoryInclusion (topRMorphismProperty.{u} n)) ⋙
        (isToposObject.{u} n).ι = F
      exact hr
    · intro a b f
      change isGeometricHom.{u} (F.map f)
      have hr' : r ⋙ topRHomotopyInclusion.{u} n = F := hr
      have hmap := CategoryTheory.Functor.congr_hom hr' f
      change (topRHomotopyInclusion.{u} n).map (r.map f) =
        eqToHom _ ≫ F.map f ≫ eqToHom _ at hmap
      have hF : F.map f = eqToHom (CategoryTheory.Functor.congr_obj hr' a).symm ≫
          (topRHomotopyInclusion.{u} n).map (r.map f) ≫
          eqToHom (CategoryTheory.Functor.congr_obj hr' b) := by
        rw [hmap, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
          ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      rw [hF]
      exact isGeometricHom.{u}.comp_mem _ _ (isGeometricHom_of_isIso (eqToHom _))
        (isGeometricHom.{u}.comp_mem _ _ (r.map f).property (isGeometricHom_of_isIso (eqToHom _)))
  · rintro ⟨⟨rP, hrP⟩, hW⟩
    let r : (nerve (WideSubcategory (topRMorphismProperty.{u} n))).obj d :=
      { obj := fun a ↦ ⟨rP.obj a⟩
        map := fun {a b} f ↦ ⟨rP.map f, by
          change isGeometricHom.{u} ((isToposObject.{u} n).ι.map (rP.map f))
          have hmap := CategoryTheory.Functor.congr_hom hrP f
          change (isToposObject.{u} n).ι.map (rP.map f) =
            eqToHom _ ≫ F.map f ≫ eqToHom _ at hmap
          rw [hmap]
          exact isGeometricHom.{u}.comp_mem _ _ (isGeometricHom_of_isIso (eqToHom _))
            (isGeometricHom.{u}.comp_mem _ _ (hW f) (isGeometricHom_of_isIso (eqToHom _)))⟩
        map_id := fun a ↦ WideSubcategory.hom_ext _ (rP.map_id a)
        map_comp := fun f g ↦ WideSubcategory.hom_ext _ (rP.map_comp f g) }
    refine ⟨r, ?_⟩
    change r ⋙ topRHomotopyInclusion.{u} n = F
    exact hrP

/-- Exact simplex membership in `Top^R_n`: every vertex is an `n`-topos and every edge represents a
geometric morphism. -/
theorem mem_topR_obj_iff (n : ENat) {d : SimplexCategoryᵒᵖ} (σ : largeCatInfinity.{u}.obj d) :
    σ ∈ (topR.{u} n).obj d ↔
      (∀ v : ⦋0⦌ ⟶ d.unop,
        IsTopos.{u, u + 1} n (catInfinity.vertexEquiv (largeCatInfinity.{u}.map v.op σ)).1) ∧
      (∀ e : ⦋1⦌ ⟶ d.unop,
        IsGeometricMorphism (edgeFunctor (Edge.mk' (largeCatInfinity.{u}.map e.op σ)))) := by
  rw [topR_eq_inf]
  change σ ∈ (fullSubcategory largeCatInfinity.{u} (isToposObject.{u} n)).obj d ∧
      σ ∈ (wideHomotopySubcategory largeCatInfinity.{u} isGeometricHom.{u}).obj d ↔ _
  rw [mem_fullSubcategory_obj, mem_wideHomotopySubcategory_iff_edges]
  exact and_congr (forall_congr' fun _ ↦ Iff.rfl)
    (forall_congr' fun e ↦ isGeometricHom_homMk_iff (Edge.mk' (largeCatInfinity.{u}.map e.op σ)))

/-- Exact vertex membership in `Top^R_n`: the objects of `Top^R_n` are precisely the `n`-topoi. -/
@[simp]
theorem mem_topR_obj_zero_iff (n : ENat) (x : largeCatInfinity.{u} _⦋0⦌) :
    x ∈ (topR.{u} n).obj (op ⦋0⦌) ↔ IsTopos.{u, u + 1} n (catInfinity.vertexEquiv x).1 := by
  rw [topR_eq_inf]
  change x ∈ (fullSubcategory largeCatInfinity.{u} (isToposObject.{u} n)).obj (op ⦋0⦌) ∧
      x ∈ (wideHomotopySubcategory largeCatInfinity.{u} isGeometricHom.{u}).obj (op ⦋0⦌) ↔ _
  rw [and_iff_left (mem_wideHomotopySubcategory_vertex largeCatInfinity.{u} isGeometricHom.{u} x),
    mem_fullSubcategory_obj_zero]
  rfl

private theorem isGeometricMorphism_edgeFunctor_mk'_iff {x y : largeCatInfinity.{u} _⦋0⦌}
    (e : largeCatInfinity.{u}.Edge x y) :
    IsGeometricMorphism (edgeFunctor (Edge.mk' e.edge)) ↔ IsGeometricMorphism (edgeFunctor e) := by
  obtain ⟨edge, hsrc, htgt⟩ := e
  subst hsrc htgt
  rfl

private theorem isGeometricMorphism_edgeFunctor_mk'_sigma (x : largeCatInfinity.{u} _⦋0⦌) :
    IsGeometricMorphism (edgeFunctor (Edge.mk' (largeCatInfinity.{u}.σ (0 : Fin 1) x))) := by
  have : (catInfinity.vertexEquiv x).1.Quasicategory := (catInfinity.vertexEquiv x).2
  have hid : IsGeometricMorphism (edgeFunctor (Edge.id x)) := by
    rw [edgeFunctor_id]
    exact isGeometricMorphism_id _
  exact (isGeometricMorphism_edgeFunctor_mk'_iff (Edge.id x)).2 hid

/-- Exact edge membership in `Top^R_n`: an edge `e : x ⟶ y` of `largeCatInfinity` belongs to
`Top^R_n` if and only if `x` and `y` are `n`-topoi and `edgeFunctor e` is a geometric morphism. -/
theorem edge_mem_topR_iff (n : ENat) {x y : largeCatInfinity.{u} _⦋0⦌}
    (e : largeCatInfinity.{u}.Edge x y) :
    e.edge ∈ (topR.{u} n).obj (op ⦋1⦌) ↔
      IsTopos.{u, u + 1} n (catInfinity.vertexEquiv x).1 ∧
      IsTopos.{u, u + 1} n (catInfinity.vertexEquiv y).1 ∧
      IsGeometricMorphism (edgeFunctor e) := by
  rw [mem_topR_obj_iff]
  have hid : largeCatInfinity.{u}.map (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).op e.edge = e.edge := by
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  constructor
  · rintro ⟨hv, he⟩
    have hx := hv (SimplexCategory.δ (1 : Fin 2))
    have hy := hv (SimplexCategory.δ (0 : Fin 2))
    have hed := he (𝟙 ⦋1⦌)
    have hdx : largeCatInfinity.{u}.map (SimplexCategory.δ (1 : Fin 2)).op e.edge = x := e.src_eq
    have hdy : largeCatInfinity.{u}.map (SimplexCategory.δ (0 : Fin 2)).op e.edge = y := e.tgt_eq
    rw [hdx] at hx
    rw [hdy] at hy
    rw [hid] at hed
    exact ⟨hx, hy, (isGeometricMorphism_edgeFunctor_mk'_iff e).1 hed⟩
  · rintro ⟨hx, hy, hgeom⟩
    refine ⟨fun v ↦ ?_, fun α ↦ ?_⟩
    · have h0 : v.toOrderHom 0 = 0 ∨ v.toOrderHom 0 = 1 := by
        generalize v.toOrderHom 0 = j
        fin_cases j <;> simp
      rcases h0 with h0 | h0
      · have hv : v = SimplexCategory.δ (1 : Fin 2) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          fin_cases i; exact h0
        rw [hv]
        change IsTopos.{u, u + 1} n (catInfinity.vertexEquiv (largeCatInfinity.{u}.δ 1 e.edge)).1
        rwa [e.src_eq]
      · have hv : v = SimplexCategory.δ (0 : Fin 2) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          fin_cases i; exact h0
        rw [hv]
        change IsTopos.{u, u + 1} n (catInfinity.vertexEquiv (largeCatInfinity.{u}.δ 0 e.edge)).1
        rwa [e.tgt_eq]
    · have hfin : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
      have hm : α.toOrderHom 0 ≤ α.toOrderHom 1 := α.toOrderHom.monotone (by decide)
      rcases hfin (α.toOrderHom 0) with h0 | h0 <;> rcases hfin (α.toOrderHom 1) with h1 | h1
      · have hα : α = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          fin_cases i <;> [exact h0; exact h1]
        rw [hα, op_comp, CategoryTheory.Functor.map_comp_apply]
        change IsGeometricMorphism (edgeFunctor (Edge.mk' (largeCatInfinity.{u}.σ 0
          (largeCatInfinity.{u}.δ 1 e.edge))))
        rw [e.src_eq]
        exact isGeometricMorphism_edgeFunctor_mk'_sigma x
      · have hα : α = 𝟙 ⦋1⦌ := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          fin_cases i <;> [exact h0; exact h1]
        rw [hα, hid]
        exact (isGeometricMorphism_edgeFunctor_mk'_iff e).2 hgeom
      · rw [h0, h1] at hm
        exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hm)
      · have hα : α = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          fin_cases i <;> [exact h0; exact h1]
        rw [hα, op_comp, CategoryTheory.Functor.map_comp_apply]
        change IsGeometricMorphism (edgeFunctor (Edge.mk' (largeCatInfinity.{u}.σ 0
          (largeCatInfinity.{u}.δ 0 e.edge))))
        rw [e.tgt_eq]
        exact isGeometricMorphism_edgeFunctor_mk'_sigma y

/-- The edge of `largeCatInfinity` determined by a functor `f : C.1 ⟶ D.1` between quasicategories
in `SSet.{u + 1}`. -/
@[expose] def edgeOfFunctor {C D : SmallQuasicategory.{u + 1}} (f : C.1 ⟶ D.1) :
    largeCatInfinity.{u}.Edge
      (catInfinity.vertexEquiv.symm C) (catInfinity.vertexEquiv.symm D) :=
  (catEdgeEquiv (catInfinity.vertexEquiv.symm C) (catInfinity.vertexEquiv.symm D)).symm
    (eqToHom (congrArg Subtype.val (catInfinity.vertexEquiv.apply_symm_apply C)) ≫
      f ≫
      eqToHom (congrArg Subtype.val (catInfinity.vertexEquiv.apply_symm_apply D)).symm)

private theorem isGeometricMorphism_eqToHom_comp_iff {A A' B B' : SSet.{w}}
    (hA : A' = A) (hB : B = B') (f : A ⟶ B) :
    IsGeometricMorphism (eqToHom hA ≫ f ≫ eqToHom hB) ↔ IsGeometricMorphism f := by
  subst hA hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- An edge `edgeOfFunctor f` of `largeCatInfinity` belongs to `Top^R_n` if and only if its source
and target are `n`-topoi and `f` is a geometric morphism. -/
theorem edgeOfFunctor_mem_topR_iff (n : ENat) {C D : SmallQuasicategory.{u + 1}} (f : C.1 ⟶ D.1) :
    (edgeOfFunctor f).edge ∈ (topR.{u} n).obj (op ⦋1⦌) ↔
      IsTopos.{u, u + 1} n C.1 ∧ IsTopos.{u, u + 1} n D.1 ∧ IsGeometricMorphism f := by
  rw [edge_mem_topR_iff]
  simp only [edgeOfFunctor, isGeometricMorphism_eqToHom_comp_iff, Equiv.apply_symm_apply]

end

end HigherToposTheory.NToposGeometricMorphisms
