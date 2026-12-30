module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.NTopoi
public import HigherToposTheory.Chapter6.ToposFibrations
public import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
public import HigherToposTheory.Chapter6.TruncatedPresheafColimits
public import HigherToposTheory.Chapter7.ClosedComplementSubtopos

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Localic `n`-topoi

[HTT Definition 6.4.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=672) introduces the
∞-category `Fun_*(X, Y)` of geometric morphisms: the full subcategory of `Fun(X, Y)` spanned by
the functors which admit a left exact left adjoint. For arbitrary simplicial sets this is
`ClosedComplementSubtopos.geometricMorphisms X Y`, already in the Book; we reuse it and export it
as `geometricMorphisms`. Its membership predicate `ClosedComplementSubtopos.IsGeometricMorphism` is
the predicate `IsGeometricPushforward` used here (`isGeometricPushforward_iff_isGeometricMorphism`),
and for ∞-topoi it says that the functor is the pushforward of a `GeometricMorphism`
(`isGeometricPushforward_iff_exists_geometricMorphism`, HTT Definition 6.3.1.1). The vertices of
`Fun(X, Y)` correspond to functors through `functionSpaceVertexEquiv`, which is inverse to
`ClosedComplementSubtopos.functorOfVertex` (`functorOfVertex_eq_functionSpaceVertexEquiv_symm`).
This ∞-category is also the `Fun_*(X, Y)` of HTT Definition 6.3.1.10.

Let `Y` and `P` have finite limits. A geometric morphism `g : Y ⟶ P` is a right adjoint, so it
preserves `k`-truncated objects. Its left exact left adjoint preserves them as well, and the two
restrictions form a geometric morphism `τ≤k Y ⟶ τ≤k P`. Restriction is a simplicial map
`truncationRestriction : Fun_*(Y, P) ⟶ Fun_*(τ≤k Y, τ≤k P)`, because `τ≤k P` is a full
subcategory and so a simplex of `Fun(τ≤k Y, P)` lies in `Fun(τ≤k Y, τ≤k P)` once its vertices do.
This is the map of [HTT Lemma 6.4.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=672)
(for `P = 𝒫(C)` and `k = n - 1`) and the first map in the comparison `θ` of
[HTT Proposition 6.4.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=674).

## Main results

- `geometricMorphisms` (`ClosedComplementSubtopos.geometricMorphisms`): the ∞-category
  `Fun_*(X, Y)`, with the bridges `isGeometricPushforward_iff_isGeometricMorphism`,
  `isGeometricPushforward_iff_exists_geometricMorphism` and
  `functorOfVertex_eq_functionSpaceVertexEquiv_symm`.
- `truncationRestriction` and `truncationRestriction_vertex`: restriction to truncated objects.
- `geometricPrecomp` and `geometricPostcomp`: composition with categorical equivalences.
- `localicComparison`: the map `θ : Fun_*(Z, X) ⟶ Fun_*(τ≤m-1 Z, Y)` of Proposition 6.4.5.7.
- `LocalicRestrictionEquivalence` and `HasLocalicEnvelope`: the statements of Lemma 6.4.5.5 and
  Proposition 6.4.5.7.
- `IsNTopos.hasLocalicEnvelope_self`: Proposition 6.4.5.7 in the case `m = n`.
- `IsNLocalic` and `IsLocalic`: `m`-localic `n`-topoi and `m`-localic ∞-topoi
  ([HTT Definition 6.4.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=674)), for finite
  `m`. For `m = n = ∞` the restriction map is the identity, so that case is not stated.
- `IsNTopos.isNLocalic_self`: every `n`-topos is `n`-localic.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

section General

variable {T A X Y Z : SSet.{w}}

/-! ### Geometric morphisms -/

/-- `g : X ⟶ Y` is the pushforward of a geometric morphism (HTT Definition 6.4.5.1): it admits a
left exact left adjoint. This is `ClosedComplementSubtopos.IsGeometricMorphism`
(`isGeometricPushforward_iff_isGeometricMorphism`); the separate name carries the API below. -/
@[expose] def IsGeometricPushforward (g : X ⟶ Y) : Prop :=
  ClosedComplementSubtopos.IsGeometricMorphism g

/-- Bridge to `ClosedComplementSubtopos.IsGeometricMorphism`: the two predicates agree. -/
theorem isGeometricPushforward_iff_isGeometricMorphism (g : X ⟶ Y) :
    IsGeometricPushforward g ↔ ClosedComplementSubtopos.IsGeometricMorphism g :=
  Iff.rfl

/-! `Fun_*(X, Y)` is `ClosedComplementSubtopos.geometricMorphisms X Y` (HTT Definitions 6.3.1.10
and 6.4.5.1); we export it to this namespace instead of redefining it. -/
export ClosedComplementSubtopos (geometricMorphisms)

/-- `ClosedComplementSubtopos.functorOfVertex` is left inverse to `functionSpaceVertexEquiv`. -/
theorem functionSpaceVertexEquiv_functorOfVertex (x : ((ihom X).obj Y) _⦋0⦌) :
    functionSpaceVertexEquiv X Y (ClosedComplementSubtopos.functorOfVertex x) = x := by
  apply SSet.yonedaEquiv.symm.injective
  rw [functionSpaceVertexEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
    curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  unfold ClosedComplementSubtopos.functorOfVertex
  generalize SSet.yonedaEquiv.symm x = φ
  rw [curry', ← curry_natural_left, curry_eq_iff]
  have h : X ◁ (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
      stdSimplex.isTerminalObj₀).inv ≫ (ρ_ X).hom ≫
        CartesianMonoidalCategory.lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id,
        CartesianMonoidalCategory.rightUnitor_hom,
        CartesianMonoidalCategory.whiskerLeft_fst, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [reassoc_of% h]
  rfl

/-- **Bridge to `ClosedComplementSubtopos.functorOfVertex`**: it is the inverse of
`functionSpaceVertexEquiv`, the vertex↔functor conversion used in this file. -/
theorem functorOfVertex_eq_functionSpaceVertexEquiv_symm (x : ((ihom X).obj Y) _⦋0⦌) :
    ClosedComplementSubtopos.functorOfVertex x = (functionSpaceVertexEquiv X Y).symm x :=
  (Equiv.eq_symm_apply _).2 (functionSpaceVertexEquiv_functorOfVertex x)

@[simp]
theorem functionSpaceVertexEquiv_mem_geometricMorphisms (g : X ⟶ Y) :
    functionSpaceVertexEquiv X Y g ∈ (geometricMorphisms X Y).obj (op ⦋0⦌) ↔
      IsGeometricPushforward g := by
  rw [ClosedComplementSubtopos.geometricMorphisms, mem_fullSubcategory_obj_zero]
  exact iff_of_eq (congrArg ClosedComplementSubtopos.IsGeometricMorphism
    ((functorOfVertex_eq_functionSpaceVertexEquiv_symm _).trans (Equiv.symm_apply_apply _ g)))

/-- A vertex of `Fun_*(X, Y)` is a geometric pushforward. -/
theorem isGeometricPushforward_vertex (x : (geometricMorphisms X Y : SSet.{w}) _⦋0⦌) :
    IsGeometricPushforward ((functionSpaceVertexEquiv X Y).symm x.val) := by
  have h := x.property
  rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv X Y) x.val,
    functionSpaceVertexEquiv_mem_geometricMorphisms] at h
  exact h

/-- The vertex of `Fun_*(X, Y)` given by a geometric pushforward. -/
def geometricVertex (g : X ⟶ Y) (hg : IsGeometricPushforward g) :
    (geometricMorphisms X Y : SSet.{w}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv X Y g, (functionSpaceVertexEquiv_mem_geometricMorphisms g).2 hg⟩

/-- `ClosedComplementSubtopos.functorOfVertex` recovers `g` from `geometricVertex g hg`. -/
@[simp]
theorem functorOfVertex_geometricVertex (g : X ⟶ Y) (hg : IsGeometricPushforward g) :
    ClosedComplementSubtopos.functorOfVertex (geometricVertex g hg).val = g := by
  rw [functorOfVertex_eq_functionSpaceVertexEquiv_symm]
  exact Equiv.symm_apply_apply _ g

private theorem exists_homotopyInverse {e : X ⟶ Y} [X.Quasicategory] [Y.Quasicategory]
    (he : categoricalEquivalences e) :
    ∃ s : Y ⟶ X, categoricalEquivalences s ∧ AreHomotopic (e ≫ s) (𝟙 X) ∧
      AreHomotopic (s ≫ e) (𝟙 Y) := by
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨s, (categoricalEquivalences_iff_exists_inverse s).2 ⟨e, h₂, h₁⟩,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

private theorem isLeftExact_of_categoricalEquivalences [X.Quasicategory] [Y.Quasicategory]
    {e : X ⟶ Y} (he : categoricalEquivalences e) : IsLeftExact e := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2 (isKappaRightExact_of_isCategoricalEquivalence
    Cardinal.isRegular_aleph0
      (.of_categoricalEquivalences _ ((SSet.categoricalEquivalences_op_iff e).2 he)))

/-- A categorical equivalence of ∞-categories is a geometric pushforward. -/
theorem isGeometricPushforward_of_categoricalEquivalences [X.Quasicategory] [Y.Quasicategory]
    {e : X ⟶ Y} (he : categoricalEquivalences e) : IsGeometricPushforward e := by
  obtain ⟨s, hs, h₁, h₂⟩ := exists_homotopyInverse he
  exact ⟨s, isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁,
    isLeftExact_of_categoricalEquivalences hs⟩

/-- Geometric pushforwards compose. -/
theorem IsGeometricPushforward.comp {g : X ⟶ Y} {g' : Y ⟶ Z} (hg : IsGeometricPushforward g)
    (hg' : IsGeometricPushforward g') : IsGeometricPushforward (g ≫ g') := by
  obtain ⟨f, hf, hfl⟩ := hg
  obtain ⟨f', hf', hfl'⟩ := hg'
  exact ⟨f' ≫ f, isQuasicategoryLeftAdjoint_comp f' f g' g hf' hf, IsKappaLeftExact.comp hfl' hfl⟩

/-! ### Lifting into function spaces of full subcategories -/

/-- A map into `Fun(A, X)` whose vertices are functors with values in a full subcategory of `X`
factors through `Fun(A, X')`, for that full subcategory `X'`. -/
theorem exists_lift_ihom_fullSubcategory (Q : ObjectProperty X.HomotopyCategory)
    (h : T ⟶ (ihom A).obj X)
    (hh : ∀ (t : T _⦋0⦌) (a : A _⦋0⦌), Q (HomotopyCategory.mk
      (((functionSpaceVertexEquiv A X).symm (h.app (op ⦋0⦌) t)).app (op ⦋0⦌) a))) :
    ∃ h' : T ⟶ (ihom A).obj (fullSubcategory X Q : SSet.{w}),
      h' ≫ (ihom A).map (fullSubcategory X Q).ι = h := by
  let j := (ihom A).map (fullSubcategory X Q).ι
  have : IsIso (toFullVertexImage j) := isIso_toFullVertexImage_ihom_fullSubcategory A Q
  have hr : Subcomplex.range h ≤ fullVertexImage j := by
    refine range_le_fullSubcategory_of_vertices _ h fun t ↦ ?_
    let φ := (functionSpaceVertexEquiv A X).symm (h.app (op ⦋0⦌) t)
    let φ' : A ⟶ (fullSubcategory X Q : SSet.{w}) :=
      Subcomplex.lift φ (range_le_fullSubcategory_of_vertices Q φ (hh t))
    refine ⟨functionSpaceVertexEquiv _ _ φ', ?_⟩
    change j.app (op ⦋0⦌) _ = h.app (op ⦋0⦌) t
    rw [functionSpaceVertexEquiv_post, Subcomplex.lift_ι]
    exact Equiv.apply_symm_apply _ _
  have e : inv (toFullVertexImage j) ≫ j = (fullVertexImage j).ι := by
    rw [IsIso.inv_comp_eq, toFullVertexImage_ι]
  exact ⟨Subcomplex.lift h hr ≫ inv (toFullVertexImage j), by
    rw [Category.assoc, e, Subcomplex.lift_ι]⟩

/-- A map into `Fun(A, X)` whose vertices are geometric pushforwards lands in `Fun_*(A, X)`. -/
private theorem range_le_geometricMorphisms (h : T ⟶ (ihom A).obj X)
    (hh : ∀ t : T _⦋0⦌, IsGeometricPushforward
      ((functionSpaceVertexEquiv A X).symm (h.app (op ⦋0⦌) t))) :
    Subcomplex.range h ≤ geometricMorphisms A X :=
  range_le_fullSubcategory_of_vertices _ h hh

/-! ### Composition with equivalences -/

/-- **Precomposition with a categorical equivalence** `e : A ⟶ Z`, as a map
`Fun_*(Z, X) ⟶ Fun_*(A, X)`. -/
def geometricPrecomp [A.Quasicategory] [Z.Quasicategory] (e : A ⟶ Z)
    (he : categoricalEquivalences e) :
    (geometricMorphisms Z X : SSet.{w}) ⟶ (geometricMorphisms A X : SSet.{w}) :=
  Subcomplex.lift ((geometricMorphisms Z X).ι ≫ (pre e).app X) <|
    range_le_geometricMorphisms _ fun x ↦ by
      have hx := isGeometricPushforward_vertex x
      change IsGeometricPushforward ((functionSpaceVertexEquiv A X).symm
        (((pre e).app X).app (op ⦋0⦌) x.val))
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Z X) x.val,
        functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      exact (isGeometricPushforward_of_categoricalEquivalences he).comp hx

@[reassoc (attr := simp)]
theorem geometricPrecomp_ι [A.Quasicategory] [Z.Quasicategory] (e : A ⟶ Z)
    (he : categoricalEquivalences e) :
    geometricPrecomp (X := X) e he ≫ (geometricMorphisms A X).ι =
      (geometricMorphisms Z X).ι ≫ (pre e).app X :=
  Subcomplex.lift_ι _ _

theorem geometricPrecomp_comp [A.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    (e : A ⟶ Y) (he : categoricalEquivalences e) (e' : Y ⟶ Z) (he' : categoricalEquivalences e')
    (he'' : categoricalEquivalences (e ≫ e')) :
    geometricPrecomp (X := X) e' he' ≫ geometricPrecomp e he = geometricPrecomp (e ≫ e') he'' := by
  apply (cancel_mono (geometricMorphisms A X).ι).1
  simp only [Category.assoc, geometricPrecomp_ι, geometricPrecomp_ι_assoc, pre_map,
    NatTrans.comp_app]

theorem geometricPrecomp_id [A.Quasicategory] (he : categoricalEquivalences (𝟙 A)) :
    geometricPrecomp (X := X) (𝟙 A) he = 𝟙 _ := by
  apply (cancel_mono (geometricMorphisms A X).ι).1
  simp only [geometricPrecomp_ι, pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]

/-- Precomposition with an isomorphism is an isomorphism of ∞-categories of geometric
morphisms. -/
theorem isIso_geometricPrecomp [A.Quasicategory] [Z.Quasicategory] (e : A ⟶ Z) [IsIso e]
    (he : categoricalEquivalences e) : IsIso (geometricPrecomp (X := X) e he) := by
  have hi : categoricalEquivalences (inv e) := categoricalEquivalences.of_isIso _
  refine ⟨geometricPrecomp (inv e) hi, ?_, ?_⟩
  · rw [geometricPrecomp_comp _ _ _ _
      (by rw [IsIso.inv_hom_id]; exact categoricalEquivalences.of_isIso _)]
    simp only [IsIso.inv_hom_id]
    exact geometricPrecomp_id _
  · rw [geometricPrecomp_comp _ _ _ _
      (by rw [IsIso.hom_inv_id]; exact categoricalEquivalences.of_isIso _)]
    simp only [IsIso.hom_inv_id]
    exact geometricPrecomp_id _

/-- **Postcomposition with a categorical equivalence** `e : X ⟶ Y`, as a map
`Fun_*(A, X) ⟶ Fun_*(A, Y)`. -/
def geometricPostcomp [X.Quasicategory] [Y.Quasicategory] (e : X ⟶ Y)
    (he : categoricalEquivalences e) :
    (geometricMorphisms A X : SSet.{w}) ⟶ (geometricMorphisms A Y : SSet.{w}) :=
  Subcomplex.lift ((geometricMorphisms A X).ι ≫ (ihom A).map e) <|
    range_le_geometricMorphisms _ fun x ↦ by
      have hx := isGeometricPushforward_vertex x
      change IsGeometricPushforward ((functionSpaceVertexEquiv A Y).symm
        (((ihom A).map e).app (op ⦋0⦌) x.val))
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv A X) x.val,
        functionSpaceVertexEquiv_post, Equiv.symm_apply_apply]
      exact hx.comp (isGeometricPushforward_of_categoricalEquivalences he)

@[reassoc (attr := simp)]
theorem geometricPostcomp_ι [X.Quasicategory] [Y.Quasicategory] (e : X ⟶ Y)
    (he : categoricalEquivalences e) :
    geometricPostcomp (A := A) e he ≫ (geometricMorphisms A Y).ι =
      (geometricMorphisms A X).ι ≫ (ihom A).map e :=
  Subcomplex.lift_ι _ _

theorem geometricPostcomp_comp [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    (e : X ⟶ Y) (he : categoricalEquivalences e) (e' : Y ⟶ Z) (he' : categoricalEquivalences e')
    (he'' : categoricalEquivalences (e ≫ e')) :
    geometricPostcomp (A := A) e he ≫ geometricPostcomp e' he' =
      geometricPostcomp (e ≫ e') he'' := by
  apply (cancel_mono (geometricMorphisms A Z).ι).1
  simp only [Category.assoc, geometricPostcomp_ι, geometricPostcomp_ι_assoc, Functor.map_comp]

theorem geometricPostcomp_id [X.Quasicategory] (he : categoricalEquivalences (𝟙 X)) :
    geometricPostcomp (A := A) (𝟙 X) he = 𝟙 _ := by
  apply (cancel_mono (geometricMorphisms A X).ι).1
  simp only [geometricPostcomp_ι, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp]

/-- Postcomposition with an isomorphism is an isomorphism of ∞-categories of geometric
morphisms. -/
theorem isIso_geometricPostcomp [X.Quasicategory] [Y.Quasicategory] (e : X ⟶ Y) [IsIso e]
    (he : categoricalEquivalences e) : IsIso (geometricPostcomp (A := A) e he) := by
  have hi : categoricalEquivalences (inv e) := categoricalEquivalences.of_isIso _
  refine ⟨geometricPostcomp (inv e) hi, ?_, ?_⟩
  · rw [geometricPostcomp_comp _ _ _ _
      (by rw [IsIso.hom_inv_id]; exact categoricalEquivalences.of_isIso _)]
    simp only [IsIso.hom_inv_id]
    exact geometricPostcomp_id _
  · rw [geometricPostcomp_comp _ _ _ _
      (by rw [IsIso.inv_hom_id]; exact categoricalEquivalences.of_isIso _)]
    simp only [IsIso.inv_hom_id]
    exact geometricPostcomp_id _

/-! ### Restriction to truncated objects -/

/-- A geometric pushforward `g : Y ⟶ P` between ∞-categories with finite limits preserves
`k`-truncated objects. -/
theorem IsGeometricPushforward.isTruncatedObject_map {P : SSet.{w}} {g : Y ⟶ P}
    (hg : IsGeometricPushforward g) (hY : AdmitsFiniteColimits Y.op) (k : ℤ) :
    ∀ y : Y _⦋0⦌, IsTruncatedObject k y → IsTruncatedObject k (g.app (op ⦋0⦌) y) := by
  obtain ⟨f, adj, hf⟩ := hg
  let : P.Quasicategory := hf.1
  let : Y.Quasicategory := hf.2.1
  have hgex : IsLeftExact g := (isLeftExact_iff_preservesFiniteLimitDiagrams hY g).2
    fun _ _ q hq ↦ adj.isLimitDiagram_comp q hq
  exact fun y hy ↦ hgex.isTruncatedObject_map
    (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hY K p) k hy

/-- **Restriction of a geometric morphism to truncated objects.** If `g : Y ⟶ P` is a geometric
pushforward between ∞-categories with finite limits, then so is `τ≤k g : τ≤k Y ⟶ τ≤k P`. -/
theorem IsGeometricPushforward.restrict_truncatedObjects {P : SSet.{w}} {g : Y ⟶ P}
    (hg : IsGeometricPushforward g) (hY : AdmitsFiniteColimits Y.op)
    (hP : AdmitsFiniteColimits P.op) (k : ℤ) :
    IsGeometricPushforward (truncatedObjectsMap g k (hg.isTruncatedObject_map hY k)) := by
  obtain ⟨f, adj, hf⟩ := hg
  let : P.Quasicategory := hf.1
  let : Y.Quasicategory := hf.2.1
  have hfk (x : P _⦋0⦌) (hx : IsTruncatedObject k x) :
      IsTruncatedObject k (f.app (op ⦋0⦌) x) := hf.isTruncatedObject_map
    (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hP K p) k hx
  let : (truncatedObjects k P : SSet.{w}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k Y : SSet.{w}).Quasicategory := fullSubcategory_quasicategory _
  exact ⟨truncatedObjectsMap f k hfk, adj.restrict_fullSubcategories (truncatedObjectsMap_ι _ _ _)
    (truncatedObjectsMap_ι _ _ _), hf.restrict_truncatedObjects hP k hfk⟩

variable {P : SSet.{w}}

private theorem truncationRestriction_aux (hY : AdmitsFiniteColimits Y.op) (k : ℤ) :
    ∃ h' : (geometricMorphisms Y P : SSet.{w}) ⟶
        (ihom (truncatedObjects k Y : SSet.{w})).obj (truncatedObjects k P : SSet.{w}),
      h' ≫ (ihom _).map (truncatedObjects k P).ι =
        (geometricMorphisms Y P).ι ≫ (pre (truncatedObjects k Y).ι).app P := by
  refine exists_lift_ihom_fullSubcategory _ _ fun x a ↦ ?_
  have hx := isGeometricPushforward_vertex x
  change IsTruncatedObject k (((functionSpaceVertexEquiv _ P).symm
    (((pre (truncatedObjects k Y).ι).app P).app (op ⦋0⦌) x.val)).app (op ⦋0⦌) a)
  rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Y P) x.val,
    functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
  exact hx.isTruncatedObject_map hY k _ (isTruncatedObject_val a)

/-- The restriction to `τ≤k Y` of the functors in `Fun_*(Y, P)`, as a map into
`Fun(τ≤k Y, τ≤k P)`. -/
private def truncationRestrictionFun (hY : AdmitsFiniteColimits Y.op) (k : ℤ) :
    (geometricMorphisms Y P : SSet.{w}) ⟶
      (ihom (truncatedObjects k Y : SSet.{w})).obj (truncatedObjects k P : SSet.{w}) :=
  (truncationRestriction_aux hY k).choose

private theorem truncationRestrictionFun_spec (hY : AdmitsFiniteColimits Y.op) (k : ℤ) :
    truncationRestrictionFun (P := P) hY k ≫ (ihom _).map (truncatedObjects k P).ι =
      (geometricMorphisms Y P).ι ≫ (pre (truncatedObjects k Y).ι).app P :=
  (truncationRestriction_aux hY k).choose_spec

private theorem truncationRestrictionFun_vertex (hY : AdmitsFiniteColimits Y.op) (k : ℤ)
    (x : (geometricMorphisms Y P : SSet.{w}) _⦋0⦌) :
    (functionSpaceVertexEquiv _ _).symm ((truncationRestrictionFun hY k).app (op ⦋0⦌) x) =
      truncatedObjectsMap ((functionSpaceVertexEquiv Y P).symm x.val) k
        ((isGeometricPushforward_vertex x).isTruncatedObject_map hY k) := by
  apply (cancel_mono (truncatedObjects k P).ι).1
  apply (functionSpaceVertexEquiv _ _).injective
  rw [truncatedObjectsMap_ι, ← functionSpaceVertexEquiv_post, ← functionSpaceVertexEquiv_pre,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg (fun φ ↦ φ.app (op ⦋0⦌) x) (truncationRestrictionFun_spec hY k)

/-- **Restriction to truncated objects** (the map of HTT Lemma 6.4.5.5):
`Fun_*(Y, P) ⟶ Fun_*(τ≤k Y, τ≤k P)`, for ∞-categories `Y` and `P` with finite limits. -/
def truncationRestriction (hY : AdmitsFiniteColimits Y.op) (hP : AdmitsFiniteColimits P.op)
    (k : ℤ) : (geometricMorphisms Y P : SSet.{w}) ⟶
      (geometricMorphisms (truncatedObjects k Y : SSet.{w}) (truncatedObjects k P) : SSet.{w}) :=
  Subcomplex.lift (truncationRestrictionFun hY k) <|
    range_le_geometricMorphisms _ fun x ↦ by
      rw [truncationRestrictionFun_vertex]
      exact (isGeometricPushforward_vertex x).restrict_truncatedObjects hY hP k

/-- On ambient function spaces, `truncationRestriction` is restriction along `τ≤k Y ⊆ Y`
followed by the corestriction to `τ≤k P ⊆ P`. -/
theorem truncationRestriction_ι_map (hY : AdmitsFiniteColimits Y.op)
    (hP : AdmitsFiniteColimits P.op) (k : ℤ) :
    truncationRestriction hY hP k ≫ (geometricMorphisms _ _).ι ≫
        (ihom _).map (truncatedObjects k P).ι =
      (geometricMorphisms Y P).ι ≫ (pre (truncatedObjects k Y).ι).app P := by
  rw [← Category.assoc, truncationRestriction, Subcomplex.lift_ι,
    truncationRestrictionFun_spec]

/-- **The vertices of `truncationRestriction`.** It sends a geometric pushforward `g` to its
restriction `τ≤k g`. -/
theorem truncationRestriction_vertex (hY : AdmitsFiniteColimits Y.op)
    (hP : AdmitsFiniteColimits P.op) (k : ℤ) (g : Y ⟶ P) (hg : IsGeometricPushforward g) :
    (truncationRestriction hY hP k).app (op ⦋0⦌) (geometricVertex g hg) =
      geometricVertex (truncatedObjectsMap g k (hg.isTruncatedObject_map hY k))
        (hg.restrict_truncatedObjects hY hP k) := by
  apply Subtype.ext
  change (truncationRestrictionFun hY k).app (op ⦋0⦌) (geometricVertex g hg) =
    functionSpaceVertexEquiv _ _ _
  apply (functionSpaceVertexEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, truncationRestrictionFun_vertex]
  congr 1

end General

/-- **Bridge to HTT Definition 6.3.1.1** (`GeometricMorphism`): between ∞-topoi, a functor is a
geometric pushforward exactly when it is the pushforward of a geometric morphism. -/
theorem isGeometricPushforward_iff_exists_geometricMorphism {X Y : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) (g : X ⟶ Y) :
    IsGeometricPushforward g ↔ ∃ φ : GeometricMorphism.{u, v} X Y, φ.pushforward = g := by
  constructor
  · rintro ⟨f, adj, hf⟩
    exact ⟨⟨hX, hY, g, f, adj, hf⟩, rfl⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.inverseImage, φ.adjunction, φ.leftExact⟩

/-! ### The statements of HTT Lemma 6.4.5.5 and Proposition 6.4.5.7 -/

/-- **The statement of HTT Lemma 6.4.5.5.** Let `C` be a small `n`-category which admits finite
limits and let `Y` be an ∞-topos. Then restriction `Fun_*(Y, 𝒫(C)) ⟶ Fun_*(τ≤n-1 Y, 𝒫_{≤n-1}(C))`
is an equivalence of ∞-categories. -/
@[expose] def LocalicRestrictionEquivalence (n : ℕ) : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], IsNCategory n C → AdmitsFiniteColimits C.op →
    ∀ (Y : SSet.{max (u + 1) v}) (hY : IsInfinityTopos.{u, v} Y),
      categoricalEquivalences (truncationRestriction hY.admitsFiniteColimits_op
        (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C) ((n : ℤ) - 1))

/-- **The comparison map `θ` of HTT Proposition 6.4.5.7**: for an `n`-topos `Z`, an `n`-topos `X`,
and `f : τ≤m-1 X ⟶ Y`, restriction to `(m-1)`-truncated objects followed by composition with `f`,
`Fun_*(Z, X) ⟶ Fun_*(τ≤m-1 Z, Y)`. -/
def localicComparison {n : ℕ} (m : ℕ) {Z X Y : SSet.{max (u + 1) v}}
    (hZ : IsNTopos.{u, v} n Z) (hX : IsNTopos.{u, v} n X) [Y.Quasicategory]
    (f : (truncatedObjects ((m : ℤ) - 1) X : SSet) ⟶ Y) (hf : categoricalEquivalences f) :
    (geometricMorphisms Z X : SSet) ⟶
      (geometricMorphisms (truncatedObjects ((m : ℤ) - 1) Z : SSet) Y : SSet) :=
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
  truncationRestriction hZ.admitsFiniteColimits_op hX.admitsFiniteColimits_op _ ≫
    geometricPostcomp f hf

set_option linter.checkUnivs false in
/-- **The statement of HTT Proposition 6.4.5.7** for finite `m ≤ n` and an `m`-topos `Y`: there
are an `n`-topos `X` and an equivalence `f : τ≤m-1 X ⟶ Y` such that, for every `n`-topos `Z`,
`θ : Fun_*(Z, X) ⟶ Fun_*(τ≤m-1 Z, Y)` is an equivalence of ∞-categories. -/
@[expose] def HasLocalicEnvelope (m n : ℕ) (Y : SSet.{max (u + 1) v}) [Y.Quasicategory] : Prop :=
  ∃ (X : SSet.{max (u + 1) v}) (hX : IsNTopos.{u, v} n X)
    (f : (truncatedObjects ((m : ℤ) - 1) X : SSet) ⟶ Y) (hf : categoricalEquivalences f),
    ∀ (Z : SSet.{max (u + 1) v}) (hZ : IsNTopos.{u, v} n Z),
      categoricalEquivalences (localicComparison m hZ hX f hf)

/-! ### The case `m = n` -/

/-- In an `n`-topos every object is `(n-1)`-truncated, so the inclusion `τ≤n-1 X ⟶ X` is an
isomorphism. -/
theorem IsNTopos.isIso_truncatedObjects_ι {n : ℕ} {X : SSet.{max (u + 1) v}}
    (h : IsNTopos.{u, v} n X) : IsIso (truncatedObjects ((n : ℤ) - 1) X).ι := by
  have htop : truncatedObjects ((n : ℤ) - 1) X = ⊤ := by
    apply le_antisymm le_top
    intro d x _ v
    exact h.isTruncatedObject _
  have key : ∀ S : X.Subcomplex, S = ⊤ → IsIso S.ι := by
    rintro S rfl
    exact (inferInstance : IsIso (Subcomplex.topIso X).hom)
  exact key _ htop

/-- **HTT Proposition 6.4.5.7 for `m = n`.** Every `n`-topos `Y` is its own localic envelope: take
`X = Y` and `f : τ≤n-1 Y ⟶ Y` the inclusion, which is an isomorphism. -/
theorem IsNTopos.hasLocalicEnvelope_self {n : ℕ} {Y : SSet.{max (u + 1) v}}
    (hY : IsNTopos.{u, v} n Y) :
    let : Y.Quasicategory := hY.quasicategory
    HasLocalicEnvelope.{u, v} n n Y := by
  intro
  have hYι := hY.isIso_truncatedObjects_ι
  refine ⟨Y, hY, (truncatedObjects ((n : ℤ) - 1) Y).ι, categoricalEquivalences.of_isIso _,
    fun Z hZ ↦ ?_⟩
  let : Z.Quasicategory := hZ.quasicategory
  let : (truncatedObjects ((n : ℤ) - 1) Z : SSet).Quasicategory := fullSubcategory_quasicategory _
  have hZι := hZ.isIso_truncatedObjects_ι
  have he : categoricalEquivalences (truncatedObjects ((n : ℤ) - 1) Z).ι :=
    categoricalEquivalences.of_isIso _
  have hθ : localicComparison n hZ hY (truncatedObjects ((n : ℤ) - 1) Y).ι
      (categoricalEquivalences.of_isIso _) =
      geometricPrecomp _ he := by
    apply (cancel_mono (geometricMorphisms _ Y).ι).1
    simp only [localicComparison, Category.assoc, geometricPostcomp_ι, geometricPrecomp_ι]
    exact truncationRestriction_ι_map _ _ _
  rw [hθ]
  have := isIso_geometricPrecomp (X := Y) _ he
  exact categoricalEquivalences.of_isIso _

/-! ### `m`-localic topoi (HTT Definition 6.4.5.8) -/

set_option linter.checkUnivs false in
/-- **HTT Definition 6.4.5.8** for finite `0 ≤ m ≤ n`. An `n`-topos `X` is *`m`-localic* if, for
every `n`-topos `Y`, restriction to `(m-1)`-truncated objects
`Fun_*(Y, X) ⟶ Fun_*(τ≤m-1 Y, τ≤m-1 X)` is an equivalence of ∞-categories. -/
@[expose] def IsNLocalic (m n : ℕ) (X : SSet.{max (u + 1) v}) : Prop :=
  m ≤ n ∧ ∃ hX : IsNTopos.{u, v} n X, ∀ (Y : SSet.{max (u + 1) v}) (hY : IsNTopos.{u, v} n Y),
    categoricalEquivalences (truncationRestriction hY.admitsFiniteColimits_op
      hX.admitsFiniteColimits_op ((m : ℤ) - 1))

set_option linter.checkUnivs false in
/-- **HTT Definition 6.4.5.8** for `n = ∞` and finite `m`. An ∞-topos `X` is *`m`-localic* if,
for every ∞-topos `Y`, restriction to `(m-1)`-truncated objects
`Fun_*(Y, X) ⟶ Fun_*(τ≤m-1 Y, τ≤m-1 X)` is an equivalence of ∞-categories. -/
@[expose] def IsLocalic (m : ℕ) (X : SSet.{max (u + 1) v}) : Prop :=
  ∃ hX : IsInfinityTopos.{u, v} X, ∀ (Y : SSet.{max (u + 1) v}) (hY : IsInfinityTopos.{u, v} Y),
    categoricalEquivalences (truncationRestriction hY.admitsFiniteColimits_op
      hX.admitsFiniteColimits_op ((m : ℤ) - 1))

/-- An `m`-localic ∞-topos is an ∞-topos. -/
theorem IsLocalic.isInfinityTopos {m : ℕ} {X : SSet.{max (u + 1) v}}
    (h : IsLocalic.{u, v} m X) : IsInfinityTopos.{u, v} X :=
  h.1

/-- An `m`-localic `n`-topos is an `n`-topos. -/
theorem IsNLocalic.isNTopos {m n : ℕ} {X : SSet.{max (u + 1) v}}
    (h : IsNLocalic.{u, v} m n X) : IsNTopos.{u, v} n X :=
  h.2.1

/-- For `n`-topoi `Y` and `X`, restriction `Fun_*(Y, X) ⟶ Fun_*(τ≤n-1 Y, τ≤n-1 X)` is an
equivalence: both inclusions of `(n-1)`-truncated objects are isomorphisms. -/
theorem IsNTopos.categoricalEquivalences_truncationRestriction {n : ℕ}
    {Y X : SSet.{max (u + 1) v}} (hY : IsNTopos.{u, v} n Y) (hX : IsNTopos.{u, v} n X) :
    categoricalEquivalences (truncationRestriction hY.admitsFiniteColimits_op
      hX.admitsFiniteColimits_op ((n : ℤ) - 1)) := by
  let : X.Quasicategory := hX.quasicategory
  let : Y.Quasicategory := hY.quasicategory
  let : (truncatedObjects ((n : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects ((n : ℤ) - 1) Y : SSet).Quasicategory := fullSubcategory_quasicategory _
  have hXι := hX.isIso_truncatedObjects_ι
  have hYι := hY.isIso_truncatedObjects_ι
  have heX : categoricalEquivalences (truncatedObjects ((n : ℤ) - 1) X).ι :=
    categoricalEquivalences.of_isIso _
  have heY : categoricalEquivalences (truncatedObjects ((n : ℤ) - 1) Y).ι :=
    categoricalEquivalences.of_isIso _
  have hθ : truncationRestriction hY.admitsFiniteColimits_op hX.admitsFiniteColimits_op
      ((n : ℤ) - 1) ≫ geometricPostcomp _ heX = geometricPrecomp _ heY := by
    apply (cancel_mono (geometricMorphisms _ X).ι).1
    simp only [Category.assoc, geometricPostcomp_ι, geometricPrecomp_ι]
    exact truncationRestriction_ι_map _ _ _
  have := isIso_geometricPrecomp (X := X) _ heY
  have := isIso_geometricPostcomp (A := (truncatedObjects ((n : ℤ) - 1) Y : SSet)) _ heX
  have hr : truncationRestriction hY.admitsFiniteColimits_op hX.admitsFiniteColimits_op
      ((n : ℤ) - 1) = geometricPrecomp _ heY ≫ inv (geometricPostcomp _ heX) := by
    rw [← hθ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hr]
  exact categoricalEquivalences.of_isIso _

/-- **Every `n`-topos is `n`-localic** (HTT Definition 6.4.5.8 with `m = n`). -/
theorem IsNTopos.isNLocalic_self {n : ℕ} {X : SSet.{max (u + 1) v}} (hX : IsNTopos.{u, v} n X) :
    IsNLocalic.{u, v} n n X :=
  ⟨le_rfl, hX, fun _ hY ↦ hY.categoricalEquivalences_truncationRestriction hX⟩

end

end HigherToposTheory
