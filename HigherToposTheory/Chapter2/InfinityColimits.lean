/-
The private `range_le_fullSubcategory_of_boundary` is adapted from the range argument of
`finalVertices_boundaryFilling` in LeanFormalizations/Quasicategories/FinalVertices.lean at
8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.RelativeOvercategories
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter2.StrongFinality
public import LeanFormalizations.Quasicategories.LimitCones
import HigherToposTheory.Chapter2.StrongInitiality
import LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.FinalVertices
import LeanFormalizations.Quasicategories.FirstOuterHornFilling
import LeanFormalizations.Quasicategories.PrefixPointJoinHorn
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms

/-!
# Limits and colimits in ∞-categories

[HTT §1.2.13, printed pp. 46–49](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=64)
(April 9, 2017, PDF pp. 64–67).

## Definition 1.2.13.4

`IsInfinityColimit p c` says that the vertex `c` of the Book undercategory `C_{p/}` is strongly
initial, using the shared `IsInitial`, which is dual to Definition 1.2.12.3 (Remark 1.2.12.6).
Dually, `IsInfinityLimit p c` says that `c` is strongly final in the Book overcategory `C_{/p}`.
The definitions make sense for every simplicial set. They agree with the shared
`IsColimitCocone` and `IsLimitCone` through the Book comparisons of slices with the shared
simplicial sets of cocones and cones, and with the trivial Kan fibration form of
Definition 1.2.12.3 for the point slices of `C_{p/}` and `C_{/p}`.

The source calls such a vertex an initial object, and a limit a final object in the sense of
Definition 1.2.12.1. For an ∞-category the limit half agrees with the source through
Corollary 1.2.12.5, which identifies final objects with strongly final ones and is proved
(`SimplicialMap.isHFinal_iff_isFinal`). The colimit half agrees with the source through the
dual of Corollary 1.2.12.5 (in Remark 1.2.12.6), which is proved as well
(`SimplicialMap.isHInitial_iff_isInitial`). The slices of an ∞-category are quasicategories,
and the leaf module `HigherToposTheory.Chapter4.InfinityColimitComparison` states both
comparisons for `IsInfinityColimit` and `IsInfinityLimit`, together with the results below for
colimits in the printed sense. The definitions here use the strong notion, which
Definition 1.2.12.3 takes from Joyal, to whom the source also credits Definition 1.2.13.4.

The names avoid `IsColimit` and `IsLimit`. Those short names would be ambiguous with Mathlib's
`CategoryTheory.Limits.IsColimit` and `CategoryTheory.Limits.IsLimit` wherever both
namespaces are open, and the Mathlib notions are structures for ordinary categories.

## Remark 1.2.13.5

A vertex of `C_{p/}` is an extension of `p` over `K ⋆ Δ⁰`
(`simplicialUndercategoryVertexEquiv`), and `IsColimitDiagram f` says that `f : K ⋆ Δ⁰ ⟶ C`
is a colimit of its restriction to `K`. Dually for `IsLimitDiagram`. The full subcategory of
`C_{p/}` on the colimits of `p` (`infinityColimits p`) is empty or a Kan complex whose terminal
map is a trivial Kan fibration. The proof applies the shared form of Proposition 1.2.12.9 to the
final vertices of the simplicial opposite of `C_{p/}`, and needs no horn fillers.

## Remark 1.2.13.7

For a Book full subcategory `C⁰ ⊆ C` and a diagram `p` in `C⁰`, the square formed by
`C⁰_{p/} ⟶ C_{p/}`, the two projections and the inclusion `C⁰ ⊆ C` is a pullback. Every vertex
of a join comes from one of its factors, so a join extension lies in `C⁰` once both
restrictions do. A boundary of positive dimension contains all vertices of its simplex, so the
boundary fillers witnessing a colimit in `C` lie in `C⁰` as well.

## Proposition 1.2.13.8

Let `q : T ⟶ C`, `p : K ⟶ C_{/q}` and `p₀ : K ⟶ C` the composite. Assertion (1) and the "if"
half of (2) are proved for every simplicial set `C`, and the "only if" half of (2) for a
quasicategory `C`. The route differs from the source, which solves one lifting problem against
a reassociated join. Here a vertex and a simplex of either `(C_{/q})_{p/}` or `(C_{p₀/})_{/r}`
are join extensions `K ⋆ Δⁿ ⋆ T ⟶ C`, bracketed in the two ways, where `r : T ⟶ C_{p₀/}`
classifies the same extension `K ⋆ T ⟶ C` as `p`. This gives
`simplicialUndercategoryOvercategoryIso`, which carries the map to `C_{p₀/}` to the
overcategory projection. The proposition then reduces to an overcategory `Y_{/r}` of
`Y = C_{p₀/}`. Over a strongly initial vertex `y` of `Y` there is a vertex `c` of `Y_{/r}`, and
every such `c` is strongly initial: the same isomorphism identifies the projection from the
undercategory of `c` with the map `(Y_{y/})_{/r'} ⟶ Y_{/r}` induced by `Y_{y/} ⟶ Y`, which is a
trivial Kan fibration because `y` is strongly initial.

For the "only if" half the source argues that two colimits of `p` are equivalent. Here the
strongly initial vertices of `Y_{/r}` span a Kan complex, so two of them are joined by an edge
with an inverse, and its image in `Y` is an invertible edge out of the colimit of `p₀`. When `C`
is a quasicategory so is `Y`, and the target of an invertible edge out of a strongly initial
vertex of a quasicategory is strongly initial. That last step cones a boundary off the
initial vertex and fills the resulting first outer horn with the shared form of Joyal's
theorem, `exists_firstOuterHornExtension_of_invStruct`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

open LeanFormalizations.Quasicategories (IsInitial IsFinal isInitial_iff_boundary
  boundaryFirstVertex finalVertices finalVertices_eq_bot_iff
  finalVertices_eq_bot_or_contractibleKan)

/-! ### Definition 1.2.13.4 -/

/-- **HTT Definition 1.2.13.4.** A vertex `c` of the Book undercategory `C_{p/}` is a colimit
of the diagram `p` when it is a strongly initial vertex there, in the sense dual to
Definition 1.2.12.3 (Remark 1.2.12.6). -/
@[expose]
def IsInfinityColimit {K C : SSet.{u}} (p : K ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌) :
    Prop :=
  IsInitial (simplicialUndercategory p) c

/-- **HTT Definition 1.2.13.4.** A vertex `c` of the Book overcategory `C_{/p}` is a limit of
the diagram `p` when it is a strongly final vertex there (Definition 1.2.12.3). -/
@[expose]
def IsInfinityLimit {K C : SSet.{u}} (p : K ⟶ C) (c : (simplicialOvercategory p) _⦋0⦌) :
    Prop :=
  IsFinal (simplicialOvercategory p) c

/-- A simplicial isomorphism carries a strongly initial vertex to a strongly initial vertex: this
is the shared `IsFinal.map_iso` for the opposite isomorphism. -/
private theorem isInitial_map_iso {X Y : SSet.{u}} {x : X _⦋0⦌} (hx : IsInitial X x)
    (e : X ≅ Y) : IsInitial Y (e.hom.app (op ⦋0⦌) x) :=
  IsFinal.map_iso hx (SSet.opFunctor.mapIso e)

private theorem iso_inv_hom_app_zero {X Y : SSet.{u}} (e : X ≅ Y) (x : X _⦋0⦌) :
    e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x := by
  change (e.hom ≫ e.inv).app (op ⦋0⦌) x = x
  rw [e.hom_inv_id]
  rfl

/-- Strong initiality is invariant under simplicial isomorphisms. -/
private theorem isInitial_iff_of_iso {X Y : SSet.{u}} (e : X ≅ Y) (x : X _⦋0⦌) :
    IsInitial X x ↔ IsInitial Y (e.hom.app (op ⦋0⦌) x) := by
  refine ⟨fun h ↦ isInitial_map_iso h e, fun h ↦ ?_⟩
  have h' := isInitial_map_iso h e.symm
  rwa [Iso.symm_hom, iso_inv_hom_app_zero] at h'

/-- The Book colimits are the shared colimit cocones: the Book undercategory is the shared
simplicial set of cocones. -/
theorem isInfinityColimit_iff_isColimitCocone {K C : SSet.{u}} (p : K ⟶ C)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ LeanFormalizations.Quasicategories.IsColimitCocone p
      ((simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) c) :=
  isInitial_iff_of_iso (simplicialUndercategoryIsoShared p) c

/-- The Book limits are the shared limit cones, through the comparison of the Book
overcategory with the shared simplicial set of cones. -/
theorem isInfinityLimit_iff_isLimitCone {K C : SSet.{u}} (p : K ⟶ C)
    (c : (simplicialOvercategory p) _⦋0⦌) :
    IsInfinityLimit p c ↔ LeanFormalizations.Quasicategories.IsLimitCone p
      ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c) := by
  refine ⟨fun h ↦ IsFinal.map_iso h (simplicialOvercategoryIsoShared p), fun h ↦ ?_⟩
  have h' := IsFinal.map_iso h (simplicialOvercategoryIsoShared p).symm
  rwa [Iso.symm_hom, iso_inv_hom_app_zero] at h'

/-- Definition 1.2.13.4 in the form of Definition 1.2.12.3: `c` is a colimit of `p` exactly
when the Book undercategory projection of the point `c` of `C_{p/}` is a trivial Kan
fibration. -/
theorem isInfinityColimit_iff_trivialKanFibrations {K C : SSet.{u}} (p : K ⟶ C)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ trivialKanFibrations (simplicialUndercategoryProjection
      (SSet.const c : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p)) :=
  isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection c

/-- Definition 1.2.13.4 in the form of Definition 1.2.12.3: `c` is a limit of `p` exactly
when the Book overcategory projection of the point `c` of `C_{/p}` is a trivial Kan
fibration. -/
theorem isInfinityLimit_iff_trivialKanFibrations {K C : SSet.{u}} (p : K ⟶ C)
    (c : (simplicialOvercategory p) _⦋0⦌) :
    IsInfinityLimit p c ↔ trivialKanFibrations (simplicialOvercategoryProjection
      (SSet.const c : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p)) :=
  isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection c

/-! ### Remark 1.2.13.5 -/

/-- A vertex of the Book undercategory `C_{p/}` is an extension of `p` over the right cone
`K ⋆ Δ⁰`. -/
def simplicialUndercategoryVertexEquiv {K C : SSet.{u}} (p : K ⟶ C) :
    (simplicialUndercategory p) _⦋0⦌ ≃
      { f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C // simplicialJoinInl K Δ[0] ≫ f = p } :=
  SSet.yonedaEquiv.symm.trans (simplicialUndercategoryHomEquiv p Δ[0])

/-- The vertex of `C_{p/}` given by an extension over `K ⋆ Δ⁰` is the vertex of the
corresponding map `Δ⁰ ⟶ C_{p/}`. -/
theorem simplicialUndercategoryVertexEquiv_symm_apply {K C : SSet.{u}} (p : K ⟶ C)
    (f : { f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C // simplicialJoinInl K Δ[0] ≫ f = p }) :
    (simplicialUndercategoryVertexEquiv p).symm f =
      SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv p Δ[0]).symm f) := by
  simp only [simplicialUndercategoryVertexEquiv, Equiv.symm_trans_apply, Equiv.symm_symm]

/-- A vertex of the Book overcategory `C_{/p}` is an extension of `p` over the left cone
`Δ⁰ ⋆ K`. -/
def simplicialOvercategoryVertexEquiv {K C : SSet.{u}} (p : K ⟶ C) :
    (simplicialOvercategory p) _⦋0⦌ ≃
      { f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C // simplicialJoinInr Δ[0] K ≫ f = p } :=
  SSet.yonedaEquiv.symm.trans (simplicialOvercategoryHomEquiv p Δ[0])

/-- The vertex of `C_{/p}` given by an extension over `Δ⁰ ⋆ K` is the vertex of the
corresponding map `Δ⁰ ⟶ C_{/p}`. -/
theorem simplicialOvercategoryVertexEquiv_symm_apply {K C : SSet.{u}} (p : K ⟶ C)
    (f : { f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C // simplicialJoinInr Δ[0] K ≫ f = p }) :
    (simplicialOvercategoryVertexEquiv p).symm f =
      SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv p Δ[0]).symm f) := by
  simp only [simplicialOvercategoryVertexEquiv, Equiv.symm_trans_apply, Equiv.symm_symm]

/-- Evaluating `simplicialOvercategoryVertexEquiv` on a vertex agrees with
`simplicialOvercategoryHomEquiv` on the corresponding map from `Δ⁰`. -/
theorem simplicialOvercategoryVertexEquiv_apply {K C : SSet.{u}} (p : K ⟶ C)
    (c : (simplicialOvercategory p) _⦋0⦌) :
    simplicialOvercategoryVertexEquiv p c =
      simplicialOvercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm c) := by
  rfl

/-- **HTT Remark 1.2.13.5.** A map `f : K ⋆ Δ⁰ ⟶ C` is a colimit diagram when, as a vertex of
the undercategory of its restriction to `K`, it is a colimit of that restriction. -/
@[expose]
def IsColimitDiagram {K C : SSet.{u}} (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) : Prop :=
  IsInfinityColimit (simplicialJoinInl K Δ[0] ≫ f)
    ((simplicialUndercategoryVertexEquiv _).symm ⟨f, rfl⟩)

/-- The dual of Remark 1.2.13.5. A map `f : Δ⁰ ⋆ K ⟶ C` is a limit diagram when, as a vertex
of the overcategory of its restriction to `K`, it is a limit of that restriction. -/
@[expose]
def IsLimitDiagram {K C : SSet.{u}} (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) : Prop :=
  IsInfinityLimit (simplicialJoinInr Δ[0] K ≫ f)
    ((simplicialOvercategoryVertexEquiv _).symm ⟨f, rfl⟩)

/-- A vertex of `C_{p/}` is a colimit of `p` exactly when its extension over `K ⋆ Δ⁰` is a
colimit diagram. -/
theorem isInfinityColimit_iff_isColimitDiagram {K C : SSet.{u}} (p : K ⟶ C)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ IsColimitDiagram (simplicialUndercategoryVertexEquiv p c).val := by
  obtain ⟨⟨f, hf⟩, rfl⟩ := (simplicialUndercategoryVertexEquiv p).symm.surjective c
  subst hf
  rw [Equiv.apply_symm_apply]
  rfl

/-- A vertex of `C_{/p}` is a limit of `p` exactly when its extension over `Δ⁰ ⋆ K` is a limit
diagram. -/
theorem isInfinityLimit_iff_isLimitDiagram {K C : SSet.{u}} (p : K ⟶ C)
    (c : (simplicialOvercategory p) _⦋0⦌) :
    IsInfinityLimit p c ↔ IsLimitDiagram (simplicialOvercategoryVertexEquiv p c).val := by
  obtain ⟨⟨f, hf⟩, rfl⟩ := (simplicialOvercategoryVertexEquiv p).symm.surjective c
  subst hf
  rw [Equiv.apply_symm_apply]
  rfl

/-- The objects of the homotopy category of `C_{p/}` whose vertex is a colimit of `p`. -/
@[expose]
def infinityColimits {K C : SSet.{u}} (p : K ⟶ C) :
    ObjectProperty (simplicialUndercategory p).HomotopyCategory :=
  fun X ↦ IsInfinityColimit p (SSet.HomotopyCategory.objEquiv X)

section InitialVertices

variable {X : SSet.{u}}

private abbrev initialObjects (X : SSet.{u}) : ObjectProperty X.HomotopyCategory :=
  fun x ↦ IsInitial X (SSet.HomotopyCategory.objEquiv x)

/-- In the simplicial opposite, the full subcategory on the strongly initial vertices is the
shared subcomplex of final vertices. -/
private theorem fullSubcategory_initialObjects_op :
    (fullSubcategory X (initialObjects X)).op = finalVertices X.op := by
  ext d x
  constructor
  · intro h v
    exact h (SimplexCategory.rev.map v)
  · intro h v
    rw [← SimplexCategory.rev_map_rev_map v]
    exact h (SimplexCategory.rev.map v)

/-- The full subcategory on the strongly initial vertices is empty exactly when there are none,
by the shared `finalVertices_eq_bot_iff` for the opposite. -/
private theorem fullSubcategory_initialObjects_eq_bot_iff :
    fullSubcategory X (initialObjects X) = ⊥ ↔ ¬ ∃ x : X _⦋0⦌, IsInitial X x := by
  have h := finalVertices_eq_bot_iff X.op
  rw [← fullSubcategory_initialObjects_op] at h
  refine Iff.trans ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩ h
  · rw [hA]
    rfl
  · ext d x
    exact Set.ext_iff.1 (congrArg (fun B : X.op.Subcomplex ↦ B.obj d) hA) x

open SSet.modelCategoryQuillen in
/-- HTT Proposition 1.2.12.9 for strongly initial vertices, from the shared
`finalVertices_eq_bot_or_contractibleKan` for the opposite. The opposite of a Kan complex is a
Kan complex, and a map lifts against all monomorphisms exactly when its opposite does. -/
private theorem fullSubcategory_initialObjects_contractibleKan
    (h : ∃ x : X _⦋0⦌, IsInitial X x) :
    SSet.KanComplex (fullSubcategory X (initialObjects X) : SSet.{u}) ∧
      trivialKanFibrations (terminal.from (fullSubcategory X (initialObjects X) : SSet.{u})) := by
  let A := fullSubcategory X (initialObjects X)
  obtain ⟨hKan, hfib⟩ := (finalVertices_eq_bot_or_contractibleKan X.op).resolve_left
    fun h' ↦ (finalVertices_eq_bot_iff X.op).1 h' h
  rw [← fullSubcategory_initialObjects_op] at hKan hfib
  have : SSet.KanComplex (A : SSet.{u}).op := hKan
  let e : Arrow.mk (SSet.opFunctor.map (terminal.from (A : SSet.{u}))) ≅
      Arrow.mk (terminal.from (A.op : SSet.{u})) :=
    Arrow.isoMk (Iso.refl _) ((terminalIsTerminal.isTerminalObj
      SSet.opEquivalence.{u}.functor).uniqueUpToIso terminalIsTerminal) (terminal.hom_ext _ _)
  rw [← (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff e,
    LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff, SSet.rlp_monomorphisms] at hfib
  exact ⟨HomotopicalAlgebra.isFibrant_of_fibration (Y := (A : SSet.{u}).op.op)
    (SSet.opFunctorCompOpFunctorIso.app (A : SSet.{u})).inv, hfib⟩

end InitialVertices

/-- The full subcategory of `C_{p/}` spanned by the colimits of `p` is empty exactly when `p`
has no colimit. -/
theorem fullSubcategory_infinityColimits_eq_bot_iff {K C : SSet.{u}} (p : K ⟶ C) :
    fullSubcategory (simplicialUndercategory p) (infinityColimits p) = ⊥ ↔
      ¬ ∃ c, IsInfinityColimit p c :=
  fullSubcategory_initialObjects_eq_bot_iff

/-- If `p` has a colimit, the full subcategory of `C_{p/}` spanned by its colimits is a Kan
complex whose terminal map is a trivial Kan fibration. -/
theorem fullSubcategory_infinityColimits_contractibleKan {K C : SSet.{u}} {p : K ⟶ C}
    (h : ∃ c, IsInfinityColimit p c) :
    SSet.KanComplex (fullSubcategory (simplicialUndercategory p) (infinityColimits p) : SSet.{u}) ∧
      trivialKanFibrations (terminal.from
        (fullSubcategory (simplicialUndercategory p) (infinityColimits p) : SSet.{u})) :=
  fullSubcategory_initialObjects_contractibleKan h

/-- **HTT Remark 1.2.13.5**, uniqueness of colimits. For any diagram in any simplicial set, the
full subcategory of `C_{p/}` on the colimits of `p` is empty, or it is a Kan complex whose
terminal map is a trivial Kan fibration. -/
theorem fullSubcategory_infinityColimits_eq_bot_or_contractibleKan {K C : SSet.{u}}
    (p : K ⟶ C) :
    fullSubcategory (simplicialUndercategory p) (infinityColimits p) = ⊥ ∨
      (SSet.KanComplex (fullSubcategory (simplicialUndercategory p) (infinityColimits p) :
          SSet.{u}) ∧
        trivialKanFibrations (terminal.from
          (fullSubcategory (simplicialUndercategory p) (infinityColimits p) : SSet.{u}))) := by
  by_cases h : ∃ c, IsInfinityColimit p c
  · exact Or.inr (fullSubcategory_infinityColimits_contractibleKan h)
  · exact Or.inl ((fullSubcategory_infinityColimits_eq_bot_iff p).2 h)

open SSet.modelCategoryQuillen in
/-- Remark 1.2.13.5 for the HTT §1.2.11 pullback model of the full subcategory of colimits. -/
theorem fullSubcategoryPullback_infinityColimits_isEmpty_or_contractibleKan {K C : SSet.{u}}
    (p : K ⟶ C) :
    IsEmpty ((fullSubcategoryPullback (simplicialUndercategory p) (infinityColimits p)) _⦋0⦌) ∨
      (SSet.KanComplex (fullSubcategoryPullback (simplicialUndercategory p) (infinityColimits p)) ∧
        trivialKanFibrations (terminal.from
          (fullSubcategoryPullback (simplicialUndercategory p) (infinityColimits p)))) := by
  let e := fullSubcategoryPullbackIso (simplicialUndercategory p) (infinityColimits p)
  by_cases h : ∃ c, IsInfinityColimit p c
  · obtain ⟨hKan, hfib⟩ := fullSubcategory_infinityColimits_contractibleKan h
    let a : Arrow.mk (terminal.from (fullSubcategoryPullback (simplicialUndercategory p)
          (infinityColimits p))) ≅
        Arrow.mk (terminal.from (fullSubcategory (simplicialUndercategory p)
          (infinityColimits p) : SSet.{u})) :=
      Arrow.isoMk e.symm (Iso.refl _) (terminal.hom_ext _ _)
    exact Or.inr ⟨HomotopicalAlgebra.isFibrant_of_fibration e.inv,
      (trivialKanFibrations.arrow_mk_iso_iff a).2 hfib⟩
  · refine Or.inl ⟨fun v ↦ h ⟨(e.inv.app (op ⦋0⦌) v).1, ?_⟩⟩
    exact (mem_fullSubcategory_obj_zero (infinityColimits p) _).1 (e.inv.app (op ⦋0⦌) v).2

/-! ### Remark 1.2.13.7 -/

section FullSubcategories

/-- A simplex of positive dimension lies in a Book full subcategory when the vertices of its
boundary do, since every vertex of the simplex lies on its boundary. -/
theorem range_le_fullSubcategory_of_boundary {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {n : ℕ} (g : Δ[n + 1] ⟶ C)
    (h : ∀ t : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌,
      P (SSet.HomotopyCategory.mk (g.app (op ⦋0⦌) t.val))) :
    SSet.Subcomplex.range g ≤ fullSubcategory C P := by
  rintro d _ ⟨s, rfl⟩ v
  let t : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
    ⟨Δ[n + 1].map v.op s, by
      rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
      trivial⟩
  have hnat := ConcreteCategory.congr_hom (g.naturality v.op) s
  change g.app (op ⦋0⦌) (Δ[n + 1].map v.op s) = C.map v.op (g.app d s) at hnat
  change P (SSet.HomotopyCategory.mk (C.map v.op (g.app d s)))
  rw [← hnat]
  exact h t

/-- A map out of a join lands in a Book full subcategory when its restrictions to both factors
do. -/
private theorem simplicialJoin_range_le_fullSubcategory {K Y C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (g : simplicialJoin K Y ⟶ C)
    (hK : SSet.Subcomplex.range (simplicialJoinInl K Y ≫ g) ≤ fullSubcategory C P)
    (hY : SSet.Subcomplex.range (simplicialJoinInr K Y ≫ g) ≤ fullSubcategory C P) :
    SSet.Subcomplex.range g ≤ fullSubcategory C P := by
  rintro d _ ⟨s, rfl⟩ v
  have hnat := ConcreteCategory.congr_hom (g.naturality v.op) s
  change g.app (op ⦋0⦌) ((simplicialJoin K Y).map v.op s) = C.map v.op (g.app d s) at hnat
  change P (SSet.HomotopyCategory.mk (C.map v.op (g.app d s)))
  rw [← hnat]
  apply (mem_fullSubcategory_obj_zero P _).1
  rcases simplicialJoin_vertex_mem_range K Y ((simplicialJoin K Y).map v.op s) with
    ⟨k, hk⟩ | ⟨y, hy⟩
  · rw [← hk]
    exact hK _ ⟨k, rfl⟩
  · rw [← hy]
    exact hY _ ⟨y, rfl⟩

end FullSubcategories

/-- Postcomposition on undercategories with the diagram shape fixed. -/
abbrev simplicialUndercategoryPostcomp {B X S : SSet.{u}} (p : B ⟶ X) (q : X ⟶ S) :
    simplicialUndercategory p ⟶ simplicialUndercategory (p ≫ q) :=
  simplicialUndercategoryChange (r := p ≫ q) p (𝟙 B) q (Category.id_comp _)

/-- Postcomposition on undercategories acts by postcomposition of the join extension. -/
theorem simplicialUndercategoryHomEquiv_postcomp {B X S Y : SSet.{u}}
    (p : B ⟶ X) (q : X ⟶ S) (z : Y ⟶ simplicialUndercategory p) :
    (simplicialUndercategoryHomEquiv (p ≫ q) Y (z ≫ simplicialUndercategoryPostcomp p q)).val =
      (simplicialUndercategoryHomEquiv p Y z).val ≫ q := by
  rw [simplicialUndercategoryPostcomp, simplicialUndercategoryHomEquiv_change,
    ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Postcomposing a vertex of `C_{p/}` postcomposes its extension over `K ⋆ Δ⁰`. -/
theorem simplicialUndercategoryVertexEquiv_postcomp {B X S : SSet.{u}} (p : B ⟶ X) (q : X ⟶ S)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    (simplicialUndercategoryVertexEquiv (p ≫ q)
        ((simplicialUndercategoryPostcomp p q).app (op ⦋0⦌) c)).val =
      (simplicialUndercategoryVertexEquiv p c).val ≫ q := by
  simp only [simplicialUndercategoryVertexEquiv, Equiv.trans_apply]
  rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryHomEquiv_postcomp]

section FullSubcategoryColimits

variable {K C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
  (p : K ⟶ (fullSubcategory C P : SSet.{u}))

/-- **HTT Remark 1.2.13.7**, first assertion. For a Book full subcategory `C⁰ ⊆ C` and a
diagram `p` in `C⁰`, the undercategory `C⁰_{p/}` is the pullback of `C_{p/}` along the
inclusion `C⁰ ⊆ C`. This holds for every simplicial set `C`. -/
theorem isPullback_simplicialUndercategory_fullSubcategory :
    IsPullback (simplicialUndercategoryPostcomp p (fullSubcategory C P).ι)
      (simplicialUndercategoryProjection p)
      (simplicialUndercategoryProjection (p ≫ (fullSubcategory C P).ι))
      (fullSubcategory C P).ι := by
  let D := fullSubcategory C P
  let ψ := simplicialUndercategoryPostcomp p D.ι
  have w : ψ ≫ simplicialUndercategoryProjection (p ≫ D.ι) =
      simplicialUndercategoryProjection p ≫ D.ι :=
    simplicialUndercategoryChange_projection p (𝟙 K) D.ι (Category.id_comp _)
  let ext (s : PullbackCone (simplicialUndercategoryProjection (p ≫ D.ι)) D.ι) :=
    simplicialUndercategoryHomEquiv (p ≫ D.ι) s.pt s.fst
  have hr (s : PullbackCone (simplicialUndercategoryProjection (p ≫ D.ι)) D.ι) :
      SSet.Subcomplex.range (ext s).val ≤ D := by
    refine simplicialJoin_range_le_fullSubcategory P _ ?_ ?_
    · rw [(ext s).property]
      rintro d _ ⟨x, rfl⟩
      exact (p.app d x).property
    · rw [← simplicialUndercategoryProjection_homEquiv, s.condition]
      rintro d _ ⟨x, rfl⟩
      exact (s.snd.app d x).property
  have hl (s : PullbackCone (simplicialUndercategoryProjection (p ≫ D.ι)) D.ι) :
      simplicialJoinInl K s.pt ≫ SSet.Subcomplex.lift (ext s).val (hr s) = p := by
    apply (cancel_mono D.ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι]
    exact (ext s).property
  let lift (s : PullbackCone (simplicialUndercategoryProjection (p ≫ D.ι)) D.ι) :
      s.pt ⟶ simplicialUndercategory p :=
    (simplicialUndercategoryHomEquiv p s.pt).symm ⟨_, hl s⟩
  have hlift (s : PullbackCone (simplicialUndercategoryProjection (p ≫ D.ι)) D.ι) :
      (simplicialUndercategoryHomEquiv p s.pt (lift s)).val ≫ D.ι = (ext s).val := by
    simp only [lift, Equiv.apply_symm_apply, SSet.Subcomplex.lift_ι]
  have fst (s : PullbackCone (simplicialUndercategoryProjection (p ≫ D.ι)) D.ι) :
      lift s ≫ ψ = s.fst := by
    apply (simplicialUndercategoryHomEquiv (p ≫ D.ι) s.pt).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp, hlift]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w lift fst ?_ ?_)
  · intro s
    apply (cancel_mono D.ι).1
    rw [Category.assoc, ← w, ← Category.assoc, fst, s.condition]
  · intro s m hm _
    apply (simplicialUndercategoryHomEquiv p s.pt).injective
    apply Subtype.ext
    apply (cancel_mono D.ι).1
    rw [hlift, ← simplicialUndercategoryHomEquiv_postcomp, hm]

/-- **HTT Remark 1.2.13.7**, second assertion. A vertex of `C⁰_{p/}` whose image in `C_{p/}` is
a colimit of `p` in `C` is a colimit of `p` in `C⁰`. This holds for every simplicial set `C`. -/
theorem isInfinityColimit_of_fullSubcategory (c : (simplicialUndercategory p) _⦋0⦌)
    (hc : IsInfinityColimit (p ≫ (fullSubcategory C P).ι)
      ((simplicialUndercategoryPostcomp p (fullSubcategory C P).ι).app (op ⦋0⦌) c)) :
    IsInfinityColimit p c := by
  have pb := isPullback_simplicialUndercategory_fullSubcategory P p
  rw [IsInfinityColimit, isInitial_iff_boundary]
  intro n f hf
  obtain ⟨g, hg⟩ := isInitial_iff_boundary.1 hc n
    (f ≫ simplicialUndercategoryPostcomp p (fullSubcategory C P).ι) (by
      change (simplicialUndercategoryPostcomp p (fullSubcategory C P).ι).app (op ⦋0⦌)
        (f.app (op ⦋0⦌) (boundaryFirstVertex n)) = _
      rw [hf])
  have hr : SSet.Subcomplex.range
      (g ≫ simplicialUndercategoryProjection (p ≫ (fullSubcategory C P).ι)) ≤
        fullSubcategory C P := by
    refine range_le_fullSubcategory_of_boundary P _ fun t ↦ ?_
    have ht := ConcreteCategory.congr_hom (congr_app (congrArg
      (· ≫ simplicialUndercategoryProjection (p ≫ (fullSubcategory C P).ι)) hg) (op ⦋0⦌)) t
    simp only [Category.assoc] at ht
    rw [pb.w] at ht
    change (g ≫ simplicialUndercategoryProjection (p ≫ (fullSubcategory C P).ι)).app
      (op ⦋0⦌) t.val = _ at ht
    rw [ht]
    exact (mem_fullSubcategory_obj_zero P _).1
      ((f ≫ simplicialUndercategoryProjection p).app (op ⦋0⦌) t).property
  have hgg : g ≫ simplicialUndercategoryProjection (p ≫ (fullSubcategory C P).ι) =
      SSet.Subcomplex.lift _ hr ≫ (fullSubcategory C P).ι :=
    (SSet.Subcomplex.lift_ι _ _).symm
  refine ⟨pb.lift g _ hgg, ?_⟩
  apply pb.hom_ext
  · rw [Category.assoc, pb.lift_fst, hg]
  · apply (cancel_mono (fullSubcategory C P).ι).1
    simp only [Category.assoc]
    rw [← pb.w, reassoc_of% (pb.lift_fst g _ hgg), reassoc_of% hg]

/-- **HTT Remark 1.2.13.7**, second assertion, from a colimit in `C`. If a colimit of `p` in `C`
lies over a vertex of `C⁰`, it is the image of a colimit of `p` in `C⁰`. -/
theorem exists_isInfinityColimit_of_fullSubcategory
    (c : (simplicialUndercategory (p ≫ (fullSubcategory C P).ι)) _⦋0⦌)
    (hc : IsInfinityColimit (p ≫ (fullSubcategory C P).ι) c)
    (hD : P (SSet.HomotopyCategory.mk
      ((simplicialUndercategoryProjection (p ≫ (fullSubcategory C P).ι)).app (op ⦋0⦌) c))) :
    ∃ c₀ : (simplicialUndercategory p) _⦋0⦌,
      (simplicialUndercategoryPostcomp p (fullSubcategory C P).ι).app (op ⦋0⦌) c₀ = c ∧
        IsInfinityColimit p c₀ := by
  have pb := isPullback_simplicialUndercategory_fullSubcategory P p
  have hx : SSet.yonedaEquiv.symm c ≫
      simplicialUndercategoryProjection (p ≫ (fullSubcategory C P).ι) =
        SSet.yonedaEquiv.symm (⟨_, (mem_fullSubcategory_obj_zero P _).2 hD⟩ :
          (fullSubcategory C P : SSet.{u}) _⦋0⦌) ≫ (fullSubcategory C P).ι := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    rfl
  have hc₀ : (simplicialUndercategoryPostcomp p (fullSubcategory C P).ι).app (op ⦋0⦌)
      (SSet.yonedaEquiv (pb.lift _ _ hx)) = c := by
    rw [← SSet.yonedaEquiv_comp, pb.lift_fst, Equiv.apply_symm_apply]
  refine ⟨_, hc₀, isInfinityColimit_of_fullSubcategory P p _ ?_⟩
  rw [hc₀]
  exact hc

end FullSubcategoryColimits

/-! ### Undercategories of overcategories -/

section MixedSlices

private abbrev mixedAssoc (X Y Z : SSet.{u}) :
    simplicialJoin (simplicialJoin X Y) Z ≅ simplicialJoin X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator X Y Z

private theorem mixedAssoc_naturality {X X' Y Y' Z Z' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') :
    simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (f ×ₘ g) ×ₘ h) ≫
        (mixedAssoc X' Y' Z').hom =
      (mixedAssoc X Y Z).hom ≫
        simplicialJoinBifunctor.map (f ×ₘ simplicialJoinBifunctor.map (g ×ₘ h)) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality f g h

private theorem mapInl_mixedAssoc (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInl X Y ×ₘ 𝟙 Z) ≫ (mixedAssoc X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInr Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator X Y Z

private theorem mapInr_mixedAssoc (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInr X Y ×ₘ 𝟙 Z) ≫ (mixedAssoc X Y Z).hom =
      simplicialJoinInr X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator X Y Z

private theorem inl_mixedAssoc (X Y Z : SSet.{u}) :
    simplicialJoinInl (simplicialJoin X Y) Z ≫ (mixedAssoc X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator X Y Z

private theorem inl_mixedAssoc_inv (X Y Z : SSet.{u}) :
    simplicialJoinInl X (simplicialJoin Y Z) ≫ (mixedAssoc X Y Z).inv =
      simplicialJoinInl X Y ≫ simplicialJoinInl (simplicialJoin X Y) Z := by
  rw [Iso.comp_inv_eq, Category.assoc, inl_mixedAssoc]
  exact ((simplicialJoinInl_naturality (𝟙 X) (simplicialJoinInl Y Z)).trans
    (Category.id_comp _)).symm

private theorem inr_mixedAssoc (X Y Z : SSet.{u}) :
    simplicialJoinInr (simplicialJoin X Y) Z ≫ (mixedAssoc X Y Z).hom =
      simplicialJoinInr Y Z ≫ simplicialJoinInr X (simplicialJoin Y Z) := by
  rw [← mapInr_mixedAssoc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

variable {K T C : SSet.{u}} (q : T ⟶ C) (p : K ⟶ simplicialOvercategory q)

/-- The restriction of the join extension classified by `p` to `K` is `p₀`. -/
private theorem inl_overcategoryHomEquiv :
    simplicialJoinInl K T ≫ (simplicialOvercategoryHomEquiv q K p).val =
      p ≫ simplicialOvercategoryProjection q :=
  (simplicialOvercategoryProjection_homEquiv q p).symm

/-- For a diagram `p : K ⟶ C_{/q}` with composite `p₀ : K ⟶ C`, the diagram `T ⟶ C_{p₀/}` that
classifies the same join extension `K ⋆ T ⟶ C`. -/
def overcategoryDiagramTranspose :
    T ⟶ simplicialUndercategory (p ≫ simplicialOvercategoryProjection q) :=
  (simplicialUndercategoryHomEquiv (p ≫ simplicialOvercategoryProjection q) T).symm
    ⟨(simplicialOvercategoryHomEquiv q K p).val, inl_overcategoryHomEquiv q p⟩

private theorem overcategoryDiagramTranspose_homEquiv :
    (simplicialUndercategoryHomEquiv (p ≫ simplicialOvercategoryProjection q) T
      (overcategoryDiagramTranspose q p)).val = (simplicialOvercategoryHomEquiv q K p).val := by
  rw [overcategoryDiagramTranspose, Equiv.apply_symm_apply]

/-- The transposed diagram lies over `q`. -/
theorem overcategoryDiagramTranspose_projection :
    overcategoryDiagramTranspose q p ≫
        simplicialUndercategoryProjection (p ≫ simplicialOvercategoryProjection q) = q := by
  rw [simplicialUndercategoryProjection_homEquiv, overcategoryDiagramTranspose_homEquiv]
  exact (simplicialOvercategoryHomEquiv q K p).property

local notation "π" => simplicialOvercategoryProjection q
local notation "𝔯" => overcategoryDiagramTranspose q p

/-- The join extension `K ⋆ (Y ⋆ T) ⟶ C` of a probe of `(C_{/q})_{p/}`. -/
private def mixedForwardExt {Y : SSet.{u}} (x : Y ⟶ simplicialUndercategory p) :
    simplicialJoin K (simplicialJoin Y T) ⟶ C :=
  (mixedAssoc K Y T).inv ≫ (simplicialOvercategoryHomEquiv q _
    (simplicialUndercategoryHomEquiv p Y x).val).val

private theorem mixedForwardExt_inl {Y : SSet.{u}} (x : Y ⟶ simplicialUndercategory p) :
    simplicialJoinInl K (simplicialJoin Y T) ≫ mixedForwardExt q p x = p ≫ π := by
  rw [mixedForwardExt, reassoc_of% inl_mixedAssoc_inv,
    ← simplicialOvercategoryProjection_homEquiv, ← Category.assoc,
    (simplicialUndercategoryHomEquiv p Y x).property]

private theorem mapInl_overcategoryHomEquiv {Y : SSet.{u}}
    (F : simplicialJoin K Y ⟶ simplicialOvercategory q) :
    simplicialJoinBifunctor.map (simplicialJoinInl K Y ×ₘ 𝟙 T) ≫
        (simplicialOvercategoryHomEquiv q _ F).val =
      (simplicialOvercategoryHomEquiv q K (simplicialJoinInl K Y ≫ F)).val :=
  (simplicialOvercategoryHomEquiv_naturality q _ F).symm

private theorem mixedForwardExt_mapInr {Y : SSet.{u}} (x : Y ⟶ simplicialUndercategory p) :
    simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInr Y T) ≫ mixedForwardExt q p x =
      (simplicialOvercategoryHomEquiv q K p).val := by
  rw [mixedForwardExt, ← mapInl_mixedAssoc, Category.assoc, Iso.hom_inv_id_assoc,
    mapInl_overcategoryHomEquiv, (simplicialUndercategoryHomEquiv p Y x).property]

/-- The probe of `(C_{p₀/})_{/r}` corresponding to a probe of `(C_{/q})_{p/}`. -/
private def mixedForward {Y : SSet.{u}} (x : Y ⟶ simplicialUndercategory p) :
    Y ⟶ simplicialOvercategory 𝔯 :=
  (simplicialOvercategoryHomEquiv 𝔯 Y).symm
    ⟨(simplicialUndercategoryHomEquiv (p ≫ π) _).symm ⟨_, mixedForwardExt_inl q p x⟩, by
      apply (simplicialUndercategoryHomEquiv (p ≫ π) T).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply,
        overcategoryDiagramTranspose_homEquiv]
      exact mixedForwardExt_mapInr q p x⟩

private theorem mixedForward_ext {Y : SSet.{u}} (x : Y ⟶ simplicialUndercategory p) :
    (simplicialUndercategoryHomEquiv (p ≫ π) _
      (simplicialOvercategoryHomEquiv 𝔯 Y (mixedForward q p x)).val).val =
        mixedForwardExt q p x := by
  simp only [mixedForward, Equiv.apply_symm_apply]

/-- The join extension `(K ⋆ Y) ⋆ T ⟶ C` of a probe of `(C_{p₀/})_{/r}`. -/
private def mixedBackwardExt {Y : SSet.{u}} (z : Y ⟶ simplicialOvercategory 𝔯) :
    simplicialJoin (simplicialJoin K Y) T ⟶ C :=
  (mixedAssoc K Y T).hom ≫ (simplicialUndercategoryHomEquiv (p ≫ π) _
    (simplicialOvercategoryHomEquiv 𝔯 Y z).val).val

private theorem mixedBackwardExt_inr {Y : SSet.{u}} (z : Y ⟶ simplicialOvercategory 𝔯) :
    simplicialJoinInr (simplicialJoin K Y) T ≫ mixedBackwardExt q p z = q := by
  rw [mixedBackwardExt, reassoc_of% inr_mixedAssoc,
    ← simplicialUndercategoryProjection_homEquiv, ← Category.assoc,
    (simplicialOvercategoryHomEquiv 𝔯 Y z).property, overcategoryDiagramTranspose_projection]

private theorem mixedBackwardExt_mapInl {Y : SSet.{u}} (z : Y ⟶ simplicialOvercategory 𝔯) :
    simplicialJoinBifunctor.map (simplicialJoinInl K Y ×ₘ 𝟙 T) ≫ mixedBackwardExt q p z =
      (simplicialOvercategoryHomEquiv q K p).val := by
  rw [mixedBackwardExt, reassoc_of% mapInl_mixedAssoc,
    ← simplicialUndercategoryHomEquiv_naturality, (simplicialOvercategoryHomEquiv 𝔯 Y z).property,
    overcategoryDiagramTranspose_homEquiv]

/-- The probe of `(C_{/q})_{p/}` corresponding to a probe of `(C_{p₀/})_{/r}`. -/
private def mixedBackward {Y : SSet.{u}} (z : Y ⟶ simplicialOvercategory 𝔯) :
    Y ⟶ simplicialUndercategory p :=
  (simplicialUndercategoryHomEquiv p Y).symm
    ⟨(simplicialOvercategoryHomEquiv q _).symm ⟨_, mixedBackwardExt_inr q p z⟩, by
      apply (simplicialOvercategoryHomEquiv q K).injective
      apply Subtype.ext
      rw [← mapInl_overcategoryHomEquiv, Equiv.apply_symm_apply]
      exact mixedBackwardExt_mapInl q p z⟩

private theorem mixedBackward_ext {Y : SSet.{u}} (z : Y ⟶ simplicialOvercategory 𝔯) :
    (simplicialOvercategoryHomEquiv q _
      (simplicialUndercategoryHomEquiv p Y (mixedBackward q p z)).val).val =
        mixedBackwardExt q p z := by
  simp only [mixedBackward, Equiv.apply_symm_apply]

/-- Probes of `(C_{/q})_{p/}` and of `(C_{p₀/})_{/r}` are both join extensions
`K ⋆ Y ⋆ T ⟶ C`, bracketed in the two possible ways. -/
private def mixedHomEquiv (Y : SSet.{u}) :
    (Y ⟶ simplicialUndercategory p) ≃ (Y ⟶ simplicialOvercategory 𝔯) where
  toFun := mixedForward q p
  invFun := mixedBackward q p
  left_inv x := by
    apply (simplicialUndercategoryHomEquiv p Y).injective
    apply Subtype.ext
    apply (simplicialOvercategoryHomEquiv q _).injective
    apply Subtype.ext
    rw [mixedBackward_ext, mixedBackwardExt, mixedForward_ext, mixedForwardExt,
      Iso.hom_inv_id_assoc]
  right_inv z := by
    apply (simplicialOvercategoryHomEquiv 𝔯 Y).injective
    apply Subtype.ext
    apply (simplicialUndercategoryHomEquiv (p ≫ π) _).injective
    apply Subtype.ext
    rw [mixedForward_ext, mixedForwardExt, mixedBackward_ext, mixedBackwardExt,
      Iso.inv_hom_id_assoc]

private theorem mixedHomEquiv_naturality {Y Y' : SSet.{u}} (f : Y' ⟶ Y)
    (x : Y ⟶ simplicialUndercategory p) :
    mixedHomEquiv q p Y' (f ≫ x) = f ≫ mixedHomEquiv q p Y x := by
  have hn : (mixedAssoc K Y' T).inv ≫
      simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (𝟙 K ×ₘ f) ×ₘ 𝟙 T) =
        simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinBifunctor.map (f ×ₘ 𝟙 T)) ≫
          (mixedAssoc K Y T).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← mixedAssoc_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  apply (simplicialOvercategoryHomEquiv 𝔯 Y').injective
  apply Subtype.ext
  apply (simplicialUndercategoryHomEquiv (p ≫ π) _).injective
  apply Subtype.ext
  change (simplicialUndercategoryHomEquiv (p ≫ π) _
    (simplicialOvercategoryHomEquiv 𝔯 Y'
      (mixedForward q p (f ≫ x))).val).val =
      (simplicialUndercategoryHomEquiv (p ≫ π) _
        (simplicialOvercategoryHomEquiv 𝔯 Y'
          (f ≫ mixedForward q p x)).val).val
  rw [mixedForward_ext, simplicialOvercategoryHomEquiv_naturality,
    simplicialUndercategoryHomEquiv_naturality, mixedForward_ext, mixedForwardExt,
    mixedForwardExt, simplicialUndercategoryHomEquiv_naturality,
    simplicialOvercategoryHomEquiv_naturality]
  exact (reassoc_of% hn) _

/-- **Commuting slices.** For `q : T ⟶ C` and a diagram `p : K ⟶ C_{/q}` with composite
`p₀ : K ⟶ C`, the undercategory `(C_{/q})_{p/}` is isomorphic to the overcategory
`(C_{p₀/})_{/r}` of the transposed diagram `r : T ⟶ C_{p₀/}`: the simplices of both are the
join extensions `K ⋆ Δⁿ ⋆ T ⟶ C` of the join extension `K ⋆ T ⟶ C` classified by `p`. -/
def simplicialUndercategoryOvercategoryIso :
    simplicialUndercategory p ≅ simplicialOvercategory 𝔯 where
  hom := mixedHomEquiv q p _ (𝟙 _)
  inv := (mixedHomEquiv q p _).symm (𝟙 _)
  hom_inv_id := by
    apply (mixedHomEquiv q p _).injective
    rw [mixedHomEquiv_naturality, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← mixedHomEquiv_naturality, Category.comp_id, Equiv.apply_symm_apply]

private theorem mixedForward_projection {Y : SSet.{u}} (x : Y ⟶ simplicialUndercategory p) :
    mixedForward q p x ≫ simplicialOvercategoryProjection 𝔯 =
      x ≫ simplicialUndercategoryPostcomp p π := by
  apply (simplicialUndercategoryHomEquiv (p ≫ π) Y).injective
  apply Subtype.ext
  rw [simplicialOvercategoryProjection_homEquiv 𝔯]
  refine Eq.trans ?_ (simplicialUndercategoryHomEquiv_postcomp p π x).symm
  rw [simplicialUndercategoryHomEquiv_naturality, mixedForward_ext, mixedForwardExt,
    ← inl_mixedAssoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← simplicialOvercategoryProjection_homEquiv]

/-- Under the commuting-slices isomorphism, the projection of `(C_{p₀/})_{/r}` to `C_{p₀/}`
is postcomposition with the projection `C_{/q} ⟶ C`. -/
theorem simplicialUndercategoryOvercategoryIso_hom_projection :
    (simplicialUndercategoryOvercategoryIso q p).hom ≫
        simplicialOvercategoryProjection 𝔯 =
      simplicialUndercategoryPostcomp p π :=
  (mixedForward_projection q p (𝟙 _)).trans (Category.id_comp _)

private theorem mixedForward_change {Y : SSet.{u}} (x : Y ⟶ simplicialUndercategory p) :
    mixedForward q p x ≫
        simplicialOvercategoryChange (r := q) 𝔯 (𝟙 T)
          (simplicialUndercategoryProjection (p ≫ π))
          (by rw [Category.id_comp, overcategoryDiagramTranspose_projection]) =
      x ≫ simplicialUndercategoryProjection p := by
  apply (simplicialOvercategoryHomEquiv q Y).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp, simplicialUndercategoryProjection_homEquiv (p ≫ π),
    simplicialUndercategoryProjection_homEquiv p x, simplicialOvercategoryHomEquiv_naturality,
    mixedForward_ext, mixedForwardExt, ← mapInr_mixedAssoc, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- Under the commuting-slices isomorphism, the projection of `(C_{/q})_{p/}` to `C_{/q}` is
the map of overcategories induced by the projection `C_{p₀/} ⟶ C`. -/
theorem simplicialUndercategoryOvercategoryIso_hom_change :
    (simplicialUndercategoryOvercategoryIso q p).hom ≫
        simplicialOvercategoryChange (r := q) 𝔯 (𝟙 T)
          (simplicialUndercategoryProjection (p ≫ π))
          (by rw [Category.id_comp, overcategoryDiagramTranspose_projection]) =
      simplicialUndercategoryProjection p :=
  (mixedForward_change q p (𝟙 _)).trans (Category.id_comp _)

end MixedSlices

/-! ### Proposition 1.2.13.8 -/

section OvercategoryColimits

/-- A map of overcategories induced by a map with the right lifting property against all
monomorphisms has the same lifting property. -/
private theorem rlp_simplicialOvercategoryChange {T E B : SSet.{u}} (r : T ⟶ E) (ρ : E ⟶ B)
    {s : T ⟶ B} (h : 𝟙 T ≫ r ≫ ρ = s) (hρ : (monomorphisms SSet.{u}).rlp ρ) :
    (monomorphisms SSet.{u}).rlp (simplicialOvercategoryChange (r := s) r (𝟙 T) ρ h) := by
  intro A B' j hj
  have : Mono j := hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  let a' := simplicialOvercategoryHomEquiv r A a
  let b' := simplicialOvercategoryHomEquiv s B' b
  let jT := simplicialJoinBifunctor.map (j ×ₘ 𝟙 T)
  have : Mono jT := LeanFormalizations.Quasicategories.simplicialJoin_map_mono j (𝟙 T)
  have hw : a'.val ≫ ρ = jT ≫ b'.val := by
    have hs := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv s A z).val) sq.w
    rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_naturality, ← prod_id,
      CategoryTheory.Functor.map_id, Category.id_comp] at hs
    exact hs
  obtain ⟨ℓ⟩ := ((hρ jT (monomorphisms.infer_property jT)).sq_hasLift ⟨hw⟩).exists_lift
  have h1 : simplicialJoinInr A T ≫ jT = simplicialJoinInr B' T :=
    (simplicialJoinInr_naturality j (𝟙 T)).trans (Category.id_comp _)
  have hℓ : simplicialJoinInr B' T ≫ ℓ.l = r :=
    calc simplicialJoinInr B' T ≫ ℓ.l = simplicialJoinInr A T ≫ jT ≫ ℓ.l := by
          rw [reassoc_of% h1]
      _ = r := by rw [ℓ.fac_left]; exact a'.property
  let L := (simplicialOvercategoryHomEquiv r B').symm ⟨ℓ.l, hℓ⟩
  have hL : (simplicialOvercategoryHomEquiv r B' L).val = ℓ.l := by
    simp only [L, Equiv.apply_symm_apply]
  refine ⟨⟨⟨L, ?_, ?_⟩⟩⟩
  · apply (simplicialOvercategoryHomEquiv r A).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hL]
    exact ℓ.fac_left
  · apply (simplicialOvercategoryHomEquiv s B').injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change, hL, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    exact ℓ.fac_right

/-- The case `K = ∅` of Proposition 1.2.13.8 (2): a vertex of `Y_{/r}` lying over a strongly
initial vertex of `Y` is strongly initial. -/
private theorem isInitial_simplicialOvercategory_of_isInitial_projection {T Y : SSet.{u}}
    (r : T ⟶ Y) (c : (simplicialOvercategory r) _⦋0⦌)
    (hc : IsInitial Y ((simplicialOvercategoryProjection r).app (op ⦋0⦌) c)) :
    IsInitial (simplicialOvercategory r) c := by
  let p : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory r := SSet.const c
  rw [isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection, trivialKanFibrations,
    ← SSet.rlp_monomorphisms]
  rw [isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection, trivialKanFibrations,
    ← SSet.rlp_monomorphisms, ← SSet.const_comp] at hc
  rw [← simplicialUndercategoryOvercategoryIso_hom_change r p]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
    (rlp_of_isIso (monomorphisms SSet.{u}) _) (rlp_simplicialOvercategoryChange _ _ _ hc)

/-- The case `K = ∅` of Proposition 1.2.13.8 (1): over a strongly initial vertex `y` of `Y`
there is a vertex of `Y_{/r}`, a cone on `r` with apex `y`. -/
private theorem exists_simplicialOvercategory_vertex_of_isInitial {T Y : SSet.{u}}
    (r : T ⟶ Y) {y : Y _⦋0⦌} (hy : IsInitial Y y) :
    ∃ c : (simplicialOvercategory r) _⦋0⦌,
      (simplicialOvercategoryProjection r).app (op ⦋0⦌) c = y := by
  let ρ := simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)
  have hρ : (monomorphisms SSet.{u}).rlp ρ := by
    rw [SSet.rlp_monomorphisms]
    exact (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection y).1 hy
  have : Mono (initial.to T) := inferInstanceAs (Mono (initial.to T))
  obtain ⟨ℓ⟩ := ((hρ (initial.to T) (monomorphisms.infer_property _)).sq_hasLift
    (⟨initialIsInitial.hom_ext _ _⟩ :
      CommSq (initial.to (simplicialUndercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)))
        (initial.to T) ρ r)).exists_lift
  let e := simplicialUndercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y) T ℓ.l
  have he : simplicialJoinInr (Δ[0] : SSet.{u}) T ≫ e.val = r := by
    rw [← simplicialUndercategoryProjection_homEquiv]
    exact ℓ.fac_right
  let c := (simplicialOvercategoryHomEquiv r (Δ[0] : SSet.{u})).symm ⟨e.val, he⟩
  refine ⟨SSet.yonedaEquiv c, ?_⟩
  rw [← SSet.yonedaEquiv_comp, simplicialOvercategoryProjection_homEquiv]
  simp only [c, Equiv.apply_symm_apply]
  rw [e.property, SSet.yonedaEquiv_const]

variable {K T C : SSet.{u}} (q : T ⟶ C) (p : K ⟶ simplicialOvercategory q)

/-- **HTT Proposition 1.2.13.8 (2)**, the "if" direction, for every simplicial set `C`. Let
`q : T ⟶ C` and `p : K ⟶ C_{/q}`, with composite `p₀ : K ⟶ C`. A vertex of `(C_{/q})_{p/}`
whose image in `C_{p₀/}` is a colimit of `p₀` is a colimit of `p`. -/
theorem isInfinityColimit_of_isInfinityColimit_postcomp (c : (simplicialUndercategory p) _⦋0⦌)
    (hc : IsInfinityColimit (p ≫ simplicialOvercategoryProjection q)
      ((simplicialUndercategoryPostcomp p (simplicialOvercategoryProjection q)).app (op ⦋0⦌) c)) :
    IsInfinityColimit p c := by
  rw [IsInfinityColimit, isInitial_iff_of_iso (simplicialUndercategoryOvercategoryIso q p)]
  apply isInitial_simplicialOvercategory_of_isInitial_projection
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    simplicialUndercategoryOvercategoryIso_hom_projection]
  exact hc

/-- **HTT Proposition 1.2.13.8 (1)**, for every simplicial set `C`. If `p₀` has a colimit in
`C`, then `p` has a colimit in `C_{/q}`, and its image in `C_{p₀/}` is a colimit of `p₀`. -/
theorem exists_isInfinityColimit_of_exists_isInfinityColimit_postcomp
    (h : ∃ c₀, IsInfinityColimit (p ≫ simplicialOvercategoryProjection q) c₀) :
    ∃ c, IsInfinityColimit p c ∧ IsInfinityColimit (p ≫ simplicialOvercategoryProjection q)
      ((simplicialUndercategoryPostcomp p (simplicialOvercategoryProjection q)).app
        (op ⦋0⦌) c) := by
  obtain ⟨c₀, hc₀⟩ := h
  obtain ⟨c', hc'⟩ := exists_simplicialOvercategory_vertex_of_isInitial
    (overcategoryDiagramTranspose q p) hc₀
  have hΦ : (simplicialUndercategoryPostcomp p (simplicialOvercategoryProjection q)).app (op ⦋0⦌)
      ((simplicialUndercategoryOvercategoryIso q p).inv.app (op ⦋0⦌) c') = c₀ := by
    rw [← simplicialUndercategoryOvercategoryIso_hom_projection q p]
    change (simplicialOvercategoryProjection _).app (op ⦋0⦌)
      (((simplicialUndercategoryOvercategoryIso q p).inv ≫
        (simplicialUndercategoryOvercategoryIso q p).hom).app (op ⦋0⦌) c') = c₀
    rw [Iso.inv_hom_id]
    exact hc'
  refine ⟨(simplicialUndercategoryOvercategoryIso q p).inv.app (op ⦋0⦌) c',
    isInfinityColimit_of_isInfinityColimit_postcomp q p _ ?_, ?_⟩ <;>
    rw [hΦ] <;> exact hc₀

/-- **HTT Proposition 1.2.13.8 (2)**, the "if" direction, for colimit diagrams. A map
`f : K ⋆ Δ⁰ ⟶ C_{/q}` is a colimit diagram when its composite with the projection to `C` is
one. -/
theorem isColimitDiagram_of_isColimitDiagram_comp_projection
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q)
    (hf : IsColimitDiagram (f ≫ simplicialOvercategoryProjection q)) : IsColimitDiagram f := by
  apply isInfinityColimit_of_isInfinityColimit_postcomp q
  rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp,
    Equiv.apply_symm_apply]
  exact hf

/-- **HTT Proposition 1.2.13.8 (1)**, for colimit diagrams. If `p₀` has a colimit in `C`, then
`p` extends to a colimit diagram `K ⋆ Δ⁰ ⟶ C_{/q}` whose composite with the projection to `C`
is again a colimit diagram. -/
theorem exists_isColimitDiagram_of_exists_isInfinityColimit_postcomp
    (h : ∃ c₀, IsInfinityColimit (p ≫ simplicialOvercategoryProjection q) c₀) :
    ∃ f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q,
      simplicialJoinInl K Δ[0] ≫ f = p ∧ IsColimitDiagram f ∧
        IsColimitDiagram (f ≫ simplicialOvercategoryProjection q) := by
  obtain ⟨c, hc, hc₀⟩ := exists_isInfinityColimit_of_exists_isInfinityColimit_postcomp q p h
  refine ⟨(simplicialUndercategoryVertexEquiv p c).val,
    (simplicialUndercategoryVertexEquiv p c).property,
    (isInfinityColimit_iff_isColimitDiagram p c).1 hc, ?_⟩
  rw [← simplicialUndercategoryVertexEquiv_postcomp]
  exact (isInfinityColimit_iff_isColimitDiagram _ _).1 hc₀

end OvercategoryColimits

/-! ### Strongly initial vertices are closed under equivalence -/

section EquivalenceClosure

open SSet

/-- Maps from `Δ[1]` into a standard simplex are determined by the images of the two
vertices. -/
private theorem stdSimplexOne_hom_ext {k : ℕ} {f g : (Δ[1] : SSet.{u}) ⟶ Δ[k]}
    (h : ∀ i : Fin 2, f.app _ (stdSimplex.obj₀Equiv.symm i) =
      g.app _ (stdSimplex.obj₀Equiv.symm i)) : f = g := by
  have key (σ : (Δ[1] : SSet.{u}) ⟶ Δ[k]) (i : Fin 2) :
      stdSimplex.obj₀Equiv (σ.app _ (stdSimplex.obj₀Equiv.symm i)) =
        stdSimplex.asOrderHom (SSet.yonedaEquiv σ) i := by
    have hv : stdSimplex.obj₀Equiv.symm i = SSet.yonedaEquiv
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
      apply stdSimplex.obj₀Equiv.injective
      rfl
    rw [hv, ← SSet.yonedaEquiv_comp, ← Equiv.symm_apply_apply SSet.yonedaEquiv σ,
      SSet.yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  exact (key f i).symm.trans ((congrArg stdSimplex.obj₀Equiv (h i)).trans (key g i))

private theorem inl'_zero_eq_δ :
    AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by
  ext x
  fin_cases x
  rfl

private theorem inr'_zero_eq_δ :
    AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
  ext x
  fin_cases x
  rfl

private abbrev ptVertex : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)

private theorem pointJoinStdIso_inl :
    (simplicialJoinStdIso.{u} 0 0).hom.app _
      ((simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]).app _ ptVertex) =
        stdSimplex.obj₀Equiv.symm 0 := by
  refine (ConcreteCategory.congr_hom (congr_app (simplicialJoinStdIso_inl.{u} 0 0) (op ⦋0⦌))
    ptVertex).trans ?_
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

private theorem pointJoinStdIso_inr :
    (simplicialJoinStdIso.{u} 0 0).hom.app _
      ((simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]).app _ ptVertex) =
        stdSimplex.obj₀Equiv.symm 1 := by
  refine (ConcreteCategory.congr_hom (congr_app (simplicialJoinStdIso_inr.{u} 0 0) (op ⦋0⦌))
    ptVertex).trans ?_
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

private theorem iso_inv_app_eq {X Z : SSet.{u}} (e : X ≅ Z) {d : SimplexCategoryᵒᵖ}
    {a : X.obj d} {b : Z.obj d} (h : e.hom.app d a = b) : e.inv.app d b = a := by
  rw [← h]
  change (e.hom ≫ e.inv).app d a = a
  rw [e.hom_inv_id]
  rfl

/-- **Closure under equivalence.** In a quasicategory, the target of an edge with an inverse
out of a strongly initial vertex is strongly initial. A boundary at the target is coned off from
the initial vertex, which gives a first outer horn whose initial edge is the invertible edge;
Joyal's filler for such horns then fills the boundary. -/
private theorem isInitial_of_invStruct {Y : SSet.{u}} [Y.Quasicategory] {y₀ y : Y _⦋0⦌}
    (hy₀ : IsInitial Y y₀) (e : SSet.Edge y₀ y) (he : Nonempty e.InvStruct) :
    IsInitial Y y := by
  have aux : ∀ (n d : ℕ), 0 + n = d → ∀ f : (∂Δ[d + 1] : SSet.{u}) ⟶ Y,
      f.app (op ⦋0⦌) (boundaryFirstVertex d) = y →
        ∃ g : (Δ[d + 1] : SSet.{u}) ⟶ Y, ∂Δ[d + 1].ι ≫ g = f := by
    intro n d hd f hf
    subst hd
    let p₀ : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const y₀
    let ρ := simplicialUndercategoryProjection p₀
    have hρ : (monomorphisms SSet.{u}).rlp ρ := by
      rw [SSet.rlp_monomorphisms]
      exact (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection y₀).1 hy₀
    let ι₀ := simplicialJoinStdIso.{u} 0 0
    let ê : (Δ[1] : SSet.{u}) ⟶ Y := SSet.yonedaEquiv.symm e.edge
    have hinl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ ι₀.hom ≫ ê = p₀ := by
      rw [reassoc_of% simplicialJoinStdIso_inl, SSet.yonedaEquiv_symm_naturality_left,
        inl'_zero_eq_δ]
      change SSet.yonedaEquiv.symm (Y.δ 1 e.edge) = _
      rw [e.src_eq, SSet.yonedaEquiv_symm_zero]
    let û : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p₀ :=
      (simplicialUndercategoryHomEquiv p₀ _).symm ⟨ι₀.hom ≫ ê, hinl⟩
    have hû : (simplicialUndercategoryHomEquiv p₀ _ û).val = ι₀.hom ≫ ê := by
      simp only [û, Equiv.apply_symm_apply]
    have hûρ : û ≫ ρ = SSet.const y := by
      rw [simplicialUndercategoryProjection_homEquiv, hû, reassoc_of% simplicialJoinStdIso_inr,
        SSet.yonedaEquiv_symm_naturality_left, inr'_zero_eq_δ]
      change SSet.yonedaEquiv.symm (Y.δ 0 e.edge) = _
      rw [e.tgt_eq, SSet.yonedaEquiv_symm_zero]
    let v₀ : (Δ[0] : SSet.{u}) ⟶ ∂Δ[0 + n + 1] :=
      SSet.yonedaEquiv.symm (boundaryFirstVertex (0 + n))
    have : Mono v₀ := stdSimplex.isTerminalObj₀.mono_from v₀
    have sq : CommSq û v₀ ρ f := ⟨by
      rw [hûρ, SSet.yonedaEquiv_symm_comp, hf, SSet.yonedaEquiv_symm_zero]⟩
    obtain ⟨L⟩ := ((hρ v₀ (monomorphisms.infer_property _)).sq_hasLift sq).exists_lift
    let F := (simplicialUndercategoryHomEquiv p₀ _ L.l).val
    let P := LeanFormalizations.Quasicategories.prefixPointJoinBoundaryIso.{u} (0 + n + 1)
    let S := LeanFormalizations.Quasicategories.prefixPointJoinStdIso.{u} (0 + n + 1)
    let E : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[0 + n + 1] : SSet.{u}) :=
      ι₀.inv ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₀)
    have hM : E ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (∂Δ[0 + n + 1]).ι) ≫
        S.hom =
          stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (0 + n + 3)) 1 (Fin.zero_le _)) := by
      have hinv0 : ι₀.inv.app _ (stdSimplex.obj₀Equiv.symm 0) =
          (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]).app _ ptVertex :=
        iso_inv_app_eq ι₀ pointJoinStdIso_inl
      have hinv1 : ι₀.inv.app _ (stdSimplex.obj₀Equiv.symm 1) =
          (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]).app _ ptVertex :=
        iso_inv_app_eq ι₀ pointJoinStdIso_inr
      apply stdSimplexOne_hom_ext
      intro i
      fin_cases i
      · have e1 := ConcreteCategory.congr_hom (congr_app
          ((simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u})) v₀).trans (Category.id_comp _))
            (op ⦋0⦌)) ptVertex
        have e2 := ConcreteCategory.congr_hom (congr_app
          ((simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u})) (∂Δ[0 + n + 1]).ι).trans
            (Category.id_comp _)) (op ⦋0⦌)) ptVertex
        have e3 := ConcreteCategory.congr_hom (congr_app
          (LeanFormalizations.Quasicategories.prefixPointJoinStdIso_point.{u} (0 + n + 1))
            (op ⦋0⦌)) ptVertex
        change S.hom.app _ ((simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ (∂Δ[0 + n + 1]).ι)).app _ ((simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₀)).app _ (ι₀.inv.app _ (stdSimplex.obj₀Equiv.symm 0)))) = _
        rw [hinv0]
        refine ((congrArg (S.hom.app _) ((congrArg _ e1).trans e2)).trans e3).trans ?_
        apply stdSimplex.obj₀Equiv.injective
        rfl
      · have e1 := ConcreteCategory.congr_hom (congr_app
          (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) v₀) (op ⦋0⦌)) ptVertex
        have e2 := ConcreteCategory.congr_hom (congr_app
          (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) (∂Δ[0 + n + 1]).ι) (op ⦋0⦌))
            (v₀.app _ ptVertex)
        have e3 := ConcreteCategory.congr_hom (congr_app
          (LeanFormalizations.Quasicategories.prefixPointJoinStdIso_base.{u} (0 + n + 1))
            (op ⦋0⦌)) ((∂Δ[0 + n + 1]).ι.app _ (v₀.app _ ptVertex))
        change S.hom.app _ ((simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ (∂Δ[0 + n + 1]).ι)).app _ ((simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₀)).app _ (ι₀.inv.app _ (stdSimplex.obj₀Equiv.symm 1)))) = _
        rw [hinv1]
        refine ((congrArg (S.hom.app _) ((congrArg _ e1).trans e2)).trans e3).trans ?_
        apply stdSimplex.obj₀Equiv.injective
        rfl
    have hPM : P.hom ≫ (horn (0 + n + 2) 0).ι =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (∂Δ[0 + n + 1]).ι) ≫ S.hom :=
      LeanFormalizations.Quasicategories.prefixPointJoinBoundaryIso_hom_ι (0 + n + 1)
    have hEP : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n = E ≫ P.hom := by
      apply (cancel_mono (horn (0 + n + 2) 0).ι).1
      refine (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι n).trans ?_
      exact hM.symm.trans ((congrArg (E ≫ ·) hPM).symm.trans (Category.assoc _ _ _).symm)
    let h : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ Y := P.inv ≫ F
    have hEF : E ≫ F = ê := by
      change ι₀.inv ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₀) ≫ F = ê
      rw [← simplicialUndercategoryHomEquiv_naturality, L.fac_left, hû, Iso.inv_hom_id_assoc]
    have hedge : SSet.yonedaEquiv
        (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ h) = e.edge := by
      have hh : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ h = ê := by
        change LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ P.inv ≫ F = ê
        rw [hEP]
        exact (Category.assoc _ _ _).trans ((congrArg (E ≫ ·) (P.hom_inv_id_assoc F)).trans hEF)
      rw [hh]
      exact Equiv.apply_symm_apply _ _
    obtain ⟨g, hg⟩ := LeanFormalizations.Quasicategories.exists_firstOuterHornExtension_of_invStruct
      n h ⟨he.some.ofEq hedge.symm⟩
    have hδ : (∂Δ[0 + n + 1]).ι ≫ stdSimplex.δ (0 : Fin (0 + n + 1 + 2)) =
        simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[0 + n + 1] : SSet.{u}) ≫ P.hom ≫
          (horn (0 + n + 2) 0).ι := by
      refine Eq.trans ?_ (congrArg (fun t ↦ simplicialJoinInr (Δ[0] : SSet.{u})
        (∂Δ[0 + n + 1] : SSet.{u}) ≫ t) hPM).symm
      rw [← LeanFormalizations.Quasicategories.prefixPointJoinStdIso_base]
      exact ((reassoc_of% (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u}))
        (∂Δ[0 + n + 1]).ι)) S.hom).symm
    refine ⟨stdSimplex.δ (0 : Fin (0 + n + 1 + 2)) ≫ g, ?_⟩
    have h₁ : (∂Δ[0 + n + 1]).ι ≫ stdSimplex.δ (0 : Fin (0 + n + 1 + 2)) ≫ g =
        simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[0 + n + 1] : SSet.{u}) ≫ P.hom ≫
          (horn (0 + n + 2) 0).ι ≫ g :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hδ).trans
        ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))))
    have h₂ : simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[0 + n + 1] : SSet.{u}) ≫ P.hom ≫
        (horn (0 + n + 2) 0).ι ≫ g =
          simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[0 + n + 1] : SSet.{u}) ≫ F :=
      (congrArg (fun t ↦ simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[0 + n + 1] : SSet.{u}) ≫
        P.hom ≫ t) hg).trans (congrArg _ (P.hom_inv_id_assoc F))
    exact h₁.trans (h₂.trans ((simplicialUndercategoryProjection_homEquiv p₀ L.l).symm.trans
      L.fac_right))
  rw [isInitial_iff_boundary]
  intro m f hf
  exact aux m m (Nat.zero_add m) f hf

/-- Two strongly initial vertices are joined by an edge with an inverse: the edge lies in the
full subcategory of strongly initial vertices, which is a Kan complex. -/
private theorem exists_edge_invStruct_of_isInitial {X : SSet.{u}} {x x' : X _⦋0⦌}
    (hx : IsInitial X x) (hx' : IsInitial X x') :
    ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ X.δ 0 e = x' ∧ Nonempty (SSet.Edge.mk' e).InvStruct := by
  obtain ⟨e, h₁, h₀⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hx x'
  let I := fullSubcategory X (initialObjects X)
  have hKan : SSet.KanComplex (I : SSet.{u}) :=
    (fullSubcategory_initialObjects_contractibleKan ⟨x, hx⟩).1
  have hmem : e ∈ I.obj (op ⦋1⦌) := by
    intro v
    have hv : v = SimplexCategory.δ (1 : Fin 2) ∨ v = SimplexCategory.δ (0 : Fin 2) := by
      have hfin : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
      rcases hfin (v.toOrderHom 0) with h | h
      · left
        ext a
        fin_cases a
        exact congrArg Fin.val h
      · right
        ext a
        fin_cases a
        exact congrArg Fin.val h
    change IsInitial X (X.map v.op e)
    rcases hv with rfl | rfl
    · change IsInitial X (X.δ 1 e)
      rw [h₁]
      exact hx
    · change IsInitial X (X.δ 0 e)
      rw [h₀]
      exact hx'
  have hcore := SSet.range_le_equivalenceCore_of_kanComplex I.ι
    (op ⦋1⦌) ⟨⟨e, hmem⟩, rfl⟩
  exact ⟨e, h₁, h₀, SSet.edge_mem_equivalenceCore_iff.mp hcore⟩

/-- Under a map to a quasicategory, the images of two strongly initial vertices are initial
together. -/
theorem isInitial_app_iff_of_isInitial {X Y : SSet.{u}} [Y.Quasicategory] (f : X ⟶ Y)
    {a b : X _⦋0⦌} (ha : IsInitial X a) (hb : IsInitial X b) :
    IsInitial Y (f.app (op ⦋0⦌) a) ↔ IsInitial Y (f.app (op ⦋0⦌) b) := by
  have transport {x y : X _⦋0⦌} (hx : IsInitial X x) (hy : IsInitial X y)
      (h : IsInitial Y (f.app (op ⦋0⦌) x)) : IsInitial Y (f.app (op ⦋0⦌) y) := by
    obtain ⟨e, hs, ht, ⟨inv⟩⟩ := exists_edge_invStruct_of_isInitial hx hy
    let edge := SSet.Edge.mk e hs ht
    exact isInitial_of_invStruct h (edge.map f) ⟨(inv.map f).ofEq rfl⟩
  exact ⟨transport ha hb, transport hb ha⟩

end EquivalenceClosure

/-- **HTT Proposition 1.2.13.8 (2)**, the "only if" direction, for a quasicategory `C`. If `p₀`
has a colimit, then the image in `C_{p₀/}` of a colimit of `p` is a colimit of `p₀`. Under the
commuting-slices isomorphism both this image and the colimit of `p₀` lie under strongly
initial vertices of `(C_{p₀/})_{/r}`, which are joined by an invertible edge; its image is an
invertible edge out of a colimit of `p₀`, and strongly initial vertices of the quasicategory
`C_{p₀/}` are closed under such edges. -/
theorem isInfinityColimit_postcomp_of_isInfinityColimit {K T C : SSet.{u}} [C.Quasicategory]
    (q : T ⟶ C) (p : K ⟶ simplicialOvercategory q)
    (h : ∃ c₀, IsInfinityColimit (p ≫ simplicialOvercategoryProjection q) c₀)
    (c : (simplicialUndercategory p) _⦋0⦌) (hc : IsInfinityColimit p c) :
    IsInfinityColimit (p ≫ simplicialOvercategoryProjection q)
      ((simplicialUndercategoryPostcomp p (simplicialOvercategoryProjection q)).app
        (op ⦋0⦌) c) := by
  obtain ⟨c₀, hc₀⟩ := h
  let r := overcategoryDiagramTranspose q p
  let πr := simplicialOvercategoryProjection r
  have : (simplicialUndercategory (p ≫ simplicialOvercategoryProjection q)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have hc' : IsInitial (simplicialOvercategory r)
      ((simplicialUndercategoryOvercategoryIso q p).hom.app (op ⦋0⦌) c) :=
    (isInitial_iff_of_iso (simplicialUndercategoryOvercategoryIso q p) c).1 hc
  obtain ⟨c₁, hc₁⟩ := exists_simplicialOvercategory_vertex_of_isInitial r hc₀
  have hc₁' : IsInitial (simplicialOvercategory r) c₁ :=
    isInitial_simplicialOvercategory_of_isInitial_projection r c₁ (by rw [hc₁]; exact hc₀)
  have hproj : πr.app (op ⦋0⦌) ((simplicialUndercategoryOvercategoryIso q p).hom.app (op ⦋0⦌) c) =
      (simplicialUndercategoryPostcomp p (simplicialOvercategoryProjection q)).app
        (op ⦋0⦌) c := by
    rw [← simplicialUndercategoryOvercategoryIso_hom_projection q p]
    rfl
  have hInitial : IsInitial _ (πr.app (op ⦋0⦌) c₁) := by
    rw [hc₁]
    exact hc₀
  exact hproj ▸ (isInitial_app_iff_of_isInitial πr hc₁' hc').1 hInitial

/-- **HTT Proposition 1.2.13.8 (2)** for a quasicategory `C`: if `p₀` has a colimit, a vertex
of `(C_{/q})_{p/}` is a colimit of `p` exactly when its image in `C_{p₀/}` is a colimit of
`p₀`. -/
theorem isInfinityColimit_iff_isInfinityColimit_postcomp {K T C : SSet.{u}} [C.Quasicategory]
    (q : T ⟶ C) (p : K ⟶ simplicialOvercategory q)
    (h : ∃ c₀, IsInfinityColimit (p ≫ simplicialOvercategoryProjection q) c₀)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ IsInfinityColimit (p ≫ simplicialOvercategoryProjection q)
      ((simplicialUndercategoryPostcomp p (simplicialOvercategoryProjection q)).app
        (op ⦋0⦌) c) :=
  ⟨isInfinityColimit_postcomp_of_isInfinityColimit q p h c,
    isInfinityColimit_of_isInfinityColimit_postcomp q p c⟩

/-- **HTT Proposition 1.2.13.8 (2)** for colimit diagrams in a quasicategory `C`: if the
restriction of `f : K ⋆ Δ⁰ ⟶ C_{/q}` to `K`, composed to `C`, has a colimit, then `f` is a
colimit diagram exactly when its composite with the projection to `C` is one. -/
theorem isColimitDiagram_iff_isColimitDiagram_comp_projection {K T C : SSet.{u}}
    [C.Quasicategory] (q : T ⟶ C)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q)
    (h : ∃ c₀, IsInfinityColimit
      ((simplicialJoinInl K Δ[0] ≫ f) ≫ simplicialOvercategoryProjection q) c₀) :
    IsColimitDiagram f ↔ IsColimitDiagram (f ≫ simplicialOvercategoryProjection q) := by
  refine ⟨fun hf ↦ ?_, isColimitDiagram_of_isColimitDiagram_comp_projection q f⟩
  have := isInfinityColimit_postcomp_of_isInfinityColimit q _ h _ hf
  rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp,
    Equiv.apply_symm_apply] at this
  exact this

end

end HigherToposTheory
