module

public import HigherToposTheory.Chapter4.DiagramDecompositionTrivialFibration
public import HigherToposTheory.Chapter4.CofinalUndercategories
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import HigherToposTheory.Chapter4.RightAnodyneJoins
public import HigherToposTheory.Chapter4.Idempotents
public import HigherToposTheory.Chapter4.InitialSimplexUndercategory
public import HigherToposTheory.Chapter4.ConcreteJoin
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.InitialFinalObjects
public import HigherToposTheory.Chapter2.HFinalInvariance
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.UndercategoryVertexChange
public import LeanFormalizations.Quasicategories.PointUndercategoryInitial
import LeanFormalizations.Quasicategories.PointOvercategoryFinal
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Pushout decomposition of colimits and finite colimits in ∞-categories

This module formalizes **HTT Proposition 4.4.2.2, Remark 4.4.2.3, Corollary 4.4.2.4, and
Corollary 4.4.2.5** (April 9, 2017, printed p. 296,
[PDF p. 314](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=314)):

1. **Pushout decomposition of diagrams and cofinality of the walking span (`SpanIdx`):**
   Given a pushout square `IsPushout u a b j` decomposing `K = K' ⨿_{L₀} L` with `[Mono u]`,
   we form the 3-object walking span diagram `spanDiagram h : SpanIdx ⥤ Over K` (with
   `nerve SpanIdx ≅ Λ[2, 0]`) and prove that `nerveInclusion (spanDiagram h)` is cofinal
   (`isCofinal_nerveInclusion_spanDiagram`), using an explicit pushout decomposition of
   `decompositionSSet` into right cones and `L₀ ⋆ Δ[1]`, together with
   `RightAnodyneJoins.isRightAnodyne_of_isPushout_join_anodyne` and
   `SectionSpaceGluing.isRightCofinal_of_isPushout`.

2. **HTT Proposition 4.4.2.2 & Remark 4.4.2.3:**
   Combining `DiagramDecompositionTrivialFibration.extension_and_trivialKanFibrations`
   (HTT Proposition 4.2.3.4) with `IsCofinal.isInitial_simplicialUndercategoryRestrict_iff`:
   - Any colimit diagrams on `L₀`, `K'`, and `L` extend to `q : K_F ⟶ C` with
     `C_{q/} ⟶ C_{p/}` a trivial Kan fibration
     (`exists_spanDecomposition_extension_and_trivialKanFibrations`, Remark 4.4.2.3).
   - A vertex of `C_{q/}` gives a colimit of `p : K ⟶ C` if and only if its restriction to the
     walking span `Λ[2, 0] ≅ nerve SpanIdx` is a pushout in `C`
     (`isInfinityColimit_iff_isPushout_of_spanDecomposition`).
   - Consequently, if `C` admits pushouts and `p|_{L₀}`, `p|_{K'}`, `p|_L` admit colimits, then
     `p` admits a colimit (`exists_isColimitDiagram_of_isPushout`), and any functor `f : C ⟶ C'`
     preserving pushouts and the three sub-colimits preserves colimits of `p`
     (`isColimitDiagram_postcomp_of_isPushout`).

3. **HTT Corollary 4.4.2.4 (`admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts`):**
   An ∞-category `C` admits all finite colimits if and only if `C` has an initial object and
   admits pushouts. Proved by outer induction on `d` for `[K.HasDimensionLT d]` and inner `Finset`
   induction attaching the finitely many nondegenerate `d`-simplices one at a time via single-cell
   pushouts `A ⨿_{∂Δ[d]} Δ[d]`.

4. **HTT Corollary 4.4.2.5
   (`preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts`):**
   For a functor `f : C ⟶ C'` between ∞-categories where `C` admits all finite colimits, `f`
   preserves all finite colimits if and only if `f` preserves initial objects and pushouts.
-/

@[expose] public section

open CategoryTheory Limits Opposite MorphismProperty
open LeanFormalizations.Quasicategories
  (IsInitial isInitial_iff_boundary boundaryFirstVertex)
open HigherToposTheory.DiagramDecomposition
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (Shape BlockOperator reindex)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

open SSet

noncomputable section

/-! ### Section 1: Trivial Kan fibrations, empty diagrams, and standard simplices -/

/-- A trivial Kan fibration between simplicial sets preserves and reflects strongly initial
vertices. -/
theorem isInitial_iff_of_trivialKanFibrations {X Y : SSet.{u}} {q : X ⟶ Y}
    (hq : trivialKanFibrations q) (x : X _⦋0⦌) :
    IsInitial X x ↔ IsInitial Y (q.app (op ⦋0⦌) x) := by
  have hrlp : (monomorphisms SSet.{u}).rlp q := by
    rw [trivialKanFibrations, ← SSet.rlp_monomorphisms] at hq
    exact hq
  rw [isInitial_iff_boundary, isInitial_iff_boundary]
  constructor
  · intro hx n f hf
    let v0 : (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1] := SSet.yonedaEquiv.symm (boundaryFirstVertex n)
    have hv0_mono : Mono v0 :=
      (NatTrans.mono_iff_mono_app v0).2 fun m ↦
        (CategoryTheory.mono_iff_injective _).2 fun a b _ ↦
          SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    have hsq : CommSq (SSet.yonedaEquiv.symm x) v0 q f := ⟨by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hf.symm⟩
    have : HasLiftingProperty v0 q := hrlp v0 (monomorphisms.infer_property v0)
    let f' : (∂Δ[n + 1] : SSet.{u}) ⟶ X := hsq.lift
    have hf'_0 : f'.app (op ⦋0⦌) (boundaryFirstVertex n) = x := by
      have h1 := congrArg SSet.yonedaEquiv hsq.fac_left
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
      exact h1
    obtain ⟨g', hg'⟩ := hx n f' hf'_0
    exact ⟨g' ≫ q, by rw [← Category.assoc, hg', hsq.fac_right]⟩
  · intro hy n f hf
    have hfq : (f ≫ q).app (op ⦋0⦌) (boundaryFirstVertex n) = q.app (op ⦋0⦌) x := by
      change q.app (op ⦋0⦌) (f.app (op ⦋0⦌) (boundaryFirstVertex n)) = _
      rw [hf]
    obtain ⟨h, hh⟩ := hy n (f ≫ q) hfq
    have hsq : CommSq f (SSet.boundary (n + 1)).ι q h := ⟨hh.symm⟩
    have : HasLiftingProperty (SSet.boundary (n + 1)).ι q :=
      hrlp _ (monomorphisms.infer_property _)
    exact ⟨hsq.lift, hsq.fac_left⟩

/-- A trivial Kan fibration admits an initial vertex in its source if and only if its target does. -/
theorem exists_isInitial_iff_of_trivialKanFibrations {X Y : SSet.{u}} {q : X ⟶ Y}
    (hq : trivialKanFibrations q) :
    (∃ x : X _⦋0⦌, IsInitial X x) ↔ (∃ y : Y _⦋0⦌, IsInitial Y y) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨q.app (op ⦋0⦌) x, (isInitial_iff_of_trivialKanFibrations hq x).1 hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hq
    refine ⟨s.app (op ⦋0⦌) y, (isInitial_iff_of_trivialKanFibrations hq _).2 ?_⟩
    have heq : q.app (op ⦋0⦌) (s.app (op ⦋0⦌) y) = y :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) y
    rwa [heq]

/-- For an empty (initial) simplicial set `K`, a vertex `c` of `C_{p/}` is a colimit of
`p : K ⟶ C` if and only if its projection to `C` is initial in `C`. -/
theorem isInfinityColimit_iff_isInitial_of_isInitial {K C : SSet.{u}} (hK : Limits.IsInitial K)
    (p : K ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔
      IsInitial C ((simplicialUndercategoryProjection p).app (op ⦋0⦌) c) := by
  have : IsIso (simplicialUndercategoryProjection p) :=
    isIso_simplicialUndercategoryProjection_of_isInitial hK p
  exact isInitial_iff_of_trivialKanFibrations
    (rlp_of_isIso _ (simplicialUndercategoryProjection p)) c

/-- An empty diagram `p : K ⟶ C` admits a colimit if and only if `C` has an initial object. -/
theorem exists_isInfinityColimit_iff_exists_isInitial_of_isInitial {K C : SSet.{u}}
    (hK : Limits.IsInitial K) (p : K ⟶ C) :
    (∃ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit p c) ↔
      (∃ x : C _⦋0⦌, IsInitial C x) := by
  have : IsIso (simplicialUndercategoryProjection p) :=
    isIso_simplicialUndercategoryProjection_of_isInitial hK p
  exact exists_isInitial_iff_of_trivialKanFibrations
    (rlp_of_isIso _ (simplicialUndercategoryProjection p))

/-- For an empty simplicial set `K`, a cone `pBar : K ⋆ Δ[0] ⟶ C` is a colimit diagram if and only
if its cone vertex is strongly initial in `C`. -/
theorem isColimitDiagram_iff_isInitial_of_isInitial {K C : SSet.{u}} (hK : Limits.IsInitial K)
    (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram pBar ↔
      IsInitial C (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ pBar)) := by
  let p : K ⟶ C := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ pBar
  let c : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨pBar, rfl⟩
  have hc : IsColimitDiagram pBar ↔ IsInfinityColimit p c := Iff.rfl
  rw [hc, isInfinityColimit_iff_isInitial_of_isInitial hK p c]
  have hproj : (simplicialUndercategoryProjection p).app (op ⦋0⦌) c =
      SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ pBar) := by
    have h1 := simplicialUndercategoryProjection_homEquiv p
      ((simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨pBar, rfl⟩)
    rw [Equiv.apply_symm_apply] at h1
    have h2 : SSet.yonedaEquiv.symm c =
        (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨pBar, rfl⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact (simplicialUndercategoryVertexEquiv_symm_apply p ⟨pBar, rfl⟩)
    have h3 : SSet.yonedaEquiv.symm ((simplicialUndercategoryProjection p).app (op ⦋0⦌) c) =
        simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ pBar := by
      rw [← h1, ← h2]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (Equiv.symm_apply_eq SSet.yonedaEquiv).1 h3
  rw [hproj]

/-- The final vertex `last n : Δ[0] ⟶ Δ[n]` is right anodyne (hence cofinal). -/
theorem isRightAnodyne_stdSimplex_lastVertex (n : ℕ) :
    IsRightAnodyne (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) :
      (Δ[0] : SSet.{u}) ⟶ Δ[n]) := by
  cases n with
  | zero =>
    have heq : (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0)) :
        (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 Δ[0] :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [heq]
    exact (isCofinal_iff_isRightAnodyne_of_mono (𝟙 _)).1 (isCofinal_of_isIso _)
  | succ m =>
    let iso : simplicialJoin (Δ[m] : SSet.{u}) Δ[0] ≅ Δ[m + 1] :=
      LeanFormalizations.Quasicategories.simplicialJoinStdIso m 0
    have hcomp : simplicialJoinInr (Δ[m] : SSet.{u}) Δ[0] ≫ iso.hom =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))) := by
      refine (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr m 0).trans ?_
      congr 1
      ext i; fin_cases i; rfl
    rw [← hcomp]
    have hcone : IsRightAnodyne (simplicialJoinInr (Δ[m] : SSet.{u}) Δ[0]) :=
      isRightAnodyne_simplicialRightConePoint (Δ[m] : SSet.{u})
    rw [isRightAnodyne_iff_rightAnodyneExtensions] at hcone ⊢
    exact LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _ hcone
      (llp_of_isIso _ iso.hom)

/-- The identity in a point undercategory is represented by the constant joined map. -/
theorem pointUndercategoryIdentity_right {C : SSet.{u}} (x : C _⦋0⦌) :
    (LeanFormalizations.Quasicategories.pointUndercategoryIdentity x).right = SSet.const x := by
  have h1 := LeanFormalizations.Quasicategories.oppositePointUndercategoryIso_app_right x (op ⦋0⦌)
    (SSet.opObjEquiv.symm (LeanFormalizations.Quasicategories.pointUndercategoryIdentity x))
  have h2 := LeanFormalizations.Quasicategories.oppositePointUndercategoryIso_app_identity x
  rw [h2, LeanFormalizations.Quasicategories.pointOvercategoryIdentity_right,
    Equiv.apply_symm_apply] at h1
  let e1 : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ≅
      LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}).op :=
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
      (Iso.prod (Iso.refl (Δ[0] : SSet.{u})) (SSet.stdSimplex.opIso ⦋0⦌).symm)
  let e2 : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}).op ≅
      (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]).op :=
    (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u}) ⦋0⦌).symm
  have hcomm : e1.hom ≫ e2.hom ≫ SSet.opFunctor.map (SSet.const x :
      LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C) =
      SSet.const (SSet.opObjEquiv.symm x) := by
    let t : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ Δ[0] :=
      SSet.stdSimplex.isTerminalObj₀.from _
    rw [← SSet.comp_const t x, CategoryTheory.Functor.map_comp,
      LeanFormalizations.Quasicategories.opFunctor_map_const_vertex]
    simp only [SSet.comp_const]
  have h1' : e1.hom ≫ e2.hom ≫ SSet.opFunctor.map
      (LeanFormalizations.Quasicategories.pointUndercategoryIdentity x).right =
      SSet.const (SSet.opObjEquiv.symm x) := h1.symm
  have h3 : SSet.opFunctor.map (LeanFormalizations.Quasicategories.pointUndercategoryIdentity x).right =
      SSet.opFunctor.map (SSet.const x :
        LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C) :=
    (Iso.cancel_iso_hom_left e2 _ _).1 ((Iso.cancel_iso_hom_left e1 _ _).1 (h1'.trans hcomm.symm))
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro s
  have happ := ConcreteCategory.congr_hom (NatTrans.congr_app h3 n) (SSet.opObjEquiv.symm s)
  exact SSet.opObjEquiv.symm.injective happ

/-- Helper: every point diagram `p : Δ[0] ⟶ C` equals `SSet.const (SSet.yonedaEquiv p)`. -/
private theorem eq_const_of_domain_stdSimplexZero {C : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ C) :
    p = SSet.const (SSet.yonedaEquiv p) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]

/-- Helper: a point diagram `SSet.const x : Δ[0] ⟶ C` admits a colimit in any quasicategory `C`. -/
private theorem exists_isInfinityColimit_point {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    ∃ c : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
      IsInfinityColimit (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) c := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let e := simplicialUndercategoryIsoShared p
  let c₀ : (simplicialUndercategory p) _⦋0⦌ :=
    e.inv.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.pointUndercategoryIdentity x)
  refine ⟨c₀, (isInfinityColimit_iff_isColimitCocone p c₀).2 ?_⟩
  have heq : e.hom.app (op ⦋0⦌) c₀ =
      LeanFormalizations.Quasicategories.pointUndercategoryIdentity x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _
  rw [heq]
  exact LeanFormalizations.Quasicategories.isInitial_pointUndercategoryIdentity x

/-- Helper: every functor `f : C ⟶ C'` between quasicategories preserves colimits of point diagrams
`SSet.const x : Δ[0] ⟶ C`. -/
private theorem isInfinityColimit_postcomp_point {C C' : SSet.{u}}
    [C.Quasicategory] [C'.Quasicategory] (f : C ⟶ C') (x : C _⦋0⦌)
    (c : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (hc : IsInfinityColimit (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) c) :
    IsInfinityColimit ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ f)
      ((simplicialUndercategoryPostcomp (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) f).app
        (op ⦋0⦌) c) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let e := simplicialUndercategoryIsoShared p
  let e' := simplicialUndercategoryIsoShared (p ≫ f)
  let c₀ : (simplicialUndercategory p) _⦋0⦌ :=
    e.inv.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.pointUndercategoryIdentity x)
  have he_c₀ : e.hom.app (op ⦋0⦌) c₀ =
      LeanFormalizations.Quasicategories.pointUndercategoryIdentity x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _
  have hc₀ : IsInfinityColimit p c₀ := by
    rw [isInfinityColimit_iff_isColimitCocone, he_c₀]
    exact LeanFormalizations.Quasicategories.isInitial_pointUndercategoryIdentity x
  let post := simplicialUndercategoryPostcomp p f
  have hc₀' : IsInfinityColimit (p ≫ f) (post.app (op ⦋0⦌) c₀) := by
    rw [isInfinityColimit_iff_isColimitCocone]
    have hcomp := ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialUndercategoryIsoShared_postcomp p f) (op ⦋0⦌)) c₀
    change e'.hom.app (op ⦋0⦌) (post.app (op ⦋0⦌) c₀) =
      (LeanFormalizations.Quasicategories.joinExtensionsPostcomp p f).app (op ⦋0⦌)
        (e.hom.app (op ⦋0⦌) c₀) at hcomp
    rw [hcomp, he_c₀]
    have hpf : p ≫ f = SSet.const (f.app (op ⦋0⦌) x) := SSet.const_comp x f
    let y : C' _⦋0⦌ := f.app (op ⦋0⦌) x
    have hid_img : (LeanFormalizations.Quasicategories.joinExtensionsPostcomp p f).app (op ⦋0⦌)
        (LeanFormalizations.Quasicategories.pointUndercategoryIdentity x) =
        (eqToIso (congrArg LeanFormalizations.Quasicategories.joinExtensions hpf)).inv.app (op ⦋0⦌)
          (LeanFormalizations.Quasicategories.pointUndercategoryIdentity y) := by
      have hright_lhs :
          ((LeanFormalizations.Quasicategories.joinExtensionsPostcomp p f).app (op ⦋0⦌)
            (LeanFormalizations.Quasicategories.pointUndercategoryIdentity x)).right =
            SSet.const y := by
        have h3 : ((LeanFormalizations.Quasicategories.joinExtensionsPostcomp p f).app (op ⦋0⦌)
            (LeanFormalizations.Quasicategories.pointUndercategoryIdentity x)).right =
            (LeanFormalizations.Quasicategories.pointUndercategoryIdentity x).right ≫ f := rfl
        rw [h3, pointUndercategoryIdentity_right]
        exact SSet.const_comp x f
      have hright_rhs :
          ((eqToIso (congrArg LeanFormalizations.Quasicategories.joinExtensions hpf)).inv.app (op ⦋0⦌)
            (LeanFormalizations.Quasicategories.pointUndercategoryIdentity y)).right =
            SSet.const y := by
        have hgen : ∀ (r : (Δ[0] : SSet.{u}) ⟶ C') (h : r = SSet.const y),
            ((eqToIso (congrArg LeanFormalizations.Quasicategories.joinExtensions h)).inv.app (op ⦋0⦌)
              (LeanFormalizations.Quasicategories.pointUndercategoryIdentity y)).right =
              SSet.const y := by
          rintro _ rfl
          exact pointUndercategoryIdentity_right y
        exact hgen (p ≫ f) hpf
      apply Under.UnderMorphism.ext
      exact hright_lhs.trans hright_rhs.symm
    rw [hid_img]
    have hinit_rhs : ∀ (r : (Δ[0] : SSet.{u}) ⟶ C') (h : r = SSet.const y),
        LeanFormalizations.Quasicategories.IsColimitCocone r
          ((eqToIso (congrArg LeanFormalizations.Quasicategories.joinExtensions h)).inv.app (op ⦋0⦌)
            (LeanFormalizations.Quasicategories.pointUndercategoryIdentity y)) := by
      rintro _ rfl
      exact LeanFormalizations.Quasicategories.isInitial_pointUndercategoryIdentity y
    exact hinit_rhs (p ≫ f) hpf
  have : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  have : (simplicialUndercategory (p ≫ f)).Quasicategory :=
    quasicategory_simplicialUndercategory (p ≫ f)
  obtain ⟨hInit⟩ := ((isInfinityColimit_iff_isHInitial p c).1 hc).isInitial_homotopyCategory
  obtain ⟨hInit₀⟩ := ((isInfinityColimit_iff_isHInitial p c₀).1 hc₀).isInitial_homotopyCategory
  let iso : SSet.HomotopyCategory.mk c₀ ≅ SSet.HomotopyCategory.mk c :=
    hInit₀.uniqueUpToIso hInit
  let iso' : SSet.HomotopyCategory.mk (post.app (op ⦋0⦌) c₀) ≅
      SSet.HomotopyCategory.mk (post.app (op ⦋0⦌) c) :=
    (SSet.hoFunctor.map post).toFunctor.mapIso iso
  rw [isInfinityColimit_iff_isHInitial]
  exact (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso iso').1
    ((isInfinityColimit_iff_isHInitial _ _).1 hc₀')

/-- Every diagram `p : Δ[n] ⟶ C` in an ∞-category `C` admits a colimit. -/
theorem exists_isColimitDiagram_stdSimplex {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (p : (Δ[n] : SSet.{u}) ⟶ C) :
    ∃ pBar : simplicialJoin (Δ[n] : SSet.{u}) Δ[0] ⟶ C,
      simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ pBar = p ∧ IsColimitDiagram pBar := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))
  have hv : IsRightAnodyne v := isRightAnodyne_stdSimplex_lastVertex n
  have htriv : trivialKanFibrations
      (simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)) :=
    trivialKanFibrations_simplicialUndercategoryRestrict v hv p
  have hv_eq : v ≫ p = SSet.const (SSet.yonedaEquiv (v ≫ p)) :=
    eq_const_of_domain_stdSimplexZero (v ≫ p)
  have hEx0 : ∃ c : (simplicialUndercategory (v ≫ p)) _⦋0⦌,
      IsInitial (simplicialUndercategory (v ≫ p)) c := by
    rw [hv_eq]
    exact exists_isInfinityColimit_point (SSet.yonedaEquiv (v ≫ p))
  obtain ⟨c, hc⟩ := (exists_isInitial_iff_of_trivialKanFibrations htriv).2 hEx0
  exact ⟨(simplicialUndercategoryVertexEquiv p c).val,
    (simplicialUndercategoryVertexEquiv p c).property,
    (isInfinityColimit_iff_isColimitDiagram p c).1 hc⟩

/-- Every functor `f : C ⟶ C'` between ∞-categories preserves colimit diagrams indexed by `Δ[n]`. -/
theorem isColimitDiagram_postcomp_stdSimplex {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    (f : C ⟶ C') (n : ℕ) (pBar : simplicialJoin (Δ[n] : SSet.{u}) Δ[0] ⟶ C)
    (hpBar : IsColimitDiagram pBar) : IsColimitDiagram (pBar ≫ f) := by
  let p : (Δ[n] : SSet.{u}) ⟶ C := simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ pBar
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))
  have hv : IsRightAnodyne v := isRightAnodyne_stdSimplex_lastVertex n
  have htriv : trivialKanFibrations
      (simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)) :=
    trivialKanFibrations_simplicialUndercategoryRestrict v hv p
  have htriv' : trivialKanFibrations
      (simplicialUndercategoryChange (r := v ≫ (p ≫ f)) (p ≫ f) v (𝟙 C') (by simp)) :=
    trivialKanFibrations_simplicialUndercategoryRestrict v hv (p ≫ f)
  let c : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨pBar, rfl⟩
  let restV := simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)
  let cV : (simplicialUndercategory (v ≫ p)) _⦋0⦌ := restV.app (op ⦋0⦌) c
  have hcV : IsInfinityColimit (v ≫ p) cV :=
    (isInitial_iff_of_trivialKanFibrations htriv c).1 hpBar
  have hv_eq : v ≫ p = SSet.const (SSet.yonedaEquiv (v ≫ p)) :=
    eq_const_of_domain_stdSimplexZero (v ≫ p)
  have hcV' : IsInfinityColimit ((v ≫ p) ≫ f)
      ((simplicialUndercategoryPostcomp (v ≫ p) f).app (op ⦋0⦌) cV) := by
    have hgen : ∀ (r : (Δ[0] : SSet.{u}) ⟶ C) (hr : r = SSet.const (SSet.yonedaEquiv r))
        (u : (simplicialUndercategory r) _⦋0⦌),
        IsInfinityColimit r u →
        IsInfinityColimit (r ≫ f) ((simplicialUndercategoryPostcomp r f).app (op ⦋0⦌) u) := by
      intro r hr u hu
      have hgen2 : ∀ (x : C _⦋0⦌) (h : r = SSet.const x) (u : (simplicialUndercategory r) _⦋0⦌),
          IsInfinityColimit r u →
          IsInfinityColimit (r ≫ f) ((simplicialUndercategoryPostcomp r f).app (op ⦋0⦌) u) := by
        intro x h; subst h; exact isInfinityColimit_postcomp_point f x
      exact hgen2 (SSet.yonedaEquiv r) hr u hu
    exact hgen (v ≫ p) hv_eq cV hcV
  let c' : (simplicialUndercategory (p ≫ f)) _⦋0⦌ :=
    (simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) c
  let restV' := simplicialUndercategoryChange (r := v ≫ (p ≫ f)) (p ≫ f) v (𝟙 C') (by simp)
  have hval_eq : (simplicialUndercategoryVertexEquiv (v ≫ (p ≫ f)) (restV'.app (op ⦋0⦌) c')).val =
      (simplicialUndercategoryVertexEquiv ((v ≫ p) ≫ f)
        ((simplicialUndercategoryPostcomp (v ≫ p) f).app (op ⦋0⦌) cV)).val := by
    dsimp only [restV', c', cV, restV]
    have hpost1 : simplicialUndercategoryPostcomp p f =
        simplicialUndercategoryChange (r := p ≫ f) p (𝟙 Δ[n]) f (by simp) := rfl
    have hpost2 : simplicialUndercategoryPostcomp (v ≫ p) f =
        simplicialUndercategoryChange (r := (v ≫ p) ≫ f) (v ≫ p) (𝟙 Δ[0]) f (by simp) := rfl
    rw [hpost1, hpost2, simplicialUndercategoryVertexEquiv_change,
      simplicialUndercategoryVertexEquiv_change, simplicialUndercategoryVertexEquiv_change,
      simplicialUndercategoryVertexEquiv_change, joinMapLeft_id, joinMapLeft_id,
      Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id, Category.assoc]
  have hrest_c' : IsInfinityColimit (v ≫ (p ≫ f)) (restV'.app (op ⦋0⦌) c') := by
    rw [isInfinityColimit_iff_isColimitDiagram, hval_eq]
    exact (isInfinityColimit_iff_isColimitDiagram _ _).1 hcV'
  have hc' : IsInfinityColimit (p ≫ f) c' :=
    (isInitial_iff_of_trivialKanFibrations htriv' c').2 hrest_c'
  have hpost_c : (simplicialUndercategoryVertexEquiv (p ≫ f) c').val = pBar ≫ f := by
    dsimp only [c']
    have hpost1 : simplicialUndercategoryPostcomp p f =
        simplicialUndercategoryChange (r := p ≫ f) p (𝟙 Δ[n]) f (by simp) := rfl
    rw [hpost1, simplicialUndercategoryVertexEquiv_change, joinMapLeft_id, Category.id_comp]
    dsimp only [c]
    rw [Equiv.apply_symm_apply]
  rw [← hpost_c]
  exact (isInfinityColimit_iff_isColimitDiagram (p ≫ f) c').1 hc'

end

/-! ### Section 2: Walking arrow, walking span, and cofinality of `spanDiagram` -/

/-- The walking arrow `0 → 1` in universe `u`. -/
inductive ArrowIdx : Type u where
  | src
  | tgt
  deriving DecidableEq

/-- The walking span `left ← mid → right` in universe `u`. -/
inductive SpanIdx : Type u where
  | mid
  | left
  | right
  deriving DecidableEq

noncomputable section

/-- Order embedding of `ArrowIdx` into `Fin 2`. -/
def ArrowIdx.toFin (a : ArrowIdx.{u}) : Fin 2 :=
  match a with
  | .src => 0
  | .tgt => 1

/-- Inverse of `ArrowIdx.toFin`. -/
def ArrowIdx.ofFin (i : Fin 2) : ArrowIdx.{u} :=
  if i.val = 0 then .src else .tgt

theorem ArrowIdx.toFin_injective : Function.Injective ArrowIdx.toFin.{u} := by
  intro a b h
  cases a <;> cases b <;> simp [ArrowIdx.toFin] at h ⊢

instance : PartialOrder ArrowIdx.{u} :=
  PartialOrder.lift ArrowIdx.toFin ArrowIdx.toFin_injective

private theorem arrowIdx_hom_subsingleton (a b : ArrowIdx.{u}) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (ULift (PLift (a ≤ b))))

theorem arrowIdx_not_tgt_le_src : ¬ (ArrowIdx.tgt.{u} ≤ ArrowIdx.src) := by
  intro h
  change ArrowIdx.toFin .tgt ≤ ArrowIdx.toFin .src at h
  exact absurd h (by decide)

private theorem arrowIdx_eq_tgt_of_tgt_le {a : ArrowIdx.{u}} (h : ArrowIdx.tgt ≤ a) :
    a = .tgt := by
  cases a
  · exact absurd h arrowIdx_not_tgt_le_src
  · rfl

private theorem arrowIdx_chain_const_tgt {l : ℕ} (c : ComposableArrows ArrowIdx.{u} l)
    (h0 : c.obj 0 = .tgt) (j : Fin (l + 1)) : c.obj j = .tgt := by
  have hle : c.obj 0 ≤ c.obj j := (c.map (homOfLE (Fin.zero_le j))).down.down
  rw [h0] at hle
  exact arrowIdx_eq_tgt_of_tgt_le hle

theorem arrowIdx_composableArrows_ext {l : ℕ} {c₁ c₂ : ComposableArrows ArrowIdx.{u} l}
    (h : ∀ j, c₁.obj j = c₂.obj j) : c₁ = c₂ := by
  refine CategoryTheory.Functor.ext h fun i j f ↦ ?_
  have := arrowIdx_hom_subsingleton (c₁.obj i) (c₁.obj j)
  exact Subsingleton.elim _ _

/-- Order relation on `SpanIdx`: `mid ≤ left`, `mid ≤ right`, and `a ≤ a`. -/
def SpanIdx.le (a b : SpanIdx.{u}) : Prop :=
  a = b ∨ a = .mid

instance : PartialOrder SpanIdx.{u} where
  le := SpanIdx.le
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | rfl
    · exact hbc
    · exact Or.inr rfl
  le_antisymm a b hab hba := by
    rcases hab with rfl | rfl
    · rfl
    · rcases hba with rfl | rfl <;> rfl

private theorem spanIdx_hom_subsingleton (a b : SpanIdx.{u}) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (ULift (PLift (a ≤ b))))

theorem spanIdx_composableArrows_ext {l : ℕ} {c₁ c₂ : ComposableArrows SpanIdx.{u} l}
    (h : ∀ j, c₁.obj j = c₂.obj j) : c₁ = c₂ := by
  refine CategoryTheory.Functor.ext h fun i j f ↦ ?_
  have := spanIdx_hom_subsingleton (c₁.obj i) (c₁.obj j)
  exact Subsingleton.elim _ _

/-- Embedding `ArrowIdx ⥤ SpanIdx` onto the left branch `mid → left`. -/
def spanLeftEmb : ArrowIdx.{u} ⥤ SpanIdx.{u} :=
  Monotone.functor
    (f := fun a : ArrowIdx.{u} ↦
      match a with
      | .src => SpanIdx.mid
      | .tgt => SpanIdx.left)
    (fun a b h ↦ by
      cases a <;> cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd h arrowIdx_not_tgt_le_src
      · exact Or.inl rfl)

/-- Embedding `ArrowIdx ⥤ SpanIdx` onto the right branch `mid → right`. -/
def spanRightEmb : ArrowIdx.{u} ⥤ SpanIdx.{u} :=
  Monotone.functor
    (f := fun a : ArrowIdx.{u} ↦
      match a with
      | .src => SpanIdx.mid
      | .tgt => SpanIdx.right)
    (fun a b h ↦ by
      cases a <;> cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd h arrowIdx_not_tgt_le_src
      · exact Or.inl rfl)

private theorem spanIdx_no_left_and_right {l : ℕ} (c : ComposableArrows SpanIdx.{u} l)
    (i j : Fin (l + 1)) (hi : c.obj i = .left) (hj : c.obj j = .right) : False := by
  rcases le_total i j with hij | hji
  · have hle : c.obj i ≤ c.obj j := (c.map (homOfLE hij)).down.down
    rw [hi, hj] at hle
    rcases hle with h | h <;> cases h
  · have hle : c.obj j ≤ c.obj i := (c.map (homOfLE hji)).down.down
    rw [hi, hj] at hle
    rcases hle with h | h <;> cases h

private theorem spanIdx_chain_in_left_or_right {l : ℕ} (c : ComposableArrows SpanIdx.{u} l) :
    (∀ j, c.obj j ≠ .right) ∨ (∀ j, c.obj j ≠ .left) := by
  by_cases hr : ∃ j, c.obj j = .right
  · obtain ⟨j, hj⟩ := hr
    exact Or.inr fun i hi ↦ spanIdx_no_left_and_right c i j hi hj
  · exact Or.inl fun j hj ↦ hr ⟨j, hj⟩

/-- Pull back a chain in `SpanIdx` avoiding `right` to `ArrowIdx`. -/
private def spanChainToLeft {l : ℕ} (c : ComposableArrows SpanIdx.{u} l)
    (hc : ∀ j, c.obj j ≠ .right) : ComposableArrows ArrowIdx.{u} l :=
  Monotone.functor
    (f := fun j : Fin (l + 1) ↦
      match c.obj j with
      | .mid => ArrowIdx.src
      | _ => ArrowIdx.tgt)
    (fun i j hij ↦ by
      have hle : c.obj i ≤ c.obj j := (c.map (homOfLE hij)).down.down
      have hi := hc i
      have hj := hc j
      dsimp only
      cases hci : c.obj i <;> cases hcj : c.obj j
      all_goals
        simp only [hci, hcj] at hle hi hj
        first
        | exact absurd rfl hi
        | exact absurd rfl hj
        | exact le_rfl
        | exact show ArrowIdx.toFin .src ≤ ArrowIdx.toFin .tgt by decide
        | (rcases hle with h | h <;> cases h))

/-- Pull back a chain in `SpanIdx` avoiding `left` to `ArrowIdx`. -/
private def spanChainToRight {l : ℕ} (c : ComposableArrows SpanIdx.{u} l)
    (hc : ∀ j, c.obj j ≠ .left) : ComposableArrows ArrowIdx.{u} l :=
  Monotone.functor
    (f := fun j : Fin (l + 1) ↦
      match c.obj j with
      | .mid => ArrowIdx.src
      | _ => ArrowIdx.tgt)
    (fun i j hij ↦ by
      have hle : c.obj i ≤ c.obj j := (c.map (homOfLE hij)).down.down
      have hi := hc i
      have hj := hc j
      dsimp only
      cases hci : c.obj i <;> cases hcj : c.obj j
      all_goals
        simp only [hci, hcj] at hle hi hj
        first
        | exact absurd rfl hi
        | exact absurd rfl hj
        | exact le_rfl
        | exact show ArrowIdx.toFin .src ≤ ArrowIdx.toFin .tgt by decide
        | (rcases hle with h | h <;> cases h))

private theorem mixedData_eq {I : Type u} [SmallCategory I] {X : SSet.{u}} {F : I ⥤ Over X}
    {k l : ℕ} {c₁ c₂ : ComposableArrows I l}
    {x₁ : (F.obj (c₁.obj 0)).left _⦋k⦌} {x₂ : (F.obj (c₂.obj 0)).left _⦋k⦌}
    (hc : c₁ = c₂) (hx : HEq x₁ x₂) :
    (MixedData.mk c₁ x₁ : MixedData F k l) = MixedData.mk c₂ x₂ := by
  cases hc
  cases hx
  rfl

private theorem spanLeftEmb_obj_ne_right {l : ℕ} (c : ComposableArrows ArrowIdx.{u} l)
    (i : Fin (l + 1)) : (c ⋙ spanLeftEmb.{u}).obj i ≠ .right := by
  dsimp only [Functor.comp_obj, spanLeftEmb, Monotone.functor]
  cases c.obj i <;> decide

private theorem spanRightEmb_obj_ne_left {l : ℕ} (c : ComposableArrows ArrowIdx.{u} l)
    (i : Fin (l + 1)) : (c ⋙ spanRightEmb.{u}).obj i ≠ .left := by
  dsimp only [Functor.comp_obj, spanRightEmb, Monotone.functor]
  cases c.obj i <;> decide

private theorem spanChainToLeft_comp_leftEmb {l : ℕ} (c : ComposableArrows ArrowIdx.{u} l)
    (hL : ∀ i, (c ⋙ spanLeftEmb.{u}).obj i ≠ .right) :
    spanChainToLeft (c ⋙ spanLeftEmb.{u}) hL = c := by
  refine arrowIdx_composableArrows_ext fun i ↦ ?_
  dsimp only [spanChainToLeft, Functor.comp_obj, spanLeftEmb, Monotone.functor]
  cases c.obj i <;> rfl

private theorem spanChainToRight_comp_rightEmb {l : ℕ} (c : ComposableArrows ArrowIdx.{u} l)
    (hR : ∀ i, (c ⋙ spanRightEmb.{u}).obj i ≠ .left) :
    spanChainToRight (c ⋙ spanRightEmb.{u}) hR = c := by
  refine arrowIdx_composableArrows_ext fun i ↦ ?_
  dsimp only [spanChainToRight, Functor.comp_obj, spanRightEmb, Monotone.functor]
  cases c.obj i <;> rfl

private theorem spanRightEmb_obj_eq_src_of_ne_right {l : ℕ} (c : ComposableArrows ArrowIdx.{u} l)
    (hL : ∀ i, (c ⋙ spanRightEmb.{u}).obj i ≠ .right) (i : Fin (l + 1)) :
    c.obj i = .src := by
  have hi := hL i
  dsimp only [Functor.comp_obj, spanRightEmb, Monotone.functor] at hi
  cases hc : c.obj i
  · rfl
  · rw [hc] at hi; exact absurd rfl hi

private theorem spanChainToLeft_comp_rightEmb_of_src {l : ℕ} (c : ComposableArrows ArrowIdx.{u} l)
    (hL : ∀ i, (c ⋙ spanRightEmb.{u}).obj i ≠ .right) :
    spanChainToLeft (c ⋙ spanRightEmb.{u}) hL = c := by
  refine arrowIdx_composableArrows_ext fun i ↦ ?_
  have hsrc : c.obj i = .src := spanRightEmb_obj_eq_src_of_ne_right c hL i
  dsimp only [spanChainToLeft, Functor.comp_obj, spanRightEmb, Monotone.functor]
  rw [hsrc]

private theorem spanChainToLeft_comp {l : ℕ} (c : ComposableArrows SpanIdx.{u} l)
    (hc : ∀ j, c.obj j ≠ .right) : spanChainToLeft c hc ⋙ spanLeftEmb = c := by
  refine spanIdx_composableArrows_ext fun j ↦ ?_
  have hj := hc j
  dsimp only [Functor.comp_obj, spanChainToLeft, spanLeftEmb, Monotone.functor]
  cases hcj : c.obj j
  · rfl
  · rfl
  · exact absurd hcj hj

private theorem spanChainToRight_comp {l : ℕ} (c : ComposableArrows SpanIdx.{u} l)
    (hc : ∀ j, c.obj j ≠ .left) : spanChainToRight c hc ⋙ spanRightEmb = c := by
  refine spanIdx_composableArrows_ext fun j ↦ ?_
  have hj := hc j
  dsimp only [Functor.comp_obj, spanChainToRight, spanRightEmb, Monotone.functor]
  cases hcj : c.obj j
  · rfl
  · exact absurd hcj hj
  · rfl

/-- The nerve of `ArrowIdx` is canonically isomorphic to `Δ[1]`. -/
def nerveArrowIso : nerve ArrowIdx.{u} ≅ (Δ[1] : SSet.{u}) where
  hom :=
    { app := fun n ↦ TypeCat.ofHom fun c ↦
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
          ⟨fun i ↦ (c.obj i).toFin, fun i j hij ↦ (c.map (homOfLE hij)).down.down⟩)
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun c ↦ by
        apply SSet.stdSimplex.objEquiv.injective
        ext i; rfl }
  inv :=
    { app := fun n ↦ TypeCat.ofHom fun s ↦
        Monotone.functor (f := fun i ↦ ArrowIdx.ofFin ((SSet.stdSimplex.objEquiv s).toOrderHom i))
          (fun i j hij ↦ by
            have h := (SSet.stdSimplex.objEquiv s).toOrderHom.monotone hij
            change ArrowIdx.toFin (ArrowIdx.ofFin _) ≤ ArrowIdx.toFin (ArrowIdx.ofFin _)
            have ha := ((SSet.stdSimplex.objEquiv s).toOrderHom i).isLt
            have hb := ((SSet.stdSimplex.objEquiv s).toOrderHom j).isLt
            simp only [ArrowIdx.ofFin]
            split_ifs <;> simp only [ArrowIdx.toFin, Fin.le_iff_val_le_val] at h ⊢ <;> omega)
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun s ↦
        arrowIdx_composableArrows_ext fun i ↦ rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
    refine arrowIdx_composableArrows_ext fun i ↦ ?_
    change ArrowIdx.ofFin (c.obj i).toFin = c.obj i
    cases c.obj i <;> rfl
  inv_hom_id := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro s
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    change ((ArrowIdx.ofFin ((SSet.stdSimplex.objEquiv s).toOrderHom i)).toFin).val =
      ((SSet.stdSimplex.objEquiv s).toOrderHom i).val
    have hi : ((SSet.stdSimplex.objEquiv s).toOrderHom i).val < 2 :=
      ((SSet.stdSimplex.objEquiv s).toOrderHom i).isLt
    simp only [ArrowIdx.ofFin]
    split_ifs <;> simp only [ArrowIdx.toFin] <;> omega

/-- Order embedding `SpanIdx → Fin 3` sending `mid ↦ 0`, `left ↦ 1`, `right ↦ 2`. -/
def SpanIdx.toFin3 (a : SpanIdx.{u}) : Fin 3 :=
  match a with
  | .mid => 0
  | .left => 1
  | .right => 2

def SpanIdx.ofFin3 (i : Fin 3) : SpanIdx.{u} :=
  match i.val with
  | 0 => .mid
  | 1 => .left
  | _ => .right

/-- The nerve of `SpanIdx` is canonically isomorphic to the horn `Λ[2, 0]`. -/
def nerveSpanIsoHorn20 : nerve SpanIdx.{u} ≅ (Λ[2, 0] : SSet.{u}) where
  hom :=
    { app := fun n ↦ TypeCat.ofHom fun c ↦
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
          ⟨fun i ↦ (c.obj i).toFin3, fun i j hij ↦ by
            have hle : c.obj i ≤ c.obj j := (c.map (homOfLE hij)).down.down
            dsimp only
            rcases hle with heq | hmid
            · rw [heq]
            · rw [hmid]; exact Fin.zero_le _⟩), by
          rw [SSet.horn_eq_iSup]
          simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
          rcases spanIdx_chain_in_left_or_right c with hL | hR
          · refine ⟨⟨(2 : Fin 3), by decide⟩, ?_⟩
            intro x hx
            simp only [Finset.mem_image, Finset.top_eq_univ, Finset.mem_univ, true_and] at hx
            obtain ⟨i, rfl⟩ := hx
            simp only [Finset.mem_compl, Finset.mem_singleton, Equiv.apply_symm_apply]
            have hi := hL i
            change (c.obj i).toFin3 ≠ 2
            cases hci : c.obj i
            · decide
            · decide
            · exact absurd hci hi
          · refine ⟨⟨(1 : Fin 3), by decide⟩, ?_⟩
            intro x hx
            simp only [Finset.mem_image, Finset.top_eq_univ, Finset.mem_univ, true_and] at hx
            obtain ⟨i, rfl⟩ := hx
            simp only [Finset.mem_compl, Finset.mem_singleton, Equiv.apply_symm_apply]
            have hi := hR i
            change (c.obj i).toFin3 ≠ 1
            cases hci : c.obj i
            · decide
            · exact absurd hci hi
            · decide⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun c ↦ by
        apply Subtype.ext
        apply SSet.stdSimplex.objEquiv.injective
        ext i; rfl }
  inv :=
    { app := fun n ↦ TypeCat.ofHom fun ⟨sx, hsx⟩ ↦
        Monotone.functor (f := fun i ↦ SpanIdx.ofFin3 ((SSet.stdSimplex.objEquiv sx).toOrderHom i))
          (fun i j hij ↦ by
            have hle := (SSet.stdSimplex.objEquiv sx).toOrderHom.monotone hij
            rw [SSet.horn_eq_iSup] at hsx
            simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hsx
            obtain ⟨⟨k, hk⟩, hface⟩ := hsx
            have hi_ne : (SSet.stdSimplex.objEquiv sx).toOrderHom i ≠ k := by
              have hmem : (SSet.stdSimplex.objEquiv sx).toOrderHom i ∈
                  Finset.image (SSet.stdSimplex.objEquiv sx).toOrderHom ⊤ :=
                Finset.mem_image_of_mem _ (by rw [Finset.top_eq_univ]; exact Finset.mem_univ i)
              simpa only [Finset.mem_compl, Finset.mem_singleton] using hface hmem
            have hj_ne : (SSet.stdSimplex.objEquiv sx).toOrderHom j ≠ k := by
              have hmem : (SSet.stdSimplex.objEquiv sx).toOrderHom j ∈
                  Finset.image (SSet.stdSimplex.objEquiv sx).toOrderHom ⊤ :=
                Finset.mem_image_of_mem _ (by rw [Finset.top_eq_univ]; exact Finset.mem_univ j)
              simpa only [Finset.mem_compl, Finset.mem_singleton] using hface hmem
            dsimp only
            generalize ha : (SSet.stdSimplex.objEquiv sx).toOrderHom i = a at hle hi_ne ⊢
            generalize hb : (SSet.stdSimplex.objEquiv sx).toOrderHom j = b at hle hj_ne ⊢
            change SpanIdx.le (SpanIdx.ofFin3 a) (SpanIdx.ofFin3 b)
            fin_cases k
            · exact absurd rfl hk
            · fin_cases a <;> fin_cases b
              all_goals
                first
                | exact absurd rfl hi_ne
                | exact absurd rfl hj_ne
                | exact Or.inl rfl
                | exact Or.inr rfl
                | exact absurd hle (by decide)
            · fin_cases a <;> fin_cases b
              all_goals
                first
                | exact absurd rfl hi_ne
                | exact absurd rfl hj_ne
                | exact Or.inl rfl
                | exact Or.inr rfl
                | exact absurd hle (by decide))
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun ⟨sx, hsx⟩ ↦
        spanIdx_composableArrows_ext fun i ↦ rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
    refine spanIdx_composableArrows_ext fun i ↦ ?_
    change SpanIdx.ofFin3 (c.obj i).toFin3 = c.obj i
    cases c.obj i <;> rfl
  inv_hom_id := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro s
    obtain ⟨sx, hsx⟩ := s
    apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    change ((SpanIdx.ofFin3 ((SSet.stdSimplex.objEquiv sx).toOrderHom i)).toFin3).val =
      ((SSet.stdSimplex.objEquiv sx).toOrderHom i).val
    generalize ha : (SSet.stdSimplex.objEquiv sx).toOrderHom i = a
    fin_cases a <;> rfl

/-- The vertex inclusion `δ 0 : Δ[0] ⟶ Δ[1]` is Kan anodyne (isomorphic to `Λ[1, 1] ↪ Δ[1]`). -/
private theorem anodyneExtensions_deltaZero :
    SSet.anodyneExtensions (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  let ι0 : (Δ[0] : SSet.{u}) ⟶ Λ[1, 1] := SSet.horn.ι (1 : Fin 2) (0 : Fin 2) (by decide)
  have hcomp : ι0 ≫ (Λ[1, 1] : SSet.Subcomplex (Δ[1] : SSet.{u})).ι =
      SSet.stdSimplex.δ (0 : Fin 2) :=
    SSet.horn.ι_ι (1 : Fin 2) (0 : Fin 2) (by decide)
  have hι0_iso : IsIso ι0 := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    constructor
    · intro a b _
      exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    · intro ⟨y, hy⟩
      refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0), ?_⟩
      apply Subtype.ext
      apply SSet.stdSimplex.objEquiv.injective
      ext i
      rw [SSet.horn_eq_iSup] at hy
      simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hy
      obtain ⟨⟨j, hj⟩, hface⟩ := hy
      have hj0 : j = 0 := by fin_cases j; rfl; exact absurd rfl hj
      subst hj0
      have hne : (SSet.stdSimplex.objEquiv y).toOrderHom i ≠ 0 := by
        have hmem : (SSet.stdSimplex.objEquiv y).toOrderHom i ∈
            Finset.image (SSet.stdSimplex.objEquiv y).toOrderHom ⊤ :=
          Finset.mem_image_of_mem _ (by rw [Finset.top_eq_univ]; exact Finset.mem_univ i)
        simpa only [Finset.mem_compl, Finset.mem_singleton] using hface hmem
      have hval : ((SSet.stdSimplex.objEquiv y).toOrderHom i).val = 1 := by
        have hlt : ((SSet.stdSimplex.objEquiv y).toOrderHom i).val < 2 :=
          ((SSet.stdSimplex.objEquiv y).toOrderHom i).isLt
        have hne' : ((SSet.stdSimplex.objEquiv y).toOrderHom i).val ≠ 0 :=
          fun h ↦ hne (Fin.ext h)
        omega
      change (1 : ℕ) = _
      exact hval.symm
  rw [← hcomp]
  exact MorphismProperty.comp_mem SSet.anodyneExtensions _ _
    (SSet.anodyneExtensions.of_isIso ι0) (SSet.anodyneExtensions.horn_ι (1 : Fin 2))

/-- For any simplicial set `L₀` and any `B` admitting a Kan anodyne vertex `b : Δ[0] ⟶ B`, the
inclusion `simplicialJoinInr L₀ B : B ⟶ L₀ ⋆ B` is right anodyne. -/
theorem isRightAnodyne_simplicialJoinInr_of_anodyne_vertex {L₀ B : SSet.{u}}
    (b : (Δ[0] : SSet.{u}) ⟶ B) (hb : SSet.anodyneExtensions b) :
    IsRightAnodyne (simplicialJoinInr L₀ B) := by
  let E : SSet.{u} := (⊥ : SSet.Subcomplex (Δ[0] : SSet.{u})).toSSet
  have hInit : Limits.IsInitial E := SSet.Subcomplex.isInitialBot
  let f : E ⟶ L₀ := hInit.to L₀
  have hf_mono : Mono f :=
    (NatTrans.mono_iff_mono_app f).2 fun n ↦
      (CategoryTheory.mono_iff_injective _).2 fun a _ _ ↦ False.elim a.property
  have hmap : IsRightAnodyne (joinMapLeft (Y := B) f) :=
    isRightAnodyne_simplicialJoin_map_of_anodyne_vertex f b hb
  have hinr_iso : IsIso (simplicialJoinInr E B) := by
    have hcomp : simplicialJoinInr E B ≫ concreteJoinComparison E B = concreteJoinInr :=
      simplicialJoinInr_concreteJoinComparison
    have hconc_iso : IsIso (concreteJoinInr (L := E) (Y := B)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro n
      rw [isIso_iff_bijective]
      constructor
      · intro x y h
        exact eq_of_heq (CutFamily.Simplex.mk.inj h).2
      · rintro ⟨sh, hsh, d⟩
        cases sh with
        | leftOnly k => exact False.elim d.property
        | rightOnly k =>
          obtain rfl : n.unop.len = k := by
            simp only [Shape.total, Shape.frontCount, Shape.backCount] at hsh; omega
          exact ⟨d, rfl⟩
        | mixed p q => exact False.elim d.1.property
    have : IsIso (simplicialJoinInr E B ≫ concreteJoinComparison E B) := by
      rw [hcomp]; exact hconc_iso
    exact IsIso.of_isIso_comp_right (simplicialJoinInr E B) (concreteJoinComparison E B)
  have hfac : simplicialJoinInr E B ≫ joinMapLeft (Y := B) f = simplicialJoinInr L₀ B :=
    simplicialJoinInr_joinMapLeft f
  rw [← hfac, isRightAnodyne_iff_rightAnodyneExtensions]
  exact LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _
    (llp_of_isIso _ (simplicialJoinInr E B))
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1 hmap)

/-- Constant diagram `ArrowIdx ⥤ Over L₀` with value `𝟙 L₀`. -/
def constArrowDiagram (L₀ : SSet.{u}) : ArrowIdx.{u} ⥤ Over L₀ where
  obj _ := Over.mk (𝟙 L₀)
  map _ := Over.homMk (𝟙 L₀)

/-- `decompositionSSet (constArrowDiagram L₀)` is canonically isomorphic to
`concreteJoin L₀ (nerve ArrowIdx)`. -/
private def constArrowIsoConcreteJoin (L₀ : SSet.{u}) :
    decompositionSSet (constArrowDiagram L₀) ≅ concreteJoin L₀ (nerve ArrowIdx.{u}) where
  hom := CutFamily.Hom.toSSetHom (D := cutFamily (constArrowDiagram L₀))
    (E := joinFamily L₀ (nerve ArrowIdx.{u}))
    { app s := match s with
        | .leftOnly _ => fun x ↦ x
        | .rightOnly _ => fun c ↦ c
        | .mixed _ _ => fun x ↦ (x.lift, x.chain)
      comm {a b} f x := by
        cases a <;> cases b
        all_goals
          first
          | exact Fin.elim0 (f.front 0)
          | exact Fin.elim0 (f.back 0)
          | rfl }
  inv := CutFamily.Hom.toSSetHom (D := joinFamily L₀ (nerve ArrowIdx.{u}))
    (E := cutFamily (constArrowDiagram L₀))
    { app s := match s with
        | .leftOnly _ => fun x ↦ x
        | .rightOnly _ => fun c ↦ c
        | .mixed _ _ => fun x ↦ ⟨x.2, x.1⟩
      comm {a b} f x := by
        cases a <;> cases b
        all_goals
          first
          | exact Fin.elim0 (f.front 0)
          | exact Fin.elim0 (f.back 0)
          | rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨s, hs, d⟩
    cases s <;> rfl
  inv_hom_id := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨s, hs, d⟩
    cases s <;> rfl

/-- `nerveInclusion (constArrowDiagram L₀)` is right anodyne. -/
private theorem isRightAnodyne_nerveInclusion_constArrowDiagram (L₀ : SSet.{u}) :
    IsRightAnodyne (nerveInclusion (constArrowDiagram L₀)) := by
  let jIso : simplicialJoin L₀ (nerve ArrowIdx.{u}) ≅ simplicialJoin L₀ (Δ[1] : SSet.{u}) :=
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
      (Iso.prod (Iso.refl L₀) nerveArrowIso)
  let e : decompositionSSet (constArrowDiagram L₀) ≅ simplicialJoin L₀ (Δ[1] : SSet.{u}) :=
    constArrowIsoConcreteJoin L₀ ≪≫
      (concreteJoinIso L₀ (nerve ArrowIdx.{u})).symm ≪≫ jIso
  have hcomm : nerveInclusion (constArrowDiagram L₀) ≫ e.hom =
      nerveArrowIso.hom ≫ simplicialJoinInr L₀ (Δ[1] : SSet.{u}) := by
    have h1 : nerveInclusion (constArrowDiagram L₀) ≫ (constArrowIsoConcreteJoin L₀).hom =
        concreteJoinInr := rfl
    have h2 : concreteJoinInr ≫ (concreteJoinIso L₀ (nerve ArrowIdx.{u})).inv =
        simplicialJoinInr L₀ (nerve ArrowIdx.{u}) := by
      rw [Iso.comp_inv_eq]
      exact simplicialJoinInr_concreteJoinComparison.symm
    have h3 : simplicialJoinInr L₀ (nerve ArrowIdx.{u}) ≫ jIso.hom =
        nerveArrowIso.hom ≫ simplicialJoinInr L₀ (Δ[1] : SSet.{u}) :=
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 L₀) nerveArrowIso.hom
    dsimp only [e]
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, ← Category.assoc, h1, h2, h3]
  have hR : IsRightAnodyne (simplicialJoinInr L₀ (Δ[1] : SSet.{u})) :=
    isRightAnodyne_simplicialJoinInr_of_anodyne_vertex (SSet.stdSimplex.δ 0)
      anodyneExtensions_deltaZero
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at hR ⊢
  have hcomp : LeanFormalizations.Quasicategories.rightFibrations.llp
      (nerveInclusion (constArrowDiagram L₀) ≫ e.hom) := by
    rw [hcomm]
    exact LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _
      (llp_of_isIso _ nerveArrowIso.hom) hR
  have hinv := LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _ hcomp
    (llp_of_isIso _ e.inv)
  change LeanFormalizations.Quasicategories.rightFibrations.llp _
  simpa [Category.assoc] using hinv

/-- The arrow diagram `L₀ → K'` over `K'` indexed by `ArrowIdx`. -/
def arrowDiagram {L₀ K' : SSet.{u}} (a : L₀ ⟶ K') : ArrowIdx.{u} ⥤ Over K' where
  obj i := match i with
    | .src => Over.mk a
    | .tgt => Over.mk (𝟙 K')
  map {i j} f :=
    match i, j with
    | .src, .src => Over.homMk (𝟙 L₀)
    | .tgt, .tgt => Over.homMk (𝟙 K')
    | .src, .tgt => Over.homMk a
    | .tgt, .src => absurd f.down.down arrowIdx_not_tgt_le_src
  map_id i := by cases i <;> rfl
  map_comp {i j k} f g := by
    cases i <;> cases j <;> cases k
    all_goals
      first
      | exact absurd f.down.down arrowIdx_not_tgt_le_src
      | exact absurd g.down.down arrowIdx_not_tgt_le_src
      | (apply Over.OverMorphism.ext; simp)

private def pointDiagramMap {L₀ K' : SSet.{u}} (a : L₀ ⟶ K') :
    DiagramHom (pointDiagram L₀) (pointDiagram K') where
  base := a
  index := 𝟭 (Discrete PUnit.{u + 1})
  lift _ := a
  lift_hom _ := by simp [pointDiagram]
  lift_naturality _ := by simp [pointDiagram]

private def pointToConstArrow (L₀ : SSet.{u}) :
    DiagramHom (pointDiagram L₀) (constArrowDiagram L₀) where
  base := 𝟙 L₀
  index := Functor.fromPUnit ArrowIdx.tgt
  lift _ := 𝟙 L₀
  lift_hom _ := by simp [pointDiagram, constArrowDiagram]
  lift_naturality _ := by simp [pointDiagram, constArrowDiagram]

private def arrowDiagramFromPoint {L₀ K' : SSet.{u}} (a : L₀ ⟶ K') :
    DiagramHom (pointDiagram K') (arrowDiagram a) where
  base := 𝟙 K'
  index := Functor.fromPUnit ArrowIdx.tgt
  lift _ := 𝟙 K'
  lift_hom _ := by simp [pointDiagram, arrowDiagram]
  lift_naturality _ := by simp [pointDiagram, arrowDiagram]

private def arrowDiagramFromConst {L₀ K' : SSet.{u}} (a : L₀ ⟶ K') :
    DiagramHom (constArrowDiagram L₀) (arrowDiagram a) where
  base := a
  index := 𝟭 ArrowIdx.{u}
  lift i := match i with
    | .src => 𝟙 L₀
    | .tgt => a
  lift_hom i := by cases i <;> simp [constArrowDiagram, arrowDiagram]
  lift_naturality {i j} g := by
    cases i <;> cases j
    all_goals
      first
      | exact absurd g.down.down arrowIdx_not_tgt_le_src
      | simp [constArrowDiagram, arrowDiagram]

/-- The unique constant chain of length `l` in `Discrete PUnit.{u + 1}`. -/
private def punitChain (l : ℕ) : ComposableArrows (Discrete PUnit.{u + 1}) l :=
  (Functor.const (Fin (l + 1))).obj (Discrete.mk PUnit.unit)

private instance mono_pointToConstArrow (L₀ : SSet.{u}) : Mono (pointToConstArrow L₀).map := by
  refine (NatTrans.mono_iff_mono_app _).2 fun n ↦ (CategoryTheory.mono_iff_injective _).2 ?_
  rintro ⟨s₁, hs₁, d₁⟩ ⟨s₂, hs₂, d₂⟩ h
  have hsh : s₁ = s₂ := congrArg CutFamily.Simplex.shape h
  subst hsh
  cases s₁ with
  | leftOnly k =>
    exact congrArg (CutFamily.Simplex.mk _ hs₁) (eq_of_heq (CutFamily.Simplex.mk.inj h).2)
  | rightOnly l =>
    exact congrArg (CutFamily.Simplex.mk _ hs₁) (Functor.punit_ext' _ _)
  | mixed k l =>
    have hd : ((pointToConstArrow L₀).mixed d₁) = ((pointToConstArrow L₀).mixed d₂) :=
      eq_of_heq (CutFamily.Simplex.mk.inj h).2
    obtain ⟨c₁, l₁⟩ := d₁
    obtain ⟨c₂, l₂⟩ := d₂
    have hlift : l₁ = l₂ := by cases hd; rfl
    subst hlift
    exact congrArg (CutFamily.Simplex.mk _ hs₁)
      (congrArg (fun c ↦ MixedData.mk (F := pointDiagram L₀) c l₁) (Functor.punit_ext' _ _))

/-- Pushout decomposition of `decompositionSSet (arrowDiagram a)` into
`decompositionSSet (pointDiagram K') ⨿_{decompositionSSet (pointDiagram L₀)} decompositionSSet (constArrowDiagram L₀)`. -/
private theorem isPushout_arrowDiagram {L₀ K' : SSet.{u}} (a : L₀ ⟶ K') :
    IsPushout (pointDiagramMap a).map (pointToConstArrow L₀).map
      (arrowDiagramFromPoint a).map (arrowDiagramFromConst a).map where
  w := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨s, hs, d⟩
    cases s with
    | leftOnly k => rfl
    | rightOnly l =>
      exact congrArg (CutFamily.Simplex.mk _ hs) (arrowIdx_composableArrows_ext fun _ ↦ rfl)
    | mixed k l =>
      exact congrArg (CutFamily.Simplex.mk (D := cutFamily (arrowDiagram a)) (.mixed k l) hs) <| by
        change MixedData.mk (F := arrowDiagram a) (d.chain ⋙ 𝟭 _ ⋙ Functor.fromPUnit ArrowIdx.tgt)
            (a.app _ d.lift) =
          MixedData.mk (F := arrowDiagram a) (d.chain ⋙ Functor.fromPUnit ArrowIdx.tgt ⋙ 𝟭 _)
            (a.app _ d.lift)
        have hch : d.chain ⋙ 𝟭 _ ⋙ Functor.fromPUnit ArrowIdx.tgt.{u} =
            d.chain ⋙ Functor.fromPUnit ArrowIdx.tgt.{u} ⋙ 𝟭 _ :=
          arrowIdx_composableArrows_ext fun _ ↦ rfl
        cases hch
        rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ fun n ↦
    (PushoutCocone.isColimitMapCoconeEquiv _ _).2 <|
      PushoutCocone.IsColimit.mk _
        (fun s ↦ TypeCat.ofHom fun σ ↦ by
          obtain ⟨sh, hsh, d⟩ := σ
          cases sh with
          | leftOnly k =>
            exact s.inl ⟨.leftOnly k, hsh, d⟩
          | rightOnly l =>
            exact s.inr ⟨.rightOnly l, hsh, d⟩
          | mixed k l =>
            by_cases h0 : d.chain.obj 0 = .src
            · have hlift : L₀ _⦋k⦌ := cast (by rw [h0]; rfl) d.lift
              exact s.inr ⟨.mixed k l, hsh, ⟨d.chain, hlift⟩⟩
            · have htgt : d.chain.obj 0 = .tgt := by
                cases h : d.chain.obj 0
                · exact absurd h h0
                · rfl
              have hlift : K' _⦋k⦌ := cast (by rw [htgt]; rfl) d.lift
              exact s.inl ⟨.mixed k l, hsh, ⟨punitChain l, hlift⟩⟩)
        (fun s ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
          obtain ⟨sh, hsh, d⟩ := w
          cases sh with
          | leftOnly k => rfl
          | rightOnly l =>
            have hcond := ConcreteCategory.congr_hom s.condition
              (⟨.rightOnly l, hsh, d⟩ : (cutFamily (pointDiagram L₀)).Simplex _)
            have heq : (⟨.rightOnly l, hsh, d ⋙ Functor.fromPUnit ArrowIdx.tgt⟩ :
                (cutFamily (constArrowDiagram L₀)).Simplex _) =
                (pointToConstArrow L₀).map.app n ⟨.rightOnly l, hsh, d⟩ := rfl
            have heq2 : (pointDiagramMap a).map.app n ⟨.rightOnly l, hsh, d⟩ =
                ⟨.rightOnly l, hsh, d⟩ :=
              congrArg (CutFamily.Simplex.mk _ hsh) (Functor.punit_ext' _ _)
            exact (congrArg s.inr heq).trans (hcond.symm.trans (congrArg s.inl heq2))
          | mixed k l =>
            trans s.inl ⟨.mixed k l, hsh, ⟨punitChain l, d.lift⟩⟩
            · change (if h0 : ((arrowDiagramFromPoint a).mixed d).chain.obj 0 = .src then
                s.inr ⟨.mixed k l, hsh, ⟨((arrowDiagramFromPoint a).mixed d).chain,
                  cast (by rw [h0]; rfl) (((arrowDiagramFromPoint a).mixed d).lift)⟩⟩
                else s.inl ⟨.mixed k l, hsh, ⟨punitChain l, d.lift⟩⟩) = _
              exact dite_eq_right_iff.2 fun h ↦ by cases h
            · exact congrArg s.inl <| congrArg (fun c ↦ (⟨.mixed k l, hsh, ⟨c, d.lift⟩⟩ :
                (cutFamily (pointDiagram K')).Simplex _)) (Functor.punit_ext' _ _))
        (fun s ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
          obtain ⟨sh, hsh, d⟩ := z
          cases sh with
          | leftOnly k =>
            exact ConcreteCategory.congr_hom s.condition ⟨.leftOnly k, hsh, d⟩
          | rightOnly l => rfl
          | mixed k l =>
            change (if h0' : (d.chain ⋙ 𝟭 ArrowIdx).obj 0 = .src then _ else _) = _
            split_ifs with h0
            · obtain ⟨ch, lf⟩ := d
              have h0' : ch.obj 0 = .src := h0
              refine congrArg s.inr <| congrArg (CutFamily.Simplex.mk (D := cutFamily (constArrowDiagram L₀))
                (.mixed k l) hsh) (mixedData_eq (arrowIdx_composableArrows_ext fun _ ↦ rfl) ?_)
              have hcast : ∀ (o : ArrowIdx.{u}) (ho : o = .src) (x : L₀ _⦋k⦌)
                  (ht : ((arrowDiagram a).obj o).left _⦋k⦌ = L₀ _⦋k⦌),
                  HEq (cast ht (((arrowDiagramFromConst a).lift o).app (op ⦋k⦌) x)) x := by
                rintro _ rfl x _; rfl
              exact hcast (ch.obj 0) h0' lf _
            · have htgt : d.chain.obj 0 = .tgt := by
                cases h : d.chain.obj 0
                · exact absurd h h0
                · rfl
              let u : (cutFamily (pointDiagram L₀)).Simplex n.unop.len :=
                ⟨.mixed k l, hsh, ⟨punitChain l, d.lift⟩⟩
              have hcond := ConcreteCategory.congr_hom s.condition u
              have htype_tgt : ((arrowDiagram a).obj (((arrowDiagramFromConst a).mixed d).chain.obj 0)).left _⦋k⦌ =
                  K' _⦋k⦌ := by
                change ((arrowDiagram a).obj (d.chain.obj 0)).left _⦋k⦌ = K' _⦋k⦌
                rw [htgt]; rfl
              have hu_inl : (pointDiagramMap a).map.app n u =
                  ⟨.mixed k l, hsh, ⟨punitChain l,
                    cast htype_tgt (((arrowDiagramFromConst a).mixed d).lift)⟩⟩ := by
                exact congrArg (CutFamily.Simplex.mk (D := cutFamily (pointDiagram K'))
                  (.mixed k l) hsh) <| by
                  have hc : punitChain l ⋙ 𝟭 (Discrete PUnit.{u + 1}) = punitChain l :=
                    Functor.punit_ext' _ _
                  have hcast : ∀ (o : ArrowIdx.{u}) (ho : o = .tgt) (x : L₀ _⦋k⦌)
                      (ht : ((arrowDiagram a).obj o).left _⦋k⦌ = K' _⦋k⦌),
                      a.app (op ⦋k⦌) x = cast ht (((arrowDiagramFromConst a).lift o).app (op ⦋k⦌) x) := by
                    rintro _ rfl x _; rfl
                  have hl : a.app (op ⦋k⦌) d.lift =
                      cast htype_tgt (((arrowDiagramFromConst a).mixed d).lift) :=
                    hcast (d.chain.obj 0) htgt d.lift htype_tgt
                  change MixedData.mk (F := pointDiagram K')
                      (punitChain l ⋙ 𝟭 (Discrete PUnit.{u + 1})) (a.app (op ⦋k⦌) d.lift) =
                    MixedData.mk (F := pointDiagram K')
                      (punitChain l) (cast htype_tgt (((arrowDiagramFromConst a).mixed d).lift))
                  rw [hc, hl]
              have hu_inr : (pointToConstArrow L₀).map.app n u = ⟨.mixed k l, hsh, d⟩ := by
                obtain ⟨ch, lf⟩ := d
                exact congrArg (CutFamily.Simplex.mk (D := cutFamily (constArrowDiagram L₀))
                  (.mixed k l) hsh) <| by
                  have hc : punitChain l ⋙ Functor.fromPUnit ArrowIdx.tgt = ch :=
                    arrowIdx_composableArrows_ext fun j ↦ (arrowIdx_chain_const_tgt ch htgt j).symm
                  change MixedData.mk (F := constArrowDiagram L₀)
                      (punitChain l ⋙ Functor.fromPUnit ArrowIdx.tgt) lf =
                    MixedData.mk (F := constArrowDiagram L₀) ch lf
                  rw [hc]
              exact (congrArg s.inl hu_inl.symm).trans (hcond.trans (congrArg s.inr hu_inr)))
        (fun s m hml hmr ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
          obtain ⟨sh, hsh, d⟩ := σ
          cases sh with
          | leftOnly k =>
            exact ConcreteCategory.congr_hom hml ⟨.leftOnly k, hsh, d⟩
          | rightOnly l =>
            exact ConcreteCategory.congr_hom hmr ⟨.rightOnly l, hsh, d⟩
          | mixed k l =>
            change m ⟨.mixed k l, hsh, d⟩ =
              (if h0' : d.chain.obj 0 = .src then _ else _)
            split_ifs with h0
            · let z : (cutFamily (constArrowDiagram L₀)).Simplex n.unop.len :=
                ⟨.mixed k l, hsh, ⟨d.chain, cast (by rw [h0]; rfl) d.lift⟩⟩
              have hz : (arrowDiagramFromConst a).map.app n z = ⟨.mixed k l, hsh, d⟩ := by
                obtain ⟨ch, lf⟩ := d
                dsimp only [z] at h0 ⊢
                refine congrArg (CutFamily.Simplex.mk (D := cutFamily (arrowDiagram a))
                  (.mixed k l) hsh) (mixedData_eq (arrowIdx_composableArrows_ext fun _ ↦ rfl) ?_)
                have hcast : ∀ (o : ArrowIdx.{u}) (ho : o = .src)
                    (x : ((arrowDiagram a).obj o).left _⦋k⦌)
                    (ht : ((arrowDiagram a).obj o).left _⦋k⦌ = L₀ _⦋k⦌),
                    HEq (((arrowDiagramFromConst a).lift o).app (op ⦋k⦌) (cast ht x)) x := by
                  rintro _ rfl x _; rfl
                exact hcast (ch.obj 0) h0 lf _
              rw [← hz]
              exact ConcreteCategory.congr_hom hmr z
            · have htgt : d.chain.obj 0 = .tgt := by
                cases h : d.chain.obj 0
                · exact absurd h h0
                · rfl
              let w : (cutFamily (pointDiagram K')).Simplex n.unop.len :=
                ⟨.mixed k l, hsh, ⟨punitChain l, cast (by rw [htgt]; rfl) d.lift⟩⟩
              have hw : (arrowDiagramFromPoint a).map.app n w = ⟨.mixed k l, hsh, d⟩ := by
                obtain ⟨ch, lf⟩ := d
                dsimp only [w] at htgt ⊢
                refine congrArg (CutFamily.Simplex.mk (D := cutFamily (arrowDiagram a))
                  (.mixed k l) hsh) (mixedData_eq
                    (arrowIdx_composableArrows_ext fun j ↦ (arrowIdx_chain_const_tgt ch htgt j).symm) ?_)
                have hcast : ∀ (o : ArrowIdx.{u}) (ho : o = .tgt)
                    (x : ((arrowDiagram a).obj o).left _⦋k⦌)
                    (ht : ((arrowDiagram a).obj o).left _⦋k⦌ = K' _⦋k⦌),
                    HEq (cast ht x) x := by
                  rintro _ rfl x _; rfl
                exact hcast (ch.obj 0) htgt lf _
              rw [← hw]
              exact ConcreteCategory.congr_hom hml w)⟩

/-- `nerveInclusion (pointDiagram K)` is right anodyne (it is `simplicialJoinInr K Δ[0]` up to
isomorphism). -/
private theorem isRightAnodyne_nerveInclusion_pointDiagram (K : SSet.{u}) :
    IsRightAnodyne (nerveInclusion (pointDiagram K)) := by
  let e : (Δ[0] : SSet.{u}) ≅ nerve (Discrete PUnit.{u + 1}) :=
    { hom := { app := fun n ↦ TypeCat.ofHom fun _ ↦ punitChain n.unop.len
               naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
                 Functor.punit_ext' _ _ }
      inv := { app := fun n ↦ TypeCat.ofHom fun _ ↦
                 SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0)
               naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
                 SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _) }
      hom_inv_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro s
        exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
      inv_hom_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
        exact Functor.punit_ext' _ _ }
  have hcomp : e.hom ≫ nerveInclusion (pointDiagram K) =
      simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ coneComparison K := by
    rw [simplicialJoinInr_coneComparison]
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro s
    have hshape : ((conePoint K).app n s).shape = .rightOnly n.unop.len := by
      have h1 := conePoint_shape (K := K) (SSet.yonedaEquiv.symm s)
      have h2 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm s ≫ conePoint K) = (conePoint K).app n s := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rwa [h2] at h1
    exact pointDiagram_eq_of_rightOnly _ _ rfl hshape
  have hcone : IsRightAnodyne (simplicialJoinInr K (Δ[0] : SSet.{u})) :=
    isRightAnodyne_simplicialRightConePoint K
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at hcone ⊢
  have h1 := LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _ hcone
    (llp_of_isIso _ (coneComparison K))
  rw [← hcomp] at h1
  have : IsIso e.inv := Iso.isIso_inv e
  have h2 := LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _
    (llp_of_isIso _ e.inv) h1
  change LeanFormalizations.Quasicategories.rightFibrations.llp _
  simpa [Category.assoc] using h2

/-- Helper: functorial action of `nerve` on a functor between small categories in universe `u`. -/
private abbrev nerveMap {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) :
    nerve C ⟶ nerve D :=
  nerveFunctor.map (Cat.Hom.ofFunctor (C := Cat.of C) (D := Cat.of D) F)

/-- For every morphism `a : L₀ ⟶ K'`, `nerveInclusion (arrowDiagram a)` is right cofinal (and
right anodyne). -/
private theorem isRightCofinal_nerveInclusion_arrowDiagram {L₀ K' : SSet.{u}} (a : L₀ ⟶ K') :
    LeanFormalizations.Quasicategories.IsRightCofinal (nerveInclusion (arrowDiagram a)) := by
  let iN : nerve (Discrete PUnit.{u + 1}) ⟶ nerve ArrowIdx.{u} :=
    nerveMap (Functor.fromPUnit ArrowIdx.tgt)
  have hiN_mono : Mono iN := by
    refine (NatTrans.mono_iff_mono_app _).2 fun n ↦ (CategoryTheory.mono_iff_injective _).2 ?_
    intro c₁ c₂ _
    exact Functor.punit_ext' _ _
  have hN_po : IsPushout (𝟙 (nerve (Discrete PUnit.{u + 1}))) iN iN (𝟙 (nerve ArrowIdx.{u})) :=
    IsPushout.of_horiz_isIso ⟨by simp⟩
  have hA : LeanFormalizations.Quasicategories.IsRightCofinal (nerveInclusion (pointDiagram L₀)) :=
    (isCofinal_iff_isRightCofinal _).1
      (isCofinal_of_isRightAnodyne (isRightAnodyne_nerveInclusion_pointDiagram L₀))
  have hB : LeanFormalizations.Quasicategories.IsRightCofinal (nerveInclusion (constArrowDiagram L₀)) :=
    (isCofinal_iff_isRightCofinal _).1
      (isCofinal_of_isRightAnodyne (isRightAnodyne_nerveInclusion_constArrowDiagram L₀))
  have hT : LeanFormalizations.Quasicategories.IsRightCofinal (nerveInclusion (pointDiagram K')) :=
    (isCofinal_iff_isRightCofinal _).1
      (isCofinal_of_isRightAnodyne (isRightAnodyne_nerveInclusion_pointDiagram K'))
  refine isRightCofinal_of_isPushout (isPushout_arrowDiagram a) hN_po
    (nerveInclusion (arrowDiagram a)) ?_ ?_ ?_ ?_ hA hB hT
  · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
    exact congrArg (CutFamily.Simplex.mk (D := cutFamily (pointDiagram K'))
      (.rightOnly n.unop.len) (Nat.zero_add _)) (Functor.punit_ext' _ _)
  · rfl
  · rfl
  · rfl

/-- Given a pushout square `h : IsPushout u a b j` (`K = K' ⨿_{L₀} L`), the walking-span
decomposition functor `SpanIdx ⥤ Over K` sending `mid ↦ L₀`, `left ↦ K'`, `right ↦ L`. -/
def spanDiagram {L₀ K' L K : SSet.{u}} {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K}
    (h : IsPushout u a b j) : SpanIdx.{u} ⥤ Over K where
  obj i := match i with
    | .mid => Over.mk (a ≫ j)
    | .left => Over.mk j
    | .right => Over.mk b
  map {i₁ i₂} f :=
    match i₁, i₂ with
    | .mid, .mid => Over.homMk (𝟙 L₀)
    | .left, .left => Over.homMk (𝟙 K')
    | .right, .right => Over.homMk (𝟙 L)
    | .mid, .left => Over.homMk a
    | .mid, .right => Over.homMk u h.w
    | .left, .mid => absurd f.down.down (by rintro (he | he) <;> cases he)
    | .right, .mid => absurd f.down.down (by rintro (he | he) <;> cases he)
    | .left, .right => absurd f.down.down (by rintro (he | he) <;> cases he)
    | .right, .left => absurd f.down.down (by rintro (he | he) <;> cases he)
  map_id i := by cases i <;> rfl
  map_comp {i₁ i₂ i₃} f g := by
    have hf := f.down.down
    have hg := g.down.down
    cases i₁ <;> cases i₂ <;> cases i₃ <;>
      rcases hf with h₁ | h₁ <;> cases h₁ <;>
      rcases hg with h₂ | h₂ <;> cases h₂ <;>
      (apply Over.OverMorphism.ext; simp)

private def pointToArrowSrc {L₀ X : SSet.{u}} (f : L₀ ⟶ X) :
    DiagramHom (pointDiagram L₀) (arrowDiagram f) where
  base := f
  index := Functor.fromPUnit ArrowIdx.src
  lift _ := 𝟙 L₀
  lift_hom _ := by simp [pointDiagram, arrowDiagram]
  lift_naturality _ := by simp [pointDiagram, arrowDiagram]

private def spanFromLeft {L₀ K' L K : SSet.{u}} {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K}
    {j : K' ⟶ K} (h : IsPushout u a b j) :
    DiagramHom (arrowDiagram a) (spanDiagram h) where
  base := j
  index := spanLeftEmb
  lift i := match i with
    | .src => 𝟙 L₀
    | .tgt => 𝟙 K'
  lift_hom i := by cases i <;> simp [arrowDiagram, spanDiagram, spanLeftEmb, Monotone.functor]
  lift_naturality {i₁ i₂} g := by
    cases i₁ <;> cases i₂
    all_goals
      first
      | exact absurd g.down.down arrowIdx_not_tgt_le_src
      | simp [arrowDiagram, spanDiagram, spanLeftEmb, Monotone.functor]

private def spanFromRight {L₀ K' L K : SSet.{u}} {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K}
    {j : K' ⟶ K} (h : IsPushout u a b j) :
    DiagramHom (arrowDiagram u) (spanDiagram h) where
  base := b
  index := spanRightEmb
  lift i := match i with
    | .src => 𝟙 L₀
    | .tgt => 𝟙 L
  lift_hom i := by
    cases i
    · simp [arrowDiagram, spanDiagram, spanRightEmb, Monotone.functor, h.w]
    · simp [arrowDiagram, spanDiagram, spanRightEmb, Monotone.functor]
  lift_naturality {i₁ i₂} g := by
    cases i₁ <;> cases i₂
    all_goals
      first
      | exact absurd g.down.down arrowIdx_not_tgt_le_src
      | simp [arrowDiagram, spanDiagram, spanRightEmb, Monotone.functor]

private instance mono_pointToArrowSrc {L₀ L : SSet.{u}} (u : L₀ ⟶ L) [Mono u] :
    Mono (pointToArrowSrc u).map := by
  refine (NatTrans.mono_iff_mono_app _).2 fun n ↦ (CategoryTheory.mono_iff_injective _).2 ?_
  rintro ⟨s₁, hs₁, d₁⟩ ⟨s₂, hs₂, d₂⟩ h
  have hsh : s₁ = s₂ := congrArg CutFamily.Simplex.shape h
  subst hsh
  cases s₁ with
  | leftOnly k =>
    have hu : u.app (op ⦋k⦌) d₁ = u.app (op ⦋k⦌) d₂ := eq_of_heq (CutFamily.Simplex.mk.inj h).2
    have hinj : Function.Injective (u.app (op ⦋k⦌)) := (CategoryTheory.mono_iff_injective _).1 inferInstance
    exact congrArg (CutFamily.Simplex.mk _ hs₁) (hinj hu)
  | rightOnly l =>
    exact congrArg (CutFamily.Simplex.mk _ hs₁) (Functor.punit_ext' _ _)
  | mixed k l =>
    have hd : ((pointToArrowSrc u).mixed d₁) = ((pointToArrowSrc u).mixed d₂) :=
      eq_of_heq (CutFamily.Simplex.mk.inj h).2
    obtain ⟨c₁, l₁⟩ := d₁
    obtain ⟨c₂, l₂⟩ := d₂
    have hlift : l₁ = l₂ := by cases hd; rfl
    subst hlift
    exact congrArg (CutFamily.Simplex.mk _ hs₁)
      (congrArg (fun c ↦ MixedData.mk (F := pointDiagram L₀) c l₁) (Functor.punit_ext' _ _))

/-- Pushout decomposition of `decompositionSSet (spanDiagram h)` into
`decompositionSSet (arrowDiagram a) ⨿_{decompositionSSet (pointDiagram L₀)} decompositionSSet (arrowDiagram u)`. -/
private theorem isPushout_spanDiagram {L₀ K' L K : SSet.{u}} {u : L₀ ⟶ L} {a : L₀ ⟶ K'}
    {b : L ⟶ K} {j : K' ⟶ K} (h : IsPushout u a b j) :
    IsPushout (pointToArrowSrc a).map (pointToArrowSrc u).map
      (spanFromLeft h).map (spanFromRight h).map where
  w := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨s, hs, d⟩
    cases s with
    | leftOnly k =>
      exact congrArg (CutFamily.Simplex.mk _ hs)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h.w.symm (op ⦋k⦌)) d)
    | rightOnly l =>
      exact congrArg (CutFamily.Simplex.mk _ hs) (spanIdx_composableArrows_ext fun _ ↦ rfl)
    | mixed k l =>
      exact congrArg (CutFamily.Simplex.mk (D := cutFamily (spanDiagram h)) (.mixed k l) hs) <| by
        have hch : d.chain ⋙ Functor.fromPUnit ArrowIdx.src.{u} ⋙ spanLeftEmb.{u} =
            d.chain ⋙ Functor.fromPUnit ArrowIdx.src.{u} ⋙ spanRightEmb.{u} :=
          spanIdx_composableArrows_ext fun _ ↦ rfl
        change MixedData.mk (F := spanDiagram h) (d.chain ⋙ Functor.fromPUnit ArrowIdx.src ⋙ spanLeftEmb) d.lift =
          MixedData.mk (F := spanDiagram h) (d.chain ⋙ Functor.fromPUnit ArrowIdx.src ⋙ spanRightEmb) d.lift
        cases hch
        rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ fun n ↦
    (PushoutCocone.isColimitMapCoconeEquiv _ _).2 <|
      PushoutCocone.IsColimit.mk _
        (fun s ↦ TypeCat.ofHom fun σ ↦ by
          obtain ⟨sh, hsh, d⟩ := σ
          cases sh with
          | leftOnly k =>
            have hpo_k : IsPushout (a.app (op ⦋k⦌)) (u.app (op ⦋k⦌))
                (j.app (op ⦋k⦌)) (b.app (op ⦋k⦌)) :=
              (h.flip).map ((evaluation _ _).obj (op ⦋k⦌))
            let coc : PushoutCocone (a.app (op ⦋k⦌)) (u.app (op ⦋k⦌)) :=
              PushoutCocone.mk
                (TypeCat.ofHom fun x ↦ s.inl ⟨.leftOnly k, hsh, x⟩)
                (TypeCat.ofHom fun y ↦ s.inr ⟨.leftOnly k, hsh, y⟩)
                (ConcreteCategory.hom_ext _ _ fun z ↦
                  ConcreteCategory.congr_hom s.condition ⟨.leftOnly k, hsh, z⟩)
            exact hpo_k.isColimit.desc coc d
          | rightOnly l =>
            by_cases hL : ∀ i, d.obj i ≠ .right
            · exact s.inl ⟨.rightOnly l, hsh, spanChainToLeft d hL⟩
            · have hR : ∀ i, d.obj i ≠ .left := by
                rcases spanIdx_chain_in_left_or_right d with h1 | h2
                · exact absurd h1 hL
                · exact h2
              exact s.inr ⟨.rightOnly l, hsh, spanChainToRight d hR⟩
          | mixed k l =>
            by_cases hL : ∀ i, d.chain.obj i ≠ .right
            · have htype : ((spanDiagram h).obj (d.chain.obj 0)).left _⦋k⦌ =
                  ((arrowDiagram a).obj ((spanChainToLeft d.chain hL).obj 0)).left _⦋k⦌ := by
                have h0 := hL 0
                dsimp only [spanChainToLeft, Monotone.functor]
                cases hc0 : d.chain.obj 0
                · rfl
                · rfl
                · exact absurd hc0 h0
              exact s.inl ⟨.mixed k l, hsh, ⟨spanChainToLeft d.chain hL, cast htype d.lift⟩⟩
            · have hR : ∀ i, d.chain.obj i ≠ .left := by
                rcases spanIdx_chain_in_left_or_right d.chain with h1 | h2
                · exact absurd h1 hL
                · exact h2
              have htype : ((spanDiagram h).obj (d.chain.obj 0)).left _⦋k⦌ =
                  ((arrowDiagram u).obj ((spanChainToRight d.chain hR).obj 0)).left _⦋k⦌ := by
                have h0 := hR 0
                dsimp only [spanChainToRight, Monotone.functor]
                cases hc0 : d.chain.obj 0
                · rfl
                · exact absurd hc0 h0
                · rfl
              exact s.inr ⟨.mixed k l, hsh, ⟨spanChainToRight d.chain hR, cast htype d.lift⟩⟩)
        (fun s ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
          obtain ⟨sh, hsh, d⟩ := w
          cases sh with
          | leftOnly k =>
            have hpo_k : IsPushout (a.app (op ⦋k⦌)) (u.app (op ⦋k⦌))
                (j.app (op ⦋k⦌)) (b.app (op ⦋k⦌)) :=
              (h.flip).map ((evaluation _ _).obj (op ⦋k⦌))
            let coc : PushoutCocone (a.app (op ⦋k⦌)) (u.app (op ⦋k⦌)) :=
              PushoutCocone.mk
                (TypeCat.ofHom fun x ↦ s.inl ⟨.leftOnly k, hsh, x⟩)
                (TypeCat.ofHom fun y ↦ s.inr ⟨.leftOnly k, hsh, y⟩)
                (ConcreteCategory.hom_ext _ _ fun z ↦
                  ConcreteCategory.congr_hom s.condition ⟨.leftOnly k, hsh, z⟩)
            exact ConcreteCategory.congr_hom (hpo_k.isColimit.fac coc WalkingSpan.left) d
          | rightOnly l =>
            have hL : ∀ i, (d ⋙ spanLeftEmb.{u}).obj i ≠ .right := spanLeftEmb_obj_ne_right d
            change (if hL' : ∀ i, (d ⋙ spanLeftEmb.{u}).obj i ≠ .right then _ else _) = _
            split_ifs
            exact congrArg s.inl <| congrArg (CutFamily.Simplex.mk _ hsh)
              (spanChainToLeft_comp_leftEmb d hL)
          | mixed k l =>
            have hL : ∀ i, (d.chain ⋙ spanLeftEmb.{u}).obj i ≠ .right :=
              spanLeftEmb_obj_ne_right d.chain
            change (if hL' : ∀ i, (d.chain ⋙ spanLeftEmb.{u}).obj i ≠ .right then _ else _) = _
            split_ifs
            obtain ⟨ch, lf⟩ := d
            refine congrArg s.inl <| congrArg (CutFamily.Simplex.mk (D := cutFamily (arrowDiagram a))
              (.mixed k l) hsh) (mixedData_eq (spanChainToLeft_comp_leftEmb ch hL) ?_)
            have hcast : ∀ (o : ArrowIdx.{u}) (x : ((arrowDiagram a).obj o).left _⦋k⦌)
                (o' : ArrowIdx.{u}) (ho : o' = o)
                (ht : ((spanDiagram h).obj (spanLeftEmb.obj o)).left _⦋k⦌ =
                  ((arrowDiagram a).obj o').left _⦋k⦌),
                HEq (cast ht (((spanFromLeft h).lift o).app (op ⦋k⦌) x)) x := by
              rintro _ x o rfl _; cases o <;> rfl
            exact hcast (ch.obj 0) lf _ (congrArg (fun c ↦ c.obj 0) (spanChainToLeft_comp_leftEmb ch hL)) _)
        (fun s ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
          obtain ⟨sh, hsh, d⟩ := z
          cases sh with
          | leftOnly k =>
            have hpo_k : IsPushout (a.app (op ⦋k⦌)) (u.app (op ⦋k⦌))
                (j.app (op ⦋k⦌)) (b.app (op ⦋k⦌)) :=
              (h.flip).map ((evaluation _ _).obj (op ⦋k⦌))
            let coc : PushoutCocone (a.app (op ⦋k⦌)) (u.app (op ⦋k⦌)) :=
              PushoutCocone.mk
                (TypeCat.ofHom fun x ↦ s.inl ⟨.leftOnly k, hsh, x⟩)
                (TypeCat.ofHom fun y ↦ s.inr ⟨.leftOnly k, hsh, y⟩)
                (ConcreteCategory.hom_ext _ _ fun z ↦
                  ConcreteCategory.congr_hom s.condition ⟨.leftOnly k, hsh, z⟩)
            exact ConcreteCategory.congr_hom (hpo_k.isColimit.fac coc WalkingSpan.right) d
          | rightOnly l =>
            change (if hL : ∀ i, (d ⋙ spanRightEmb.{u}).obj i ≠ .right then _ else _) = _
            split_ifs with hL
            · have hall : ∀ i, d.obj i = .src := spanRightEmb_obj_eq_src_of_ne_right d hL
              let v : (cutFamily (pointDiagram L₀)).Simplex n.unop.len :=
                ⟨.rightOnly l, hsh, punitChain l⟩
              have hcond := ConcreteCategory.congr_hom s.condition v
              have hv_inl : (pointToArrowSrc a).map.app n v =
                  ⟨.rightOnly l, hsh, spanChainToLeft (d ⋙ spanRightEmb.{u}) hL⟩ :=
                congrArg (CutFamily.Simplex.mk _ hsh) <|
                  (arrowIdx_composableArrows_ext fun i ↦ (hall i).symm).trans
                    (spanChainToLeft_comp_rightEmb_of_src d hL).symm
              have hv_inr : (pointToArrowSrc u).map.app n v = ⟨.rightOnly l, hsh, d⟩ :=
                congrArg (CutFamily.Simplex.mk _ hsh) <|
                  arrowIdx_composableArrows_ext fun i ↦ (hall i).symm
              exact (congrArg s.inl hv_inl.symm).trans (hcond.trans (congrArg s.inr hv_inr))
            · exact congrArg s.inr <| congrArg (CutFamily.Simplex.mk _ hsh)
                (spanChainToRight_comp_rightEmb d _)
          | mixed k l =>
            change (if hL : ∀ i, (d.chain ⋙ spanRightEmb.{u}).obj i ≠ .right then _ else _) = _
            split_ifs with hL
            · have hall : ∀ i, d.chain.obj i = .src :=
                spanRightEmb_obj_eq_src_of_ne_right d.chain hL
              have h0 : d.chain.obj 0 = .src := hall 0
              let lf0 : L₀ _⦋k⦌ := cast (by rw [h0]; rfl) d.lift
              let v : (cutFamily (pointDiagram L₀)).Simplex n.unop.len :=
                ⟨.mixed k l, hsh, ⟨punitChain l, lf0⟩⟩
              have hcond := ConcreteCategory.congr_hom s.condition v
              have htype_inl : ((spanDiagram h).obj (((spanFromRight h).mixed d).chain.obj 0)).left _⦋k⦌ =
                  ((arrowDiagram a).obj ((spanChainToLeft (d.chain ⋙ spanRightEmb.{u}) hL).obj 0)).left _⦋k⦌ := by
                have h1 : (spanChainToLeft (d.chain ⋙ spanRightEmb.{u}) hL).obj 0 = .src := by
                  rw [spanChainToLeft_comp_rightEmb_of_src d.chain hL]; exact h0
                change ((spanDiagram h).obj (spanRightEmb.obj (d.chain.obj 0))).left _⦋k⦌ = _
                rw [h0, h1]; rfl
              have hv_inl : (pointToArrowSrc a).map.app n v =
                  ⟨.mixed k l, hsh, ⟨spanChainToLeft (d.chain ⋙ spanRightEmb.{u}) hL,
                    cast htype_inl (((spanFromRight h).mixed d).lift)⟩⟩ := by
                obtain ⟨ch, lf⟩ := d
                dsimp only [v, lf0] at h0 hall hL ⊢
                have hch : punitChain l ⋙ Functor.fromPUnit ArrowIdx.src =
                    spanChainToLeft (ch ⋙ spanRightEmb.{u}) hL :=
                  (arrowIdx_composableArrows_ext fun i ↦ (hall i).symm).trans
                    (spanChainToLeft_comp_rightEmb_of_src ch hL).symm
                exact congrArg (CutFamily.Simplex.mk (D := cutFamily (arrowDiagram a))
                  (.mixed k l) hsh) (mixedData_eq hch <| by
                  have hcast : ∀ (o : ArrowIdx.{u}) (ho : o = .src)
                      (x : ((arrowDiagram u).obj o).left _⦋k⦌)
                      (ht1 : ((arrowDiagram u).obj o).left _⦋k⦌ = L₀ _⦋k⦌)
                      (o' : ArrowIdx.{u}) (ho' : o' = .src)
                      (ht2 : ((spanDiagram h).obj (spanRightEmb.obj o)).left _⦋k⦌ =
                        ((arrowDiagram a).obj o').left _⦋k⦌),
                      HEq (cast ht1 x) (cast ht2 (((spanFromRight h).lift o).app (op ⦋k⦌) x)) := by
                    rintro _ rfl x _ _ rfl _; rfl
                  have h1 : (spanChainToLeft (ch ⋙ spanRightEmb.{u}) hL).obj 0 = .src := by
                    rw [spanChainToLeft_comp_rightEmb_of_src ch hL]; exact h0
                  exact hcast (ch.obj 0) h0 lf _ _ h1 _)
              have hv_inr : (pointToArrowSrc u).map.app n v = ⟨.mixed k l, hsh, d⟩ := by
                obtain ⟨ch, lf⟩ := d
                dsimp only [v, lf0] at h0 hall ⊢
                have hch : punitChain l ⋙ Functor.fromPUnit ArrowIdx.src = ch :=
                  arrowIdx_composableArrows_ext fun i ↦ (hall i).symm
                exact congrArg (CutFamily.Simplex.mk (D := cutFamily (arrowDiagram u))
                  (.mixed k l) hsh) <| by
                  change MixedData.mk (F := arrowDiagram u)
                      (punitChain l ⋙ Functor.fromPUnit ArrowIdx.src)
                      (cast _ lf) = MixedData.mk (F := arrowDiagram u) ch lf
                  cases hch
                  rfl
              exact (congrArg s.inl hv_inl.symm).trans (hcond.trans (congrArg s.inr hv_inr))
            · obtain ⟨ch, lf⟩ := d
              refine congrArg s.inr <| congrArg (CutFamily.Simplex.mk (D := cutFamily (arrowDiagram u))
                (.mixed k l) hsh) (mixedData_eq
                  (spanChainToRight_comp_rightEmb ch (spanRightEmb_obj_ne_left ch)) ?_)
              have hcast : ∀ (o : ArrowIdx.{u}) (x : ((arrowDiagram u).obj o).left _⦋k⦌)
                  (o' : ArrowIdx.{u}) (ho : o' = o)
                  (ht : ((spanDiagram h).obj (spanRightEmb.obj o)).left _⦋k⦌ =
                    ((arrowDiagram u).obj o').left _⦋k⦌),
                  HEq (cast ht (((spanFromRight h).lift o).app (op ⦋k⦌) x)) x := by
                rintro _ x o rfl _; cases o <;> rfl
              exact hcast (ch.obj 0) lf _
                (congrArg (fun c ↦ c.obj 0)
                  (spanChainToRight_comp_rightEmb ch (spanRightEmb_obj_ne_left ch))) _)
        (fun s m hml hmr ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
          obtain ⟨sh, hsh, d⟩ := σ
          cases sh with
          | leftOnly k =>
            have hpo_k : IsPushout (a.app (op ⦋k⦌)) (u.app (op ⦋k⦌))
                (j.app (op ⦋k⦌)) (b.app (op ⦋k⦌)) :=
              (h.flip).map ((evaluation _ _).obj (op ⦋k⦌))
            let coc : PushoutCocone (a.app (op ⦋k⦌)) (u.app (op ⦋k⦌)) :=
              PushoutCocone.mk
                (TypeCat.ofHom fun x ↦ s.inl ⟨.leftOnly k, hsh, x⟩)
                (TypeCat.ofHom fun y ↦ s.inr ⟨.leftOnly k, hsh, y⟩)
                (ConcreteCategory.hom_ext _ _ fun z ↦
                  ConcreteCategory.congr_hom s.condition ⟨.leftOnly k, hsh, z⟩)
            let m' : K _⦋k⦌ ⟶ s.pt := TypeCat.ofHom fun x ↦ m ⟨.leftOnly k, hsh, x⟩
            have hm' : m' = hpo_k.isColimit.desc coc :=
              hpo_k.isColimit.uniq coc m' fun t ↦ by
                cases t with
                | none =>
                  apply ConcreteCategory.hom_ext; intro z
                  exact ConcreteCategory.congr_hom hml ⟨.leftOnly k, hsh, a.app (op ⦋k⦌) z⟩
                | some t =>
                  cases t with
                  | left =>
                    apply ConcreteCategory.hom_ext; intro x
                    exact ConcreteCategory.congr_hom hml ⟨.leftOnly k, hsh, x⟩
                  | right =>
                    apply ConcreteCategory.hom_ext; intro y
                    exact ConcreteCategory.congr_hom hmr ⟨.leftOnly k, hsh, y⟩
            exact ConcreteCategory.congr_hom hm' d
          | rightOnly l =>
            change m ⟨.rightOnly l, hsh, d⟩ = (if hL : ∀ i, d.obj i ≠ .right then _ else _)
            split_ifs with hL
            · have hw : (spanFromLeft h).map.app n ⟨.rightOnly l, hsh, spanChainToLeft d hL⟩ =
                  ⟨.rightOnly l, hsh, d⟩ :=
                congrArg (CutFamily.Simplex.mk _ hsh) (spanChainToLeft_comp d hL)
              exact (congrArg m hw.symm).trans (ConcreteCategory.congr_hom hml _)
            · have hR : ∀ i, d.obj i ≠ .left := by
                rcases spanIdx_chain_in_left_or_right d with h1 | h2
                · exact absurd h1 hL
                · exact h2
              have hz : (spanFromRight h).map.app n ⟨.rightOnly l, hsh, spanChainToRight d hR⟩ =
                  ⟨.rightOnly l, hsh, d⟩ :=
                congrArg (CutFamily.Simplex.mk _ hsh) (spanChainToRight_comp d hR)
              exact (congrArg m hz.symm).trans (ConcreteCategory.congr_hom hmr _)
          | mixed k l =>
            change m ⟨.mixed k l, hsh, d⟩ = (if hL : ∀ i, d.chain.obj i ≠ .right then _ else _)
            split_ifs with hL
            · have htype : ((spanDiagram h).obj (d.chain.obj 0)).left _⦋k⦌ =
                  ((arrowDiagram a).obj ((spanChainToLeft d.chain hL).obj 0)).left _⦋k⦌ := by
                have h0 := hL 0
                dsimp only [spanChainToLeft, Monotone.functor]
                cases hc0 : d.chain.obj 0
                · rfl
                · rfl
                · exact absurd hc0 h0
              have hw : (spanFromLeft h).map.app n
                  ⟨.mixed k l, hsh, ⟨spanChainToLeft d.chain hL, cast htype d.lift⟩⟩ =
                  ⟨.mixed k l, hsh, d⟩ := by
                obtain ⟨ch, lf⟩ := d
                refine congrArg (CutFamily.Simplex.mk (D := cutFamily (spanDiagram h))
                  (.mixed k l) hsh) (mixedData_eq (spanChainToLeft_comp ch hL) ?_)
                have hcast : ∀ (o : ArrowIdx.{u}) (s0 : SpanIdx.{u}) (hs0 : spanLeftEmb.obj o = s0)
                    (x : ((spanDiagram h).obj s0).left _⦋k⦌)
                    (ht : ((spanDiagram h).obj s0).left _⦋k⦌ = ((arrowDiagram a).obj o).left _⦋k⦌),
                    HEq (((spanFromLeft h).lift o).app (op ⦋k⦌) (cast ht x)) x := by
                  rintro o _ rfl x _; cases o <;> rfl
                exact hcast ((spanChainToLeft ch hL).obj 0) (ch.obj 0)
                  (congrArg (fun c ↦ c.obj 0) (spanChainToLeft_comp ch hL)) lf htype
              exact (congrArg m hw.symm).trans (ConcreteCategory.congr_hom hml _)
            · have hR : ∀ i, d.chain.obj i ≠ .left := by
                rcases spanIdx_chain_in_left_or_right d.chain with h1 | h2
                · exact absurd h1 hL
                · exact h2
              have htype : ((spanDiagram h).obj (d.chain.obj 0)).left _⦋k⦌ =
                  ((arrowDiagram u).obj ((spanChainToRight d.chain hR).obj 0)).left _⦋k⦌ := by
                have h0 := hR 0
                dsimp only [spanChainToRight, Monotone.functor]
                cases hc0 : d.chain.obj 0
                · rfl
                · exact absurd hc0 h0
                · rfl
              have hz : (spanFromRight h).map.app n
                  ⟨.mixed k l, hsh, ⟨spanChainToRight d.chain hR, cast htype d.lift⟩⟩ =
                  ⟨.mixed k l, hsh, d⟩ := by
                obtain ⟨ch, lf⟩ := d
                refine congrArg (CutFamily.Simplex.mk (D := cutFamily (spanDiagram h))
                  (.mixed k l) hsh) (mixedData_eq (spanChainToRight_comp ch hR) ?_)
                have hcast : ∀ (o : ArrowIdx.{u}) (s0 : SpanIdx.{u}) (hs0 : spanRightEmb.obj o = s0)
                    (x : ((spanDiagram h).obj s0).left _⦋k⦌)
                    (ht : ((spanDiagram h).obj s0).left _⦋k⦌ = ((arrowDiagram u).obj o).left _⦋k⦌),
                    HEq (((spanFromRight h).lift o).app (op ⦋k⦌) (cast ht x)) x := by
                  rintro o _ rfl x _; cases o <;> rfl
                exact hcast ((spanChainToRight ch hR).obj 0) (ch.obj 0)
                  (congrArg (fun c ↦ c.obj 0) (spanChainToRight_comp ch hR)) lf htype
              exact (congrArg m hz.symm).trans (ConcreteCategory.congr_hom hmr _))⟩

/-- The pushout square for `nerve SpanIdx` as `nerve ArrowIdx ⨿_{nerve PUnit} nerve ArrowIdx`. -/
private theorem isPushout_nerveSpan :
    IsPushout (nerveMap (Functor.fromPUnit ArrowIdx.src.{u}))
      (nerveMap (Functor.fromPUnit ArrowIdx.src.{u}))
      (nerveMap spanLeftEmb.{u})
      (nerveMap spanRightEmb.{u}) where
  w := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
    exact spanIdx_composableArrows_ext fun _ ↦ rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ fun n ↦
    (PushoutCocone.isColimitMapCoconeEquiv _ _).2 <|
      PushoutCocone.IsColimit.mk _
        (fun s ↦ TypeCat.ofHom fun c ↦ by
          by_cases hL : ∀ i, c.obj i ≠ .right
          · exact s.inl (spanChainToLeft c hL)
          · have hR : ∀ i, c.obj i ≠ .left := by
              rcases spanIdx_chain_in_left_or_right c with h1 | h2
              · exact absurd h1 hL
              · exact h2
            exact s.inr (spanChainToRight c hR))
        (fun s ↦ ConcreteCategory.hom_ext _ _ fun c ↦ by
          have hL : ∀ i, (c ⋙ spanLeftEmb.{u}).obj i ≠ .right := spanLeftEmb_obj_ne_right c
          change (if hL' : ∀ i, (c ⋙ spanLeftEmb.{u}).obj i ≠ .right then _ else _) = _
          split_ifs
          exact congrArg s.inl (spanChainToLeft_comp_leftEmb c hL))
        (fun s ↦ ConcreteCategory.hom_ext _ _ fun c ↦ by
          change (if hL : ∀ i, (c ⋙ spanRightEmb.{u}).obj i ≠ .right then _ else _) = _
          split_ifs with hL
          · have hall : ∀ i, c.obj i = .src := spanRightEmb_obj_eq_src_of_ne_right c hL
            let v : (nerve (Discrete PUnit.{u + 1})).obj n := punitChain.{u} n.unop.len
            have hcond := ConcreteCategory.congr_hom s.condition v
            have hv1 : (nerveMap (Functor.fromPUnit ArrowIdx.src.{u})).app n v =
                spanChainToLeft (c ⋙ spanRightEmb.{u}) hL :=
              (arrowIdx_composableArrows_ext fun i ↦ (hall i).symm).trans
                (spanChainToLeft_comp_rightEmb_of_src c hL).symm
            have hv2 : (nerveMap (Functor.fromPUnit ArrowIdx.src.{u})).app n v = c :=
              arrowIdx_composableArrows_ext fun i ↦ (hall i).symm
            exact (congrArg s.inl hv1.symm).trans (hcond.trans (congrArg s.inr hv2))
          · exact congrArg s.inr (spanChainToRight_comp_rightEmb c _))
        (fun s m hml hmr ↦ ConcreteCategory.hom_ext _ _ fun c ↦ by
          change m c = (if hL : ∀ i, c.obj i ≠ .right then _ else _)
          split_ifs with hL
          · have hw : (nerveMap spanLeftEmb.{u}).app n (spanChainToLeft c hL) = c :=
              spanChainToLeft_comp c hL
            exact (congrArg m hw.symm).trans (ConcreteCategory.congr_hom hml _)
          · have hR : ∀ i, c.obj i ≠ .left := by
              rcases spanIdx_chain_in_left_or_right c with h1 | h2
              · exact absurd h1 hL
              · exact h2
            have hz : (nerveMap spanRightEmb.{u}).app n (spanChainToRight c hR) = c :=
              spanChainToRight_comp c hR
            exact (congrArg m hz.symm).trans (ConcreteCategory.congr_hom hmr _))⟩

/-- Given a pushout `K = K' ⨿_{L₀} L` with `[Mono u]`, the inclusion
`nerveInclusion (spanDiagram h) : nerve SpanIdx ⟶ decompositionSSet (spanDiagram h)` is
right cofinal (hence cofinal and right anodyne). -/
theorem isRightAnodyne_nerveInclusion_spanDiagram {L₀ K' L K : SSet.{u}}
    {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K} (h : IsPushout u a b j) [Mono u] :
    IsRightAnodyne (nerveInclusion (spanDiagram h)) := by
  have : Mono (nerveMap (Functor.fromPUnit ArrowIdx.src.{u})) := by
    refine (NatTrans.mono_iff_mono_app _).2 fun n ↦ (CategoryTheory.mono_iff_injective _).2 ?_
    intro c₁ c₂ _
    exact Functor.punit_ext' _ _
  have hA : LeanFormalizations.Quasicategories.IsRightCofinal (nerveInclusion (pointDiagram L₀)) :=
    (isCofinal_iff_isRightCofinal _).1
      (isCofinal_of_isRightAnodyne (isRightAnodyne_nerveInclusion_pointDiagram L₀))
  have hB : LeanFormalizations.Quasicategories.IsRightCofinal (nerveInclusion (arrowDiagram u)) :=
    isRightCofinal_nerveInclusion_arrowDiagram u
  have hT : LeanFormalizations.Quasicategories.IsRightCofinal (nerveInclusion (arrowDiagram a)) :=
    isRightCofinal_nerveInclusion_arrowDiagram a
  have hRC : LeanFormalizations.Quasicategories.IsRightCofinal (nerveInclusion (spanDiagram h)) :=
    isRightCofinal_of_isPushout (isPushout_spanDiagram h) isPushout_nerveSpan.{u}
      (nerveInclusion (spanDiagram h)) rfl rfl rfl rfl hA hB hT
  exact (isCofinal_iff_isRightAnodyne_of_mono (nerveInclusion (spanDiagram h))).1
    ((isCofinal_iff_isRightCofinal _).2 hRC)

/-- Cofinality of `nerveInclusion (spanDiagram h)` for a pushout along a monomorphism. -/
theorem isCofinal_nerveInclusion_spanDiagram {L₀ K' L K : SSet.{u}}
    {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K} (h : IsPushout u a b j) [Mono u] :
    IsCofinal (nerveInclusion (spanDiagram h)) :=
  isCofinal_of_isRightAnodyne (isRightAnodyne_nerveInclusion_spanDiagram h)

/-- The canonical right anodyne inclusion `Λ[2, 0] ⟶ decompositionSSet (spanDiagram h)`. -/
def spanHornInclusion {L₀ K' L K : SSet.{u}} {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K}
    (h : IsPushout u a b j) : (Λ[2, 0] : SSet.{u}) ⟶ decompositionSSet (spanDiagram h) :=
  nerveSpanIsoHorn20.inv ≫ nerveInclusion (spanDiagram h)

theorem isRightAnodyne_spanHornInclusion {L₀ K' L K : SSet.{u}}
    {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K} (h : IsPushout u a b j) [Mono u] :
    IsRightAnodyne (spanHornInclusion h) := by
  have h1 := isRightAnodyne_nerveInclusion_spanDiagram h
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at h1 ⊢
  exact LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _
    (llp_of_isIso _ nerveSpanIsoHorn20.inv) h1

/-! ### Section 3: HTT Proposition 4.4.2.2 and Remark 4.4.2.3 -/

/-- Assemble three cones on `L₀`, `K'`, `L` into the family required by `DiagramDecomposition`. -/
def spanCones {L₀ K' L K C : SSet.{u}} {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K}
    (h : IsPushout u a b j)
    (qMid : simplicialRightCone L₀ ⟶ C) (qLeft : simplicialRightCone K' ⟶ C)
    (qRight : simplicialRightCone L ⟶ C) (i : SpanIdx.{u}) :
    simplicialRightCone ((spanDiagram h).obj i).left ⟶ C :=
  match i with
  | .mid => qMid
  | .left => qLeft
  | .right => qRight

/-- **HTT Remark 4.4.2.3** (contractibility of the induced colimit comparison space): given
`a : L₀ ⟶ K'`, a diagram `p : K' ⟶ C` in an ∞-category `C`, a colimit diagram `qMid` of `a ≫ p`,
and any cone `qLeft` over `p`, the vertex `qMid` is homotopy-initial in `C_{(a ≫ p)/}`, so the
coherent mapping space from `qMid` to the restricted cone `(a ⋆ Δ[0]) ≫ qLeft` in `C_{(a ≫ p)/}`
is contractible (terminal in the simplicial homotopy category `H`). -/
theorem isTerminal_inducedColimitComparisonSpace {L₀ K' C : SSet.{u}} [C.Quasicategory]
    (a : L₀ ⟶ K') (p : K' ⟶ C)
    (qMid : simplicialRightCone L₀ ⟶ C) (hqMid : simplicialRightConeDiagram.app L₀ ≫ qMid = a ≫ p)
    (hcMid : IsColimitDiagram qMid)
    (qLeft : simplicialRightCone K' ⟶ C) (hqLeft : simplicialRightConeDiagram.app K' ≫ qLeft = p) :
    let cMid : (simplicialUndercategory (a ≫ p)) _⦋0⦌ :=
      (simplicialUndercategoryVertexEquiv (a ≫ p)).symm ⟨qMid, hqMid⟩
    let cLeft : (simplicialUndercategory p) _⦋0⦌ :=
      (simplicialUndercategoryVertexEquiv p).symm ⟨qLeft, hqLeft⟩
    let cLeftRest : (simplicialUndercategory (a ≫ p)) _⦋0⦌ :=
      (simplicialUndercategoryChange (r := a ≫ p) p a (𝟙 C) (by simp)).app (op ⦋0⦌) cLeft
    Nonempty (Limits.IsTerminal
      (toSimplicialGeometricHomotopyCategory.obj
        (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHom
          coherentRealization coherentRealizationObjectsIso cMid cLeftRest))) := by
  intro cMid cLeft cLeftRest
  have : (simplicialUndercategory (a ≫ p)).Quasicategory :=
    quasicategory_simplicialUndercategory (a ≫ p)
  have hInit : IsInfinityColimit (a ≫ p) cMid := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    dsimp only [cMid]
    rw [Equiv.apply_symm_apply]
    exact hcMid
  have hHInit : SimplicialMap.IsHInitial cMid :=
    (isInfinityColimit_iff_isHInitial (a ≫ p) cMid).1 hInit
  exact (SimplicialMap.isHInitial_iff toSimplicialGeometricHomotopyCategory cMid).1 hHInit cLeftRest

/-- **HTT Proposition 4.4.2.2 & Remark 4.4.2.3** (extension and trivial Kan fibrations):
given a pushout `K = K' ⨿_{L₀} L` with `[Mono u]`, a diagram `p : K ⟶ C` in an ∞-category `C`,
and colimit diagrams `qMid`, `qLeft`, `qRight` for `p|_{L₀}`, `p|_{K'}`, `p|_L`, there exists an
extension `q : decompositionSSet (spanDiagram h) ⟶ C` restricting to `p`, `qMid`, `qLeft`, `qRight`.
Moreover, for every such `q`, BOTH undercategory restrictions `C_{q/} ⟶ C_{p/}` and
`C_{q/} ⟶ C_{(spanHornInclusion h ≫ q)/}` are trivial Kan fibrations. -/
theorem exists_spanDecomposition_extension_and_trivialKanFibrations
    {L₀ K' L K C : SSet.{u}} [C.Quasicategory]
    {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K} (h : IsPushout u a b j) [Mono u]
    (p : K ⟶ C)
    (qMid : simplicialRightCone L₀ ⟶ C)
    (hqMid : simplicialRightConeDiagram.app L₀ ≫ qMid = (a ≫ j) ≫ p)
    (hcMid : IsColimitDiagram qMid)
    (qLeft : simplicialRightCone K' ⟶ C)
    (hqLeft : simplicialRightConeDiagram.app K' ≫ qLeft = j ≫ p)
    (hcLeft : IsColimitDiagram qLeft)
    (qRight : simplicialRightCone L ⟶ C)
    (hqRight : simplicialRightConeDiagram.app L ≫ qRight = b ≫ p)
    (hcRight : IsColimitDiagram qRight) :
    (∃ q : decompositionSSet (spanDiagram h) ⟶ C,
      prefixInclusion (spanDiagram h) ≫ q = p ∧
      coneMap (spanDiagram h) .mid ≫ q = qMid ∧
      coneMap (spanDiagram h) .left ≫ q = qLeft ∧
      coneMap (spanDiagram h) .right ≫ q = qRight) ∧
    ∀ (q : decompositionSSet (spanDiagram h) ⟶ C)
      (hp : prefixInclusion (spanDiagram h) ≫ q = p),
      coneMap (spanDiagram h) .mid ≫ q = qMid →
      coneMap (spanDiagram h) .left ≫ q = qLeft →
      coneMap (spanDiagram h) .right ≫ q = qRight →
      trivialKanFibrations (simplicialUndercategoryChange (r := p) q
        (prefixInclusion (spanDiagram h)) (𝟙 C) (by rw [Category.comp_id, hp])) ∧
      trivialKanFibrations (simplicialUndercategoryChange (r := spanHornInclusion h ≫ q) q
        (spanHornInclusion h) (𝟙 C) (by simp)) := by
  let qI := spanCones h qMid qLeft qRight
  have hqI : ∀ i, simplicialRightConeDiagram.app ((spanDiagram h).obj i).left ≫ qI i =
      ((spanDiagram h).obj i).hom ≫ p := fun i ↦ by
    cases i
    · exact hqMid
    · exact hqLeft
    · exact hqRight
  have hcI : ∀ i, IsColimitDiagram (qI i) := fun i ↦ by
    cases i
    · exact hcMid
    · exact hcLeft
    · exact hcRight
  obtain ⟨⟨q₀, hqp₀, hqc₀⟩, htriv⟩ :=
    extension_and_trivialKanFibrations (spanDiagram h) p qI hqI hcI
  refine ⟨⟨q₀, hqp₀, hqc₀ .mid, hqc₀ .left, hqc₀ .right⟩, fun q hp hm hl hr ↦ ⟨?_, ?_⟩⟩
  · refine htriv q hp fun i ↦ ?_
    cases i
    · exact hm
    · exact hl
    · exact hr
  · exact trivialKanFibrations_simplicialUndercategoryRestrict (spanHornInclusion h)
      (isRightAnodyne_spanHornInclusion h) q

/-- **HTT Proposition 4.4.2.2** (identification of colimits of `p` with pushouts of the induced
span `X ← Y → Z`): for any extension `q : decompositionSSet (spanDiagram h) ⟶ C` as above and any
cocone `c` under `q`, its restriction to `p` is a colimit of `p` if and only if its restriction to
the induced span `spanHornInclusion h ≫ q : Λ[2, 0] ⟶ C` is a pushout in `C`. -/
theorem isInfinityColimit_iff_isPushout_of_spanDecomposition
    {L₀ K' L K C : SSet.{u}} [C.Quasicategory]
    {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K} (h : IsPushout u a b j) [Mono u]
    (p : K ⟶ C) (q : decompositionSSet (spanDiagram h) ⟶ C)
    (hp : prefixInclusion (spanDiagram h) ≫ q = p)
    (hcMid : IsColimitDiagram (coneMap (spanDiagram h) .mid ≫ q))
    (hcLeft : IsColimitDiagram (coneMap (spanDiagram h) .left ≫ q))
    (hcRight : IsColimitDiagram (coneMap (spanDiagram h) .right ≫ q))
    (c : (simplicialUndercategory q) _⦋0⦌) :
    IsInfinityColimit p
      ((simplicialUndercategoryChange (r := p) q (prefixInclusion (spanDiagram h)) (𝟙 C)
        (by rw [Category.comp_id, hp])).app (op ⦋0⦌) c) ↔
    IsInfinityColimit (spanHornInclusion h ≫ q)
      ((simplicialUndercategoryChange (r := spanHornInclusion h ≫ q) q (spanHornInclusion h) (𝟙 C)
        (by simp)).app (op ⦋0⦌) c) := by
  have htrivP : trivialKanFibrations (simplicialUndercategoryChange (r := p) q
      (prefixInclusion (spanDiagram h)) (𝟙 C) (by rw [Category.comp_id, hp])) :=
    trivialKanFibrations_decompositionRestrict (spanDiagram h) p q hp fun i ↦ by
      cases i
      · exact hcMid
      · exact hcLeft
      · exact hcRight
  have htrivS : trivialKanFibrations (simplicialUndercategoryChange (r := spanHornInclusion h ≫ q)
      q (spanHornInclusion h) (𝟙 C) (by simp)) :=
    trivialKanFibrations_simplicialUndercategoryRestrict (spanHornInclusion h)
      (isRightAnodyne_spanHornInclusion h) q
  exact (isInitial_iff_of_trivialKanFibrations htrivP c).symm.trans
    (isInitial_iff_of_trivialKanFibrations htrivS c)

/-- **HTT Proposition 4.4.2.2** (existence): if `K = K' ⨿_{L₀} L` with `[Mono u]`, `p|_{L₀}`,
`p|_{K'}`, `p|_L` admit colimits in `C`, and `C` admits pushouts (colimits indexed by `Λ[2, 0]`),
then `p : K ⟶ C` admits a colimit. -/
theorem exists_isColimitDiagram_of_isPushout
    {L₀ K' L K C : SSet.{u}} [C.Quasicategory]
    {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K} (h : IsPushout u a b j) [Mono u]
    (p : K ⟶ C)
    (hMid : ∃ qMid : simplicialRightCone L₀ ⟶ C,
      simplicialRightConeDiagram.app L₀ ≫ qMid = (a ≫ j) ≫ p ∧ IsColimitDiagram qMid)
    (hLeft : ∃ qLeft : simplicialRightCone K' ⟶ C,
      simplicialRightConeDiagram.app K' ≫ qLeft = j ≫ p ∧ IsColimitDiagram qLeft)
    (hRight : ∃ qRight : simplicialRightCone L ⟶ C,
      simplicialRightConeDiagram.app L ≫ qRight = b ≫ p ∧ IsColimitDiagram qRight)
    (hPush : ∀ s : (Λ[2, 0] : SSet.{u}) ⟶ C,
      ∃ sBar : simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C,
        simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ sBar = s ∧
        IsColimitDiagram sBar) :
    ∃ pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ pBar = p ∧ IsColimitDiagram pBar := by
  obtain ⟨qMid, hqMid, hcMid⟩ := hMid
  obtain ⟨qLeft, hqLeft, hcLeft⟩ := hLeft
  obtain ⟨qRight, hqRight, hcRight⟩ := hRight
  obtain ⟨⟨q, hp, hm, hl, hr⟩, htriv⟩ :=
    exists_spanDecomposition_extension_and_trivialKanFibrations h p qMid hqMid hcMid
      qLeft hqLeft hcLeft qRight hqRight hcRight
  obtain ⟨htrivP, htrivS⟩ := htriv q hp hm hl hr
  obtain ⟨sBar, hsBar, hcsBar⟩ := hPush (spanHornInclusion h ≫ q)
  have hExS : ∃ c : (simplicialUndercategory (spanHornInclusion h ≫ q)) _⦋0⦌,
      IsInitial (simplicialUndercategory (spanHornInclusion h ≫ q)) c := by
    refine ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨sBar, hsBar⟩, ?_⟩
    change IsInfinityColimit _ _
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hcsBar
  have hExQ : ∃ c : (simplicialUndercategory q) _⦋0⦌, IsInitial (simplicialUndercategory q) c :=
    (exists_isInitial_iff_of_trivialKanFibrations htrivS).2 hExS
  obtain ⟨cP, hcP⟩ := (exists_isInitial_iff_of_trivialKanFibrations htrivP).1 hExQ
  exact ⟨(simplicialUndercategoryVertexEquiv p cP).val,
    (simplicialUndercategoryVertexEquiv p cP).property,
    (isInfinityColimit_iff_isColimitDiagram p cP).1 hcP⟩

/-- **HTT Proposition 4.4.2.2** (functorial preservation): if `K = K' ⨿_{L₀} L` with `[Mono u]`,
`p|_{L₀}`, `p|_{K'}`, `p|_L` admit colimits in `C` that are preserved by `f : C ⟶ C'`, and `f`
preserves pushouts, then `f` preserves every colimit diagram of `p : K ⟶ C`. -/
theorem isColimitDiagram_postcomp_of_isPushout
    {L₀ K' L K C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    (f : C ⟶ C')
    {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K} (h : IsPushout u a b j) [Mono u]
    (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (hpBar : IsColimitDiagram pBar)
    (hMid : ∃ qMid : simplicialRightCone L₀ ⟶ C,
      simplicialRightConeDiagram.app L₀ ≫ qMid = (a ≫ j) ≫ (simplicialJoinInl K Δ[0] ≫ pBar) ∧
      IsColimitDiagram qMid ∧ IsColimitDiagram (qMid ≫ f))
    (hLeft : ∃ qLeft : simplicialRightCone K' ⟶ C,
      simplicialRightConeDiagram.app K' ≫ qLeft = j ≫ (simplicialJoinInl K Δ[0] ≫ pBar) ∧
      IsColimitDiagram qLeft ∧ IsColimitDiagram (qLeft ≫ f))
    (hRight : ∃ qRight : simplicialRightCone L ⟶ C,
      simplicialRightConeDiagram.app L ≫ qRight = b ≫ (simplicialJoinInl K Δ[0] ≫ pBar) ∧
      IsColimitDiagram qRight ∧ IsColimitDiagram (qRight ≫ f))
    (hPresPush : ∀ sBar : simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C,
      IsColimitDiagram sBar → IsColimitDiagram (sBar ≫ f)) :
    IsColimitDiagram (pBar ≫ f) := by
  let p : K ⟶ C := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ pBar
  obtain ⟨qMid, hqMid, hcMid, hcMid'⟩ := hMid
  obtain ⟨qLeft, hqLeft, hcLeft, hcLeft'⟩ := hLeft
  obtain ⟨qRight, hqRight, hcRight, hcRight'⟩ := hRight
  obtain ⟨⟨q, hp, hm, hl, hr⟩, htriv⟩ :=
    exists_spanDecomposition_extension_and_trivialKanFibrations h p qMid hqMid hcMid
      qLeft hqLeft hcLeft qRight hqRight hcRight
  obtain ⟨htrivP, htrivS⟩ := htriv q hp hm hl hr
  -- Lift `cP` across the trivial Kan fibration `C_{q/} ⟶ C_{p/}` to `cQ : C_{q/}_0`.
  obtain ⟨sec, hsec⟩ := exists_section_of_trivialKanFibrations htrivP
  let cP : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨pBar, rfl⟩
  let cQ : (simplicialUndercategory q) _⦋0⦌ := sec.app (op ⦋0⦌) cP
  let restP := simplicialUndercategoryChange (r := p) q (prefixInclusion (spanDiagram h)) (𝟙 C)
    (by rw [Category.comp_id, hp])
  let restS := simplicialUndercategoryChange (r := spanHornInclusion h ≫ q) q
    (spanHornInclusion h) (𝟙 C) (by simp)
  have hrestP_cQ : restP.app (op ⦋0⦌) cQ = cP :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hsec (op ⦋0⦌)) cP
  have hcQ : IsInitial (simplicialUndercategory q) cQ :=
    (isInitial_iff_of_trivialKanFibrations htrivP cQ).2 (hrestP_cQ.symm ▸ hpBar)
  have hcS : IsInfinityColimit (spanHornInclusion h ≫ q) (restS.app (op ⦋0⦌) cQ) :=
    (isInitial_iff_of_trivialKanFibrations htrivS cQ).1 hcQ
  -- Now postcompose `q` and `cQ` with `f : C ⟶ C'`.
  let q' : decompositionSSet (spanDiagram h) ⟶ C' := q ≫ f
  have hp' : prefixInclusion (spanDiagram h) ≫ q' = p ≫ f := by
    dsimp only [q']; rw [← Category.assoc, hp]
  have hm' : coneMap (spanDiagram h) .mid ≫ q' = qMid ≫ f := by
    dsimp only [q']
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hm)
  have hl' : coneMap (spanDiagram h) .left ≫ q' = qLeft ≫ f := by
    dsimp only [q']
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hl)
  have hr' : coneMap (spanDiagram h) .right ≫ q' = qRight ≫ f := by
    dsimp only [q']
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hr)
  have htrivP' : trivialKanFibrations (simplicialUndercategoryChange (r := p ≫ f) q'
      (prefixInclusion (spanDiagram h)) (𝟙 C') (by rw [Category.comp_id, hp'])) :=
    trivialKanFibrations_decompositionRestrict (spanDiagram h) (p ≫ f) q' hp' fun i ↦ by
      cases i
      · exact hm'.symm ▸ hcMid'
      · exact hl'.symm ▸ hcLeft'
      · exact hr'.symm ▸ hcRight'
  have htrivS' : trivialKanFibrations (simplicialUndercategoryChange (r := spanHornInclusion h ≫ q')
      q' (spanHornInclusion h) (𝟙 C') (by simp)) :=
    trivialKanFibrations_simplicialUndercategoryRestrict (spanHornInclusion h)
      (isRightAnodyne_spanHornInclusion h) q'
  let cQ' : (simplicialUndercategory q') _⦋0⦌ :=
    (simplicialUndercategoryChange (r := q') q (𝟙 _) f (by simp [q'])).app (op ⦋0⦌) cQ
  let restP' := simplicialUndercategoryChange (r := p ≫ f) q' (prefixInclusion (spanDiagram h))
    (𝟙 C') (by rw [Category.comp_id, hp'])
  let restS' := simplicialUndercategoryChange (r := spanHornInclusion h ≫ q') q'
    (spanHornInclusion h) (𝟙 C') (by simp)
  -- The image of `cQ'` in `C'_{(span ≫ f)/}` is `sBar ≫ f`, which is a colimit since `f` preserves pushouts.
  have hvalS' : (simplicialUndercategoryVertexEquiv (spanHornInclusion h ≫ q')
      (restS'.app (op ⦋0⦌) cQ')).val =
      (simplicialUndercategoryVertexEquiv (spanHornInclusion h ≫ q) (restS.app (op ⦋0⦌) cQ)).val ≫
        f := by
    dsimp only [restS', cQ', restS]
    rw [simplicialUndercategoryVertexEquiv_change, simplicialUndercategoryVertexEquiv_change,
      simplicialUndercategoryVertexEquiv_change, joinMapLeft_id, Category.id_comp,
      Category.comp_id, Category.comp_id, Category.assoc]
  have hcS' : IsInfinityColimit (spanHornInclusion h ≫ q') (restS'.app (op ⦋0⦌) cQ') := by
    rw [isInfinityColimit_iff_isColimitDiagram, hvalS']
    exact hPresPush _ ((isInfinityColimit_iff_isColimitDiagram _ _).1 hcS)
  have hcQ' : IsInitial (simplicialUndercategory q') cQ' :=
    (isInitial_iff_of_trivialKanFibrations htrivS' cQ').2 hcS'
  have hcP' : IsInfinityColimit (p ≫ f) (restP'.app (op ⦋0⦌) cQ') :=
    (isInitial_iff_of_trivialKanFibrations htrivP' cQ').1 hcQ'
  have hvalP' : (simplicialUndercategoryVertexEquiv (p ≫ f) (restP'.app (op ⦋0⦌) cQ')).val =
      pBar ≫ f := by
    have hvalP : (simplicialUndercategoryVertexEquiv p (restP.app (op ⦋0⦌) cQ)).val = pBar := by
      rw [hrestP_cQ]
      dsimp only [cP]
      rw [Equiv.apply_symm_apply]
    dsimp only [restP', cQ']
    rw [simplicialUndercategoryVertexEquiv_change, simplicialUndercategoryVertexEquiv_change,
      joinMapLeft_id, Category.id_comp, Category.comp_id]
    have h1 := simplicialUndercategoryVertexEquiv_change (p := q) (r := p)
      (prefixInclusion (spanDiagram h)) (𝟙 C) (by rw [Category.comp_id, hp]) cQ
    have h1' : joinMapLeft (Y := (Δ[0] : SSet.{u})) (prefixInclusion (spanDiagram h)) ≫
        (simplicialUndercategoryVertexEquiv q cQ).val = pBar := by
      have h2 := hvalP.symm.trans h1
      simpa only [Category.comp_id] using h2.symm
    change joinMapLeft (Y := (Δ[0] : SSet.{u})) (prefixInclusion (spanDiagram h)) ≫
      (simplicialUndercategoryVertexEquiv q cQ).val ≫ f = pBar ≫ f
    rw [← Category.assoc, h1']
  rw [← hvalP']
  exact (isInfinityColimit_iff_isColimitDiagram (p ≫ f) (restP'.app (op ⦋0⦌) cQ')).1 hcP'

/-! ### 4. Single-cell pushouts and HTT Corollary 4.4.2.4 -/

private def isInitial_of_hasDimensionLT_zero {K : SSet.{u}} [K.HasDimensionLT 0] :
    Limits.IsInitial K := by
  have hempty : ∀ n, IsEmpty (K.obj n) := fun ⟨n⟩ ↦ by
    induction n using SimplexCategory.rec with | _ n
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨m, _, _, y, _⟩ := K.exists_nonDegenerate x
    have := K.dim_lt_of_nonDegenerate y 0
    omega
  exact Limits.IsInitial.ofUniqueHom
    (fun Y ↦
      { app := fun n ↦ TypeCat.ofHom fun x ↦ (hempty n).elim x
        naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (hempty _).elim x })
    (fun Y f ↦ SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (hempty n).elim x)

private instance hasDimensionLT_skeleton (K : SSet.{u}) (d : ℕ) :
    SSet.HasDimensionLT (K.skeleton d) d where
  degenerate_eq_top n hn := by
    ext ⟨x, hx⟩
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true, SSet.mem_degenerate_iff_notMem_nonDegenerate]
    intro hnd
    rw [SSet.Subcomplex.mem_nonDegenerate_iff] at hnd
    have hlt : n < d := (K.mem_skeleton_obj_iff_of_nonDegenerate ⟨x, hnd⟩ d).1 hx
    omega

private theorem subcomplex_le_skeleton_of_hasDimensionLT {K : SSet.{u}} (A : K.Subcomplex)
    (d : ℕ) [SSet.HasDimensionLT A d] : A ≤ K.skeleton d := by
  rw [SSet.Subcomplex.le_iff_contains_nonDegenerate]
  intro n x hx
  have hndA : (⟨x.1, hx⟩ : A _⦋n⦌) ∈ (A : SSet.{u}).nonDegenerate n := by
    rw [SSet.Subcomplex.mem_nonDegenerate_iff]
    exact x.2
  exact K.mem_skeleton x.1 ((A : SSet.{u}).dim_lt_of_nonDegenerate ⟨⟨x.1, hx⟩, hndA⟩ d)

/-- A simplicial set of dimension less than `d` is equal to its `d`-skeleton. -/
theorem skeleton_eq_top_of_hasDimensionLT (K : SSet.{u}) (d : ℕ) [K.HasDimensionLT d] :
    K.skeleton d = ⊤ := by
  rw [SSet.Subcomplex.eq_top_iff_of_hasDimensionLT (K.skeleton d) d]
  intro i hi x _
  exact K.mem_skeleton x hi

private theorem notMem_skeleton_sup_biSup_ofSimplex {K : SSet.{u}} {d : ℕ}
    (S : Finset (K.nonDegenerate d)) {x : K.nonDegenerate d} (hx : x ∉ S) :
    x.1 ∉ (K.skeleton d ⊔ ⨆ y ∈ S, SSet.Subcomplex.ofSimplex y.1).obj (op ⦋d⦌) := by
  intro hmem
  simp only [Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union, Set.mem_iUnion,
    exists_prop] at hmem
  rcases hmem with hsk | ⟨y, hyS, hy⟩
  · have hlt : d < d := (K.mem_skeleton_obj_iff_of_nonDegenerate x d).1 hsk
    omega
  · rw [SSet.Subcomplex.mem_ofSimplex_obj_iff] at hy
    obtain ⟨f, hf⟩ := hy
    have hmono : Mono f := K.mono_of_nonDegenerate x f y hf
    have hinj : Function.Injective f.toOrderHom := SimplexCategory.mono_iff_injective.1 hmono
    have hepi : Epi f :=
      SimplexCategory.epi_iff_surjective.2 (Finite.injective_iff_surjective.1 hinj)
    have hxy : x = y := K.unique_nonDegenerate_simplex x.1 (𝟙 ⦋d⦌) x (by simp) f y hf.symm
    exact hx (hxy ▸ hyS)

/-- Attaching a single nondegenerate `d`-simplex `x` to a subcomplex `A` containing `K.skeleton d`
yields a pushout square `A ⨿_{∂Δ[d]} Δ[d] ≅ A ⊔ ofSimplex x`. -/
private theorem isPushout_attachSingleSimplex {K : SSet.{u}} {d : ℕ} {A : K.Subcomplex}
    (hsk : K.skeleton d ≤ A) (x : K.nonDegenerate d) (hx : x.1 ∉ A.obj (op ⦋d⦌)) :
    ∃ (g : (∂Δ[d] : SSet.{u}) ⟶ A)
      (b : (Δ[d] : SSet.{u}) ⟶ (A ⊔ SSet.Subcomplex.ofSimplex x.1 : K.Subcomplex)),
      IsPushout (SSet.boundary d).ι g b (SSet.Subcomplex.homOfLE le_sup_left) := by
  let fx : (Δ[d] : SSet.{u}) ⟶ K := SSet.yonedaEquiv.symm x.1
  let B : K.Subcomplex := A ⊔ SSet.Subcomplex.ofSimplex x.1
  have hrange_g : SSet.Subcomplex.range ((SSet.boundary d).ι ≫ fx) ≤ A :=
    (subcomplex_le_skeleton_of_hasDimensionLT _ d).trans hsk
  have hrange_b : SSet.Subcomplex.range fx ≤ B := by
    intro n y hy
    rcases hy with ⟨s, rfl⟩
    refine Or.inr ?_
    rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
    refine ⟨SSet.stdSimplex.objEquiv s, ?_⟩
    simpa [fx] using
      (SSet.yonedaEquiv_symm_app_objEquiv_symm x.1 (SSet.stdSimplex.objEquiv s)).symm
  let g : (∂Δ[d] : SSet.{u}) ⟶ A := SSet.Subcomplex.lift ((SSet.boundary d).ι ≫ fx) hrange_g
  let b : (Δ[d] : SSet.{u}) ⟶ B := SSet.Subcomplex.lift fx hrange_b
  let j : (A : SSet.{u}) ⟶ B := SSet.Subcomplex.homOfLE le_sup_left
  have hw : g ≫ j = (SSet.boundary d).ι ≫ b := by
    apply (cancel_mono B.ι).1
    simp [g, b, j]
  have hpb : IsPullback g (SSet.boundary d).ι j b :=
    { w := hw
      isLimit' := ⟨evaluationJointlyReflectsLimits _ fun ⟨n⟩ ↦ by
        induction n using SimplexCategory.rec with | _ n
        refine (isLimitMapConePullbackConeEquiv _ _).2 (IsPullback.isLimit ?_)
        dsimp
        rw [Types.isPullback_iff]
        refine ⟨congrArg (fun f ↦ f.app (op ⦋n⦌)) hw,
          fun s₁ s₂ ⟨_, h⟩ ↦
            injective_of_mono (((SSet.boundary d).ι : (∂Δ[d] : SSet.{u}) ⟶ Δ[d]).app (op ⦋n⦌)) h,
          fun ⟨y, hyA⟩ s h ↦ ?_⟩
        rw [Subtype.ext_iff] at h
        change y = fx.app (op ⦋n⦌) s at h
        have hs : s ∈ (SSet.boundary d).obj (op ⦋n⦌) := by
          by_contra hs
          have hepi : Epi (SSet.stdSimplex.objEquiv s) := by
            simpa [SimplexCategory.epi_iff_surjective, SSet.boundary] using! hs
          have hfx : fx.app (op ⦋n⦌) s = K.map (SSet.stdSimplex.objEquiv s).op x.1 := by
            simp [fx]
          rw [hfx] at h
          have hmem : K.map (SSet.stdSimplex.objEquiv s).op x.1 ∈ A.obj (op ⦋n⦌) := h ▸ hyA
          have := isSplitEpi_of_epi (SSet.stdSimplex.objEquiv s)
          have hxA : x.1 ∈ A.obj (op ⦋d⦌) := by
            have hmap := A.map (section_ (SSet.stdSimplex.objEquiv s)).op hmem
            simpa [← Functor.map_comp_apply, ← op_comp] using hmap
          exact hx hxA
        refine ⟨⟨s, hs⟩, ?_, rfl⟩
        apply Subtype.ext
        exact h.symm⟩ }
  have hpo : IsPushout g (SSet.boundary d).ι j b :=
    { w := hw
      isColimit' := ⟨evaluationJointlyReflectsColimits _ fun ⟨n⟩ ↦ by
        induction n using SimplexCategory.rec with | _ n
        refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
        refine Types.isPushout_of_isPullback_of_mono' (hpb.map ((evaluation _ _).obj (op ⦋n⦌))) ?_ ?_
        · ext ⟨y, hyB⟩
          simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
          rcases hyB with hyA | hyx
          · exact Or.inl ⟨⟨y, hyA⟩, rfl⟩
          · rw [SSet.Subcomplex.mem_ofSimplex_obj_iff] at hyx
            obtain ⟨φ, rfl⟩ := hyx
            refine Or.inr ⟨SSet.stdSimplex.objEquiv.symm φ, ?_⟩
            apply Subtype.ext
            simp [b, fx]
        · dsimp only [evaluation_obj_obj, evaluation_obj_map]
          intro s₁ s₂ hs₁ hs₂ heq
          have h1 : s₁ ∉ (SSet.boundary d).obj (op ⦋n⦌) :=
            fun h ↦ hs₁ ⟨⟨s₁, h⟩, rfl⟩
          have h2 : s₂ ∉ (SSet.boundary d).obj (op ⦋n⦌) :=
            fun h ↦ hs₂ ⟨⟨s₂, h⟩, rfl⟩
          have : Epi (SSet.stdSimplex.objEquiv s₁) := by
            simpa [SimplexCategory.epi_iff_surjective, SSet.boundary] using! h1
          have : Epi (SSet.stdSimplex.objEquiv s₂) := by
            simpa [SimplexCategory.epi_iff_surjective, SSet.boundary] using! h2
          rw [Subtype.ext_iff] at heq
          change fx.app (op ⦋n⦌) s₁ = fx.app (op ⦋n⦌) s₂ at heq
          have hfx₁ : fx.app (op ⦋n⦌) s₁ = K.map (SSet.stdSimplex.objEquiv s₁).op x.1 := by
            simp [fx]
          have hfx₂ : fx.app (op ⦋n⦌) s₂ = K.map (SSet.stdSimplex.objEquiv s₂).op x.1 := by
            simp [fx]
          rw [hfx₁, hfx₂] at heq
          have hφ : SSet.stdSimplex.objEquiv s₁ = SSet.stdSimplex.objEquiv s₂ :=
            K.unique_nonDegenerate_map _ (SSet.stdSimplex.objEquiv s₁) x rfl
              (SSet.stdSimplex.objEquiv s₂) x heq
          exact SSet.stdSimplex.objEquiv.injective hφ⟩ }
  exact ⟨g, b, hpo.flip⟩

/-- A simplicial set `C` has an initial object (HTT Definition 1.2.12.3). -/
def HasInitialObject (C : SSet.{u}) : Prop :=
  ∃ x : C _⦋0⦌, IsInitial C x

/-- For a quasicategory `C`, `HasInitialObject C` is equivalent to the existence of an H-initial
object (the printed HTT Definition 1.2.12.1 / Remark 1.2.12.6 formulation). -/
theorem hasInitialObject_iff_exists_isHInitial (C : SSet.{u}) [C.Quasicategory] :
    HasInitialObject C ↔ ∃ x : C _⦋0⦌, SimplicialMap.IsHInitial x := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (SimplicialMap.isHInitial_iff_isInitial x).2 hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (SimplicialMap.isHInitial_iff_isInitial x).1 hx⟩

/-- A simplicial set `C` admits pushouts (every diagram `Λ[2, 0] ⟶ C` admits a colimit). -/
def AdmitsPushouts (C : SSet.{u}) : Prop :=
  ∀ p : (Λ[2, 0] : SSet.{u}) ⟶ C,
    ∃ pBar : simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ pBar = p ∧
      IsColimitDiagram pBar

/-- A simplicial set `C` admits all finite colimits (every diagram indexed by a finite simplicial
set `K` — i.e., one with finitely many nondegenerate simplices — admits a colimit). -/
def AdmitsFiniteColimits (C : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C),
    ∃ pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ pBar = p ∧
      IsColimitDiagram pBar

/-- `AdmitsPushouts C` is equivalent to existence of colimit vertices in `C_{p/}` for all
`p : Λ[2, 0] ⟶ C`. -/
theorem admitsPushouts_iff_exists_isInfinityColimit (C : SSet.{u}) :
    AdmitsPushouts C ↔
      ∀ p : (Λ[2, 0] : SSet.{u}) ⟶ C,
        ∃ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit p c := by
  constructor
  · intro h p
    obtain ⟨pBar, hpBar, hc⟩ := h p
    refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨pBar, hpBar⟩, ?_⟩
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hc
  · intro h p
    obtain ⟨c, hc⟩ := h p
    exact ⟨(simplicialUndercategoryVertexEquiv p c).val,
      (simplicialUndercategoryVertexEquiv p c).property,
      (isInfinityColimit_iff_isColimitDiagram p c).1 hc⟩

/-- `AdmitsFiniteColimits C` is equivalent to existence of colimit vertices in `C_{p/}` for all
diagrams indexed by finite simplicial sets `K`. -/
theorem admitsFiniteColimits_iff_exists_isInfinityColimit (C : SSet.{u}) :
    AdmitsFiniteColimits C ↔
      ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C),
        ∃ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit p c := by
  constructor
  · intro h K _ p
    obtain ⟨pBar, hpBar, hc⟩ := h K p
    refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨pBar, hpBar⟩, ?_⟩
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hc
  · intro h K _ p
    obtain ⟨c, hc⟩ := h K p
    exact ⟨(simplicialUndercategoryVertexEquiv p c).val,
      (simplicialUndercategoryVertexEquiv p c).property,
      (isInfinityColimit_iff_isColimitDiagram p c).1 hc⟩

/-- Inductive core of **HTT Corollary 4.4.2.4**: for every `d : ℕ`, every diagram `p : K ⟶ C`
indexed by a finite simplicial set of dimension `< d` admits a colimit. -/
private theorem exists_isColimitDiagram_of_hasDimensionLT {C : SSet.{u}} [C.Quasicategory]
    (hInit : HasInitialObject C) (hPush : AdmitsPushouts C) (d : ℕ) :
    ∀ (K : SSet.{u}) [K.Finite] [K.HasDimensionLT d] (p : K ⟶ C),
      ∃ pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
        simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ pBar = p ∧ IsColimitDiagram pBar := by
  induction d with
  | zero =>
    intro K _ _ p
    have hK : Limits.IsInitial K := isInitial_of_hasDimensionLT_zero
    obtain ⟨c, hc⟩ := (exists_isInfinityColimit_iff_exists_isInitial_of_isInitial hK p).2 hInit
    exact ⟨(simplicialUndercategoryVertexEquiv p c).val,
      (simplicialUndercategoryVertexEquiv p c).property,
      (isInfinityColimit_iff_isColimitDiagram p c).1 hc⟩
  | succ d ihd =>
    intro K _ _ p
    classical
    have : Fintype (K.nonDegenerate d) := Fintype.ofFinite _
    let sub (S : Finset (K.nonDegenerate d)) : K.Subcomplex :=
      K.skeleton d ⊔ ⨆ y ∈ S, SSet.Subcomplex.ofSimplex y.1
    have hstep : ∀ (S : Finset (K.nonDegenerate d)),
        ∃ pBar : simplicialJoin (sub S : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C,
          simplicialJoinInl (sub S : SSet.{u}) (Δ[0] : SSet.{u}) ≫ pBar = (sub S).ι ≫ p ∧
          IsColimitDiagram pBar := by
      intro S
      induction S using Finset.induction with
      | empty =>
        have heq : sub ∅ = K.skeleton d := by simp [sub]
        let e : (sub ∅ : SSet.{u}) ≅ (K.skeleton d : SSet.{u}) := SSet.Subcomplex.eqToIso heq
        obtain ⟨qBar, hqBar, hcq⟩ := ihd (K.skeleton d) ((K.skeleton d).ι ≫ p)
        refine ⟨joinMapLeft (Y := (Δ[0] : SSet.{u})) e.hom ≫ qBar, ?_, ?_⟩
        · rw [← Category.assoc, simplicialJoinInl_joinMapLeft, Category.assoc, hqBar]
          simp [e]
        · exact (isColimitDiagram_iff_of_iso e qBar).1 hcq
      | @insert x S hx ih =>
        have hsk : K.skeleton d ≤ sub S := le_sup_left
        have hx' : x.1 ∉ (sub S).obj (op ⦋d⦌) := notMem_skeleton_sup_biSup_ofSimplex S hx
        obtain ⟨g, b, hpo⟩ := isPushout_attachSingleSimplex hsk x hx'
        let B : K.Subcomplex := sub S ⊔ SSet.Subcomplex.ofSimplex x.1
        have hsub : sub (insert x S) = B := by
          simp only [sub, B, Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
          ac_rfl
        let e : (B : SSet.{u}) ≅ (sub (insert x S) : SSet.{u}) := SSet.Subcomplex.eqToIso hsub.symm
        let pB : (B : SSet.{u}) ⟶ C := B.ι ≫ p
        have hMid := ihd (∂Δ[d] : SSet.{u}) ((g ≫ SSet.Subcomplex.homOfLE le_sup_left) ≫ pB)
        have hLeft : ∃ qLeft : simplicialJoin (sub S : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C,
            simplicialJoinInl (sub S : SSet.{u}) (Δ[0] : SSet.{u}) ≫ qLeft =
              SSet.Subcomplex.homOfLE le_sup_left ≫ pB ∧ IsColimitDiagram qLeft := by
          simpa [pB, B] using ih
        have hRight := exists_isColimitDiagram_stdSimplex d (b ≫ pB)
        obtain ⟨qBar, hqBar, hcq⟩ :=
          exists_isColimitDiagram_of_isPushout hpo pB hMid hLeft hRight hPush
        refine ⟨joinMapLeft (Y := (Δ[0] : SSet.{u})) e.inv ≫ qBar, ?_, ?_⟩
        · rw [← Category.assoc, simplicialJoinInl_joinMapLeft, Category.assoc, hqBar]
          simp [e, pB]
        · exact (isColimitDiagram_iff_of_iso e.symm qBar).1 hcq
    have htop : sub Finset.univ = ⊤ := by
      have h1 : sub Finset.univ = K.skeleton (d + 1) := by
        simp [sub, SSet.skeleton_succ]
      rw [h1, skeleton_eq_top_of_hasDimensionLT K (d + 1)]
    let eTop : K ≅ (sub Finset.univ : SSet.{u}) :=
      (SSet.Subcomplex.topIso K).symm ≪≫ SSet.Subcomplex.eqToIso htop.symm
    obtain ⟨qBar, hqBar, hcq⟩ := hstep Finset.univ
    refine ⟨joinMapLeft (Y := (Δ[0] : SSet.{u})) eTop.hom ≫ qBar, ?_, ?_⟩
    · rw [← Category.assoc, simplicialJoinInl_joinMapLeft, Category.assoc, hqBar]
      have hι : eTop.hom ≫ (sub Finset.univ).ι = 𝟙 K := by
        dsimp only [eTop, Iso.trans_hom, Iso.symm_hom]
        rw [Category.assoc, SSet.Subcomplex.eqToIso_hom, SSet.Subcomplex.homOfLE_ι]
        exact (SSet.Subcomplex.topIso K).inv_hom_id
      rw [← Category.assoc, hι, Category.id_comp]
    · exact (isColimitDiagram_iff_of_iso eTop qBar).1 hcq

/-- **HTT Corollary 4.4.2.4** (April 9, 2017, printed p. 296, PDF p. 314):
An ∞-category `C` admits all finite colimits if and only if `C` has an initial object and admits
pushouts. -/
theorem admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts
    (C : SSet.{u}) [C.Quasicategory] :
    AdmitsFiniteColimits C ↔ HasInitialObject C ∧ AdmitsPushouts C := by
  constructor
  · intro hFin
    refine ⟨?_, fun p ↦ hFin (Λ[2, 0] : SSet.{u}) p⟩
    let E : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
    have hE : Limits.IsInitial E := isInitial_of_hasDimensionLT_zero
    let p : E ⟶ C := hE.to C
    obtain ⟨pBar, hpBar, hcp⟩ := hFin E p
    have hc : IsInfinityColimit p ((simplicialUndercategoryVertexEquiv p).symm ⟨pBar, hpBar⟩) := by
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hcp
    exact (exists_isInfinityColimit_iff_exists_isInitial_of_isInitial hE p).1 ⟨_, hc⟩
  · rintro ⟨hInit, hPush⟩ K _ p
    obtain ⟨d, _⟩ := K.hasDimensionLT_of_finite
    exact exists_isColimitDiagram_of_hasDimensionLT hInit hPush d K p

/-! ### 5. Preservation of finite colimits (HTT Corollary 4.4.2.5) -/

/-- A morphism `f : C ⟶ C'` preserves initial objects if it sends every initial object of `C` to an
initial object of `C'`. -/
def PreservesInitialObjects {C C' : SSet.{u}} (f : C ⟶ C') : Prop :=
  ∀ x : C _⦋0⦌, IsInitial C x → IsInitial C' (f.app (op ⦋0⦌) x)

/-- For quasicategories `C` and `C'`, `PreservesInitialObjects f` is equivalent to preserving
H-initial objects (HTT Definition 1.2.12.1 / Remark 1.2.12.6). -/
theorem preservesInitialObjects_iff_isHInitial {C C' : SSet.{u}}
    [C.Quasicategory] [C'.Quasicategory] (f : C ⟶ C') :
    PreservesInitialObjects f ↔
      ∀ x : C _⦋0⦌, SimplicialMap.IsHInitial x → SimplicialMap.IsHInitial (f.app (op ⦋0⦌) x) := by
  constructor
  · intro h x hx
    exact (SimplicialMap.isHInitial_iff_isInitial _).2
      (h x ((SimplicialMap.isHInitial_iff_isInitial x).1 hx))
  · intro h x hx
    exact (SimplicialMap.isHInitial_iff_isInitial _).1
      (h x ((SimplicialMap.isHInitial_iff_isInitial x).2 hx))

/-- A morphism `f : C ⟶ C'` preserves pushouts if it sends every colimit diagram indexed by
`Λ[2, 0]` in `C` to a colimit diagram in `C'`. -/
def PreservesPushouts {C C' : SSet.{u}} (f : C ⟶ C') : Prop :=
  ∀ pBar : simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C,
    IsColimitDiagram pBar → IsColimitDiagram (pBar ≫ f)

/-- A morphism `f : C ⟶ C'` preserves all finite colimits if for every finite simplicial set `K`,
postcomposition with `f` sends every colimit diagram `K ⋆ Δ[0] ⟶ C` to a colimit diagram in `C'`. -/
def PreservesFiniteColimits {C C' : SSet.{u}} (f : C ⟶ C') : Prop :=
  ∀ (K : SSet.{u}) [K.Finite] (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C),
    IsColimitDiagram pBar → IsColimitDiagram (pBar ≫ f)

/-- `PreservesFiniteColimits f` is equivalent to preserving `IsInfinityColimit` under
`simplicialUndercategoryPostcomp` for all finite diagram shapes `K`. -/
theorem preservesFiniteColimits_iff_isInfinityColimit_postcomp {C C' : SSet.{u}} (f : C ⟶ C') :
    PreservesFiniteColimits f ↔
      ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌),
        IsInfinityColimit p c →
          IsInfinityColimit (p ≫ f)
            ((simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) c) := by
  constructor
  · intro hf K _ p c hc
    rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp]
    exact hf K _ ((isInfinityColimit_iff_isColimitDiagram p c).1 hc)
  · intro hf K _ pBar hpBar
    let p : K ⟶ C := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ pBar
    let c : (simplicialUndercategory p) _⦋0⦌ :=
      (simplicialUndercategoryVertexEquiv p).symm ⟨pBar, rfl⟩
    have hc : IsInfinityColimit p c := by
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hpBar
    have hpost := (isInfinityColimit_iff_isColimitDiagram (p ≫ f) _).1 (hf K p c hc)
    rw [simplicialUndercategoryVertexEquiv_postcomp] at hpost
    dsimp only [c] at hpost
    simpa only [Equiv.apply_symm_apply] using hpost

/-- Inductive core of **HTT Corollary 4.4.2.5**: if `C` admits all finite colimits and `f : C ⟶ C'`
preserves initial objects and pushouts, then `f` preserves all colimit diagrams indexed by finite
simplicial sets of dimension `< d`. -/
private theorem isColimitDiagram_postcomp_of_hasDimensionLT
    {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    (hFin : AdmitsFiniteColimits C) {f : C ⟶ C'}
    (hPresInit : PreservesInitialObjects f) (hPresPush : PreservesPushouts f) (d : ℕ) :
    ∀ (K : SSet.{u}) [K.Finite] [K.HasDimensionLT d]
      (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C),
      IsColimitDiagram pBar → IsColimitDiagram (pBar ≫ f) := by
  induction d with
  | zero =>
    intro K _ _ pBar hpBar
    have hK : Limits.IsInitial K := isInitial_of_hasDimensionLT_zero
    rw [isColimitDiagram_iff_isInitial_of_isInitial hK (pBar ≫ f)]
    have hinit : IsInitial C (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ pBar)) :=
      (isColimitDiagram_iff_isInitial_of_isInitial hK pBar).1 hpBar
    have hEq : SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ (pBar ≫ f)) =
        f.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ pBar)) := by
      rw [← Category.assoc]
      exact SSet.yonedaEquiv_comp _ f
    rw [hEq]
    exact hPresInit _ hinit
  | succ d ihd =>
    intro K _ _ pBar hpBar
    classical
    have : Fintype (K.nonDegenerate d) := Fintype.ofFinite _
    let sub (S : Finset (K.nonDegenerate d)) : K.Subcomplex :=
      K.skeleton d ⊔ ⨆ y ∈ S, SSet.Subcomplex.ofSimplex y.1
    have hstep : ∀ (S : Finset (K.nonDegenerate d))
        (qBar : simplicialJoin (sub S : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C),
        IsColimitDiagram qBar → IsColimitDiagram (qBar ≫ f) := by
      intro S
      induction S using Finset.induction with
      | empty =>
        intro qBar hqBar
        have heq : sub ∅ = K.skeleton d := by simp [sub]
        let e : (sub ∅ : SSet.{u}) ≅ (K.skeleton d : SSet.{u}) := SSet.Subcomplex.eqToIso heq
        let qBar' : simplicialJoin (K.skeleton d : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C :=
          joinMapLeft (Y := (Δ[0] : SSet.{u})) e.inv ≫ qBar
        have hqBar' : IsColimitDiagram qBar' := (isColimitDiagram_iff_of_iso e.symm qBar).1 hqBar
        have hpost' : IsColimitDiagram (qBar' ≫ f) := ihd (K.skeleton d) qBar' hqBar'
        have hcomp : joinMapLeft (Y := (Δ[0] : SSet.{u})) e.hom ≫ (qBar' ≫ f) = qBar ≫ f := by
          dsimp only [qBar']
          rw [← Category.assoc, ← Category.assoc, ← joinMapLeft_comp, e.hom_inv_id,
            joinMapLeft_id, Category.id_comp]
        rw [← hcomp]
        exact (isColimitDiagram_iff_of_iso e (qBar' ≫ f)).1 hpost'
      | @insert x S hx ih =>
        intro qBar hqBar
        have hsk : K.skeleton d ≤ sub S := le_sup_left
        have hx' : x.1 ∉ (sub S).obj (op ⦋d⦌) := notMem_skeleton_sup_biSup_ofSimplex S hx
        obtain ⟨g, b, hpo⟩ := isPushout_attachSingleSimplex hsk x hx'
        let B : K.Subcomplex := sub S ⊔ SSet.Subcomplex.ofSimplex x.1
        have hsub : sub (insert x S) = B := by
          simp only [sub, B, Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
          ac_rfl
        let e : (B : SSet.{u}) ≅ (sub (insert x S) : SSet.{u}) := SSet.Subcomplex.eqToIso hsub.symm
        let qBarB : simplicialJoin (B : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C :=
          joinMapLeft (Y := (Δ[0] : SSet.{u})) e.hom ≫ qBar
        have hqBarB : IsColimitDiagram qBarB := (isColimitDiagram_iff_of_iso e qBar).1 hqBar
        let pB := simplicialJoinInl (B : SSet.{u}) (Δ[0] : SSet.{u}) ≫ qBarB
        have hMid : ∃ qMid : simplicialRightCone (∂Δ[d] : SSet.{u}) ⟶ C,
            simplicialRightConeDiagram.app (∂Δ[d] : SSet.{u}) ≫ qMid =
              (g ≫ SSet.Subcomplex.homOfLE le_sup_left) ≫ pB ∧
            IsColimitDiagram qMid ∧ IsColimitDiagram (qMid ≫ f) := by
          obtain ⟨qMid, hqMid, hcMid⟩ := hFin (∂Δ[d] : SSet.{u})
            ((g ≫ SSet.Subcomplex.homOfLE le_sup_left) ≫ pB)
          exact ⟨qMid, hqMid, hcMid, ihd (∂Δ[d] : SSet.{u}) qMid hcMid⟩
        have hLeft : ∃ qLeft : simplicialRightCone (sub S : SSet.{u}) ⟶ C,
            simplicialRightConeDiagram.app (sub S : SSet.{u}) ≫ qLeft =
              SSet.Subcomplex.homOfLE le_sup_left ≫ pB ∧
            IsColimitDiagram qLeft ∧ IsColimitDiagram (qLeft ≫ f) := by
          obtain ⟨qLeft, hqLeft, hcLeft⟩ := hFin (sub S : SSet.{u})
            (SSet.Subcomplex.homOfLE le_sup_left ≫ pB)
          exact ⟨qLeft, hqLeft, hcLeft, ih qLeft hcLeft⟩
        have hRight : ∃ qRight : simplicialRightCone (Δ[d] : SSet.{u}) ⟶ C,
            simplicialRightConeDiagram.app (Δ[d] : SSet.{u}) ≫ qRight = b ≫ pB ∧
            IsColimitDiagram qRight ∧ IsColimitDiagram (qRight ≫ f) := by
          obtain ⟨qRight, hqRight, hcRight⟩ := exists_isColimitDiagram_stdSimplex d (b ≫ pB)
          exact ⟨qRight, hqRight, hcRight,
            isColimitDiagram_postcomp_stdSimplex f d qRight hcRight⟩
        have hpostB : IsColimitDiagram (qBarB ≫ f) :=
          isColimitDiagram_postcomp_of_isPushout f hpo qBarB hqBarB hMid hLeft hRight hPresPush
        have hcomp : joinMapLeft (Y := (Δ[0] : SSet.{u})) e.inv ≫ (qBarB ≫ f) = qBar ≫ f := by
          dsimp only [qBarB]
          rw [← Category.assoc, ← Category.assoc, ← joinMapLeft_comp, e.inv_hom_id,
            joinMapLeft_id, Category.id_comp]
        rw [← hcomp]
        exact (isColimitDiagram_iff_of_iso e.symm (qBarB ≫ f)).1 hpostB
    have htop : sub Finset.univ = ⊤ := by
      have h1 : sub Finset.univ = K.skeleton (d + 1) := by
        simp [sub, SSet.skeleton_succ]
      rw [h1, skeleton_eq_top_of_hasDimensionLT K (d + 1)]
    let eTop : (sub Finset.univ : SSet.{u}) ≅ K :=
      SSet.Subcomplex.eqToIso htop ≪≫ SSet.Subcomplex.topIso K
    let qBar : simplicialJoin (sub Finset.univ : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C :=
      joinMapLeft (Y := (Δ[0] : SSet.{u})) eTop.hom ≫ pBar
    have hqBar : IsColimitDiagram qBar := (isColimitDiagram_iff_of_iso eTop pBar).1 hpBar
    have hpost : IsColimitDiagram (qBar ≫ f) := hstep Finset.univ qBar hqBar
    have hcomp : joinMapLeft (Y := (Δ[0] : SSet.{u})) eTop.inv ≫ (qBar ≫ f) = pBar ≫ f := by
      dsimp only [qBar]
      rw [← Category.assoc, ← Category.assoc, ← joinMapLeft_comp, eTop.inv_hom_id,
        joinMapLeft_id, Category.id_comp]
    rw [← hcomp]
    exact (isColimitDiagram_iff_of_iso eTop.symm (qBar ≫ f)).1 hpost

/-- **HTT Corollary 4.4.2.5** (April 9, 2017, printed p. 296, PDF p. 314):
Let `f : C ⟶ C'` be a functor between ∞-categories, and assume `C` admits all finite colimits.
Then `f` preserves all finite colimits if and only if `f` preserves initial objects and
pushouts. -/
theorem preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts
    {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    (hFin : AdmitsFiniteColimits C) (f : C ⟶ C') :
    PreservesFiniteColimits f ↔ PreservesInitialObjects f ∧ PreservesPushouts f := by
  constructor
  · intro hf
    refine ⟨?_, fun pBar hpBar ↦ hf (Λ[2, 0] : SSet.{u}) pBar hpBar⟩
    intro x hx
    let E : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
    have hE : Limits.IsInitial E := isInitial_of_hasDimensionLT_zero
    let p : E ⟶ C := hE.to C
    have : IsIso (simplicialUndercategoryProjection p) :=
      isIso_simplicialUndercategoryProjection_of_isInitial hE p
    let c : (simplicialUndercategory p) _⦋0⦌ :=
      (inv (simplicialUndercategoryProjection p)).app (op ⦋0⦌) x
    have hproj : (simplicialUndercategoryProjection p).app (op ⦋0⦌) c = x := by
      have hinv : inv (simplicialUndercategoryProjection p) ≫
          simplicialUndercategoryProjection p = 𝟙 C := IsIso.inv_hom_id _
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hinv (op ⦋0⦌)) x
    let pBar : simplicialJoin E (Δ[0] : SSet.{u}) ⟶ C := (simplicialUndercategoryVertexEquiv p c).val
    have hpBar : IsColimitDiagram pBar :=
      (isInfinityColimit_iff_isColimitDiagram p c).1
        ((isInfinityColimit_iff_isInitial_of_isInitial hE p c).2 (hproj.symm ▸ hx))
    have hpost : IsColimitDiagram (pBar ≫ f) := hf E pBar hpBar
    have hvertex : SSet.yonedaEquiv (simplicialJoinInr E (Δ[0] : SSet.{u}) ≫ pBar) = x := by
      have h1 := simplicialUndercategoryProjection_homEquiv p
        ((simplicialUndercategoryHomEquiv p Δ[0]).symm (simplicialUndercategoryVertexEquiv p c))
      rw [Equiv.apply_symm_apply] at h1
      have h2 : SSet.yonedaEquiv.symm c =
          (simplicialUndercategoryHomEquiv p Δ[0]).symm (simplicialUndercategoryVertexEquiv p c) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact (Equiv.symm_apply_apply (simplicialUndercategoryVertexEquiv p) c).symm.trans
          (simplicialUndercategoryVertexEquiv_symm_apply p _)
      have h3 : SSet.yonedaEquiv.symm ((simplicialUndercategoryProjection p).app (op ⦋0⦌) c) =
          simplicialJoinInr E (Δ[0] : SSet.{u}) ≫ pBar := by
        rw [← h1, ← h2]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ((Equiv.symm_apply_eq SSet.yonedaEquiv).1 h3).symm.trans hproj
    have hinit' := (isColimitDiagram_iff_isInitial_of_isInitial hE (pBar ≫ f)).1 hpost
    have hEq : SSet.yonedaEquiv (simplicialJoinInr E (Δ[0] : SSet.{u}) ≫ (pBar ≫ f)) =
        f.app (op ⦋0⦌) x := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp, hvertex]
    rwa [hEq] at hinit'
  · rintro ⟨hPresInit, hPresPush⟩ K _ pBar hpBar
    obtain ⟨d, _⟩ := K.hasDimensionLT_of_finite
    exact isColimitDiagram_postcomp_of_hasDimensionLT hFin hPresInit hPresPush d K pBar hpBar

end

end HigherToposTheory
