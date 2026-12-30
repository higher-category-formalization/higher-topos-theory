module

public import HigherToposTheory.Chapter7.CoherentSpaceSheaves
public import HigherToposTheory.Chapter7.StrictSheavesOfSpace
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter6.InitialSheaves
public import HigherToposTheory.Chapter6.ProductDiagramLegs
public import Mathlib.CategoryTheory.Sites.Spaces

import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter6.InitialSheaves
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.FilteredRepresentableColimitRetracts
import all HigherToposTheory.Chapter7.ClosedComplementSubtopos
import all HigherToposTheory.Chapter7.ClosedSubtoposSubterminals
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter3.CatInfinity
import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
import HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import HigherToposTheory.Chapter5.PresheafRightAdjoints
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.PrintedYoneda
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter5.YonedaValueUniverse
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.FilteredUniverseJoin
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity
import LeanFormalizations.Quasicategories.NerveJoin

/-!
# Limit Sheaf Condition and `Shv(X) = Shv(X; S)` Identification (HTT Remarks 7.3.3.2, 7.3.3.3)

Formalization of **HTT Remark 7.3.3.2** and **HTT Remark 7.3.3.3**
(April 9, 2017, [PDF p. 782](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=782),
printed p. 764) in the original quasicategory setting.

## Main results

1. **Remark 7.3.3.2 (Limit-comparison and colimit-in-`Cᵒᵖ` sheaf criteria)**:
   - `exists_coneComparisonEdge` and `coneComparisonApexEdge_homMk_unique`: given any cone `c` and
     limit cone `q` over the same diagram `p : K ⟶ C` in a quasicategory `C`, there exists a cone
     morphism `e : c̃ ⟶ q̃` in `C_{/p}`, and its projected apex morphism
     `coneComparisonApexEdge e : C.Edge (apex c) (apex q)` is unique up to homotopy in `hC`.
   - `isLimitDiagram_iff_isEquivalence_coneComparison`: `c` is a limit diagram in `C` if and only
     if for any (equivalently, every) cone morphism `e : c̃ ⟶ q̃` to a limit cone `q`, the
     projected canonical map `apex c ⟶ apex q` is an equivalence in `C`.
   - `isSheaf_iff_isColimitDiagram_op`: `IsSheaf F` (defined by limit diagrams in `C` in
     `CoherentSpaceSheaves.lean`) is equivalent to the literal Definition 7.3.3.1 condition that
     for every open `U` and covering sieve `S` on `U`, the opposite cocone
     `N(S)▷ ⟶ N(Opens X) ⟶ Cᵒᵖ` is a colimit diagram in `Cᵒᵖ`.
   - `isLimitDiagram_posetCone_iff_isEquivalence_comparison`,
     `isSheaf_iff_comparisonMap_isEquivalence`, and `isSheaf_iff_exists_limit_and_comparison`:
     the chosen-limit formulation of HTT Remark 7.3.3.2 without requiring `C` to admit all limits.

2. **Remark 7.3.3.3 (`Shv(X) = Shv(X; S)` identification)**:
   - `openGrothendieckTopology`: the open-cover ∞-Grothendieck topology on `nerve (Opens X)`
     corresponding to Mathlib's `Opens.grothendieckTopology X` under
     `infinityGrothendieckTopologyNerveEquiv`.
   - `presheavesOpensIso`: for any homeomorphism `e : Y ≃ₜ X` with `Y : Type (u + 1)` (in
     particular `Y = ULift.{u + 1} X`), the canonical simplicial isomorphism
     `presheaves (nerve (Opens X)) ≅ (ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u}`.
   - `mem_sheavesOnSite_iff_isSheaf`: a space-valued presheaf on `X` satisfies the §6.2.2
     Grothendieck-topology sheaf condition (`SiteSheaves.sheavesOnSite (openGrothendieckTopology X)`)
     if and only if its transport along `presheavesOpensIso e` satisfies `IsSheaf` of Definition
     7.3.3.1.
   - `sheavesOnSite_eq_preimage_sheavesOfSpace`, `sheavesOnSiteIsoSheavesOfSpace`,
     `sheavesOnSiteIsoSheavesOfSpaceULift`, and
     `categoricalEquivalences_sheavesOnSiteToSheavesOfSpace`: the exact identification
     `Shv(X) ≅ Shv(X; S)` as an isomorphism of simplicial sets (and hence a categorical
     equivalence).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open TopologicalSpace Topology
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal edge_mem_equivalenceCore_iff_isIso_homMk
    isIso_toKanHomotopyCategory_map_iff_of_kan kanComplex_ulift_iff leftFibrations
    leftJoinExtensions leftJoinExtensionsProjection leftMappingSpace nerveJoinIso nerveJoinIso_inl
    nerveJoinIso_inr quasicategory_ulift_iff rightFibrations
    rightFibrations_leftJoinExtensionsProjection rightFibrations_ulift sectionSpaceRestriction
    stdSimplex_opIso_inv_naturality uliftJoinIso uliftJoinIso_inl uliftJoinIso_inr
    uliftLeftJoinExtensionsEquiv uliftLeftJoinExtensionsIso uliftLeftJoinExtensionsIso_projection
    uliftPointOvercategoryIso uliftPointOvercategoryIso_projection uliftStdIso)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: HTT Remark 7.3.3.2 — Limit-Comparison and Opposite-Colimit Sheaf Criteria -/

section ConeComparison

variable {K C : SSet.{u}}

/-- The vertex of `simplicialOvercategory p` corresponding to a cone `c` extending `p`. -/
@[expose]
def coneVertex {p : K ⟶ C} (c : simplicialLeftCone K ⟶ C)
    (hc : simplicialLeftConeDiagram.app K ≫ c = p) : (simplicialOvercategory p) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩

/-- The projection `C_{/p} ⟶ C` sends `coneVertex c hc` to the apex of `c`. -/
@[simp]
theorem simplicialOvercategoryProjection_coneVertex {p : K ⟶ C}
    (c : simplicialLeftCone K ⟶ C) (hc : simplicialLeftConeDiagram.app K ≫ c = p) :
    (simplicialOvercategoryProjection p).app (op ⦋0⦌) (coneVertex c hc) = limitConeApex c := by
  have h0 : SSet.yonedaEquiv.symm (coneVertex c hc) ≫ simplicialOvercategoryProjection p =
      simplicialLeftConePoint.app K ≫ c := by
    rw [simplicialOvercategoryProjection_homEquiv]
    have hv : (simplicialOvercategoryHomEquiv p Δ[0]
        (SSet.yonedaEquiv.symm (coneVertex c hc))).val = c := by
      have h1 := simplicialOvercategoryVertexEquiv_apply_val p (coneVertex c hc)
      rw [coneVertex, Equiv.apply_symm_apply] at h1
      exact h1.symm
    rw [hv]
    rfl
  have h1 := congrArg SSet.yonedaEquiv h0
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
  exact h1

/-- The apex edge in `C` obtained by projecting a cone morphism in `C_{/p}`. -/
@[expose]
def coneComparisonApexEdge {p : K ⟶ C} {c q : simplicialLeftCone K ⟶ C}
    {hc : simplicialLeftConeDiagram.app K ≫ c = p}
    {hq : simplicialLeftConeDiagram.app K ≫ q = p}
    (e : (simplicialOvercategory p).Edge (coneVertex c hc) (coneVertex q hq)) :
    C.Edge (limitConeApex c) (limitConeApex q) :=
  (e.map (simplicialOvercategoryProjection p)).ofEq
    (simplicialOvercategoryProjection_coneVertex c hc)
    (simplicialOvercategoryProjection_coneVertex q hq)

private theorem homMk_ofEq {X : SSet.{u}} {x y x' y' : X _⦋0⦌}
    (e : X.Edge x y) (hx : x = x') (hy : y = y') :
    HomotopyCategory.homMk (e.ofEq hx hy) =
      eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫
      HomotopyCategory.homMk e ≫
      eqToHom (congrArg HomotopyCategory.mk hy) := by
  subst hx hy
  simpa using congrArg HomotopyCategory.homMk (Edge.ext rfl : e.ofEq rfl rfl = e)

/-- A cone `c` extending `p` is a limit diagram iff `coneVertex c hc` is final in `C_{/p}`. -/
theorem isLimitDiagram_iff_isFinal_coneVertex [C.Quasicategory] {p : K ⟶ C}
    (c : simplicialLeftCone K ⟶ C) (hc : simplicialLeftConeDiagram.app K ≫ c = p) :
    IsLimitDiagram c ↔ IsFinal (simplicialOvercategory p) (coneVertex c hc) := by
  have h := isInfinityLimit_iff_isLimitDiagram p (coneVertex c hc)
  change IsFinal (simplicialOvercategory p) (coneVertex c hc) ↔
    IsLimitDiagram ((simplicialOvercategoryVertexEquiv p) (coneVertex c hc)).val at h
  rw [coneVertex, Equiv.apply_symm_apply] at h
  exact h.symm

/-- Given any cone `c` and limit cone `q` over the same diagram `p : K ⟶ C` in a quasicategory
`C`, there exists a cone morphism `e : coneVertex c hc ⟶ coneVertex q hq` in `C_{/p}`. -/
theorem exists_coneComparisonEdge [C.Quasicategory] {p : K ⟶ C}
    (c q : simplicialLeftCone K ⟶ C)
    (hc : simplicialLeftConeDiagram.app K ≫ c = p)
    (hq : simplicialLeftConeDiagram.app K ≫ q = p)
    (hqLim : IsLimitDiagram q) :
    Nonempty ((simplicialOvercategory p).Edge (coneVertex c hc) (coneVertex q hq)) := by
  have hFin : IsFinal (simplicialOvercategory p) (coneVertex q hq) :=
    (isLimitDiagram_iff_isFinal_coneVertex q hq).1 hqLim
  obtain ⟨e, hsrc, htgt⟩ := hFin.exists_hom (coneVertex c hc)
  exact ⟨Edge.mk e hsrc htgt⟩

/-- Any two cone morphisms from `c` to a limit cone `q` over `p` represent the same morphism in
the homotopy category `h(C_{/p})`, and hence their projected apex morphisms represent the same
canonical map `apex c ⟶ apex q` in `hC`. -/
theorem coneComparisonApexEdge_homMk_unique [C.Quasicategory] {p : K ⟶ C}
    {c q : simplicialLeftCone K ⟶ C}
    {hc : simplicialLeftConeDiagram.app K ≫ c = p}
    {hq : simplicialLeftConeDiagram.app K ≫ q = p}
    (hqLim : IsLimitDiagram q)
    (e₁ e₂ : (simplicialOvercategory p).Edge (coneVertex c hc) (coneVertex q hq)) :
    HomotopyCategory.homMk (coneComparisonApexEdge e₁) =
      HomotopyCategory.homMk (coneComparisonApexEdge e₂) := by
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  have hFin : IsFinal (simplicialOvercategory p) (coneVertex q hq) :=
    (isLimitDiagram_iff_isFinal_coneVertex q hq).1 hqLim
  obtain ⟨hTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin).isTerminal_homotopyCategory
  have hEq : HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂ :=
    hTerm.hom_ext _ _
  have hMap : HomotopyCategory.homMk (e₁.map (simplicialOvercategoryProjection p)) =
      HomotopyCategory.homMk (e₂.map (simplicialOvercategoryProjection p)) :=
    congrArg (SSet.mapHomotopyCategory (simplicialOvercategoryProjection p)).map hEq
  rw [coneComparisonApexEdge, coneComparisonApexEdge, homMk_ofEq, homMk_ofEq, hMap]

/-- **General limit-comparison criterion in a quasicategory.**
Let `c` and `q` be cones over the same diagram `p : K ⟶ C` in a quasicategory `C`, with `q` a
limit diagram, and let `e : coneVertex c hc ⟶ coneVertex q hq` be any cone morphism in `C_{/p}`.
Then `c` is a limit diagram if and only if the projected canonical comparison map
`coneComparisonApexEdge e : limitConeApex c ⟶ limitConeApex q` is an equivalence in `C`. -/
theorem isLimitDiagram_iff_isEquivalence_coneComparison [C.Quasicategory] {p : K ⟶ C}
    {c q : simplicialLeftCone K ⟶ C}
    {hc : simplicialLeftConeDiagram.app K ≫ c = p}
    {hq : simplicialLeftConeDiagram.app K ≫ q = p}
    (hqLim : IsLimitDiagram q)
    (e : (simplicialOvercategory p).Edge (coneVertex c hc) (coneVertex q hq)) :
    IsLimitDiagram c ↔ IsIso (HomotopyCategory.homMk (coneComparisonApexEdge e)) := by
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  have hqFin : IsFinal (simplicialOvercategory p) (coneVertex q hq) :=
    (isLimitDiagram_iff_isFinal_coneVertex q hq).1 hqLim
  have hEdgeIff : IsIso (HomotopyCategory.homMk e) ↔
      IsIso (HomotopyCategory.homMk (coneComparisonApexEdge e)) := by
    have hProj : IsIso (HomotopyCategory.homMk e) ↔
        IsIso (HomotopyCategory.homMk (e.map (simplicialOvercategoryProjection p))) := by
      rw [← isTruncatedMorphism_neg_two_iff_isIso, ← isTruncatedMorphism_neg_two_iff_isIso]
      exact (isRightFibration_simplicialOvercategoryProjection p).isTruncatedMorphism_map_iff
        (-2) e
    refine hProj.trans ⟨fun h ↦ isIso_homMk_of_edge_eq
        (e.map (simplicialOvercategoryProjection p)) (coneComparisonApexEdge e) rfl h,
      fun h ↦ isIso_homMk_of_edge_eq
        (coneComparisonApexEdge e) (e.map (simplicialOvercategoryProjection p)) rfl h⟩
  rw [isLimitDiagram_iff_isFinal_coneVertex c hc, ← hEdgeIff]
  constructor
  · intro hcFin
    obtain ⟨hcTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hcFin).isTerminal_homotopyCategory
    obtain ⟨hqTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hqFin).isTerminal_homotopyCategory
    exact isIso_of_isTerminal hcTerm hqTerm (HomotopyCategory.homMk e)
  · intro heIso
    exact (isTruncatedObject_neg_two_iff_isFinal (coneVertex c hc)).1
      ((isTruncatedObject_iff_of_iso (asIso (HomotopyCategory.homMk e)) (-2)).2
        ((isTruncatedObject_neg_two_iff_isFinal (coneVertex q hq)).2 hqFin))

/-- Equivalent `IsEquivalenceEdge` form of `isLimitDiagram_iff_isEquivalence_coneComparison`. -/
theorem isLimitDiagram_iff_isEquivalenceEdge_coneComparison [C.Quasicategory] {p : K ⟶ C}
    {c q : simplicialLeftCone K ⟶ C}
    {hc : simplicialLeftConeDiagram.app K ≫ c = p}
    {hq : simplicialLeftConeDiagram.app K ≫ q = p}
    (hqLim : IsLimitDiagram q)
    (e : (simplicialOvercategory p).Edge (coneVertex c hc) (coneVertex q hq)) :
    IsLimitDiagram c ↔ IsEquivalenceEdge (SSet.yonedaEquiv.symm (coneComparisonApexEdge e).edge) := by
  refine (isLimitDiagram_iff_isEquivalence_coneComparison hqLim e).trans ?_
  rw [IsEquivalenceEdge]
  constructor
  · intro h
    exact isIso_homMk_of_edge_eq (coneComparisonApexEdge e)
      (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (coneComparisonApexEdge e).edge)))
      (Equiv.apply_symm_apply _ _).symm h
  · intro h
    exact isIso_homMk_of_edge_eq
      (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (coneComparisonApexEdge e).edge)))
      (coneComparisonApexEdge e)
      (Equiv.apply_symm_apply _ _) h

end ConeComparison

/-! #### Literal Definition 7.3.3.1 Colimit-in-`Cᵒᵖ` Formulation -/

section OppositeColimitSheaf

/-- The vertex of `nerve P` corresponding to an element `u` of a partial order `P`. -/
abbrev posetVertex {P : Type u} [PartialOrder P] (u : P) : (nerve P) _⦋0⦌ :=
  ComposableArrows.mk₀ u

/-- The canonical right-cone functor `Join (posetSubBelow Q u) (Discrete PUnit) ⥤ P` sending
`v ≤ u` to `v` and the cone point to `u`. -/
@[expose]
def posetRightConeFunctor {P : Type u} [PartialOrder P] (Q : P → Prop) (u : P) :
    Join (posetSubBelow Q u) (Discrete PUnit.{u + 1}) ⥤ P where
  obj := fun x ↦ match x with
    | .left v => v.1
    | .right _ => u
  map := fun {x y} f ↦
    match x, y, f with
    | .left _, .left _, f => homOfLE (leOfHom f.down)
    | .left v, .right _, _ => homOfLE v.2.1
    | .right _, .left _, f => f.elim
    | .right _, .right _, _ => 𝟙 u
  map_id := fun x ↦ by cases x <;> exact Subsingleton.elim _ _
  map_comp := fun _ _ ↦ Subsingleton.elim _ _

private def stdZeroIsoNerveDiscrete : (Δ[0] : SSet.{u}) ≅ nerve (Discrete PUnit.{u + 1}) :=
  stdSimplex.isoNerve 0 ≪≫
    { hom := nerveMap { obj := fun _ ↦ ⟨PUnit.unit⟩, map := fun _ ↦ 𝟙 _ }
      inv := nerveMap { obj := fun _ ↦ ⟨0⟩, map := fun _ ↦ 𝟙 _ }
      hom_inv_id := by
        ext d x
        exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      inv_hom_id := by ext d x }

/-- The canonical right cocone `N(posetSubBelow Q u) ⋆ Δ[0] ⟶ N(P)` with apex `u`, corresponding
to `N(U(X)_{/U}^{(0)})▷ ⟶ N(U(X))` in HTT Definition 7.3.3.1. -/
def posetRightCone {P : Type u} [PartialOrder P] (Q : P → Prop) (u : P) :
    simplicialRightCone (nerve (posetSubBelow Q u)) ⟶ nerve P :=
  simplicialJoinBifunctor.map (𝟙 (nerve (posetSubBelow Q u)) ×ₘ stdZeroIsoNerveDiscrete.hom) ≫
    (nerveJoinIso (posetSubBelow Q u) (Discrete PUnit.{u + 1})).inv ≫
    nerveMap (posetRightConeFunctor Q u)

/-- The canonical inclusion functor `posetSubBelow Q u ⥤ P`. -/
@[expose]
def posetSubBelowCovIncl {P : Type u} [PartialOrder P] (Q : P → Prop) (u : P) :
    posetSubBelow Q u ⥤ P where
  obj v := v.1
  map f := homOfLE (leOfHom f)

private theorem nerve_poset_hom_ext' {P : Type u} [PartialOrder P] {K : SSet.{u}}
    {f g : K ⟶ nerve P} (h : ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  refine CategoryTheory.Functor.ext (F := f.app d x) (G := g.app d x)
    (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  let v : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop i
  have hv := (f.naturality_apply v.op x).symm.trans ((h _).trans (g.naturality_apply v.op x))
  exact congrArg (fun z : ComposableArrows P 0 ↦ z.obj 0) hv

@[reassoc (attr := simp)]
theorem posetRightCone_inl {P : Type u} [PartialOrder P] (Q : P → Prop) (u : P) :
    simplicialJoinInl (nerve (posetSubBelow Q u)) (Δ[0] : SSet.{u}) ≫ posetRightCone Q u =
      nerveMap (posetSubBelowCovIncl Q u) := by
  have hJoinInl : simplicialJoinInl (nerve (posetSubBelow Q u)) (nerve (Discrete PUnit.{u + 1})) ≫
      (nerveJoinIso (posetSubBelow Q u) (Discrete PUnit.{u + 1})).inv =
      nerveMap (Join.inclLeft (posetSubBelow Q u) (Discrete PUnit.{u + 1})) :=
    nerveJoinIso_inl _ _
  rw [posetRightCone, ← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality,
    Category.id_comp, ← Category.assoc, hJoinInl]
  rfl

@[reassoc (attr := simp)]
theorem posetRightCone_inr {P : Type u} [PartialOrder P] (Q : P → Prop) (u : P) :
    simplicialJoinInr (nerve (posetSubBelow Q u)) (Δ[0] : SSet.{u}) ≫ posetRightCone Q u =
      SSet.const (posetVertex u) := by
  apply nerve_poset_hom_ext'
  intro x
  have hJoinInr : simplicialJoinInr (nerve (posetSubBelow Q u)) (nerve (Discrete PUnit.{u + 1})) ≫
      (nerveJoinIso (posetSubBelow Q u) (Discrete PUnit.{u + 1})).inv =
      nerveMap (Join.inclRight (posetSubBelow Q u) (Discrete PUnit.{u + 1})) :=
    nerveJoinIso_inr _ _
  have h1 : simplicialJoinInr (nerve (posetSubBelow Q u)) (Δ[0] : SSet.{u}) ≫ posetRightCone Q u =
      stdZeroIsoNerveDiscrete.hom ≫
        nerveMap (Join.inclRight (posetSubBelow Q u) (Discrete PUnit.{u + 1}) ⋙
          posetRightConeFunctor Q u) := by
    rw [posetRightCone, ← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality,
      Category.assoc, ← Category.assoc (simplicialJoinInr _ _), hJoinInr]
    rfl
  rw [h1]
  exact ComposableArrows.ext₀ rfl

/-- The canonical isomorphism `(nerve Pᵒᵖ).op ≅ nerve P` for any small category `P`. -/
@[expose]
def nerveOpOpIso (P : Type u) [SmallCategory P] : (nerve Pᵒᵖ).op ≅ nerve P :=
  SSet.opFunctor.mapIso (nerveOpIso P) ≪≫ SSet.opFunctorCompOpFunctorIso.app (nerve P)

/-- Given a contravariant presheaf `F : nerve Pᵒᵖ ⟶ C`, its opposite covariant diagram
`nerve P ⟶ C.op` (used in the literal statement of HTT Definition 7.3.3.1). -/
@[expose]
def presheafOp {P : Type u} [SmallCategory P] {C : SSet.{u}} (F : nerve Pᵒᵖ ⟶ C) :
    nerve P ⟶ C.op :=
  (nerveOpOpIso P).inv ≫ SSet.opFunctor.map F

private theorem nerveOpOpIso_hom_vertex {P : Type u} [SmallCategory P]
    (x : (nerve Pᵒᵖ).op _⦋0⦌) :
    ((nerveOpOpIso P).hom.app (op ⦋0⦌) x).obj 0 = ((SSet.opObjEquiv x).obj 0).unop := by
  change (SSet.opObjEquiv ((nerveOpIso P).hom.app (op ⦋0⦌) (SSet.opObjEquiv x))).obj 0 = _
  exact nerveOpIso_hom_app_obj P (SSet.opObjEquiv x) 0

private theorem simplicialLeftConeOpIso_inv_point (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoinInr K.op (Δ[0] : SSet.{u}) ≫
        (simplicialLeftConeOpIso K).inv =
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
        SSet.opFunctor.map
          (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) K) := by
  rw [Iso.comp_inv_eq]
  change LeanFormalizations.Quasicategories.simplicialJoinInr K.op (Δ[0] : SSet.{u}) =
    (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
    SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) K) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 K.op ×ₘ (stdSimplex.opIso.{u} ⦋0⦌).hom)
  rw [← Category.assoc (SSet.opFunctor.map _),
    LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private theorem posetRightCone_eq_oppositeLimitCone {P : Type u} [PartialOrder P]
    (Q : P → Prop) (u : P) :
    simplicialJoinBifunctor.map ((nerveOpOpIso (posetSubBelow Q u)).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        posetRightCone Q u =
      oppositeLimitConeDiagram (posetCone Q u) ≫ (nerveOpOpIso P).hom := by
  apply nerve_poset_hom_ext'
  intro z
  rcases simplicialJoin_vertex_mem_range (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) z with
    ⟨x, rfl⟩ | ⟨y, rfl⟩
  · have hL : simplicialJoinInl (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) ≫
        simplicialJoinBifunctor.map
          ((nerveOpOpIso (posetSubBelow Q u)).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          posetRightCone Q u =
        (nerveOpOpIso (posetSubBelow Q u)).hom ≫ nerveMap (posetSubBelowCovIncl Q u) := by
      rw [← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality,
        Category.assoc, posetRightCone_inl]
    have hR : simplicialJoinInl (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) ≫
        oppositeLimitConeDiagram (posetCone Q u) ≫ (nerveOpOpIso P).hom =
        SSet.opFunctor.map (nerveMap (posetSubBelowIncl Q u)) ≫ (nerveOpOpIso P).hom := by
      rw [← Category.assoc, oppositeLimitConeDiagram, ← Category.assoc]
      have hD : simplicialJoinInl (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) ≫
          (simplicialLeftConeOpIso (nerve (posetSubBelow Q u)ᵒᵖ)).inv =
          SSet.opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ)) :=
        simplicialLeftConeOpIso_inv_diagram _
      rw [hD, Category.assoc, ← SSet.opFunctor.map_comp_assoc, posetCone_inr]
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) x
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) x
    refine h1.trans (Eq.trans ?_ h2.symm)
    refine ComposableArrows.ext₀ ?_
    change (((nerveOpOpIso (posetSubBelow Q u)).hom.app (op ⦋0⦌) x).obj 0).1 =
      ((nerveOpOpIso P).hom.app (op ⦋0⦌)
        ((SSet.opFunctor.map (nerveMap (posetSubBelowIncl Q u))).app (op ⦋0⦌) x)).obj 0
    rw [nerveOpOpIso_hom_vertex, nerveOpOpIso_hom_vertex]
    rfl
  · have hL : simplicialJoinInr (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) ≫
        simplicialJoinBifunctor.map
          ((nerveOpOpIso (posetSubBelow Q u)).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          posetRightCone Q u = SSet.const (posetVertex u) := by
      rw [← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality,
        Category.id_comp, posetRightCone_inr]
    have hR : simplicialJoinInr (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) ≫
        oppositeLimitConeDiagram (posetCone Q u) ≫ (nerveOpOpIso P).hom =
        (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
          SSet.opFunctor.map (SSet.const (posetOpVertex u)) ≫ (nerveOpOpIso P).hom := by
      rw [← Category.assoc, oppositeLimitConeDiagram, ← Category.assoc]
      have hP : simplicialJoinInr (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) ≫
          (simplicialLeftConeOpIso (nerve (posetSubBelow Q u)ᵒᵖ)).inv =
          (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
            SSet.opFunctor.map
              (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ)) :=
        simplicialLeftConeOpIso_inv_point _
      rw [hP, Category.assoc, Category.assoc, ← SSet.opFunctor.map_comp_assoc, posetCone_inl]
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) y
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) y
    refine h1.trans (Eq.trans ?_ h2.symm)
    refine ComposableArrows.ext₀ ?_
    change u = ((nerveOpOpIso P).hom.app (op ⦋0⦌) _).obj 0
    rw [nerveOpOpIso_hom_vertex]
    rfl

/-- A poset cone `posetCone Q u ≫ F` is a limit diagram in `C` if and only if the literal opposite
cocone `posetRightCone Q u ≫ presheafOp F` is a colimit diagram in `C.op`. -/
theorem isLimitDiagram_posetCone_iff_isColimitDiagram_op {P : Type u} [PartialOrder P]
    {C : SSet.{u}} [C.Quasicategory] (Q : P → Prop) (F : nerve Pᵒᵖ ⟶ C) (u : P) :
    IsLimitDiagram (posetCone Q u ≫ F) ↔
      IsColimitDiagram (posetRightCone Q u ≫ presheafOp F) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [isLimitDiagram_iff_isColimitDiagram_opposite]
  have hComp : oppositeLimitConeDiagram (posetCone Q u ≫ F) =
      simplicialJoinBifunctor.map
          ((nerveOpOpIso (posetSubBelow Q u)).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (posetRightCone Q u ≫ presheafOp F) := by
    have h1 : oppositeLimitConeDiagram (posetCone Q u ≫ F) =
        oppositeLimitConeDiagram (posetCone Q u) ≫ SSet.opFunctor.map F := by
      unfold oppositeLimitConeDiagram
      rw [SSet.opFunctor.map_comp, Category.assoc]
    calc
      oppositeLimitConeDiagram (posetCone Q u ≫ F)
          = oppositeLimitConeDiagram (posetCone Q u) ≫ SSet.opFunctor.map F := h1
      _ = (oppositeLimitConeDiagram (posetCone Q u) ≫ (nerveOpOpIso P).hom) ≫ presheafOp F := by
            rw [presheafOp, Category.assoc, Iso.hom_inv_id_assoc]
      _ = (simplicialJoinBifunctor.map
            ((nerveOpOpIso (posetSubBelow Q u)).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            posetRightCone Q u) ≫ presheafOp F := by
            rw [posetRightCone_eq_oppositeLimitCone]
      _ = _ := Category.assoc _ _ _
  rw [hComp]
  exact (isColimitDiagram_restrict_iff
    (isCofinal_of_isIso (nerveOpOpIso (posetSubBelow Q u)).hom)
    (posetRightCone Q u ≫ presheafOp F)).symm

/-- **HTT Definition 7.3.3.1 / Remark 7.3.3.2 (colimit-in-`Cᵒᵖ` vs limit-in-`C` equivalence).**
A presheaf `F : nerve (Opens X)ᵒᵖ ⟶ C` satisfies `IsSheaf F` (limit diagrams in `C`) if and only
if it satisfies the literal Definition 7.3.3.1 colimit condition in `Cᵒᵖ`: for every open `U` and
covering sieve `S` on `U`, `posetRightCone (· ∈ S) U ≫ presheafOp F` is a colimit diagram in
`Cᵒᵖ`. -/
theorem isSheaf_iff_isColimitDiagram_op {X : Type u} [TopologicalSpace X] {C : SSet.{u}}
    [C.Quasicategory] (F : nerve (Opens X)ᵒᵖ ⟶ C) :
    IsSheaf F ↔
      ∀ (U : Opens X) (S : Set (Opens X)), IsCoveringSieve U S →
        IsColimitDiagram (posetRightCone (· ∈ S) U ≫ presheafOp F) :=
  forall₃_congr fun U S _ ↦ isLimitDiagram_posetCone_iff_isColimitDiagram_op (· ∈ S) F U

end OppositeColimitSheaf

/-! #### HTT Remark 7.3.3.2: Chosen-Limit Comparison Map Formulation -/

section Remark7332

variable {X : Type u} [TopologicalSpace X] {C : SSet.{u}}

/-- The restricted diagram `N((posetSubBelow (· ∈ S) U)ᵒᵖ) ⟶ C` of a presheaf `F` on a sieve `S`
below `U`. -/
abbrev sievePresheafDiagram (F : nerve (Opens X)ᵒᵖ ⟶ C) (U : Opens X) (S : Set (Opens X)) :
    nerve (posetSubBelow (· ∈ S) U)ᵒᵖ ⟶ C :=
  nerveMap (posetSubBelowIncl (· ∈ S) U) ≫ F

/-- The restriction cone `posetCone (· ∈ S) U ≫ F` extends `sievePresheafDiagram F U S`. -/
theorem simplicialLeftConeDiagram_posetCone_comp (F : nerve (Opens X)ᵒᵖ ⟶ C)
    (U : Opens X) (S : Set (Opens X)) :
    simplicialLeftConeDiagram.app (nerve (posetSubBelow (· ∈ S) U)ᵒᵖ) ≫
        (posetCone (· ∈ S) U ≫ F) =
      sievePresheafDiagram F U S :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) (posetCone_inr (· ∈ S) U))

/-- The apex of `posetCone (· ∈ S) U ≫ F` is `F(U)`. -/
@[simp]
theorem limitConeApex_posetCone_comp (F : nerve (Opens X)ᵒᵖ ⟶ C)
    (U : Opens X) (S : Set (Opens X)) :
    limitConeApex (posetCone (· ∈ S) U ≫ F) = F.app (op ⦋0⦌) (posetOpVertex U) := by
  change (F.app (op ⦋0⦌)) ((posetCone (· ∈ S) U).app (op ⦋0⦌) (simplicialLeftConeVertex _)) = _
  congr 1
  have h := congrArg SSet.yonedaEquiv (posetCone_inl (· ∈ S) U)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
  exact h

/-- **HTT Remark 7.3.3.2 (per-cover chosen-limit formulation).**
Let `F : nerve (Opens X)ᵒᵖ ⟶ C` be a presheaf into a quasicategory `C`, `U : Opens X`, `S` a sieve
on `U`, and `q` a chosen limit cone for the restricted diagram `sievePresheafDiagram F U S`
(`hqLim : IsLimitDiagram q`). Let `e` be any canonical cone morphism from the restriction cone
`posetCone (· ∈ S) U ≫ F` to `q` (which always exists by `exists_coneComparisonEdge`, and whose
projected apex map `F(U) ⟶ limitConeApex q` is unique up to homotopy in `hC` by
`coneComparisonApexEdge_homMk_unique`). Then `posetCone (· ∈ S) U ≫ F` is a limit diagram if and
only if the canonical comparison map `F(U) ⟶ limitConeApex q` is an equivalence in `C`. -/
theorem isLimitDiagram_posetCone_iff_isEquivalence_comparison [C.Quasicategory]
    (F : nerve (Opens X)ᵒᵖ ⟶ C) (U : Opens X) (S : Set (Opens X))
    (q : simplicialLeftCone (nerve (posetSubBelow (· ∈ S) U)ᵒᵖ) ⟶ C)
    (hq : simplicialLeftConeDiagram.app _ ≫ q = sievePresheafDiagram F U S)
    (hqLim : IsLimitDiagram q)
    (e : (simplicialOvercategory (sievePresheafDiagram F U S)).Edge
      (coneVertex (posetCone (· ∈ S) U ≫ F) (simplicialLeftConeDiagram_posetCone_comp F U S))
      (coneVertex q hq)) :
    IsLimitDiagram (posetCone (· ∈ S) U ≫ F) ↔
      IsIso (HomotopyCategory.homMk
        ((coneComparisonApexEdge e).ofEq (limitConeApex_posetCone_comp F U S) rfl)) := by
  refine (isLimitDiagram_iff_isEquivalence_coneComparison hqLim e).trans ?_
  exact ⟨fun h ↦ isIso_homMk_of_edge_eq (coneComparisonApexEdge e)
      ((coneComparisonApexEdge e).ofEq (limitConeApex_posetCone_comp F U S) rfl) rfl h,
    fun h ↦ isIso_homMk_of_edge_eq
      ((coneComparisonApexEdge e).ofEq (limitConeApex_posetCone_comp F U S) rfl)
      (coneComparisonApexEdge e) rfl h⟩

/-- **HTT Remark 7.3.3.2 (chosen-limit sheaf criterion, without assuming all limits in `C`).**
Suppose that for every open subset `U : Opens X` and every covering sieve `S` on `U`, the
restricted diagram `sievePresheafDiagram F U S` admits a limit cone `q U S` in `C`. Then `F` is a
sheaf (`IsSheaf F`) if and only if for every open `U`, covering sieve `S`, and canonical cone
comparison `e` from `posetCone (· ∈ S) U ≫ F` to `q U S`, the natural map
`F(U) ⟶ limitConeApex (q U S)` is an equivalence in `C`. -/
theorem isSheaf_iff_comparisonMap_isEquivalence [C.Quasicategory]
    (F : nerve (Opens X)ᵒᵖ ⟶ C)
    (q : ∀ (U : Opens X) (S : Set (Opens X)), IsCoveringSieve U S →
      (simplicialLeftCone (nerve (posetSubBelow (· ∈ S) U)ᵒᵖ) ⟶ C))
    (hq : ∀ U S (hS : IsCoveringSieve U S),
      simplicialLeftConeDiagram.app _ ≫ q U S hS = sievePresheafDiagram F U S)
    (hqLim : ∀ U S (hS : IsCoveringSieve U S), IsLimitDiagram (q U S hS)) :
    IsSheaf F ↔
      ∀ (U : Opens X) (S : Set (Opens X)) (hS : IsCoveringSieve U S)
        (e : (simplicialOvercategory (sievePresheafDiagram F U S)).Edge
          (coneVertex (posetCone (· ∈ S) U ≫ F) (simplicialLeftConeDiagram_posetCone_comp F U S))
          (coneVertex (q U S hS) (hq U S hS))),
        IsIso (HomotopyCategory.homMk
          ((coneComparisonApexEdge e).ofEq (limitConeApex_posetCone_comp F U S) rfl)) := by
  constructor
  · intro hF U S hS e
    exact (isLimitDiagram_posetCone_iff_isEquivalence_comparison F U S (q U S hS) (hq U S hS)
      (hqLim U S hS) e).1 (hF U S hS)
  · intro hComp U S hS
    obtain ⟨e⟩ := exists_coneComparisonEdge (posetCone (· ∈ S) U ≫ F) (q U S hS)
      (simplicialLeftConeDiagram_posetCone_comp F U S) (hq U S hS) (hqLim U S hS)
    exact (isLimitDiagram_posetCone_iff_isEquivalence_comparison F U S (q U S hS) (hq U S hS)
      (hqLim U S hS) e).2 (hComp U S hS e)

/-- **HTT Remark 7.3.3.2 (unconditional limit-comparison characterization).**
Without assuming that `C` admits any limits beforehand, a presheaf `F : nerve (Opens X)ᵒᵖ ⟶ C` is
a sheaf if and only if for every open `U` and every covering sieve `S` on `U`, the restricted
diagram `sievePresheafDiagram F U S` admits a limit cone `q` in `C` and the canonical comparison
map `F(U) ⟶ limitConeApex q` is an equivalence in `C`. -/
theorem isSheaf_iff_exists_limit_and_comparison [C.Quasicategory]
    (F : nerve (Opens X)ᵒᵖ ⟶ C) :
    IsSheaf F ↔
      ∀ (U : Opens X) (S : Set (Opens X)), IsCoveringSieve U S →
        ∃ (q : simplicialLeftCone (nerve (posetSubBelow (· ∈ S) U)ᵒᵖ) ⟶ C)
          (hq : simplicialLeftConeDiagram.app _ ≫ q = sievePresheafDiagram F U S),
          IsLimitDiagram q ∧
            ∀ (e : (simplicialOvercategory (sievePresheafDiagram F U S)).Edge
              (coneVertex (posetCone (· ∈ S) U ≫ F)
                (simplicialLeftConeDiagram_posetCone_comp F U S))
              (coneVertex q hq)),
              IsIso (HomotopyCategory.homMk
                ((coneComparisonApexEdge e).ofEq (limitConeApex_posetCone_comp F U S) rfl)) := by
  constructor
  · intro hF U S hS
    refine ⟨posetCone (· ∈ S) U ≫ F, simplicialLeftConeDiagram_posetCone_comp F U S,
      hF U S hS, fun e ↦ ?_⟩
    exact (isLimitDiagram_posetCone_iff_isEquivalence_comparison F U S _ _ (hF U S hS) e).1
      (hF U S hS)
  · intro h U S hS
    obtain ⟨q, hq, hqLim, hComp⟩ := h U S hS
    obtain ⟨e⟩ := exists_coneComparisonEdge (posetCone (· ∈ S) U ≫ F) q
      (simplicialLeftConeDiagram_posetCone_comp F U S) hq hqLim
    exact (isLimitDiagram_posetCone_iff_isEquivalence_comparison F U S q hq hqLim e).2 (hComp e)

end Remark7332

/-! ### Section 2: HTT Remark 7.3.3.3 — `Shv(X) = Shv(X; S)` Identification -/

section Remark7333

/-! #### 2.1 The open-cover Grothendieck topology on `nerve (Opens X)` -/

/-- The open-cover ∞-Grothendieck topology on `nerve (Opens X)` (HTT §6.5.4), obtained from
Mathlib's `Opens.grothendieckTopology X` via `infinityGrothendieckTopologyNerveEquiv`. -/
@[expose]
def openGrothendieckTopology (X : Type u) [TopologicalSpace X] :
    InfinityGrothendieckTopology (nerve (Opens X)) :=
  (infinityGrothendieckTopologyNerveEquiv (Opens X)).symm (Opens.grothendieckTopology X)

/-- The set of open subsets supporting an `ObjectSieve` on `U : Opens X`. -/
@[expose]
def objectSieveOpens {X : Type u} [TopologicalSpace X] {U : Opens X}
    (R : ObjectSieve (posetVertex U)) : Set (Opens X) :=
  Set.ofPred fun V ↦
    ∃ v : (simplicialOvercategory
        (SSet.const (posetVertex U) : (Δ[0] : SSet.{u}) ⟶ nerve (Opens X))) _⦋0⦌,
      edgeVertex (overVertexEdge (posetVertex U) v) 0 = posetVertex V ∧
        R.obj (HomotopyCategory.mk v)

/-- The `InfinitySieve` on `nerve P` determined by a lower set `S : Set P`. -/
@[expose]
def infinitySieveOfLowerSet {P : Type u} [PartialOrder P] (S : Set P) (hS : IsLowerSet S) :
    InfinitySieve (nerve P) where
  obj c := (HomotopyCategory.objEquiv c).obj 0 ∈ S
  closed := (InfinitySieve.closed_iff_edges _).2 fun f hf ↦ by
    have hle : (edgeVertex f 0).obj 0 ≤ (edgeVertex f 1).obj 0 := by
      let σ : ComposableArrows P 1 := SSet.yonedaEquiv f
      have h0 : σ.obj 0 = (edgeVertex f 0).obj 0 :=
        congrArg (fun z : ComposableArrows P 0 ↦ z.obj 0) (edge_δ_one f)
      have h1 : σ.obj 1 = (edgeVertex f 1).obj 0 :=
        congrArg (fun z : ComposableArrows P 0 ↦ z.obj 0) (edge_δ_zero f)
      rw [← h0, ← h1]
      exact leOfHom (σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    exact hS hle hf

private theorem nerve_opens_vertex_eq {X : Type u} [TopologicalSpace X]
    (c : (nerve (Opens X)) _⦋0⦌) : c = posetVertex (c.obj 0) :=
  ComposableArrows.ext₀ rfl

private theorem nerve_opens_le_of_edge {X : Type u} [TopologicalSpace X]
    {a b : (nerve (Opens X)) _⦋0⦌} (e : (nerve (Opens X)).Edge a b) :
    a.obj 0 ≤ b.obj 0 := by
  have h0 : e.edge.obj 0 = a.obj 0 :=
    congrArg (fun z : ComposableArrows (Opens X) 0 ↦ z.obj 0) e.src_eq
  have h1 : e.edge.obj 1 = b.obj 0 :=
    congrArg (fun z : ComposableArrows (Opens X) 0 ↦ z.obj 0) e.tgt_eq
  rw [← h0, ← h1]
  exact leOfHom (e.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

private def nerve_opens_edge_of_le {X : Type u} [TopologicalSpace X]
    {V U : Opens X} (h : V ≤ U) :
    (nerve (Opens X)).Edge (posetVertex V) (posetVertex U) :=
  Edge.mk (ComposableArrows.mk₁ (homOfLE h)) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

private theorem nerve_opens_hom_subsingleton {X : Type u} [TopologicalSpace X]
    (a b : (nerve (Opens X)).HomotopyCategory) : Subsingleton (a ⟶ b) := by
  let e : (nerve (Opens X)).HomotopyCategory ≌ Opens X :=
    Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of (Opens X))))
  exact ⟨fun f g ↦ e.functor.map_injective (Subsingleton.elim _ _)⟩

private theorem overVertexEdge_le {X : Type u} [TopologicalSpace X] {U : Opens X}
    (v : (simplicialOvercategory
      (SSet.const (posetVertex U) : (Δ[0] : SSet.{u}) ⟶ nerve (Opens X))) _⦋0⦌) :
    (edgeVertex (overVertexEdge (posetVertex U) v) 0).obj 0 ≤ U := by
  have ht : edgeVertex (overVertexEdge (posetVertex U) v) 1 = posetVertex U := by
    have h := (simplicialOvercategoryVertexEquiv (SSet.const (posetVertex U)) v).property
    have h0 : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
        stdSimplex.δ (0 : Fin 2) := by
      rw [simplicialJoinStdIso_inr 0 0]
      change _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
      congr 1; ext i; fin_cases i; rfl
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ overVertexEdge (posetVertex U) v =
        SSet.const (posetVertex U) := by
      rw [← h0, overVertexEdge, Category.assoc, Iso.hom_inv_id_assoc]
      exact h
    rw [edgeVertex_δ_zero] at h1
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h1
  have hle := nerve_opens_le_of_edge (edgeOfMap (overVertexEdge (posetVertex U) v))
  rw [ht] at hle
  exact hle

private theorem overHomotopyFunctor_sieve_iff {X : Type u} [TopologicalSpace X] {U : Opens X}
    (R : ObjectSieve (posetVertex U)) (V : Opens X) :
    V ∈ objectSieveOpens R ↔
      ∃ h : V ≤ U,
        ((sieveEquivObjectSieve (posetVertex U)).symm R).arrows
          (HomotopyCategory.homMk (nerve_opens_edge_of_le h)) := by
  let S := (sieveEquivObjectSieve (posetVertex U)).symm R
  have hSR : sieveEquivObjectSieve (posetVertex U) S = R :=
    (sieveEquivObjectSieve (posetVertex U)).apply_symm_apply R
  constructor
  · rintro ⟨v, hv0, hvR⟩
    have hle : V ≤ U := by
      have h := overVertexEdge_le v
      rw [hv0] at h
      exact h
    refine ⟨hle, ?_⟩
    have hS : S.arrows ((overHomotopyFunctor (posetVertex U)).obj (HomotopyCategory.mk v)).hom := by
      rw [← hSR] at hvR
      exact hvR
    let a := ((overHomotopyFunctor (posetVertex U)).obj (HomotopyCategory.mk v)).left
    have ha : a = HomotopyCategory.mk (posetVertex V) := by
      change HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const (posetVertex U))).app (op ⦋0⦌) v) = _
      rw [← overVertexEdge_source, hv0]
    let f : HomotopyCategory.mk (posetVertex V) ⟶ HomotopyCategory.mk (posetVertex U) :=
      HomotopyCategory.homMk (nerve_opens_edge_of_le hle)
    have hEq : f = eqToHom ha.symm ≫
        ((overHomotopyFunctor (posetVertex U)).obj (HomotopyCategory.mk v)).hom :=
      (nerve_opens_hom_subsingleton _ _).elim _ _
    change S.arrows f
    rw [hEq]
    exact S.downward_closed hS _
  · rintro ⟨hle, hS⟩
    let e := nerve_opens_edge_of_le hle
    let f : (Δ[1] : SSet.{u}) ⟶ nerve (Opens X) := SSet.yonedaEquiv.symm e.edge
    have hf1 : edgeVertex f 1 = posetVertex U := by
      rw [← edge_δ_zero, Equiv.apply_symm_apply, e.tgt_eq]
    have hf0 : edgeVertex f 0 = posetVertex V := by
      rw [← edge_δ_one, Equiv.apply_symm_apply, e.src_eq]
    obtain ⟨v, hv⟩ := SiteSheaves.exists_overVertexEdge_eq (posetVertex U) f hf1
    refine ⟨v, (congrArg (fun g ↦ edgeVertex g 0) hv).trans hf0, ?_⟩
    rw [← hSR]
    change S.arrows ((overHomotopyFunctor (posetVertex U)).obj (HomotopyCategory.mk v)).hom
    let a := ((overHomotopyFunctor (posetVertex U)).obj (HomotopyCategory.mk v)).left
    have ha : a = HomotopyCategory.mk (posetVertex V) := by
      change HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const (posetVertex U))).app (op ⦋0⦌) v) = _
      rw [← overVertexEdge_source, hv, hf0]
    have hEq : ((overHomotopyFunctor (posetVertex U)).obj (HomotopyCategory.mk v)).hom =
        eqToHom ha ≫ HomotopyCategory.homMk e :=
      (nerve_opens_hom_subsingleton _ _).elim _ _
    rw [hEq]
    exact S.downward_closed hS _

private theorem objectSieveOpens_isLowerSet {X : Type u} [TopologicalSpace X] {U : Opens X}
    (R : ObjectSieve (posetVertex U)) : IsLowerSet (objectSieveOpens R) := by
  intro V W hWV hV
  rw [overHomotopyFunctor_sieve_iff] at hV ⊢
  obtain ⟨hVU, hS⟩ := hV
  refine ⟨hWV.trans hVU, ?_⟩
  have hEq : HomotopyCategory.homMk (nerve_opens_edge_of_le (hWV.trans hVU)) =
      HomotopyCategory.homMk (nerve_opens_edge_of_le hWV) ≫
        HomotopyCategory.homMk (nerve_opens_edge_of_le hVU) :=
    (nerve_opens_hom_subsingleton _ _).elim _ _
  rw [hEq]
  exact ((sieveEquivObjectSieve (posetVertex U)).symm R).downward_closed hS _

private theorem objectSieveOpens_le {X : Type u} [TopologicalSpace X] {U : Opens X}
    (R : ObjectSieve (posetVertex U)) : ∀ V ∈ objectSieveOpens R, V ≤ U := fun V hV ↦
  ((overHomotopyFunctor_sieve_iff R V).1 hV).1

/-- A sieve `R` on `U : Opens X` is covering in `openGrothendieckTopology X` if and only if its
open-subset support `objectSieveOpens R` satisfies `IsCoveringSieve U`. -/
theorem mem_openGrothendieckTopology_iff_isCoveringSieve {X : Type u} [TopologicalSpace X]
    {U : Opens X} (R : ObjectSieve (posetVertex U)) :
    R ∈ (openGrothendieckTopology X).sieves (posetVertex U) ↔
      IsCoveringSieve U (objectSieveOpens R) := by
  let e : (nerve (Opens X)).HomotopyCategory ≌ Opens X :=
    Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of (Opens X))))
  let S : Sieve (HomotopyCategory.mk (posetVertex U)) :=
    (sieveEquivObjectSieve (posetVertex U)).symm R
  have heU : e.functor.obj (HomotopyCategory.mk (posetVertex U)) = U :=
    SiteSheaves.counit_obj_mk₀ U
  have heV (V : Opens X) : e.functor.obj (HomotopyCategory.mk (posetVertex V)) = V :=
    SiteSheaves.counit_obj_mk₀ V
  have hMem : R ∈ (openGrothendieckTopology X).sieves (posetVertex U) ↔
      Sieve.functorPullback e.inverse
          (S.pullback (e.unitInv.app (HomotopyCategory.mk (posetVertex U)))) ∈
        Opens.grothendieckTopology X (e.functor.obj (HomotopyCategory.mk (posetVertex U))) := Iff.rfl
  rw [hMem]
  have hArr : ∀ (V : Opens X) (f : V ⟶ e.functor.obj (HomotopyCategory.mk (posetVertex U))),
      (Sieve.functorPullback e.inverse
          (S.pullback (e.unitInv.app (HomotopyCategory.mk (posetVertex U))))).arrows f ↔
        V ∈ objectSieveOpens R := by
    intro V f
    rw [overHomotopyFunctor_sieve_iff]
    have hVU : V ≤ U := leOfHom (f ≫ eqToHom heU)
    have hInvV : e.inverse.obj V ≅ HomotopyCategory.mk (posetVertex V) :=
      e.inverse.mapIso (eqToIso (heV V).symm) ≪≫
        (e.unitIso.app (HomotopyCategory.mk (posetVertex V))).symm
    change S.arrows (e.inverse.map f ≫ e.unitInv.app (HomotopyCategory.mk (posetVertex U))) ↔ _
    constructor
    · intro hf
      refine ⟨hVU, ?_⟩
      have hEq : HomotopyCategory.homMk (nerve_opens_edge_of_le hVU) =
          hInvV.inv ≫ e.inverse.map f ≫ e.unitInv.app (HomotopyCategory.mk (posetVertex U)) :=
        (nerve_opens_hom_subsingleton _ _).elim _ _
      rw [hEq]
      exact S.downward_closed hf _
    · rintro ⟨_, hS⟩
      have hEq : e.inverse.map f ≫ e.unitInv.app (HomotopyCategory.mk (posetVertex U)) =
          hInvV.hom ≫ HomotopyCategory.homMk (nerve_opens_edge_of_le hVU) :=
        (nerve_opens_hom_subsingleton _ _).elim _ _
      rw [hEq]
      exact S.downward_closed hS _
  rw [Opens.mem_grothendieckTopology]
  constructor
  · intro hcov
    refine ⟨objectSieveOpens_isLowerSet R, objectSieveOpens_le R, fun x hx ↦ ?_⟩
    have hx' : x ∈ e.functor.obj (HomotopyCategory.mk (posetVertex U)) := heU.symm ▸ hx
    obtain ⟨V, f, hf, hxV⟩ := hcov x hx'
    exact Set.mem_iUnion₂.2 ⟨V, (hArr V f).1 hf, hxV⟩
  · intro hcov x hx
    have hxU : x ∈ (U : Set X) := heU ▸ hx
    obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hcov.2.2 hxU)
    have hVU : V ≤ e.functor.obj (HomotopyCategory.mk (posetVertex U)) := heU.symm ▸ hcov.2.1 V hV
    exact ⟨V, homOfLE hVU, (hArr V (homOfLE hVU)).2 hV, hxV⟩

/-- The `ObjectSieve` on `posetVertex U` determined by a lower set `S ⊆ Iic U`. -/
def objectSieveOfLowerSet {X : Type u} [TopologicalSpace X] {U : Opens X}
    (S : Set (Opens X)) (hS : IsLowerSet S) (_hU : ∀ V ∈ S, V ≤ U) :
    ObjectSieve (posetVertex U) :=
  sieveEquivObjectSieve (posetVertex U)
    { arrows := fun d _ ↦ (HomotopyCategory.objEquiv d).obj 0 ∈ S
      downward_closed := fun {d₁ d₂} {_} hd₁ g ↦ by
        obtain ⟨a₁, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective d₁
        obtain ⟨a₂, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective d₂
        obtain ⟨e, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
        exact hS (nerve_opens_le_of_edge e) hd₁ }

private theorem objectSieveOpens_ofLowerSet {X : Type u} [TopologicalSpace X] {U : Opens X}
    (S : Set (Opens X)) (hS : IsLowerSet S) (hU : ∀ V ∈ S, V ≤ U) :
    objectSieveOpens (objectSieveOfLowerSet S hS hU) = S := by
  ext V
  rw [overHomotopyFunctor_sieve_iff]
  let S₀ : Sieve (HomotopyCategory.mk (posetVertex U)) :=
    { arrows := fun d _ ↦ (HomotopyCategory.objEquiv d).obj 0 ∈ S
      downward_closed := fun {d₁ d₂} {_} hd₁ g ↦ by
        obtain ⟨a₁, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective d₁
        obtain ⟨a₂, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective d₂
        obtain ⟨e, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
        exact hS (nerve_opens_le_of_edge e) hd₁ }
  have hS₀ : (sieveEquivObjectSieve (posetVertex U)).symm (objectSieveOfLowerSet S hS hU) = S₀ :=
    (sieveEquivObjectSieve (posetVertex U)).symm_apply_apply S₀
  rw [hS₀]
  exact ⟨fun ⟨_, hV⟩ ↦ hV, fun hV ↦ ⟨hU V hV, hV⟩⟩

/-! #### 2.2 Subterminal representables on `Opens X` and canonicalization of covering maps -/

private theorem isWeaklyContractible_rightMappingSpace_opens {X : Type u} [TopologicalSpace X]
    {V U : Opens X} (h : V ≤ U) :
    IsWeaklyContractible (rightMappingSpace (posetVertex V) (posetVertex U)) := by
  let R := rightMappingSpace (posetVertex V) (posetVertex U)
  have hSub (n : ℕ) : Subsingleton (R _⦋n⦌) :=
    (nerveRightMappingSpaceEquiv (posetVertex V) (posetVertex U) n).injective.subsingleton
  have hNe : Nonempty (R _⦋0⦌) :=
    ⟨(rightMappingSpaceIso (posetVertex V) (posetVertex U)).inv.app (op ⦋0⦌)
      ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _).symm
        (nerve_opens_edge_of_le h))⟩
  obtain ⟨r₀⟩ := hNe
  have hTerm : IsTerminal R :=
    IsTerminal.ofUniqueHom (fun _ ↦ SSet.const r₀) fun _ g ↦ by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro z
      let : Subsingleton (R.obj d) := hSub d.unop.len
      exact Subsingleton.elim _ _
  have : IsIso (stdSimplex.isTerminalObj₀.from R) :=
    isIso_of_isTerminal hTerm stdSimplex.isTerminalObj₀ _
  exact simplicialGeometricWeakEquivalences.of_isIso _

/-- Every representable presheaf `j(U)` on `nerve (Opens X)` is `(-1)`-truncated (subterminal). -/
theorem isTruncatedObject_printedYonedaVertex_opens {X : Type u} [TopologicalSpace X]
    (c : (nerve (Opens X)) _⦋0⦌) :
    IsTruncatedObject (-1) (printedYonedaVertex c) := by
  apply presheaves.isTruncatedObject_of_subterminalValues
  intro d
  by_cases hle : d.obj 0 ≤ c.obj 0
  · have hc : c = posetVertex (c.obj 0) := nerve_opens_vertex_eq c
    have hd : d = posetVertex (d.obj 0) := nerve_opens_vertex_eq d
    have hW : IsWeaklyContractible (rightMappingSpace d c) := by
      rw [hc, hd]
      exact isWeaklyContractible_rightMappingSpace_opens hle
    let : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X))).Quasicategory :=
      (quasicategory_ulift_iff (nerve (Opens X))).2 inferInstance
    let d' : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X))) _⦋0⦌ := ULift.up d
    let c' : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X))) _⦋0⦌ := ULift.up c
    have hLift : IsWeaklyContractible (rightMappingSpace d' c') := by
      have h1 : IsWeaklyContractible
          ((SSet.uliftFunctor.{u + 1, u}).obj (rightMappingSpace d c)) :=
        (isWeaklyContractible_ulift_iff _).2 hW
      exact (isWeaklyContractible_iff_of_iso
        (uliftRightMappingSpaceIso.{u} d c)).1 h1
    have hY : HasSimplicialHomotopyInverse
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (printedYonedaEmbedding (nerve (Opens X))) d' c') :=
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        (printedYonedaEmbedding (nerve (Opens X)))).1
        (printedYonedaEmbedding_isFullyFaithful (nerve (Opens X))) d' c'
    have hR : IsWeaklyContractible
        (LeanFormalizations.Quasicategories.rightMappingSpace (printedYonedaVertex d)
          (printedYonedaVertex c)) := by
      have hS : IsWeaklyContractible
          (LeanFormalizations.Quasicategories.rightMappingSpace d' c') :=
        (isWeaklyContractible_iff_of_iso (rightMappingSpaceIso d' c')).1 hLift
      exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (simplicialGeometricWeakEquivalences_of_homotopyInverse hY)).1 hS
    have hL : IsWeaklyContractible
        (leftMappingSpace (printedYonedaVertex d) (printedYonedaVertex c)) :=
      (ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace _ _).2 hR
    have hK : IsWeaklyContractible (presheaves.kanValue (printedYonedaVertex c) d).obj :=
      (presheaves.isWeaklyContractible_leftMappingSpace_printedYonedaVertex_iff d _).1 hL
    let : (presheaves.kanValue (printedYonedaVertex c) d).obj.KanComplex :=
      (presheaves.kanValue (printedYonedaVertex c) d).property
    let : (Δ[0] : SSet.{u}).KanComplex :=
      (kanComplex_iff_hornFilling _).2 fun _ _ _ ↦
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact isHomotopyTruncated_neg_one_iff.2 (Or.inr
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).1
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hK)))
  · have hEmpty : IsEmpty ((presheaves.kanValue (printedYonedaVertex c) d).obj _⦋0⦌) :=
      not_nonempty_iff.1 fun hne ↦ by
        obtain ⟨g⟩ := (presheaves.nonempty_kanValue_iff_nonempty_edge _ _).1 hne
        obtain ⟨e, -, -, -⟩ := SiteSheaves.exists_edge_yonedaArrow g
        exact hle (nerve_opens_le_of_edge e)
    exact isHomotopyTruncated_of_isEmpty (by decide)

private theorem isEquivalenceEdge_of_isIso_homMk {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (e : C.Edge x y) (he : IsIso (HomotopyCategory.homMk e)) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) := by
  rw [IsEquivalenceEdge]
  exact isIso_homMk_of_edge_eq e
    (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)))
    (Equiv.apply_symm_apply _ _).symm he

private theorem uliftStdIso_inv_natural.{v, w} {d e : SimplexCategory} (f : d ⟶ e) :
    SSet.stdSimplex.map f ≫ (uliftStdIso.{v, w} e).inv =
      (uliftStdIso.{v, w} d).inv ≫ (SSet.uliftFunctor.{w, v}).map (SSet.stdSimplex.map f) := rfl

private theorem stdSimplex_δ_comp_opIso_inv {n : ℕ} (i : Fin (n + 2)) :
    stdSimplex.δ.{u} i ≫ (stdSimplex.opIso.{u} ⦋n + 1⦌).inv =
      (stdSimplex.opIso.{u} ⦋n⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ.{u} i.rev) := by
  have hRev : SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ i.rev := by
    apply SimplexCategory.Hom.ext
    ext k
    have hi : i.val < n + 2 := i.isLt
    have hk : k.val < n + 1 := k.isLt
    change ((i.succAbove k.rev).rev : ℕ) = (i.rev.succAbove k : ℕ)
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_rev]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_rev] at * <;> omega
  change stdSimplex.map (SimplexCategory.δ i) ≫ (stdSimplex.opIso.{u} ⦋n + 1⦌).inv =
    (stdSimplex.opIso.{u} ⦋n⦌).inv ≫ SSet.opFunctor.map (stdSimplex.map (SimplexCategory.δ i.rev))
  simpa only [hRev] using (stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ i))

private theorem isEquivalenceEdge_representedEdge_of_isEquivalenceEdge {C : SSet.{u}}
    [C.Quasicategory] (z : C _⦋0⦌) {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsEquivalenceEdge f) :
    IsEquivalenceEdge (LocalEquivalences.representedEdge z f) := by
  let : C.op.Quasicategory := quasicategory_op
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  let e := uliftStdMapEquiv.{u, u + 1} ⦋1⦌ C.op (edgeOp f)
  let a := Edge.mk' (SSet.yonedaEquiv e)
  have ho := isEquivalenceEdge_op_iff.2 hf
  have hc := (edge_mem_equivalenceCore_iff_isIso_homMk _).2 ho
  have hu : (ULift.up (SSet.yonedaEquiv (edgeOp f)) : (L.obj C.op) _⦋1⦌) ∈
      (equivalenceCore (L.obj C.op)).obj (op ⦋1⦌) :=
    (mem_equivalenceCore_uliftFunctor_iff _).2 hc
  let : IsIso (HomotopyCategory.homMk a) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk a).1 hu
  change IsEquivalenceEdge (e ≫ LocalEquivalences.representedBy z)
  let b := Edge.mk' (SSet.yonedaEquiv (e ≫ LocalEquivalences.representedBy z))
  have he : (a.map (LocalEquivalences.representedBy z)).edge = b.edge :=
    (SSet.yonedaEquiv_comp e (LocalEquivalences.representedBy z)).symm
  apply isIso_homMk_of_edge_eq (a.map (LocalEquivalences.representedBy z)) b he
  rw [← SSet.mapHomotopyCategory_map_homMk]
  exact (SSet.mapHomotopyCategory (LocalEquivalences.representedBy z)).map_isIso
    (HomotopyCategory.homMk a)

private theorem isEquivalenceEdge_representedEdge_of_triangle {C : SSet.{u}} [C.Quasicategory]
    (F : C _⦋0⦌) (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (he : IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ)) :
    IsEquivalenceEdge (LocalEquivalences.representedEdge F (stdSimplex.δ (0 : Fin 3) ≫ σ)) ↔
      IsEquivalenceEdge (LocalEquivalences.representedEdge F (stdSimplex.δ (1 : Fin 3) ≫ σ)) := by
  let : C.op.Quasicategory := quasicategory_op
  let U := SSet.uliftFunctor.{u + 1, u}
  let : (U.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  let τ : (Δ[2] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (uliftStdIso.{u, u + 1} ⦋2⦌).inv ≫
      U.map ((stdSimplex.opIso.{u} ⦋2⦌).inv ≫ SSet.opFunctor.map σ) ≫
      LocalEquivalences.representedBy F
  have hFace (i : Fin 3) :
      stdSimplex.δ i ≫ τ =
        LocalEquivalences.representedEdge F (stdSimplex.δ i.rev ≫ σ) := by
    unfold τ LocalEquivalences.representedEdge edgeOp
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    have hU : stdSimplex.δ i ≫ (uliftStdIso.{u, u + 1} ⦋2⦌).inv =
        (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ U.map (stdSimplex.δ i) :=
      uliftStdIso_inv_natural.{u, u + 1} (SimplexCategory.δ i)
    rw [hU, Category.assoc, Category.assoc, ← U.map_comp_assoc]
    exact congrArg
      (fun t ↦ (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ U.map t ≫ LocalEquivalences.representedBy F)
      (by rw [← Category.assoc, stdSimplex_δ_comp_opIso_inv i, Category.assoc,
        ← SSet.opFunctor.map_comp])
  have hTgt : edgeVertex (stdSimplex.δ (1 : Fin 3) ≫ τ) 1 =
      edgeVertex (stdSimplex.δ (0 : Fin 3) ≫ τ) 1 := by
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      congr 1
    have h1 : SSet.const (X := (Δ[0] : SSet.{u + 1})) (edgeVertex (stdSimplex.δ (1 : Fin 3) ≫ τ) 1) =
        SSet.const (X := (Δ[0] : SSet.{u + 1})) (edgeVertex (stdSimplex.δ (0 : Fin 3) ≫ τ) 1) := by
      rw [← edgeVertex_δ_zero, ← edgeVertex_δ_zero, ← Category.assoc (stdSimplex.δ (0 : Fin 2)),
        ← Category.assoc (stdSimplex.δ (0 : Fin 2)), h0]
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h1
  let e₂ := edgeOfMap (stdSimplex.δ (2 : Fin 3) ≫ τ)
  let e₀ := (edgeOfMap (stdSimplex.δ (0 : Fin 3) ≫ τ)).ofEq (SiteSheaves.edgeVertex_face τ).2.symm rfl
  let e₁ := (edgeOfMap (stdSimplex.δ (1 : Fin 3) ≫ τ)).ofEq (SiteSheaves.edgeVertex_face τ).1.symm hTgt
  let c : Edge.CompStruct e₂ e₀ e₁ :=
    { simplex := SSet.yonedaEquiv τ
      d₂ := (SSet.yonedaEquiv_naturality (SimplexCategory.δ 2) τ).trans rfl
      d₀ := (SSet.yonedaEquiv_naturality (SimplexCategory.δ 0) τ).trans rfl
      d₁ := (SSet.yonedaEquiv_naturality (SimplexCategory.δ 1) τ).trans rfl }
  have hComp : HomotopyCategory.homMk e₂ ≫ HomotopyCategory.homMk e₀ =
      HomotopyCategory.homMk e₁ :=
    HomotopyCategory.homMk_comp_homMk c
  have hF0 : stdSimplex.δ (0 : Fin 3) ≫ τ =
      LocalEquivalences.representedEdge F (stdSimplex.δ (2 : Fin 3) ≫ σ) := hFace 0
  have hF1 : stdSimplex.δ (1 : Fin 3) ≫ τ =
      LocalEquivalences.representedEdge F (stdSimplex.δ (1 : Fin 3) ≫ σ) := hFace 1
  have hF2 : stdSimplex.δ (2 : Fin 3) ≫ τ =
      LocalEquivalences.representedEdge F (stdSimplex.δ (0 : Fin 3) ≫ σ) := hFace 2
  have hIso0 : IsIso (HomotopyCategory.homMk e₀) := by
    have hRaw : IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ τ) :=
      hF0.symm ▸ isEquivalenceEdge_representedEdge_of_isEquivalenceEdge F he
    exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ τ)))
      e₀ rfl hRaw
  have hEq2 : IsEquivalenceEdge (LocalEquivalences.representedEdge F (stdSimplex.δ (0 : Fin 3) ≫ σ)) ↔
      IsIso (HomotopyCategory.homMk e₂) := by
    rw [← hF2, IsEquivalenceEdge]
    exact ⟨isIso_homMk_of_edge_eq _ e₂ rfl, isIso_homMk_of_edge_eq e₂ _ rfl⟩
  have hEq1 : IsEquivalenceEdge (LocalEquivalences.representedEdge F (stdSimplex.δ (1 : Fin 3) ≫ σ)) ↔
      IsIso (HomotopyCategory.homMk e₁) := by
    rw [← hF1, IsEquivalenceEdge]
    exact ⟨isIso_homMk_of_edge_eq _ e₁ rfl, isIso_homMk_of_edge_eq e₁ _ rfl⟩
  rw [hEq2, hEq1]
  constructor
  · intro h2
    rw [← hComp]
    infer_instance
  · intro h1
    rw [← hComp] at h1
    exact IsIso.of_isIso_comp_right (HomotopyCategory.homMk e₂) (HomotopyCategory.homMk e₀)

private theorem supportSieve_of_correspondsToSieve {X : Type u} [TopologicalSpace X] {U : Opens X}
    {R : ObjectSieve (posetVertex U)}
    {w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve (Opens X))}
    (hRw : SiteSheaves.CorrespondsToSieve R w) :
    presheaves.supportSieve (edgeVertex w 0) =
      infinitySieveOfLowerSet (objectSieveOpens R) (objectSieveOpens_isLowerSet R) := by
  apply InfinitySieve.ext
  intro c
  obtain ⟨d, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
  change Nonempty ((presheaves.kanValue (edgeVertex w 0) d).obj _⦋0⦌) ↔
    d.obj 0 ∈ objectSieveOpens R
  constructor
  · intro hd
    obtain ⟨v, hv0, hvR⟩ := hRw.exists_of_nonempty_kanValue d hd
    exact ⟨v, hv0.trans (nerve_opens_vertex_eq d), hvR⟩
  · rintro ⟨v, hv0, hvR⟩
    have h := hRw.nonempty_kanValue hvR
    rw [hv0, ← nerve_opens_vertex_eq d] at h
    exact h

/-- Any two monomorphisms `w₁, w₂` into `j(U)` corresponding to the same sieve `R` on `Opens X`
impose the exact same locality condition on every presheaf `F`. -/
private theorem isEquivalenceEdge_representedEdge_iff_of_same_sieve
    {X : Type u} [TopologicalSpace X] {U : Opens X}
    {R : ObjectSieve (posetVertex U)}
    {w₁ w₂ : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve (Opens X))}
    (hm₁ : IsMonomorphism (edgeOfMap w₁)) (hR₁ : SiteSheaves.CorrespondsToSieve R w₁)
    (hm₂ : IsMonomorphism (edgeOfMap w₂)) (hR₂ : SiteSheaves.CorrespondsToSieve R w₂)
    (F : (presheaves (nerve (Opens X))) _⦋0⦌) :
    IsEquivalenceEdge (LocalEquivalences.representedEdge F w₁) ↔
      IsEquivalenceEdge (LocalEquivalences.representedEdge F w₂) := by
  have hTarget : IsTruncatedObject (-1) (printedYonedaVertex (posetVertex U)) :=
    isTruncatedObject_printedYonedaVertex_opens (posetVertex U)
  have hT₁ : IsTruncatedObject (-1) (edgeVertex w₁ 0) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism (hR₁.1.symm ▸ hTarget) (edgeOfMap w₁)).2 hm₁
  have hT₂ : IsTruncatedObject (-1) (edgeVertex w₂ 0) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism (hR₂.1.symm ▸ hTarget) (edgeOfMap w₂)).2 hm₂
  have hSupp : presheaves.supportSieve (edgeVertex w₁ 0) =
      presheaves.supportSieve (edgeVertex w₂ 0) :=
    (supportSieve_of_correspondsToSieve hR₁).trans (supportSieve_of_correspondsToSieve hR₂).symm
  obtain ⟨iso⟩ := presheaves.iso_of_supportSieve_eq hT₁ hT₂ hSupp
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom iso.hom
  have heIso : IsIso (HomotopyCategory.homMk e) := he.symm ▸ inferInstanceAs (IsIso iso.hom)
  let w₁' : (presheaves (nerve (Opens X))).Edge (edgeVertex w₁ 0)
      (printedYonedaVertex (posetVertex U)) := (edgeOfMap w₁).ofEq rfl hR₁.1
  let w₂' : (presheaves (nerve (Opens X))).Edge (edgeVertex w₂ 0)
      (printedYonedaVertex (posetVertex U)) := (edgeOfMap w₂).ofEq rfl hR₂.1
  have hSub : Subsingleton (HomotopyCategory.mk (edgeVertex w₁ 0) ⟶
      HomotopyCategory.mk (printedYonedaVertex (posetVertex U))) :=
    subterminalHom_subsingleton hTarget (edgeVertex w₁ 0)
  have hComp : HomotopyCategory.homMk e ≫ HomotopyCategory.homMk w₂' =
      HomotopyCategory.homMk w₁' := hSub.elim _ _
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq hComp
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ presheaves (nerve (Opens X)) := SSet.yonedaEquiv.symm t.simplex
  have hd₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]; exact congrArg SSet.yonedaEquiv.symm t.d₂
  have hd₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = w₂ := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    change SSet.yonedaEquiv.symm ((presheaves (nerve (Opens X))).δ 0 t.simplex) = w₂
    rw [t.d₀]
    exact Equiv.symm_apply_apply _ w₂
  have hd₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = w₁ := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    change SSet.yonedaEquiv.symm ((presheaves (nerve (Opens X))).δ 1 t.simplex) = w₁
    rw [t.d₁]
    exact Equiv.symm_apply_apply _ w₁
  have hEq := isEquivalenceEdge_representedEdge_of_triangle F σ
    (hd₂.symm ▸ isEquivalenceEdge_of_isIso_homMk e heIso)
  rw [hd₀, hd₁] at hEq
  exact hEq.symm

/-- Any morphism `w : W ⟶ j(U)` from a subterminal presheaf `W` with support `S` into `j(U)` is
automatically a monomorphism corresponding to `objectSieveOfLowerSet S hS hU`. -/
private theorem mem_coveringSubobjectMaps_of_supportSieve {X : Type u} [TopologicalSpace X]
    {U : Opens X} {S : Set (Opens X)} (hcov : IsCoveringSieve U S)
    {w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve (Opens X))}
    (hW : IsTruncatedObject (-1) (edgeVertex w 0))
    (hSupp : presheaves.supportSieve (edgeVertex w 0) = infinitySieveOfLowerSet S hcov.1)
    (htgt : edgeVertex w 1 = printedYonedaVertex (posetVertex U)) :
    w ∈ SiteSheaves.coveringSubobjectMaps (openGrothendieckTopology X) ∧
      SiteSheaves.CorrespondsToSieve (objectSieveOfLowerSet S hcov.1 hcov.2.1) w := by
  have hTarget : IsTruncatedObject (-1) (printedYonedaVertex (posetVertex U)) :=
    isTruncatedObject_printedYonedaVertex_opens (posetVertex U)
  have hMono : IsMonomorphism (edgeOfMap w) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism (htgt.symm ▸ hTarget) (edgeOfMap w)).1 hW
  let R := objectSieveOfLowerSet S hcov.1 hcov.2.1
  have hRcov : R ∈ (openGrothendieckTopology X).sieves (posetVertex U) :=
    (mem_openGrothendieckTopology_iff_isCoveringSieve R).2
      ((objectSieveOpens_ofLowerSet S hcov.1 hcov.2.1).symm ▸ hcov)
  have hCorr : SiteSheaves.CorrespondsToSieve R w := by
    refine ⟨htgt, fun v ↦ ⟨fun hv ↦ ?_, ?_⟩⟩
    · let d := edgeVertex (overVertexEdge (posetVertex U) v) 0
      have hdS : d.obj 0 ∈ S := by
        have h1 : d.obj 0 ∈ objectSieveOpens R := ⟨v, nerve_opens_vertex_eq d, hv⟩
        rwa [objectSieveOpens_ofLowerSet] at h1
      have hne : Nonempty ((presheaves.kanValue (edgeVertex w 0) d).obj _⦋0⦌) := by
        rw [← presheaves.supportSieve_obj_mk, hSupp]
        exact hdS
      obtain ⟨g⟩ := (presheaves.nonempty_kanValue_iff_nonempty_edge _ _).1 hne
      let w' : (presheaves (nerve (Opens X))).Edge (edgeVertex w 0)
          (printedYonedaVertex (posetVertex U)) := (edgeOfMap w).ofEq rfl htgt
      let yf := SiteSheaves.yonedaArrow (overVertexEdge (posetVertex U) v)
      have hyf0 : edgeVertex yf 0 = printedYonedaVertex d :=
        SiteSheaves.yonedaArrow_vertex _ 0
      have hyf1 : edgeVertex yf 1 = printedYonedaVertex (posetVertex U) := by
        have h1 := (SiteSheaves.yonedaArrow_vertex (overVertexEdge (posetVertex U) v) 1)
        have ht : edgeVertex (overVertexEdge (posetVertex U) v) 1 = posetVertex U := by
          have h := (simplicialOvercategoryVertexEquiv (SSet.const (posetVertex U)) v).property
          have h0 : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
              stdSimplex.δ (0 : Fin 2) := by
            rw [simplicialJoinStdIso_inr 0 0]
            change _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
            congr 1; ext i; fin_cases i; rfl
          have h2 : stdSimplex.δ (0 : Fin 2) ≫ overVertexEdge (posetVertex U) v =
              SSet.const (posetVertex U) := by
            rw [← h0, overVertexEdge, Category.assoc, Iso.hom_inv_id_assoc]
            exact h
          rw [edgeVertex_δ_zero] at h2
          simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h2
        rw [ht] at h1
        exact h1
      let yf' : (presheaves (nerve (Opens X))).Edge (printedYonedaVertex d)
          (printedYonedaVertex (posetVertex U)) := (edgeOfMap yf).ofEq hyf0 hyf1
      have hSub : Subsingleton (HomotopyCategory.mk (printedYonedaVertex d) ⟶
          HomotopyCategory.mk (printedYonedaVertex (posetVertex U))) :=
        subterminalHom_subsingleton hTarget (printedYonedaVertex d)
      obtain ⟨t⟩ := compStruct_of_homMk_comp_eq
        (hSub.elim (HomotopyCategory.homMk g ≫ HomotopyCategory.homMk w')
          (HomotopyCategory.homMk yf'))
      refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_⟩
      · rw [stdSimplex.δ_comp_yonedaEquiv_symm]
        exact (congrArg SSet.yonedaEquiv.symm t.d₀).trans (Equiv.symm_apply_apply _ w)
      · rw [stdSimplex.δ_comp_yonedaEquiv_symm]
        exact (congrArg SSet.yonedaEquiv.symm t.d₁).trans (Equiv.symm_apply_apply _ yf)
    · rintro ⟨σ, h₀, h₁⟩
      have hne := SiteSheaves.nonempty_kanValue_of_triangle h₀ h₁
      rw [← presheaves.supportSieve_obj_mk, hSupp] at hne
      let d := edgeVertex (overVertexEdge (posetVertex U) v) 0
      have hdS : d.obj 0 ∈ objectSieveOpens R := by
        rw [objectSieveOpens_ofLowerSet]
        exact hne
      obtain ⟨hVU, hArr⟩ := (overHomotopyFunctor_sieve_iff R (d.obj 0)).1 hdS
      let SR := (sieveEquivObjectSieve (posetVertex U)).symm R
      have hSR : sieveEquivObjectSieve (posetVertex U) SR = R :=
        (sieveEquivObjectSieve (posetVertex U)).apply_symm_apply R
      rw [← hSR]
      change SR.arrows ((overHomotopyFunctor (posetVertex U)).obj (HomotopyCategory.mk v)).hom
      have ha : ((overHomotopyFunctor (posetVertex U)).obj (HomotopyCategory.mk v)).left =
          HomotopyCategory.mk (posetVertex (d.obj 0)) := by
        change HomotopyCategory.mk
          ((simplicialOvercategoryProjection (SSet.const (posetVertex U))).app (op ⦋0⦌) v) = _
        rw [← overVertexEdge_source]
        exact congrArg HomotopyCategory.mk (nerve_opens_vertex_eq d)
      have hEq : ((overHomotopyFunctor (posetVertex U)).obj (HomotopyCategory.mk v)).hom =
          eqToHom ha ≫ HomotopyCategory.homMk (nerve_opens_edge_of_le hVU) :=
        (nerve_opens_hom_subsingleton _ _).elim _ _
      rw [hEq]
      exact SR.downward_closed hArr _
  exact ⟨⟨hMono, posetVertex U, R, hRcov, hCorr⟩, hCorr⟩

/-! #### 2.3 Colimit-of-representables presentation of `ofSieve` on `Opens X` -/

private theorem mono_nerveMap_posetSubBelowCovIncl {P : Type u} [PartialOrder P]
    (Q : P → Prop) (u : P) :
    Mono (nerveMap (posetSubBelowCovIncl Q u)) := by
  have (d : SimplexCategoryᵒᵖ) : Mono ((nerveMap (posetSubBelowCovIncl Q u)).app d) := by
    rw [mono_iff_injective]
    intro x y hxy
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
    exact Subtype.ext (congrArg (fun σ : ComposableArrows P d.unop.len ↦ σ.obj i) hxy)
  exact NatTrans.mono_of_mono_app _

private theorem exists_sieveColimitCone {X : Type u} [TopologicalSpace X]
    (U : Opens X) (S : Set (Opens X)) (hS : IsLowerSet S) (hU : ∀ V ∈ S, V ≤ U) :
    let A := nerve (Opens X)
    let U₁ := SSet.uliftFunctor.{u + 1, u}
    let K := U₁.obj (nerve (posetSubBelow (· ∈ S) U))
    let d := U₁.map (nerveMap (posetSubBelowCovIncl (· ∈ S) U)) ≫ printedYonedaEmbedding A
    let W := presheaves.ofSieve (infinitySieveOfLowerSet S hS)
    ∃ q : simplicialRightCone K ⟶ presheaves A,
      simplicialRightConeDiagram.app K ≫ q = d ∧
      simplicialRightConePoint.app K ≫ q = SSet.const W ∧
      IsColimitDiagram q := by
  dsimp only
  let A := nerve (Opens X)
  let U₁ := SSet.uliftFunctor.{u + 1, u}
  let ι := nerveMap (posetSubBelowCovIncl (· ∈ S) U)
  let K := U₁.obj (nerve (posetSubBelow (· ∈ S) U))
  let W := presheaves.ofSieve (infinitySieveOfLowerSet S hS)
  let I := printedYonedaDensityIndex A W
  let pRaw : I ⟶ U₁.obj A :=
    PointwiseKanExtension.linkProjection (printedYonedaEmbedding A) (SSet.const W)
  have hMono : Mono (U₁.map ι) := by
    have : Mono ι := mono_nerveMap_posetSubBelowCovIncl (· ∈ S) U
    infer_instance
  -- Every vertex of `I` lies over `S ⊆ Iic U`, so `pRaw` factors through `U₁.map ι`:
  have hMem (n : SimplexCategoryᵒᵖ) (z : I.obj n) (i : Fin (n.unop.len + 1)) :
      ((pRaw.app n z).down.obj i ≤ U) ∧ ((pRaw.app n z).down.obj i ∈ S) := by
    let v : ⦋0⦌ ⟶ n.unop := SimplexCategory.const ⦋0⦌ n.unop i
    let z0 : I _⦋0⦌ := I.map v.op z
    have hv : (pRaw.app (op ⦋0⦌) z0).down.obj 0 = (pRaw.app n z).down.obj i := by
      have hnat := pRaw.naturality_apply v.op z
      exact congrArg (fun a : (U₁.obj A) _⦋0⦌ ↦ a.down.obj 0) hnat
    have hEdge : Nonempty ((presheaves A).Edge (printedYonedaVertex (pRaw.app (op ⦋0⦌) z0).down) W) := by
      let leg := PointwiseKanExtension.linkEvaluation (printedYonedaEmbedding A)
        (SSet.const (X := (Δ[0] : SSet.{u + 1})) W)
      let f0 : (Δ[0] : SSet.{u + 1}) ⟶ I := SSet.yonedaEquiv.symm z0
      let E : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A :=
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (f0 ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ leg
      have ha : stdSimplex.δ (1 : Fin 2) ≫ E =
          SSet.const (printedYonedaVertex (pRaw.app (op ⦋0⦌) z0).down) := by
        have h1 : stdSimplex.δ (1 : Fin 2) =
            simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom := by
          rw [simplicialJoinStdIso_inl 0 0]
          change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = _
          congr 1; ext j; fin_cases j; rfl
        rw [h1]
        dsimp only [E]
        have hf0 : f0 = SSet.const z0 := SSet.yonedaEquiv_symm_zero z0
        rw [Category.assoc, Iso.hom_inv_id_assoc,
          ← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality,
          Category.assoc, PointwiseKanExtension.linkEvaluation_inl,
          ← Category.assoc, hf0, SSet.const_comp, SSet.const_comp]
        rfl
      have hb : stdSimplex.δ (0 : Fin 2) ≫ E = SSet.const W := by
        have h0 : stdSimplex.δ (0 : Fin 2) =
            simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom := by
          rw [simplicialJoinStdIso_inr 0 0]
          change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = _
          congr 1; ext j; fin_cases j; rfl
        rw [h0]
        dsimp only [E]
        rw [Category.assoc, Iso.hom_inv_id_assoc,
          ← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality,
          Category.id_comp, PointwiseKanExtension.linkEvaluation_inr]
      exact ⟨(edgeOfMap E).ofEq
        (by
          rw [edgeVertex_δ_one] at ha
          simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv ha)
        (by
          rw [edgeVertex_δ_zero] at hb
          simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hb)⟩
    have hInS : ((pRaw.app (op ⦋0⦌) z0).down).obj 0 ∈ S := by
      have hne := (presheaves.nonempty_kanValue_iff_nonempty_edge W _).2 hEdge
      rw [← presheaves.supportSieve_obj_mk, presheaves.supportSieve_ofSieve] at hne
      exact hne
    rw [hv] at hInS
    exact ⟨hU _ hInS, hInS⟩
  let pS : I ⟶ K :=
    { app := fun n ↦ ↾fun z ↦ ULift.up
        { obj := fun i ↦ ⟨(pRaw.app n z).down.obj i, hMem n z i⟩
          map := fun f ↦ homOfLE (leOfHom ((pRaw.app n z).down.map f))
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      naturality := fun n m f ↦ by
        apply ConcreteCategory.hom_ext
        intro z
        apply ULift.ext
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        apply Subtype.ext
        exact congrArg (fun a : (U₁.obj A).obj m ↦ a.down.obj i) (pRaw.naturality_apply f z) }
  have hpS : pS ≫ U₁.map ι = pRaw := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    apply ULift.ext
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hPb : IsPullback (𝟙 I) pS pRaw (U₁.map ι) := by
    refine IsPullback.mk' ((Category.id_comp _).trans hpS.symm) ?_ ?_
    · intro T f g hfg _; simpa only [Category.comp_id] using hfg
    · intro T f g hfg
      refine ⟨f, Category.comp_id f, ?_⟩
      apply (cancel_mono (U₁.map ι)).1
      rw [Category.assoc, hpS]
      exact hfg
  have hpRawR : rightFibrations pRaw :=
    rightFibrations.of_isPullback
      (IsPullback.of_hasPullback (simplicialOvercategoryProjection (SSet.const W))
        (printedYonedaEmbedding A))
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection (SSet.const W)))
  have hpSR : IsRightFibration pS :=
    (isRightFibration_iff_rightFibrations pS).2 (rightFibrations.of_isPullback hPb hpRawR)
  have hTriv : trivialKanFibrations pS := by
    apply trivialKanFibrations_of_isRightFibration_of_contractibleFibers pS hpSR
    intro t
    let k : K _⦋0⦌ := SSet.yonedaEquiv t
    have ht : SSet.const k = t := (SSet.yonedaEquiv_symm_zero k).symm.trans (Equiv.symm_apply_apply _ t)
    rw [← ht]
    let V : Opens X := (k.down.obj 0).1
    have hVS : V ∈ S := (k.down.obj 0).2.2
    have hpb_k : IsPullback
        (pullback.fst pS (SSet.const (X := (Δ[0] : SSet.{u + 1})) k) ≫
          pullback.fst (simplicialOvercategoryProjection (SSet.const W)) (printedYonedaEmbedding A))
        (pullback.snd pS (SSet.const (X := (Δ[0] : SSet.{u + 1})) k))
        (simplicialOvercategoryProjection (SSet.const W))
        (SSet.const (X := (Δ[0] : SSet.{u + 1})) (printedYonedaVertex (posetVertex V))) := by
      have h1 := (IsPullback.of_hasPullback pS (SSet.const (X := (Δ[0] : SSet.{u + 1})) k)).paste_horiz hPb
      have h2 := h1.paste_horiz
        (IsPullback.of_hasPullback (simplicialOvercategoryProjection (SSet.const W))
          (printedYonedaEmbedding A))
      have hBot : SSet.const (X := (Δ[0] : SSet.{u + 1})) k ≫ U₁.map ι ≫ printedYonedaEmbedding A =
          SSet.const (X := (Δ[0] : SSet.{u + 1})) (printedYonedaVertex (posetVertex V)) := by
        rw [SSet.const_comp]
        congr 1
        apply congrArg ((printedYonedaEmbedding A).app (op ⦋0⦌))
        apply ULift.ext
        exact ComposableArrows.ext₀ rfl
      simpa only [Category.id_comp, Category.assoc, hBot] using h2
    let e_k : pullback pS (SSet.const (X := (Δ[0] : SSet.{u + 1})) k) ≅
        LeanFormalizations.Quasicategories.rightMappingSpace
          (printedYonedaVertex (posetVertex V)) W :=
      hpb_k.isoPullback ≪≫
        ClosedComplementSubtopos.overcategoryPointFiberIsoRightMappingSpace
          (printedYonedaVertex (posetVertex V)) W
    have hLwk : IsWeaklyContractible
        (leftMappingSpace (printedYonedaVertex (posetVertex V)) W) := by
      rw [presheaves.isWeaklyContractible_leftMappingSpace_printedYonedaVertex_iff]
      exact SiteSheaves.isWeaklyContractible_kanValue_ofSieve hVS
    have hRwk : IsWeaklyContractible
        (LeanFormalizations.Quasicategories.rightMappingSpace
          (printedYonedaVertex (posetVertex V)) W) :=
      (ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace _ _).1
        hLwk
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (printedYonedaVertex (posetVertex V)) W).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (pullback pS (SSet.const (X := (Δ[0] : SSet.{u + 1})) k)).KanComplex :=
      (kanComplex_iff_hornFilling _).2 fun n i a ↦ by
        obtain ⟨g, hg⟩ := ((kanComplex_iff_hornFilling _).1
          (LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
            (printedYonedaVertex (posetVertex V)) W)) n i (a ≫ e_k.hom)
        exact ⟨g ≫ e_k.inv, by rw [← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
    have htriv_R : trivialKanFibrations (terminal.from
        (LeanFormalizations.Quasicategories.rightMappingSpace
          (printedYonedaVertex (posetVertex V)) W)) :=
      ClosedComplementSubtopos.trivialKanFibrations_terminal_of_kan_isWeaklyContractible hRwk
    have htriv_k : trivialKanFibrations (terminal.from
        (pullback pS (SSet.const (X := (Δ[0] : SSet.{u + 1})) k))) := by
      let arr : Arrow.mk (terminal.from
            (pullback pS (SSet.const (X := (Δ[0] : SSet.{u + 1})) k))) ≅
          Arrow.mk (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace
            (printedYonedaVertex (posetVertex V)) W)) :=
        Arrow.isoMk e_k (Iso.refl _) (terminalIsTerminal.hom_ext _ _)
      exact (trivialKanFibrations.arrow_mk_iso_iff arr).2 htriv_R
    let : (⊤_ SSet.{u + 1}).KanComplex :=
      (kanComplex_iff_hornFilling _).2 fun _ _ _ ↦ ⟨terminal.from _, terminal.hom_ext _ _⟩
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (by
      rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv_k
      exact htriv_k)
  -- Take a section `s : K ⟶ I` of the trivial Kan fibration `pS`:
  have hLift : HasLiftingProperty (initial.to K) pS := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
    exact hTriv (initial.to K) inferInstance
  have hSq : CommSq (initial.to I) (initial.to K) pS (𝟙 K) :=
    ⟨initial.hom_ext _ _⟩
  let s : K ⟶ I := hSq.lift
  have hs : s ≫ pS = 𝟙 K := hSq.fac_right
  have hpSCat : SSet.categoricalEquivalences pS :=
    categoricalEquivalences_of_trivialKanFibrations hTriv
  have hsCat : SSet.categoricalEquivalences s :=
    SSet.categoricalEquivalences.of_postcomp s pS hpSCat
      (hs.symm ▸ SSet.categoricalEquivalences.id_mem K)
  have hsCof : IsCofinal s :=
    isCofinal_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences s hsCat)
  let q : simplicialRightCone K ⟶ presheaves A :=
    simplicialJoinBifunctor.map (s ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ printedYonedaDensityCone A W
  refine ⟨q, ?_, ?_, ?_⟩
  · change simplicialJoinInl K Δ[0] ≫ _ = _
    rw [← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality, Category.assoc]
    have hd := printedYonedaDensityCone_diagram A W
    change simplicialJoinInl I Δ[0] ≫ printedYonedaDensityCone A W = pRaw ≫ printedYonedaEmbedding A at hd
    rw [hd, ← hpS, ← Category.assoc, ← Category.assoc, hs, Category.id_comp]
  · change simplicialJoinInr K Δ[0] ≫ _ = _
    rw [← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality, Category.id_comp]
    exact printedYonedaDensityCone_apex A W
  · exact (isColimitDiagram_restrict_iff hsCof (printedYonedaDensityCone A W)).1
      (isColimitDiagram_printedYonedaDensityCone A W)

/-! #### 2.4 Limit preservation, edge locality, and Yoneda limit transfer -/

private abbrev LiftUp := SSet.uliftFunctor.{u + 2, u + 1}

private theorem isLimitDiagram_ulift {K C : SSet.{u + 1}} [C.Quasicategory]
    (c : simplicialLeftCone K ⟶ C) (hc : IsLimitDiagram c) :
    IsLimitDiagram ((LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K).inv ≫
      LiftUp.map c) := by
  let cLift : simplicialLeftCone (LiftUp.obj K) ⟶ LiftUp.obj C :=
    (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K).inv ≫ LiftUp.map c
  have : (LiftUp.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let e := uliftLeftJoinExtensionsIso.{u + 1, u + 2} (simplicialLeftConeDiagram.app K ≫ c)
  have hcFin : IsFinal (leftJoinExtensions (simplicialLeftConeDiagram.app K ≫ c))
      ((simplicialOvercategoryIsoShared _).hom.app (op ⦋0⦌) (coneVertex c rfl)) :=
    ((isLimitDiagram_iff_isFinal_coneVertex c rfl).1 hc).map_iso
      (simplicialOvercategoryIsoShared _)
  have hLiftFin : IsFinal (LiftUp.obj (leftJoinExtensions (simplicialLeftConeDiagram.app K ≫ c)))
      (ULift.up ((simplicialOvercategoryIsoShared _).hom.app (op ⦋0⦌) (coneVertex c rfl))) :=
    isFinal_uliftFunctor hcFin
  have hEFin := hLiftFin.map_iso (e ≪≫ (simplicialOvercategoryIsoShared _).symm)
  have hInr : simplicialLeftConeDiagram.app (LiftUp.obj K) ≫
      (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K).inv =
      LiftUp.map (simplicialLeftConeDiagram.app K) := by
    rw [Iso.comp_inv_eq]
    exact (LeanFormalizations.Quasicategories.uliftStdJoinIso_inr.{u + 1, u + 2} ⦋0⦌ K).symm
  have hBase : simplicialLeftConeDiagram.app (LiftUp.obj K) ≫ cLift =
      LiftUp.map (simplicialLeftConeDiagram.app K ≫ c) := by
    dsimp only [cLift]
    rw [← Category.assoc, hInr, ← LiftUp.map_comp]
  have hV : coneVertex cLift hBase =
      (e ≪≫ (simplicialOvercategoryIsoShared _).symm).hom.app (op ⦋0⦌)
        (ULift.up ((simplicialOvercategoryIsoShared _).hom.app (op ⦋0⦌) (coneVertex c rfl))) := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [coneVertex, Equiv.apply_symm_apply, ← sharedOvercategoryVertex_right]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, comp_apply, Iso.inv_hom_id_app_apply]
    symm
    change (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K).inv ≫
        LiftUp.map ((simplicialOvercategoryIsoShared _).hom.app (op ⦋0⦌) (coneVertex c rfl)).right ≫
        𝟙 _ = cLift
    rw [Category.comp_id, sharedOvercategoryVertex_right, coneVertex, Equiv.apply_symm_apply]
  exact (isLimitDiagram_iff_isFinal_coneVertex cLift hBase).2 (hV.symm ▸ hEFin)

private theorem sectionRestriction_pullback_comp_iff {E S T B A : SSet.{u}}
    {p : E ⟶ S} (hp : leftFibrations p) (b : T ⟶ S) (f : B ⟶ T) (j : A ⟶ B) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction j p (f ≫ b)) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction j (pullback.snd p b) f) := by
  have hp' : leftFibrations (pullback.snd p b) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p b) hp
  rw [sectionRestriction_iff_baseChange hp (f ≫ b) j,
    sectionRestriction_iff_baseChange hp' f j]
  let sq := (IsPullback.of_hasPullback (pullback.snd p b) f).paste_horiz
    (IsPullback.of_hasPullback p b)
  let hIso : Over.mk (pullback.snd (pullback.snd p b) f) ≅ Over.mk (pullback.snd p (f ≫ b)) :=
    Over.isoMk sq.isoPullback sq.isoPullback_hom_snd
  have hZig : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd (pullback.snd p b) f)) (Over.mk (pullback.snd p (f ≫ b))) :=
    LeftFibrationCovariantZigzag.of_iso hIso
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback p (f ≫ b)) hp)
  exact (hZig.sectionRestriction_iff (𝟙 _) j).symm

private theorem geometric_sectionRestriction_pullback_comp_iff {E S T B A : SSet.{u}}
    {p : E ⟶ S} (hp : leftFibrations p) (b : T ⟶ S) (f : B ⟶ T) (j : A ⟶ B) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction j p (f ≫ b)) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction j (pullback.snd p b) f) := by
  rw [← LocalEquivalences.geometric_restrict_of_pullback p (f ≫ b) j,
    ← LocalEquivalences.geometric_restrict_of_pullback (pullback.snd p b) f j]
  let sq := (IsPullback.of_hasPullback (pullback.snd p b) f).paste_horiz
    (IsPullback.of_hasPullback p b)
  have hP1 : leftFibrations (pullback.snd p (f ≫ b)) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
  have hP2 : leftFibrations (pullback.snd (pullback.snd p b) f) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp)
  let hIso : Over.mk (pullback.snd (pullback.snd p b) f) ≅ Over.mk (pullback.snd p (f ≫ b)) :=
    Over.isoMk sq.isoPullback sq.isoPullback_hom_snd
  have hZig : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd (pullback.snd p b) f)) (Over.mk (pullback.snd p (f ≫ b))) :=
    LeftFibrationCovariantZigzag.of_iso hIso hP1
  exact (LocalEquivalences.geometric_restrict_of_leftZigzag hP2 hP1 hZig (𝟙 _) j).symm

private theorem isLimitDiagram_printedCovariantYonedaRestriction
    {C : SSet.{u + 1}} [C.Quasicategory] (F : C _⦋0⦌) {K : SSet.{u + 1}}
    (c : simplicialLeftCone K ⟶ C.op) (hc : IsLimitDiagram c) :
    IsLimitDiagram ((LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K).inv ≫
      LiftUp.map c ≫ printedCovariantYonedaRestriction (SSet.opObjEquiv.symm F)) := by
  let zOp : C.op _⦋0⦌ := SSet.opObjEquiv.symm F
  let i := realizationSingularCovariantPresentation C.op
  let a := i.app (op ⦋0⦌) (ULift.up zOp)
  let p := simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u + 2}) ⟶ _)
  let q := (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K).inv ≫
    LiftUp.map c ≫ printedCovariantYonedaRestriction zOp
  let cLift : simplicialLeftCone (LiftUp.obj K) ⟶ LiftUp.obj C.op :=
    (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K).inv ≫ LiftUp.map c
  have : C.op.Quasicategory := quasicategory_op
  have : (LiftUp.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  have hLimLift : IsLimitDiagram cLift := isLimitDiagram_ulift c hc
  -- Transport along the categorical equivalence `i` and use `isLimitDiagram_iff_representableSectionRestriction`:
  let B := realizationSingularCategory C.op.op
  have hKan (x y : coherentYonedaLift B) : (x ⟶[SSet.{u + 2}] y).KanComplex :=
    (kanComplex_ulift_iff (x.down ⟶[SSet.{u + 1}] y.down)).2 (rsKan C.op.op x.down y.down)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} (coherentYonedaLift B)) _ _ hKan
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).op.Quasicategory := quasicategory_op
  have hiLim : IsLimitDiagram (cLift ≫ i) :=
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (realizationSingularCovariantPresentation_isCategoricalEquivalence C.op) cLift).2 hLimLift
  have hSec := (isLimitDiagram_iff_representableSectionRestriction (cLift ≫ i)).1 hiLim a
  have hp : leftFibrations p :=
    (isLeftFibration_iff_leftFibrations p).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hZig := printedCovariantYonedaRestriction_zigzag zOp (AreHomotopic.refl _)
  have hBaseSec : HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app (LiftUp.obj K))
        (pullback.snd p i) cLift) :=
    (sectionRestriction_pullback_comp_iff hp i cLift
      (simplicialLeftConeDiagram.app (LiftUp.obj K))).1 hSec
  have hPtSec : HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app (LiftUp.obj K))
        pointedSpacesProjection q) := by
    have h1 := (hZig.sectionRestriction_iff cLift (simplicialLeftConeDiagram.app (LiftUp.obj K))).2
      hBaseSec
    have h2 := (sectionRestriction_pullback_comp_iff leftFibrations_pointedSpacesProjection
      (printedCovariantYonedaRestriction zOp) cLift
      (simplicialLeftConeDiagram.app (LiftUp.obj K))).2 h1
    have hqEq : cLift ≫ printedCovariantYonedaRestriction zOp = q := Category.assoc _ _ _
    exact hqEq ▸ h2
  exact (isLimitDiagram_iff_pointedSectionRestriction q).2 hPtSec

private theorem isEquivalenceEdge_printedCovariantYonedaRestriction_iff
    {C : SSet.{u + 1}} [C.Quasicategory] (F : C _⦋0⦌) (w : (Δ[1] : SSet.{u + 1}) ⟶ C) :
    IsEquivalenceEdge (LocalEquivalences.representedEdge F w) ↔
      IsEquivalenceEdge ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
        LiftUp.map (edgeOp w) ≫
        printedCovariantYonedaRestriction (SSet.opObjEquiv.symm F)) := by
  let : C.op.Quasicategory := quasicategory_op
  let : (LiftUp.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  let zOp : C.op _⦋0⦌ := SSet.opObjEquiv.symm F
  let g : (Δ[1] : SSet.{u + 2}) ⟶ LiftUp.obj C.op :=
    (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ LiftUp.map (edgeOp w)
  let i := realizationSingularCovariantPresentation C.op
  let B := realizationSingularCategory C.op.op
  have hKan (x y : coherentYonedaLift B) : (x ⟶[SSet.{u + 2}] y).KanComplex :=
    (kanComplex_ulift_iff (x.down ⟶[SSet.{u + 1}] y.down)).2 (rsKan C.op.op x.down y.down)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} (coherentYonedaLift B)) _ _ hKan
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).op.Quasicategory := quasicategory_op
  rw [← LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge]
  let p := leftJoinExtensionsProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ C)
  let q := leftJoinExtensionsProjection
    (SSet.const (ULift.up F) : (Δ[0] : SSet.{u + 2}) ⟶ LiftUp.obj C)
  have hp : rightFibrations p := rightFibrations_leftJoinExtensionsProjection _
  have hLift : rightFibrations (LiftUp.map p) := rightFibrations_ulift hp
  let h₀ := LocalEquivalences.isIso_reverseEdgeTransport_iff_geometric p hp w
  let h₁ := LocalEquivalences.geometric_edgeInclusion_ulift p w 0
  let h₂ := (LocalEquivalences.isIso_reverseEdgeTransport_iff_geometric (LiftUp.map p) hLift
      (LocalEquivalences.liftEdge w)).symm.trans
    (LocalEquivalences.isIso_reverseEdgeTransport_iff_geometricRestriction (LiftUp.map p) hLift
      (LocalEquivalences.liftEdge w))
  have hq : (uliftPointOvercategoryIso.{u + 1, u + 2} F).hom ≫ q = LiftUp.map p :=
    uliftPointOvercategoryIso_projection F
  have hw : (uliftPointOvercategoryIso.{u + 1, u + 2} F).inv ≫ LiftUp.map p = q := by
    rw [← hq, Iso.inv_hom_id_assoc]
  have h₃ := geometric_sectionSpaceRestriction_iff_of_targetIso
    (uliftPointOvercategoryIso.{u + 1, u + 2} F).symm hw (LocalEquivalences.liftEdge w)
    (stdSimplex.δ (1 : Fin 2))
  have h₄ := LocalEquivalences.geometric_overSections_iff_opUnder (ULift.up F)
    (LocalEquivalences.liftEdge w)
  rw [LocalEquivalences.liftEdge_op] at h₄
  have hMid : IsIso (LocalEquivalences.nativePrecomposition F w) ↔
      simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2))
          (simplicialUndercategoryProjection (SSet.const (ULift.up zOp) : Δ[0] ⟶ LiftUp.obj C.op)) g) :=
    h₀.trans (h₁.symm.trans (h₂.trans (h₃.symm.trans h₄)))
  rw [hMid]
  have hPres := LocalEquivalences.geometric_underSections_iff_presentation i
    (realizationSingularCovariantPresentation_isCategoricalEquivalence C.op)
    (ULift.up zOp) g (stdSimplex.δ (0 : Fin 2))
  rw [hPres]
  let a := i.app (op ⦋0⦌) (ULift.up zOp)
  let pa := simplicialUndercategoryProjection (SSet.const a : Δ[0] ⟶ _)
  have hpa : leftFibrations pa :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hZig := printedCovariantYonedaRestriction_zigzag zOp (AreHomotopic.refl _)
  rw [LocalEquivalences.isEquivalenceEdge_iff_pointedSections,
    LocalEquivalences.geometric_restrict_iff_of_left leftFibrations_pointedSpacesProjection]
  have hPull1 := geometric_sectionRestriction_pullback_comp_iff hpa i g (stdSimplex.δ (0 : Fin 2))
  have hPull2 := (geometric_sectionRestriction_pullback_comp_iff
    leftFibrations_pointedSpacesProjection (printedCovariantYonedaRestriction zOp) g
    (stdSimplex.δ (0 : Fin 2))).symm
  have hZigSec : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2)) (pullback.snd pa i) g) ↔
      simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2))
          (pullback.snd pointedSpacesProjection (printedCovariantYonedaRestriction zOp)) g) :=
    (LocalEquivalences.geometric_restrict_of_leftZigzag
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        leftFibrations_pointedSpacesProjection)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hpa)
      hZig g (stdSimplex.δ (0 : Fin 2))).symm
  have hgEq : g ≫ printedCovariantYonedaRestriction zOp =
      (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
        LiftUp.map (edgeOp w) ≫ printedCovariantYonedaRestriction zOp :=
    Category.assoc _ _ _
  rw [← hgEq]
  exact hPull1.trans (hZigSec.trans hPull2)

private theorem isLimitDiagram_printedOppositeYonedaRepresentedDiagram_iff
    {A : SSet.{u}} (f : (SSet.uliftFunctor.{u + 1, u}).obj A.op ⟶ spaces.{u})
    {K : SSet.{u + 1}} (c : simplicialLeftCone K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj A.op) :
    IsLimitDiagram (c ≫ f) ↔
      IsLimitDiagram ((LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K).inv ≫
        LiftUp.map c ≫ printedOppositeYonedaRepresentedDiagram A f) := by
  let cLift : simplicialLeftCone (LiftUp.obj K) ⟶
      LiftUp.obj ((SSet.uliftFunctor.{u + 1, u}).obj A.op) :=
    (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K).inv ≫ LiftUp.map c
  let p0 : pullback pointedSpacesProjection (c ≫ f) ⟶ simplicialLeftCone K :=
    pullback.snd pointedSpacesProjection (c ≫ f)
  have hp0 : leftFibrations p0 :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      leftFibrations_pointedSpacesProjection
  have hStep1 : IsLimitDiagram (c ≫ f) ↔
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p0 (𝟙 _)) :=
    (isLimitDiagram_iff_pointedSectionRestriction (c ≫ f)).trans
      (sectionRestriction_iff_baseChange leftFibrations_pointedSpacesProjection (c ≫ f) _)
  -- Compare `uliftLeftConeProjection p0` with `pullback.snd pointedSpacesProjection (cLift ≫ LiftUp.map f ≫ spacesValueUniverseLift)`:
  have hPbLift : LeftFibrationCovariantZigzag
      (Over.mk (uliftLeftConeProjection.{u + 1, u + 2} p0))
      (Over.mk (pullback.snd pointedSpacesProjection
        (cLift ≫ LiftUp.map f ≫ spacesValueUniverseLift))) := by
    let : PreservesLimitsOfShape WalkingCospan LiftUp.{u} := by
      unfold LiftUp SSet.uliftFunctor
      infer_instance
    have sq1 : IsPullback (LiftUp.map (pullback.fst pointedSpacesProjection (c ≫ f)))
        (uliftLeftConeProjection.{u + 1, u + 2} p0)
        (LiftUp.map pointedSpacesProjection.{u}) (cLift ≫ LiftUp.map f) := by
      have h := (IsPullback.of_hasPullback pointedSpacesProjection (c ≫ f)).map LiftUp
      refine h.of_iso (Iso.refl _) (Iso.refl _)
        (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K) (Iso.refl _)
        (by simp) (by simp only [Iso.refl_hom, Category.id_comp, uliftLeftConeProjection,
          liftLeftConeIso]; rfl)
        (by simp) ?_
      simp only [Iso.refl_hom, Category.comp_id, cLift, LiftUp.map_comp, ← Category.assoc]
      rw [Iso.hom_inv_id, Category.id_comp]
    have sq2 := sq1.paste_horiz isPullback_pointedSpacesValueUniverseLift.{u}
    have hEq : (cLift ≫ LiftUp.map f) ≫ spacesValueUniverseLift.{u} =
        cLift ≫ LiftUp.map f ≫ spacesValueUniverseLift.{u} := Category.assoc _ _ _
    let hIso1 : Over.mk (uliftLeftConeProjection.{u + 1, u + 2} p0) ≅
        Over.mk (pullback.snd pointedSpacesProjection.{u + 1}
          ((cLift ≫ LiftUp.map f) ≫ spacesValueUniverseLift.{u})) :=
      Over.isoMk sq2.isoPullback sq2.isoPullback_hom_snd
    exact LeftFibrationCovariantZigzag.of_iso
      (hIso1 ≪≫
        eqToIso (congrArg (fun t ↦ Over.mk (pullback.snd pointedSpacesProjection.{u + 1} t)) hEq))
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        leftFibrations_pointedSpacesProjection)
  have hStep2 : IsLimitDiagram (cLift ≫ LiftUp.map f ≫ spacesValueUniverseLift.{u}) ↔
      IsLimitDiagram (c ≫ f) :=
    (isLimitDiagram_iff_classifiedSectionRestriction_native.{u + 1, u + 1}
      (cLift ≫ LiftUp.map f ≫ spacesValueUniverseLift.{u}) p0 hp0 hPbLift).trans hStep1.symm
  -- Transport along `printedOppositeYonedaRepresentedDiagram_zigzag A f` pulled back along `cLift`:
  have hZigBase := printedOppositeYonedaRepresentedDiagram_zigzag A f
  have hZigCone : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd pointedSpacesProjection
        (cLift ≫ printedOppositeYonedaRepresentedDiagram A f)))
      (Over.mk (pullback.snd pointedSpacesProjection
        (cLift ≫ LiftUp.map f ≫ spacesValueUniverseLift))) := by
    have hPb (g : LiftUp.obj ((SSet.uliftFunctor.{u + 1, u}).obj A.op) ⟶ spaces.{u + 1}) :
        LeftFibrationCovariantZigzag
          ((Over.pullback cLift).obj (Over.mk (pullback.snd pointedSpacesProjection g)))
          (Over.mk (pullback.snd pointedSpacesProjection (cLift ≫ g))) := by
      let sq := (IsPullback.of_hasPullback (pullback.snd pointedSpacesProjection g) cLift).paste_horiz
        (IsPullback.of_hasPullback pointedSpacesProjection g)
      exact LeftFibrationCovariantZigzag.of_iso (Over.isoMk sq.isoPullback sq.isoPullback_hom_snd)
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          leftFibrations_pointedSpacesProjection)
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (hPb _))
      (Relation.EqvGen.trans _ _ _ (zigzag_pullback cLift hZigBase) (hPb _))
  have hStep3 : IsLimitDiagram (cLift ≫ printedOppositeYonedaRepresentedDiagram A f) ↔
      IsLimitDiagram (cLift ≫ LiftUp.map f ≫ spacesValueUniverseLift) := by
    rw [isLimitDiagram_iff_classifiedSectionRestriction _ _ hZigCone,
      ← sectionRestriction_iff_baseChange leftFibrations_pointedSpacesProjection _,
      ← isLimitDiagram_iff_pointedSectionRestriction]
  have hAssoc : cLift ≫ printedOppositeYonedaRepresentedDiagram A f =
      (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K).inv ≫
        LiftUp.map c ≫ printedOppositeYonedaRepresentedDiagram A f := Category.assoc _ _ _
  rw [← hAssoc]
  exact hStep2.symm.trans hStep3.symm

/-! #### 2.5 Main Theorem: `Shv(X) = Shv(X; S)` (HTT Remark 7.3.3.3) -/

/-- For any homeomorphism `e : Y ≃ₜ X` with `Y : Type (u + 1)` (in particular `Y = ULift X`),
the canonical isomorphism `nerve (Opens Y)ᵒᵖ ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)).op`. -/
@[expose]
def nerveOpensOpLiftIso {X : Type u} [TopologicalSpace X]
    {Y : Type (u + 1)} [TopologicalSpace Y] (e : Y ≃ₜ X) :
    nerve (Opens Y)ᵒᵖ ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)).op :=
  nerveOpLiftIso e.opensCongr ≪≫ (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso (Opens X))

/-- The canonical isomorphism between the Chapter 6 presheaf ∞-category `presheaves (nerve (Opens X))`
and the Chapter 7 presheaf ∞-category `(ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u}` for any
homeomorphism `e : Y ≃ₜ X` with `Y : Type (u + 1)`. -/
@[expose]
def presheavesOpensIso {X : Type u} [TopologicalSpace X]
    {Y : Type (u + 1)} [TopologicalSpace Y] (e : Y ≃ₜ X) :
    presheaves (nerve (Opens X)) ≅ (ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u} where
  hom := (pre (nerveOpensOpLiftIso e).hom).app spaces.{u}
  inv := (pre (nerveOpensOpLiftIso e).inv).app spaces.{u}
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id,
      MonoidalClosed.pre_id, NatTrans.id_app]
    rfl
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id,
      MonoidalClosed.pre_id, NatTrans.id_app]

/-- On vertices, `presheavesOpensIso e` precomposes a presheaf with `(nerveOpensOpLiftIso e).hom`. -/
theorem presheavesOpensIso_hom_vertex {X : Type u} [TopologicalSpace X]
    {Y : Type (u + 1)} [TopologicalSpace Y] (e : Y ≃ₜ X)
    (F : (presheaves (nerve (Opens X))) _⦋0⦌) :
    (functionSpaceVertexEquiv (nerve (Opens Y)ᵒᵖ) spaces.{u}).symm
        ((presheavesOpensIso e).hom.app (op ⦋0⦌) F) =
      (nerveOpensOpLiftIso e).hom ≫ presheaves.vertexEquiv (nerve (Opens X)) F := by
  let f := presheaves.vertexEquiv (nerve (Opens X)) F
  have hF : F = functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)).op)
      spaces.{u} f :=
    (Equiv.apply_symm_apply _ F).symm
  apply (functionSpaceVertexEquiv (nerve (Opens Y)ᵒᵖ) spaces.{u}).injective
  rw [Equiv.apply_symm_apply]
  change ((pre (nerveOpensOpLiftIso e).hom).app spaces.{u}).app (op ⦋0⦌) F =
    functionSpaceVertexEquiv (nerve (Opens Y)ᵒᵖ) spaces.{u} ((nerveOpensOpLiftIso e).hom ≫ f)
  rw [hF, SSet.functionSpaceVertexEquiv_pre]

private def liftedRightConeIso (K : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (simplicialRightCone K) ≅
      simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) :=
  uliftJoinIso.{u, u + 1} K Δ[0] ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl _).prod (uliftStdIso.{u, u + 1} ⦋0⦌))

private theorem liftedRightConeIso_inl (K : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).map (simplicialJoinInl K (Δ[0] : SSet.{u})) ≫
      (liftedRightConeIso K).hom =
      simplicialJoinInl ((SSet.uliftFunctor.{u + 1, u}).obj K) (Δ[0] : SSet.{u + 1}) := by
  change (SSet.uliftFunctor.{u + 1, u}).map
      (LeanFormalizations.Quasicategories.simplicialJoinInl K (Δ[0] : SSet.{u})) ≫ _ = _
  rw [liftedRightConeIso, Iso.trans_hom, ← Category.assoc, uliftJoinIso_inl]
  exact (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 _)
    (uliftStdIso.{u, u + 1} ⦋0⦌).hom).trans (Category.id_comp _)

private theorem liftedRightConeIso_inr (K : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).map (simplicialJoinInr K (Δ[0] : SSet.{u})) ≫
      (liftedRightConeIso K).hom =
      (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
        simplicialJoinInr ((SSet.uliftFunctor.{u + 1, u}).obj K) (Δ[0] : SSet.{u + 1}) := by
  change (SSet.uliftFunctor.{u + 1, u}).map
      (LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{u})) ≫ _ = _
  rw [liftedRightConeIso, Iso.trans_hom, ← Category.assoc, uliftJoinIso_inr]
  exact LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 _)
    (uliftStdIso.{u, u + 1} ⦋0⦌).hom

private theorem uliftNerveOp_hom_ext {P : Type u} [PartialOrder P] {K : SSet.{u + 1}}
    {f g : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve P).op}
    (h : ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  let e := (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso P)
  apply (cancel_mono e.inv).1
  apply uliftNerve_hom_ext
  intro x
  exact congrArg (e.inv.app (op ⦋0⦌)) (h x)

private theorem isLimitDiagram_cOp_iff_posetCone
    {X : Type u} [TopologicalSpace X] {Y : Type (u + 1)} [TopologicalSpace Y] (e : Y ≃ₜ X)
    (F : (presheaves (nerve (Opens X))) _⦋0⦌) (U : Opens X) (S : Set (Opens X))
    (cS : simplicialRightCone
        ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (posetSubBelow (· ∈ S) U))) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)))
    (hcBase : simplicialRightConeDiagram.app _ ≫ cS =
      (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (posetSubBelowCovIncl (· ∈ S) U)))
    (hcApex : simplicialRightConePoint.app _ ≫ cS = SSet.const (ULift.up (posetVertex U))) :
    IsLimitDiagram
        ((oppositeCoconeDiagram cS ≫ (liftedOpposite (nerve (Opens X))).inv) ≫
          presheaves.vertexEquiv (nerve (Opens X)) F) ↔
      IsLimitDiagram (posetCone (· ∈ e.opensCongr.symm '' S) (e.opensCongr.symm U) ≫
        ((functionSpaceVertexEquiv (nerve (Opens Y)ᵒᵖ) spaces.{u}).symm
          ((presheavesOpensIso e).hom.app (op ⦋0⦌) F))) := by
  let A := nerve (Opens X)
  let U₁ := SSet.uliftFunctor.{u + 1, u}
  let ι := nerveMap (posetSubBelowCovIncl (· ∈ S) U)
  let KS := U₁.obj (nerve (posetSubBelow (· ∈ S) U))
  let cOp : simplicialLeftCone KS.op ⟶ U₁.obj A.op :=
    oppositeCoconeDiagram cS ≫ (liftedOpposite A).inv
  rw [presheavesOpensIso_hom_vertex e F]
  let S' : Set (Opens Y) := e.opensCongr.symm '' S
  let U' : Opens Y := e.opensCongr.symm U
  let hOrder : posetSubBelow (· ∈ S') U' ≃o posetSubBelow (· ∈ S) U :=
    { toFun := fun v ↦ ⟨e.opensCongr v.1,
        by simpa only [U', OrderIso.apply_symm_apply] using e.opensCongr.monotone v.2.1,
        by
          rcases v.2.2 with ⟨w, hw, hweq⟩
          simpa only [← hweq, OrderIso.apply_symm_apply] using hw⟩
      invFun := fun v ↦ ⟨e.opensCongr.symm v.1, e.opensCongr.symm.monotone v.2.1, ⟨v.1, v.2.2, rfl⟩⟩
      left_inv := fun v ↦ Subtype.ext (e.opensCongr.symm_apply_apply v.1)
      right_inv := fun v ↦ Subtype.ext (e.opensCongr.apply_symm_apply v.1)
      map_rel_iff' := fun {_ _} ↦ e.opensCongr.le_iff_le }
  let eIdx : nerve (posetSubBelow (· ∈ S') U')ᵒᵖ ≅ KS.op :=
    nerveOpLiftIso hOrder ≪≫
      U₁.mapIso (nerveOpIso (posetSubBelow (· ∈ S) U)) ≪≫
      liftedOpposite (nerve (posetSubBelow (· ∈ S) U))
  have hConeEq : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eIdx.hom) ≫ cOp =
      posetCone (· ∈ S') U' ≫ (nerveOpensOpLiftIso e).hom := by
    apply uliftNerveOp_hom_ext
    intro z
    rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 1})
        (nerve (posetSubBelow (· ∈ S') U')ᵒᵖ) z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hL : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow (· ∈ S') U')ᵒᵖ) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eIdx.hom) ≫ cOp =
          SSet.const (ULift.up (SSet.opObjEquiv.symm (posetVertex U))) := by
        rw [← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality, Category.id_comp]
        dsimp only [cOp]
        have hOppApex : simplicialJoinInl (Δ[0] : SSet.{u + 1}) KS.op ≫ oppositeCoconeDiagram cS =
            SSet.const (SSet.opObjEquiv.symm (ULift.up (posetVertex U))) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
          change (oppositeCoconeDiagram cS).app (op ⦋0⦌) (simplicialLeftConeVertex KS.op) = _
          rw [LocalEquivalences.oppositeCocone_apex cS]
          congr 1
          have h1 := congrArg SSet.yonedaEquiv hcApex
          rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h1
        rw [← Category.assoc, hOppApex, SSet.const_comp]
        rfl
      have hR : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow (· ∈ S') U')ᵒᵖ) ≫
          posetCone (· ∈ S') U' ≫ (nerveOpensOpLiftIso e).hom =
          SSet.const (ULift.up (SSet.opObjEquiv.symm (posetVertex U))) := by
        rw [← Category.assoc, posetCone_inl, SSet.const_comp]
        congr 1
        apply ULift.ext
        apply SSet.opObjEquiv.injective
        refine ComposableArrows.ext₀ ?_
        change (SSet.opObjEquiv ((nerveOpIso (Opens X)).hom.app (op ⦋0⦌) _)).obj 0 = U
        rw [nerveOpIso_hom_app_obj]
        exact e.opensCongr.apply_symm_apply U
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) x).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) x).symm
    · have hL : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow (· ∈ S') U')ᵒᵖ) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eIdx.hom) ≫ cOp =
          eIdx.hom ≫ SSet.opFunctor.map (U₁.map ι) ≫ (liftedOpposite A).inv := by
        rw [← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality, Category.assoc]
        dsimp only [cOp]
        have hcBase' : simplicialJoinInl KS Δ[0] ≫ cS = U₁.map ι := hcBase
        rw [← Category.assoc (simplicialJoinInr _ _), oppositeCoconeDiagram_restrict, hcBase']
      have hR : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (posetSubBelow (· ∈ S') U')ᵒᵖ) ≫
          posetCone (· ∈ S') U' ≫ (nerveOpensOpLiftIso e).hom =
          nerveMap (posetSubBelowIncl (· ∈ S') U') ≫ (nerveOpensOpLiftIso e).hom := by
        rw [← Category.assoc, posetCone_inr]
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) y
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) y
      refine h1.trans (Eq.trans ?_ h2.symm)
      apply ULift.ext
      apply SSet.opObjEquiv.injective
      refine ComposableArrows.ext₀ ?_
      dsimp only [eIdx, nerveOpensOpLiftIso, Iso.trans_hom, NatTrans.comp_app, comp_apply,
        liftedOpposite]
      have hL1 := nerveOpIso_hom_app_obj (posetSubBelow (· ∈ S) U)
        (((nerveOpLiftIso hOrder).hom.app (op ⦋0⦌) y).down) 0
      have hR1 := nerveOpIso_hom_app_obj (Opens X)
        (((nerveMap (posetSubBelowIncl (· ∈ S') U') ≫ (nerveOpLiftIso e.opensCongr).hom).app
          (op ⦋0⦌) y).down) 0
      change ((SSet.opObjEquiv ((nerveOpIso (posetSubBelow (· ∈ S) U)).hom.app (op ⦋0⦌)
        ((nerveOpLiftIso hOrder).hom.app (op ⦋0⦌) y).down)).obj 0).1 =
        (SSet.opObjEquiv ((nerveOpIso (Opens X)).hom.app (op ⦋0⦌)
          ((nerveMap (posetSubBelowIncl (· ∈ S') U') ≫ (nerveOpLiftIso e.opensCongr).hom).app
            (op ⦋0⦌) y).down)).obj 0
      rw [hL1, hR1]
      simp [nerveOpLiftIso, hOrder, nerveMap, posetSubBelowIncl]
  have hConeF : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eIdx.hom) ≫
      (cOp ≫ presheaves.vertexEquiv A F) =
      posetCone (· ∈ S') U' ≫ ((nerveOpensOpLiftIso e).hom ≫ presheaves.vertexEquiv A F) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hConeEq).trans (Category.assoc _ _ _))
  have hIff := isLimitDiagram_restrict_iff_of_op_cofinal
    (isCofinal_of_isIso (SSet.opFunctor.map eIdx.hom)) (cOp ≫ presheaves.vertexEquiv A F)
  exact hIff.trans (Eq.mp (congrArg (fun d ↦ IsLimitDiagram _ ↔ IsLimitDiagram d) hConeF) Iff.rfl)

private theorem opObjEquiv_yonedaEquiv_opIso_inv_map {X : SSet.{u}} (v : X _⦋0⦌) :
    SSet.opObjEquiv (SSet.yonedaEquiv ((stdSimplex.opIso.{u} ⦋0⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm v))) = v := by
  rw [SSet.yonedaEquiv_comp]
  have h0 : SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{u} ⦋0⦌).inv) =
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    ext k
    exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  change (SSet.yonedaEquiv.symm v).app (op ⦋0⦌)
    (SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{u} ⦋0⦌).inv)) = v
  rw [h0]
  exact Equiv.apply_symm_apply SSet.yonedaEquiv v

private theorem uliftLeftJoinExtensions_vertex_right {K C : SSet.{u + 1}}
    (p : K ⟶ C) (v0 : (simplicialOvercategory p) _⦋0⦌) :
    (simplicialOvercategoryHomEquiv (LiftUp.map p) Δ[0]
      ((uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫
        LiftUp.map (SSet.yonedaEquiv.symm v0 ≫ (simplicialOvercategoryIsoShared p).hom) ≫
        (uliftLeftJoinExtensionsIso.{u + 1, u + 2} p).hom ≫
        (simplicialOvercategoryIsoShared (LiftUp.map p)).inv)).val =
      (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K).inv ≫
        LiftUp.map (simplicialOvercategoryVertexEquiv p v0).val := by
  have hApp : ((uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫
      LiftUp.map (SSet.yonedaEquiv.symm v0 ≫ (simplicialOvercategoryIsoShared p).hom) ≫
      (uliftLeftJoinExtensionsIso.{u + 1, u + 2} p).hom ≫
      (simplicialOvercategoryIsoShared (LiftUp.map p)).inv) =
    SSet.yonedaEquiv.symm
      ((simplicialOvercategoryIsoShared (LiftUp.map p)).inv.app (op ⦋0⦌)
        ((uliftLeftJoinExtensionsIso.{u + 1, u + 2} p).hom.app (op ⦋0⦌)
          (ULift.up ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) v0)))) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_comp]
    congr 2
    change ((LiftUp.map _).app (op ⦋0⦌) _) = _
    have h1 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm v0 ≫
        (simplicialOvercategoryIsoShared p).hom) =
        (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) v0 := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [← h1]
    rfl
  rw [hApp, ← simplicialOvercategoryVertexEquiv_apply_val, ← sharedOvercategoryVertex_right]
  simp only [Iso.inv_hom_id_app_apply]
  change (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K).inv ≫
      LiftUp.map ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) v0).right ≫ 𝟙 _ = _
  rw [Category.comp_id, sharedOvercategoryVertex_right]

private theorem coconeEdge_mG_endpoint {C : SSet.{u + 1}} {K : SSet.{u + 1}} {d : K ⟶ C}
    (g : LiftUp.obj C.op ⟶ spaces.{u + 1})
    (mOver : (Δ[1] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.opFunctor.map d))
    (j : Fin 2) (c : simplicialRightCone K ⟶ C)
    (hc : simplicialRightConeDiagram.app K ≫ c = d)
    (hcb : simplicialLeftConeDiagram.app (LiftUp.obj K.op) ≫
      ((LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K.op).inv ≫
        LiftUp.map (oppositeCoconeDiagram c) ≫ g) = LiftUp.map (SSet.opFunctor.map d) ≫ g)
    (hj : stdSimplex.δ j ≫ mOver =
      SSet.yonedaEquiv.symm ((simplicialUndercategoryOpIso d).hom.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm ((simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩)))) :
    stdSimplex.δ j ≫
        (((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
          LiftUp.map (mOver ≫ (simplicialOvercategoryIsoShared _).hom) ≫
          (uliftLeftJoinExtensionsIso.{u + 1, u + 2} (SSet.opFunctor.map d)).hom ≫
          (simplicialOvercategoryIsoShared _).inv) ≫
        simplicialOvercategoryChange (LiftUp.map (SSet.opFunctor.map d)) (𝟙 _) g
          (Category.id_comp _)) =
      SSet.yonedaEquiv.symm (coneVertex
        ((LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K.op).inv ≫
          LiftUp.map (oppositeCoconeDiagram c) ≫ g) hcb) := by
  let baseG : LiftUp.obj K.op ⟶ spaces.{u + 1} := LiftUp.map (SSet.opFunctor.map d) ≫ g
  apply (simplicialOvercategoryHomEquiv baseG Δ[0]).injective
  apply Subtype.ext
  have hUδ : stdSimplex.δ j ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv =
      (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫ LiftUp.map (stdSimplex.δ j) := rfl
  have hArg : stdSimplex.δ j ≫
      (((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
        LiftUp.map (mOver ≫ (simplicialOvercategoryIsoShared _).hom) ≫
        (uliftLeftJoinExtensionsIso.{u + 1, u + 2} (SSet.opFunctor.map d)).hom ≫
        (simplicialOvercategoryIsoShared _).inv) ≫
      simplicialOvercategoryChange (LiftUp.map (SSet.opFunctor.map d)) (𝟙 _) g
        (Category.id_comp _)) =
      ((uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫
        LiftUp.map (SSet.yonedaEquiv.symm ((simplicialUndercategoryOpIso d).hom.app (op ⦋0⦌)
          (SSet.opObjEquiv.symm ((simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩))) ≫
          (simplicialOvercategoryIsoShared _).hom) ≫
        (uliftLeftJoinExtensionsIso.{u + 1, u + 2} (SSet.opFunctor.map d)).hom ≫
        (simplicialOvercategoryIsoShared _).inv) ≫
      simplicialOvercategoryChange (LiftUp.map (SSet.opFunctor.map d)) (𝟙 _) g
        (Category.id_comp _) := by
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      hUδ, Category.assoc (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv, ← LiftUp.map_comp,
      ← Category.assoc (stdSimplex.δ j), hj,
      Category.assoc (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv,
      Category.assoc (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv]
    simp only [Category.assoc]
  rw [hArg, simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp]
  have hV1 : (simplicialOvercategoryHomEquiv (LiftUp.map (SSet.opFunctor.map d)) Δ[0]
      ((uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫
        LiftUp.map (SSet.yonedaEquiv.symm ((simplicialUndercategoryOpIso d).hom.app (op ⦋0⦌)
          (SSet.opObjEquiv.symm ((simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩))) ≫
          (simplicialOvercategoryIsoShared _).hom) ≫
        (uliftLeftJoinExtensionsIso.{u + 1, u + 2} (SSet.opFunctor.map d)).hom ≫
        (simplicialOvercategoryIsoShared _).inv)).val =
      (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K.op).inv ≫
        LiftUp.map (oppositeCoconeDiagram c) := by
    rw [uliftLeftJoinExtensions_vertex_right]
    have h := simplicialUndercategoryOpIso_coneDiagram d
      ((simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩)
    rw [Equiv.apply_symm_apply] at h
    rw [h]
  rw [hV1, Category.assoc]
  have hV2 : (simplicialOvercategoryHomEquiv baseG Δ[0]
      (SSet.yonedaEquiv.symm (coneVertex
        ((LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K.op).inv ≫
          LiftUp.map (oppositeCoconeDiagram c) ≫ g) hcb))).val =
      (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K.op).inv ≫
        LiftUp.map (oppositeCoconeDiagram c) ≫ g := by
    have h1 := simplicialOvercategoryVertexEquiv_apply_val baseG (coneVertex _ hcb)
    rw [coneVertex, Equiv.apply_symm_apply] at h1
    exact h1.symm
  exact hV2.symm

private theorem isEquivalenceEdge_printedCovariantYonedaRestriction_of_coconeEdge
    {C : SSet.{u + 1}} [C.Quasicategory] {K : SSet.{u + 1}} {d : K ⟶ C}
    (F : C _⦋0⦌) (q r : simplicialRightCone K ⟶ C)
    (hq : simplicialRightConeDiagram.app K ≫ q = d)
    (hr : simplicialRightConeDiagram.app K ≫ r = d)
    (hqColim : IsColimitDiagram q)
    (eS : (simplicialUndercategory d).Edge
      ((simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩)
      ((simplicialUndercategoryVertexEquiv d).symm ⟨r, hr⟩)) :
    IsEquivalenceEdge ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
        LiftUp.map (edgeOp (SSet.yonedaEquiv.symm
          (eS.map (simplicialUndercategoryProjection d)).edge)) ≫
        printedCovariantYonedaRestriction (SSet.opObjEquiv.symm F)) ↔
      IsLimitDiagram ((LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K.op).inv ≫
        LiftUp.map (oppositeCoconeDiagram r) ≫
        printedCovariantYonedaRestriction (SSet.opObjEquiv.symm F)) := by
  let qV : (simplicialUndercategory d) _⦋0⦌ := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩
  let rV : (simplicialUndercategory d) _⦋0⦌ := (simplicialUndercategoryVertexEquiv d).symm ⟨r, hr⟩
  let wS : (Δ[1] : SSet.{u + 1}) ⟶ C :=
    SSet.yonedaEquiv.symm (eS.map (simplicialUndercategoryProjection d)).edge
  let g := printedCovariantYonedaRestriction (SSet.opObjEquiv.symm F)
  let eOpMap : (Δ[1] : SSet.{u + 1}) ⟶ (simplicialUndercategory d).op :=
    edgeOp (SSet.yonedaEquiv.symm eS.edge)
  let mOver : (Δ[1] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.opFunctor.map d) :=
    eOpMap ≫ (simplicialUndercategoryOpIso d).hom
  let mLift : (Δ[1] : SSet.{u + 2}) ⟶
      simplicialOvercategory (LiftUp.map (SSet.opFunctor.map d)) :=
    (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
      LiftUp.map (mOver ≫ (simplicialOvercategoryIsoShared _).hom) ≫
      (uliftLeftJoinExtensionsIso.{u + 1, u + 2} (SSet.opFunctor.map d)).hom ≫
      (simplicialOvercategoryIsoShared _).inv
  let baseG : LiftUp.obj K.op ⟶ spaces.{u + 1} := LiftUp.map (SSet.opFunctor.map d) ≫ g
  let mG : (Δ[1] : SSet.{u + 2}) ⟶ simplicialOvercategory baseG :=
    mLift ≫ simplicialOvercategoryChange (LiftUp.map (SSet.opFunctor.map d)) (𝟙 _) g
      (Category.id_comp _)
  let cone_r : simplicialLeftCone (LiftUp.obj K.op) ⟶ spaces.{u + 1} :=
    (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K.op).inv ≫
      LiftUp.map (oppositeCoconeDiagram r) ≫ g
  let cone_q : simplicialLeftCone (LiftUp.obj K.op) ⟶ spaces.{u + 1} :=
    (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K.op).inv ≫
      LiftUp.map (oppositeCoconeDiagram q) ≫ g
  have hInrLift : simplicialLeftConeDiagram.app (LiftUp.obj K.op) ≫
      (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ K.op).inv =
      LiftUp.map (simplicialJoinInr Δ[0] K.op) := by
    rw [Iso.comp_inv_eq]
    exact (LeanFormalizations.Quasicategories.uliftStdJoinIso_inr.{u + 1, u + 2} ⦋0⦌ K.op).symm
  have hcrBase : simplicialLeftConeDiagram.app (LiftUp.obj K.op) ≫ cone_r = baseG := by
    dsimp only [cone_r, baseG]
    rw [← Category.assoc, ← Category.assoc, hInrLift, ← LiftUp.map_comp]
    have h1 : simplicialJoinInr Δ[0] K.op ≫ oppositeCoconeDiagram r = SSet.opFunctor.map d :=
      (oppositeCoconeDiagram_restrict r).trans (congrArg SSet.opFunctor.map hr)
    rw [h1]
  have hcqBase : simplicialLeftConeDiagram.app (LiftUp.obj K.op) ≫ cone_q = baseG := by
    dsimp only [cone_q, baseG]
    rw [← Category.assoc, ← Category.assoc, hInrLift, ← LiftUp.map_comp]
    have h1 : simplicialJoinInr Δ[0] K.op ≫ oppositeCoconeDiagram q = SSet.opFunctor.map d :=
      (oppositeCoconeDiagram_restrict q).trans (congrArg SSet.opFunctor.map hq)
    rw [h1]
  have hmG_proj : mG ≫ simplicialOvercategoryProjection baseG =
      (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ LiftUp.map (edgeOp wS) ≫ g := by
    have hIsoProj : (simplicialOvercategoryIsoShared (LiftUp.map (SSet.opFunctor.map d))).inv ≫
        simplicialOvercategoryProjection (LiftUp.map (SSet.opFunctor.map d)) =
        leftJoinExtensionsProjection (LiftUp.map (SSet.opFunctor.map d)) := by
      rw [← simplicialOvercategoryIsoShared_projection, Iso.inv_hom_id_assoc]
    have hProj1 : (eOpMap ≫ (simplicialUndercategoryOpIso d).hom ≫
        (simplicialOvercategoryIsoShared _).hom) ≫
        leftJoinExtensionsProjection (SSet.opFunctor.map d) = edgeOp wS := by
      rw [Category.assoc, Category.assoc, simplicialOvercategoryIsoShared_projection,
        simplicialUndercategoryOpIso_projection]
      dsimp only [eOpMap]
      unfold edgeOp wS
      rw [Category.assoc, ← SSet.opFunctor.map_comp]
      congr 2
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    dsimp only [mG, mLift]
    rw [Category.assoc, simplicialOvercategoryChange_projection,
      Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc (simplicialOvercategoryIsoShared _).inv, hIsoProj,
      ← Category.assoc (uliftLeftJoinExtensionsIso _).hom, uliftLeftJoinExtensionsIso_projection,
      ← LiftUp.map_comp_assoc, hProj1]
  have hmOver1 : stdSimplex.δ (1 : Fin 2) ≫ mOver =
      SSet.yonedaEquiv.symm ((simplicialUndercategoryOpIso d).hom.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm rV)) := by
    dsimp only [mOver, eOpMap, edgeOp]
    have hOp1 : stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.opIso.{u + 1} ⦋1⦌).inv =
        (stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) :=
      stdSimplex_δ_comp_opIso_inv (1 : Fin 2)
    rw [← Category.assoc, ← Category.assoc, hOp1, Category.assoc, Category.assoc,
      ← SSet.opFunctor.map_comp_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, eS.tgt_eq]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp]
    congr 1
    apply SSet.opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact opObjEquiv_yonedaEquiv_opIso_inv_map rV
  have hmOver0 : stdSimplex.δ (0 : Fin 2) ≫ mOver =
      SSet.yonedaEquiv.symm ((simplicialUndercategoryOpIso d).hom.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm qV)) := by
    dsimp only [mOver, eOpMap, edgeOp]
    have hOp0 : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso.{u + 1} ⦋1⦌).inv =
        (stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) :=
      stdSimplex_δ_comp_opIso_inv (0 : Fin 2)
    rw [← Category.assoc, ← Category.assoc, hOp0, Category.assoc, Category.assoc,
      ← SSet.opFunctor.map_comp_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, eS.src_eq]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp]
    congr 1
    apply SSet.opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact opObjEquiv_yonedaEquiv_opIso_inv_map qV
  let eG : (simplicialOvercategory baseG).Edge (coneVertex cone_r hcrBase)
      (coneVertex cone_q hcqBase) :=
    Edge.mk (SSet.yonedaEquiv mG)
      ((SSet.yonedaEquiv_naturality (SimplexCategory.δ 1) mG).trans
        (congrArg SSet.yonedaEquiv (coconeEdge_mG_endpoint g mOver 1 r hr hcrBase hmOver1) |>.trans
          (Equiv.apply_symm_apply _ _)))
      ((SSet.yonedaEquiv_naturality (SimplexCategory.δ 0) mG).trans
        (congrArg SSet.yonedaEquiv (coconeEdge_mG_endpoint g mOver 0 q hq hcqBase hmOver0) |>.trans
          (Equiv.apply_symm_apply _ _)))
  have hqLimG : IsLimitDiagram cone_q :=
    isLimitDiagram_printedCovariantYonedaRestriction F (oppositeCoconeDiagram q)
      ((isColimitDiagram_iff_isLimitDiagram_opposite q).1 hqColim)
  have hApexEq : SSet.yonedaEquiv.symm (coneComparisonApexEdge eG).edge =
      (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ LiftUp.map (edgeOp wS) ≫ g := by
    rw [← hmG_proj]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl
  rw [← hApexEq, ← isLimitDiagram_iff_isEquivalenceEdge_coneComparison hqLimG eG]

/-- Core single-sieve equivalence: for any presheaf `F` on `nerve (Opens X)`, open `U`, and
covering sieve `S` on `U`, `F` is local at `coveringSubobjectMaps` for `(U, S)` if and only if
the lifted poset cone for `(U, S)` in `presheavesOpensIso e F` is a limit diagram in `spaces.{u}`. -/
private theorem isLocal_at_coveringSieve_iff_isLimitDiagram
    {X : Type u} [TopologicalSpace X] {Y : Type (u + 1)} [TopologicalSpace Y] (e : Y ≃ₜ X)
    (F : (presheaves (nerve (Opens X))) _⦋0⦌)
    (U : Opens X) (S : Set (Opens X)) (hcov : IsCoveringSieve U S) :
    (∀ w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve (Opens X)),
        IsMonomorphism (edgeOfMap w) →
        SiteSheaves.CorrespondsToSieve (objectSieveOfLowerSet S hcov.1 hcov.2.1) w →
        IsEquivalenceEdge (LocalEquivalences.representedEdge F w)) ↔
      IsLimitDiagram (posetCone (· ∈ e.opensCongr.symm '' S) (e.opensCongr.symm U) ≫
        ((functionSpaceVertexEquiv (nerve (Opens Y)ᵒᵖ) spaces.{u}).symm
          ((presheavesOpensIso e).hom.app (op ⦋0⦌) F))) := by
  let A := nerve (Opens X)
  let U₁ := SSet.uliftFunctor.{u + 1, u}
  let ι := nerveMap (posetSubBelowCovIncl (· ∈ S) U)
  let KS := U₁.obj (nerve (posetSubBelow (· ∈ S) U))
  let dS : KS ⟶ presheaves A := U₁.map ι ≫ printedYonedaEmbedding A
  let W := presheaves.ofSieve (infinitySieveOfLowerSet S hcov.1)
  -- Step 1: Colimit cocone `qS` with base `dS` and apex `W`:
  obtain ⟨qS, hqBase, hqApex, hqColim⟩ := exists_sieveColimitCone U S hcov.1 hcov.2.1
  -- Step 2: Cocone `rS` with the same base `dS` and apex `j(U)`:
  let cS : simplicialRightCone KS ⟶ U₁.obj A :=
    (liftedRightConeIso (nerve (posetSubBelow (· ∈ S) U))).inv ≫
      U₁.map (posetRightCone (· ∈ S) U)
  let rS : simplicialRightCone KS ⟶ presheaves A := cS ≫ printedYonedaEmbedding A
  have hcBase : simplicialRightConeDiagram.app KS ≫ cS = U₁.map ι := by
    dsimp only [cS]
    rw [← Category.assoc]
    have h1 : simplicialRightConeDiagram.app KS ≫ (liftedRightConeIso _).inv =
        U₁.map (simplicialJoinInl _ (Δ[0] : SSet.{u})) := by
      rw [Iso.comp_inv_eq]
      exact (liftedRightConeIso_inl _).symm
    rw [h1, ← U₁.map_comp, posetRightCone_inl]
  have hcApex : simplicialRightConePoint.app KS ≫ cS = SSet.const (ULift.up (posetVertex U)) := by
    dsimp only [cS]
    rw [← Category.assoc]
    have h1 : simplicialRightConePoint.app KS ≫
        (liftedRightConeIso (nerve (posetSubBelow (· ∈ S) U))).inv =
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
          U₁.map (simplicialJoinInr (nerve (posetSubBelow (· ∈ S) U)) (Δ[0] : SSet.{u})) := by
      rw [Iso.comp_inv_eq, Category.assoc, liftedRightConeIso_inr, Iso.inv_hom_id_assoc]
      rfl
    rw [h1, Category.assoc, ← U₁.map_comp, posetRightCone_inr]
    apply SSet.yonedaEquiv.injective
    rfl
  have hrBase : simplicialRightConeDiagram.app KS ≫ rS = dS := by
    dsimp only [rS, dS]
    rw [← Category.assoc, hcBase]
  have hrApex : simplicialRightConePoint.app KS ≫ rS =
      SSet.const (printedYonedaVertex (posetVertex U)) := by
    dsimp only [rS]
    rw [← Category.assoc, hcApex, SSet.const_comp]
    rfl
  -- Step 3: Canonical cocone morphism `eS : q̃ ⟶ r̃` in `simplicialUndercategory dS`:
  let qV : (simplicialUndercategory dS) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv dS).symm ⟨qS, hqBase⟩
  let rV : (simplicialUndercategory dS) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv dS).symm ⟨rS, hrBase⟩
  have hqInit : LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory dS) qV := by
    have h := (isInfinityColimit_iff_isColimitDiagram dS qV).2 (by
      rw [Equiv.apply_symm_apply]
      exact hqColim)
    exact h
  obtain ⟨eRaw, heSrc, heTgt⟩ := hqInit.exists_hom rV
  let eS : (simplicialUndercategory dS).Edge qV rV := Edge.mk eRaw heSrc heTgt
  let wS : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A :=
    SSet.yonedaEquiv.symm (eS.map (simplicialUndercategoryProjection dS)).edge
  have hwSrc : edgeVertex wS 0 = W := by
    have hproj (c : simplicialRightCone KS ⟶ presheaves A)
        (hc : simplicialRightConeDiagram.app KS ≫ c = dS) (a : (presheaves A) _⦋0⦌)
        (ha : simplicialRightConePoint.app KS ≫ c = SSet.const a) :
        (simplicialUndercategoryProjection dS).app (op ⦋0⦌)
          ((simplicialUndercategoryVertexEquiv dS).symm ⟨c, hc⟩) = a := by
      have h0 : SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv dS).symm ⟨c, hc⟩) ≫
          simplicialUndercategoryProjection dS = simplicialRightConePoint.app KS ≫ c := by
        rw [simplicialUndercategoryProjection_homEquiv]
        have hv : (simplicialUndercategoryHomEquiv dS Δ[0]
            (SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv dS).symm ⟨c, hc⟩))).val = c := by
          have h1 := simplicialUndercategoryVertexEquiv_apply_val dS
            ((simplicialUndercategoryVertexEquiv dS).symm ⟨c, hc⟩)
          rw [Equiv.apply_symm_apply] at h1
          exact h1.symm
        rw [hv]
        rfl
      have h1 := congrArg SSet.yonedaEquiv (h0.trans ha)
      rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h1
    rw [← edge_δ_one, Equiv.apply_symm_apply]
    exact (eS.map (simplicialUndercategoryProjection dS)).src_eq.trans
      (hproj qS hqBase W hqApex)
  have hwTgt : edgeVertex wS 1 = printedYonedaVertex (posetVertex U) := by
    have hproj (c : simplicialRightCone KS ⟶ presheaves A)
        (hc : simplicialRightConeDiagram.app KS ≫ c = dS) (a : (presheaves A) _⦋0⦌)
        (ha : simplicialRightConePoint.app KS ≫ c = SSet.const a) :
        (simplicialUndercategoryProjection dS).app (op ⦋0⦌)
          ((simplicialUndercategoryVertexEquiv dS).symm ⟨c, hc⟩) = a := by
      have h0 : SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv dS).symm ⟨c, hc⟩) ≫
          simplicialUndercategoryProjection dS = simplicialRightConePoint.app KS ≫ c := by
        rw [simplicialUndercategoryProjection_homEquiv]
        have hv : (simplicialUndercategoryHomEquiv dS Δ[0]
            (SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv dS).symm ⟨c, hc⟩))).val = c := by
          have h1 := simplicialUndercategoryVertexEquiv_apply_val dS
            ((simplicialUndercategoryVertexEquiv dS).symm ⟨c, hc⟩)
          rw [Equiv.apply_symm_apply] at h1
          exact h1.symm
        rw [hv]
        rfl
      have h1 := congrArg SSet.yonedaEquiv (h0.trans ha)
      rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h1
    rw [← edge_δ_zero, Equiv.apply_symm_apply]
    exact (eS.map (simplicialUndercategoryProjection dS)).tgt_eq.trans
      (hproj rS hrBase (printedYonedaVertex (posetVertex U)) hrApex)
  have ⟨hwMem, hwCorr⟩ := mem_coveringSubobjectMaps_of_supportSieve hcov
    (hwSrc.symm ▸ presheaves.ofSieve_isTruncatedObject _)
    (hwSrc.symm ▸ presheaves.supportSieve_ofSieve _) hwTgt
  -- Step 4: Reduce the universal quantifier over `w` to our single canonical `wS`:
  have hRed : (∀ w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A,
      IsMonomorphism (edgeOfMap w) →
      SiteSheaves.CorrespondsToSieve (objectSieveOfLowerSet S hcov.1 hcov.2.1) w →
      IsEquivalenceEdge (LocalEquivalences.representedEdge F w)) ↔
      IsEquivalenceEdge (LocalEquivalences.representedEdge F wS) :=
    ⟨fun h ↦ h wS hwMem.1 hwCorr, fun h w hm hR ↦
      (isEquivalenceEdge_representedEdge_iff_of_same_sieve hm hR hwMem.1 hwCorr F).2 h⟩
  rw [hRed, isEquivalenceEdge_printedCovariantYonedaRestriction_iff F wS,
    isEquivalenceEdge_printedCovariantYonedaRestriction_of_coconeEdge F qS rS hqBase hrBase
      hqColim eS]
  -- Step 6: Identify `IsLimitDiagram cone_r` with `IsLimitDiagram (posetCone ... ≫ Φ_e F)`:
  let g := printedCovariantYonedaRestriction (SSet.opObjEquiv.symm F)
  let cOp : simplicialLeftCone KS.op ⟶ U₁.obj A.op :=
    oppositeCoconeDiagram cS ≫ (liftedOpposite A).inv
  have hcrEq :
      (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ KS.op).inv ≫
        LiftUp.map (oppositeCoconeDiagram rS) ≫ g =
      (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u + 1, u + 2} ⦋0⦌ KS.op).inv ≫
        LiftUp.map cOp ≫
        printedOppositeYonedaRepresentedDiagram A (presheaves.vertexEquiv A F) := by
    dsimp only [rS, cOp, g, printedOppositeYonedaRepresentedDiagram,
      printedOppositeYonedaEmbedding]
    have hFv : functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj A.op) spaces.{u}
        (presheaves.vertexEquiv A F) = F :=
      Equiv.apply_symm_apply _ F
    rw [hFv, oppositeCoconeDiagram_postcomp]
    simp only [Category.assoc, ← LiftUp.map_comp_assoc, Iso.inv_hom_id_assoc]
    rfl
  rw [hcrEq, ← isLimitDiagram_printedOppositeYonedaRepresentedDiagram_iff
    (presheaves.vertexEquiv A F) cOp]
  exact isLimitDiagram_cOp_iff_posetCone e F U S cS hcBase hcApex

/-- **HTT Remark 7.3.3.3 (object-level equivalence of sheaf conditions).**
For any topological space `X : Type u`, any homeomorphism `e : Y ≃ₜ X` with `Y : Type (u + 1)`,
and any space-valued presheaf `F : (presheaves (nerve (Opens X))) _⦋0⦌`, `F` satisfies the §6.2.2
Grothendieck-topology sheaf condition (`SiteSheaves.sheavesOnSite (openGrothendieckTopology X)`)
if and only if its transport along `presheavesOpensIso e` satisfies `IsSheaf` of Definition
7.3.3.1. -/
theorem mem_sheavesOnSite_iff_isSheaf {X : Type u} [TopologicalSpace X]
    {Y : Type (u + 1)} [TopologicalSpace Y] (e : Y ≃ₜ X)
    (F : (presheaves (nerve (Opens X))) _⦋0⦌) :
    F ∈ (SiteSheaves.sheavesOnSite (openGrothendieckTopology X)).obj (op ⦋0⦌) ↔
      IsSheaf ((functionSpaceVertexEquiv (nerve (Opens Y)ᵒᵖ) spaces.{u}).symm
        ((presheavesOpensIso e).hom.app (op ⦋0⦌) F)) := by
  rw [SiteSheaves.mem_sheavesOnSite_iff, LocalEquivalences.IsLocal]
  constructor
  · intro hLoc U' S' hcov'
    let U : Opens X := e.opensCongr U'
    let S : Set (Opens X) := e.opensCongr '' S'
    have hcov : IsCoveringSieve U S := by
      refine ⟨?_, ?_, ?_⟩
      · intro a b hab ha
        rcases ha with ⟨a', ha', rfl⟩
        refine ⟨e.opensCongr.symm b, hcov'.1 ?_ ha', e.opensCongr.apply_symm_apply b⟩
        exact e.opensCongr.le_iff_le.1 (by simpa only [OrderIso.apply_symm_apply] using hab)
      · rintro _ ⟨a', ha', rfl⟩
        exact e.opensCongr.monotone (hcov'.2.1 a' ha')
      · intro x hx
        have hx' : e.symm x ∈ (U' : Set Y) := hx
        obtain ⟨V', hV', hxV'⟩ := Set.mem_iUnion₂.1 (hcov'.2.2 hx')
        exact Set.mem_iUnion₂.2 ⟨e.opensCongr V', ⟨V', hV', rfl⟩, hxV'⟩
    have hS' : e.opensCongr.symm '' S = S' := by
      ext V'
      simp only [S, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨W', hW', rfl⟩, hEq⟩
        rw [e.opensCongr.symm_apply_apply] at hEq
        exact hEq ▸ hW'
      · intro hV'
        exact ⟨e.opensCongr V', ⟨V', hV', rfl⟩, e.opensCongr.symm_apply_apply V'⟩
    have hU' : e.opensCongr.symm U = U' := e.opensCongr.symm_apply_apply U'
    rw [← hS', ← hU']
    refine (isLocal_at_coveringSieve_iff_isLimitDiagram e F U S hcov).1 fun w hm hR ↦ ?_
    have hRcov : objectSieveOfLowerSet S hcov.1 hcov.2.1 ∈
        (openGrothendieckTopology X).sieves (posetVertex U) :=
      (mem_openGrothendieckTopology_iff_isCoveringSieve _).2
        ((objectSieveOpens_ofLowerSet S hcov.1 hcov.2.1).symm ▸ hcov)
    exact hLoc w ⟨hm, posetVertex U, objectSieveOfLowerSet S hcov.1 hcov.2.1, hRcov, hR⟩
  · intro hShv w ⟨hm, c, R, hRcov, hRw⟩
    generalize hU : c.obj 0 = U
    have hc : c = posetVertex U := by
      rw [← hU]
      exact nerve_opens_vertex_eq c
    subst hc
    have hcov : IsCoveringSieve U (objectSieveOpens R) :=
      (mem_openGrothendieckTopology_iff_isCoveringSieve R).1 hRcov
    let S := objectSieveOpens R
    have hcov' : IsCoveringSieve (e.opensCongr.symm U) (e.opensCongr.symm '' S) := by
      refine ⟨?_, ?_, ?_⟩
      · intro a b hab ha
        rcases ha with ⟨a', ha', rfl⟩
        refine ⟨e.opensCongr b, hcov.1 ?_ ha', e.opensCongr.symm_apply_apply b⟩
        exact e.opensCongr.symm.le_iff_le.1 (by simpa only [OrderIso.symm_apply_apply] using hab)
      · rintro _ ⟨a', ha', rfl⟩
        exact e.opensCongr.symm.monotone (hcov.2.1 a' ha')
      · intro y hy
        have hy' : e y ∈ (U : Set X) := by
          change y ∈ e ⁻¹' (U : Set X) at hy
          exact hy
        obtain ⟨V, hV, hyV⟩ := Set.mem_iUnion₂.1 (hcov.2.2 hy')
        refine Set.mem_iUnion₂.2 ⟨e.opensCongr.symm V, ⟨V, hV, rfl⟩, ?_⟩
        change y ∈ e ⁻¹' (V : Set X)
        exact hyV
    have hR' : R = objectSieveOfLowerSet S hcov.1 hcov.2.1 := by
      apply (sieveEquivObjectSieve (posetVertex U)).symm.injective
      ext d f
      obtain ⟨a, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective d
      obtain ⟨ef, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
      have hle : a.obj 0 ≤ U := nerve_opens_le_of_edge ef
      have hEq : f = eqToHom (congrArg HomotopyCategory.mk (nerve_opens_vertex_eq a)) ≫
          HomotopyCategory.homMk (nerve_opens_edge_of_le hle) :=
        (nerve_opens_hom_subsingleton _ _).elim _ _
      have h1 : ((sieveEquivObjectSieve (posetVertex U)).symm R).arrows f ↔ a.obj 0 ∈ S := by
        rw [overHomotopyFunctor_sieve_iff]
        constructor
        · intro hf
          refine ⟨hle, ?_⟩
          have hEq' : HomotopyCategory.homMk (nerve_opens_edge_of_le hle) =
              eqToHom (congrArg HomotopyCategory.mk (nerve_opens_vertex_eq a).symm) ≫ f :=
            (nerve_opens_hom_subsingleton _ _).elim _ _
          rw [hEq']
          exact ((sieveEquivObjectSieve (posetVertex U)).symm R).downward_closed hf _
        · rintro ⟨_, hS⟩
          rw [hEq]
          exact ((sieveEquivObjectSieve (posetVertex U)).symm R).downward_closed hS _
      rw [h1]
      let S₀ : Sieve (HomotopyCategory.mk (posetVertex U)) :=
        { arrows := fun d _ ↦ (HomotopyCategory.objEquiv d).obj 0 ∈ S
          downward_closed := fun {d₁ d₂} {_} hd₁ g ↦ by
            obtain ⟨a₁, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective d₁
            obtain ⟨a₂, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective d₂
            obtain ⟨eg, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
            exact hcov.1 (nerve_opens_le_of_edge eg) hd₁ }
      have hS₀ : (sieveEquivObjectSieve (posetVertex U)).symm
          (objectSieveOfLowerSet S hcov.1 hcov.2.1) = S₀ :=
        (sieveEquivObjectSieve (posetVertex U)).symm_apply_apply S₀
      rw [hS₀]
      rfl
    rw [hR'] at hRw
    exact (isLocal_at_coveringSieve_iff_isLimitDiagram e F U S hcov).2
      (hShv (e.opensCongr.symm U) (e.opensCongr.symm '' S) hcov') w hm hRw

/-- **HTT Remark 7.3.3.3 (subcomplex equality on `presheaves (nerve (Opens X))`).**
Under the canonical presheaf isomorphism `presheavesOpensIso e`, `SiteSheaves.sheavesOnSite
(openGrothendieckTopology X)` is literally equal to the preimage of `sheavesOfSpace Y spaces.{u}`. -/
theorem sheavesOnSite_eq_preimage_sheavesOfSpace {X : Type u} [TopologicalSpace X]
    {Y : Type (u + 1)} [TopologicalSpace Y] (e : Y ≃ₜ X) :
    SiteSheaves.sheavesOnSite (openGrothendieckTopology X) =
      (sheavesOfSpace Y spaces.{u}).preimage (presheavesOpensIso e).hom := by
  ext d x
  simp only [Subcomplex.preimage_obj, Set.mem_preimage, SiteSheaves.sheavesOnSite,
    sheavesOfSpace, mem_fullSubcategory_obj]
  refine forall_congr' fun v ↦ ?_
  rw [← NatTrans.naturality_apply]
  let F := (presheaves (nerve (Opens X))).map v.op x
  have h := mem_sheavesOnSite_iff_isSheaf e F
  rw [SiteSheaves.mem_sheavesOnSite_iff] at h
  exact h

/-- **HTT Remark 7.3.3.3 (`Shv(X) ≅ Shv(X; S)` as an isomorphism of simplicial sets).**
For any topological space `X : Type u` and any homeomorphism `e : Y ≃ₜ X` with `Y : Type (u + 1)`,
the Chapter 6 ∞-topos of sheaves on the open-cover site `Shv(X) = sheavesOnSite
(openGrothendieckTopology X)` is canonically isomorphic to the Chapter 7 ∞-category of
space-valued sheaves `Shv(Y; S) = sheavesOfSpace Y spaces.{u}`. -/
def sheavesOnSiteIsoSheavesOfSpace {X : Type u} [TopologicalSpace X]
    {Y : Type (u + 1)} [TopologicalSpace Y] (e : Y ≃ₜ X) :
    (SiteSheaves.sheavesOnSite (openGrothendieckTopology X) : SSet.{u + 1}) ≅
      (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) :=
  let : IsIso ((sheavesOfSpace Y spaces.{u}).fromPreimage (presheavesOpensIso e).hom) :=
    ((sheavesOfSpace Y spaces.{u}).isPullback_fromPreimage
      (presheavesOpensIso e).hom).isIso_fst_of_isIso
  Subcomplex.eqToIso (sheavesOnSite_eq_preimage_sheavesOfSpace e) ≪≫
    asIso ((sheavesOfSpace Y spaces.{u}).fromPreimage (presheavesOpensIso e).hom)

/-- The isomorphism `sheavesOnSiteIsoSheavesOfSpace e` commutes with the full subcategory
inclusions into presheaves. -/
@[reassoc (attr := simp)]
theorem sheavesOnSiteIsoSheavesOfSpace_hom_ι {X : Type u} [TopologicalSpace X]
    {Y : Type (u + 1)} [TopologicalSpace Y] (e : Y ≃ₜ X) :
    (sheavesOnSiteIsoSheavesOfSpace e).hom ≫ (sheavesOfSpace Y spaces.{u}).ι =
      (SiteSheaves.sheavesOnSite (openGrothendieckTopology X)).ι ≫
        (presheavesOpensIso e).hom := by
  dsimp only [sheavesOnSiteIsoSheavesOfSpace, Iso.trans_hom, asIso_hom]
  rw [Category.assoc, Subcomplex.fromPreimage_ι]
  rfl

/-- The inverse isomorphism `(sheavesOnSiteIsoSheavesOfSpace e).inv` also commutes with the full
subcategory inclusions into presheaves. -/
@[reassoc (attr := simp)]
theorem sheavesOnSiteIsoSheavesOfSpace_inv_ι {X : Type u} [TopologicalSpace X]
    {Y : Type (u + 1)} [TopologicalSpace Y] (e : Y ≃ₜ X) :
    (sheavesOnSiteIsoSheavesOfSpace e).inv ≫
        (SiteSheaves.sheavesOnSite (openGrothendieckTopology X)).ι =
      (sheavesOfSpace Y spaces.{u}).ι ≫ (presheavesOpensIso e).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, sheavesOnSiteIsoSheavesOfSpace_hom_ι,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **HTT Remark 7.3.3.3 (canonical `ULift` specialization).**
For any topological space `X : Type u`, `SiteSheaves.sheavesOnSite (openGrothendieckTopology X)`
is canonically isomorphic to `sheavesOfSpace (ULift.{u + 1} X) spaces.{u}`. -/
@[expose]
def sheavesOnSiteIsoSheavesOfSpaceULift (X : Type u) [TopologicalSpace X] :
    (SiteSheaves.sheavesOnSite (openGrothendieckTopology X) : SSet.{u + 1}) ≅
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :=
  sheavesOnSiteIsoSheavesOfSpace (Homeomorph.ulift.{u + 1, u} (X := X))

/-- In particular, `Shv(X) ⟶ Shv(Y; S)` is a categorical equivalence (Joyal equivalence). -/
theorem categoricalEquivalences_sheavesOnSiteToSheavesOfSpace {X : Type u} [TopologicalSpace X]
    {Y : Type (u + 1)} [TopologicalSpace Y] (e : Y ≃ₜ X) :
    SSet.categoricalEquivalences (sheavesOnSiteIsoSheavesOfSpace e).hom :=
  SSet.categoricalEquivalences.of_isIso _

end Remark7333

end

end HigherToposTheory
