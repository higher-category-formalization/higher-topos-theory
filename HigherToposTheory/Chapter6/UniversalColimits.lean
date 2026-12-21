module

public import HigherToposTheory.Chapter6.CartesianTransformations
public import HigherToposTheory.Chapter6.PullbackStableArrowClasses
public import HigherToposTheory.Chapter4.FixedTargetSliceComparison
public import HigherToposTheory.Chapter5.CartesianCocartesianAdjoints
public import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
public import HigherToposTheory.Chapter1.SimplicialCones
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter2.OvercategoryChange
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.CartesianInverseEdges

/-!
# Universal colimits and Cartesian transformations

Formalization of HTT §6.1.1 and §6.1.3 (`6.1.1.2`, `6.1.3.3`, `6.1.3.6`; April 9, 2017,
[PDF p. 550](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=550) and
[PDF pp. 563–565](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=563),
printed pp. 532 and 545–547):

- **Definition 6.1.1.2**: `arrowPullbackCorrespondence`, `slicePullbackCorrespondence`,
  `HasUniversalColimitsOfShape`, and `HasUniversalColimits`, expressing that pullback functors
  `f^* : X_{/S} → X_{/T}` along edges `f : T → S` preserve colimits (formulated both on the
  strict arrow fibers `fixedTargetArrowFiber` and on the join-model overcategories
  `simplicialOvercategory`, proved equivalent via `overcategoryToFixedTargetArrowFiber`).
- **Lemma 6.1.3.3**: `universalColimitsOfShape_tfae` and `hasUniversalColimits_tfae`, proving the
  full five-way equivalence between universal colimits and the four Cartesian-transformation
  criteria `(2)`–`(5)` on fat cones `K▷ ⋄ Δ⁰`, join intervals `K ⋆ Δ¹`, and right cones `K▷`.
- **Lemma 6.1.3.6**: `isInitial_of_edge_to_isInitial`, proving that in an ∞-category with
  pullbacks and universal colimits, any object admitting a morphism `f : x → ∅` to an initial
  object `∅` is itself initial.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (arrowEndpoint leftCylinderEndpoint curry_arrowEndpoint
   ι₀_braiding_eq_leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint
   exists_coherentCylinder_of_functionSpaceIsoClass_eq)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Homotopy invariance of colimit and limit diagrams, fixed-target slice colimits, and
uniqueness of Cartesian cylinders -/

/-- Endpoint vertex of an edge `f : Δ[1] ⟶ X` as a point `Δ[0] ⟶ X`: `0` is source, `1` is target. -/
abbrev edgeEndpointPoint {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) :
    (Δ[0] : SSet.{u}) ⟶ X :=
  SSet.const (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))

theorem edgeEndpointPoint_zero {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    edgeEndpointPoint f 0 = stdSimplex.δ (1 : Fin 2) ≫ f := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
  congr 1
  apply SSet.stdSimplex.objEquiv.injective
  ext i; fin_cases i; rfl

theorem edgeEndpointPoint_one {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    edgeEndpointPoint f 1 = stdSimplex.δ (0 : Fin 2) ≫ f := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
  congr 1
  apply SSet.stdSimplex.objEquiv.injective
  ext i; fin_cases i; rfl

private def pointIhomIso (C : SSet.{u}) : (ihom (Δ[0] : SSet.{u})).obj C ≅ C :=
  Yoneda.fullyFaithful.preimageIso
    (NatIso.ofComponents (fun T ↦
      (((ihom.adjunction (Δ[0] : SSet.{u})).homEquiv T.unop C).symm.trans
        (Equiv.ofBijective (fun g ↦ lift (stdSimplex.isTerminalObj₀.from T.unop) (𝟙 T.unop) ≫ g)
          ⟨fun g₁ g₂ h ↦ by
            have hEq : snd (Δ[0] : SSet.{u}) T.unop ≫
                lift (stdSimplex.isTerminalObj₀.from T.unop) (𝟙 T.unop) = 𝟙 _ := by
              apply CartesianMonoidalCategory.hom_ext
              · exact stdSimplex.isTerminalObj₀.hom_ext _ _
              · simp
            simpa [← Category.assoc, hEq] using congrArg (snd (Δ[0] : SSet.{u}) T.unop ≫ ·) h,
           fun h ↦ ⟨snd (Δ[0] : SSet.{u}) T.unop ≫ h, by simp [← Category.assoc]⟩⟩)).toIso)
      (fun {T U} α ↦ by
        ext g
        change lift (stdSimplex.isTerminalObj₀.from U.unop) (𝟙 U.unop) ≫
          uncurry (α.unop ≫ g) =
          α.unop ≫ lift (stdSimplex.isTerminalObj₀.from T.unop) (𝟙 T.unop) ≫ uncurry g
        rw [uncurry_natural_left, ← Category.assoc, ← Category.assoc]
        congr 1))

private theorem coherentIso_endpoint_categoricalEquivalence (x : SSet.coherentIso.{u} _⦋0⦌) :
    SSet.categoricalEquivalences (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u}) := by
  let eT := terminalIsoIsTerminal (stdSimplex.isTerminalObj₀.{u})
  have hTerm : SSet.categoricalEquivalences
      (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u}) := by
    have hEq : terminal.from SSet.coherentIso.{u} ≫ eT.hom =
        stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u} :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hEq]
    exact SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalence_of_rlp_monomorphisms SSet.coherentIso.rlp_terminal_from)
      (SSet.categoricalEquivalences.of_isIso _)
  have hComp : SSet.const x ≫ stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u} =
      𝟙 (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hId : SSet.categoricalEquivalences (𝟙 (Δ[0] : SSet.{u})) :=
    SSet.categoricalEquivalences.id_mem _
  rw [← hComp] at hId
  exact SSet.categoricalEquivalences.of_postcomp _ _ hTerm hId

/-- Homotopic diagrams on a right cone `K ⋆ Δ⁰` are colimit diagrams together. -/
theorem isColimitDiagram_iff_of_areHomotopic {K C : SSet.{u}} [C.Quasicategory]
    {p q : simplicialRightCone K ⟶ C} (h : AreHomotopic p q) :
    IsColimitDiagram p ↔ IsColimitDiagram q := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq p q).1 h)
  let J : SSet.{u} := SSet.coherentIso.{u}
  let H' : simplicialRightCone K ⟶ (ihom J).obj C := curry ((β_ J (simplicialRightCone K)).hom ≫ H)
  let ev (x : J _⦋0⦌) : (ihom J).obj C ⟶ C :=
    (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ J)).app C ≫ (pointIhomIso C).hom
  have hEvEq (x : J _⦋0⦌) :
      H' ≫ ev x = lift (𝟙 (simplicialRightCone K)) (SSet.const x) ≫ H := by
    change curry ((β_ J (simplicialRightCone K)).hom ≫ H) ≫
      (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ J)).app C ≫ (pointIhomIso C).hom = _
    rw [← Category.assoc]
    dsimp only [pointIhomIso]
    change lift (stdSimplex.isTerminalObj₀.from (simplicialRightCone K)) (𝟙 (simplicialRightCone K)) ≫
      uncurry (curry ((β_ J (simplicialRightCone K)).hom ≫ H) ≫
        (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ J)).app C) = _
    rw [uncurry_pre_app, uncurry_curry, ← Category.assoc, ← Category.assoc]
    congr 1
  have hEvCat (x : J _⦋0⦌) : SSet.categoricalEquivalences (ev x) :=
    SSet.categoricalEquivalences.comp_mem _ _
      ((SSet.categoricalEquivalences_iff_pre (SSet.const x)).1
        (coherentIso_endpoint_categoricalEquivalence x) C)
      (SSet.categoricalEquivalences.of_isIso _)
  have h0 : H' ≫ ev SSet.coherentIso.x₀ = p := (hEvEq SSet.coherentIso.x₀).trans h₀
  have h1 : H' ≫ ev SSet.coherentIso.x₁ = q := (hEvEq SSet.coherentIso.x₁).trans h₁
  rw [← h0, ← h1]
  exact (isColimitDiagram_comp_iff_of_categoricalEquivalences (hEvCat SSet.coherentIso.x₀) H').trans
    (isColimitDiagram_comp_iff_of_categoricalEquivalences (hEvCat SSet.coherentIso.x₁) H').symm

/-- Homotopic functors preserve a given colimit diagram together. -/
theorem isColimitDiagram_comp_iff_of_areHomotopic {K D C : SSet.{u}} [C.Quasicategory]
    {g g' : D ⟶ C} (h : AreHomotopic g g') (q : simplicialRightCone K ⟶ D) :
    IsColimitDiagram (q ≫ g) ↔ IsColimitDiagram (q ≫ g') :=
  isColimitDiagram_iff_of_areHomotopic (h.comp_left q)

/-- Homotopic diagrams on a left cone `Δ⁰ ⋆ K` are limit diagrams together. This is the dual of
`isColimitDiagram_iff_of_areHomotopic`. -/
theorem isLimitDiagram_iff_of_areHomotopic {K C : SSet.{u}} [C.Quasicategory]
    {p q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C} (h : AreHomotopic p q) :
    IsLimitDiagram p ↔ IsLimitDiagram q := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq p q).1 h)
  let L : SSet.{u} := simplicialJoin (Δ[0] : SSet.{u}) K
  let J : SSet.{u} := SSet.coherentIso.{u}
  let H' : L ⟶ (ihom J).obj C := curry ((β_ J L).hom ≫ H)
  let ev (x : J _⦋0⦌) : (ihom J).obj C ⟶ C :=
    (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ J)).app C ≫ (pointIhomIso C).hom
  have hEvEq (x : J _⦋0⦌) :
      H' ≫ ev x = lift (𝟙 L) (SSet.const x) ≫ H := by
    change curry ((β_ J L).hom ≫ H) ≫
      (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ J)).app C ≫ (pointIhomIso C).hom = _
    rw [← Category.assoc]
    dsimp only [pointIhomIso]
    change lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L) ≫
      uncurry (curry ((β_ J L).hom ≫ H) ≫
        (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ J)).app C) = _
    rw [uncurry_pre_app, uncurry_curry, ← Category.assoc, ← Category.assoc]
    congr 1
  have hEvCat (x : J _⦋0⦌) : SSet.categoricalEquivalences (ev x) :=
    SSet.categoricalEquivalences.comp_mem _ _
      ((SSet.categoricalEquivalences_iff_pre (SSet.const x)).1
        (coherentIso_endpoint_categoricalEquivalence x) C)
      (SSet.categoricalEquivalences.of_isIso _)
  have e0 : H' ≫ ev SSet.coherentIso.x₀ = p := (hEvEq SSet.coherentIso.x₀).trans h₀
  have e1 : H' ≫ ev SSet.coherentIso.x₁ = q := (hEvEq SSet.coherentIso.x₁).trans h₁
  rw [← e0, ← e1]
  exact (isLimitDiagram_comp_iff_of_categoricalEquivalences (hEvCat SSet.coherentIso.x₀) H').trans
    (isLimitDiagram_comp_iff_of_categoricalEquivalences (hEvCat SSet.coherentIso.x₁) H').symm

/-- Source projection from the strict arrow fiber `fixedTargetArrowFiber y` (`X^{/y} ⟶ X`). -/
abbrev fixedTargetSource {X : SSet.{u}} (y : (Δ[0] : SSet.{u}) ⟶ X) :
    fixedTargetArrowFiber y ⟶ X :=
  pullback.fst (arrowEndpoint X 1) y ≫ arrowEndpoint X 0

private instance fixedTargetArrowFiber_quasicategory {X : SSet.{u}} [X.Quasicategory]
    (y : (Δ[0] : SSet.{u}) ⟶ X) : (fixedTargetArrowFiber y).Quasicategory := by
  let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  exact SSet.quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) y)

private instance simplicialOvercategory_quasicategory {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) : (simplicialOvercategory p).Quasicategory :=
  quasicategory_simplicialOvercategory p

private theorem isColimitDiagram_of_eq {K X : SSet.{u}}
    {p q : simplicialRightCone K ⟶ X} (h : p = q) (hp : IsColimitDiagram p) :
    IsColimitDiagram q := h ▸ hp

/-- The projection `fixedTargetSource y : X^{/y} ⟶ X` reflects colimit diagrams. -/
theorem isColimitDiagram_of_isColimitDiagram_comp_fixedTargetSource {K X : SSet.{u}}
    [X.Quasicategory] (y : (Δ[0] : SSet.{u}) ⟶ X)
    (q : simplicialRightCone K ⟶ fixedTargetArrowFiber y)
    (hq : IsColimitDiagram (q ≫ fixedTargetSource y)) :
    IsColimitDiagram q := by
  let u := overcategoryToFixedTargetArrowFiber y
  have hu : SSet.categoricalEquivalences u :=
    categoricalEquivalences_overcategoryToFixedTargetArrowFiber y
  obtain ⟨v, _, hvu⟩ := (SSet.categoricalEquivalences_iff_exists_inverse u).1 hu
  have hvu' : AreHomotopic (v ≫ u) (𝟙 (fixedTargetArrowFiber y)) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hvu
  have hqv : IsColimitDiagram ((q ≫ v) ≫ simplicialOvercategoryProjection y) := by
    rw [← overcategoryToFixedTargetArrowFiber_source y, ← Category.assoc]
    have hEq : AreHomotopic ((q ≫ v ≫ u) ≫ fixedTargetSource y) (q ≫ fixedTargetSource y) := by
      simpa only [Category.assoc, Category.comp_id] using
        (hvu'.comp_left q).comp_right (fixedTargetSource y)
    exact (isColimitDiagram_iff_of_areHomotopic hEq).2 hq
  have hqv' : IsColimitDiagram (q ≫ v) :=
    isColimitDiagram_of_isColimitDiagram_comp_projection y (q ≫ v) hqv
  have hqvu : IsColimitDiagram ((q ≫ v) ≫ u) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences hu (q ≫ v)).2 hqv'
  have hqvu' : IsColimitDiagram (q ≫ v ≫ u) :=
    isColimitDiagram_of_eq (Category.assoc q v u) hqvu
  have hComp : AreHomotopic (q ≫ v ≫ u) q := by
    simpa only [Category.comp_id] using hvu'.comp_left q
  exact (isColimitDiagram_iff_of_areHomotopic hComp).1 hqvu'

/-- The projection `fixedTargetSource y : X^{/y} ⟶ X` preserves and reflects colimit diagrams
whenever the underlying `K`-diagram in `X` admits a colimit (HTT Proposition 1.2.13.8 transported
across `overcategoryToFixedTargetArrowFiber`). -/
theorem isColimitDiagram_iff_isColimitDiagram_comp_fixedTargetSource {K X : SSet.{u}}
    [X.Quasicategory] (y : (Δ[0] : SSet.{u}) ⟶ X)
    (q : simplicialRightCone K ⟶ fixedTargetArrowFiber y)
    (hColim : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c) :
    IsColimitDiagram q ↔ IsColimitDiagram (q ≫ fixedTargetSource y) := by
  refine ⟨fun hq ↦ ?_, isColimitDiagram_of_isColimitDiagram_comp_fixedTargetSource y q⟩
  let u := overcategoryToFixedTargetArrowFiber y
  have hu : SSet.categoricalEquivalences u :=
    categoricalEquivalences_overcategoryToFixedTargetArrowFiber y
  obtain ⟨v, _, hvu⟩ := (SSet.categoricalEquivalences_iff_exists_inverse u).1 hu
  have hvu' : AreHomotopic (v ≫ u) (𝟙 (fixedTargetArrowFiber y)) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hvu
  have hqvu : IsColimitDiagram ((q ≫ v) ≫ u) := by
    have hComp : AreHomotopic (q ≫ v ≫ u) q := by
      simpa only [Category.comp_id] using hvu'.comp_left q
    have h1 : IsColimitDiagram (q ≫ v ≫ u) :=
      (isColimitDiagram_iff_of_areHomotopic hComp).2 hq
    exact isColimitDiagram_of_eq (Category.assoc q v u).symm h1
  have hqv : IsColimitDiagram (q ≫ v) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences hu (q ≫ v)).1 hqvu
  have hqvProj : IsColimitDiagram ((q ≫ v) ≫ simplicialOvercategoryProjection y) :=
    (isColimitDiagram_iff_isColimitDiagram_comp_projection y (q ≫ v) (hColim _)).1 hqv
  have hqvProj' : IsColimitDiagram (q ≫ (v ≫ u) ≫ fixedTargetSource y) :=
    isColimitDiagram_of_eq (by
      rw [← overcategoryToFixedTargetArrowFiber_source y, Category.assoc, ← Category.assoc v u]
      rfl) hqvProj
  have hEq : AreHomotopic (q ≫ (v ≫ u) ≫ fixedTargetSource y) (q ≫ fixedTargetSource y) := by
    simpa only [Category.assoc, Category.id_comp] using
      (hvu'.comp_right (fixedTargetSource y)).comp_left q
  exact (isColimitDiagram_iff_of_areHomotopic hEq).1 hqvProj'

/-- Uniqueness of Cartesian cylinders over `Δ[1]`: if two Cartesian cylinders `H₁, H₂ : A ⊗ Δ[1] ⟶ E`
for a Cartesian fibration `p : E ⟶ Δ[1]` have the same target face at `1`, then their source faces
in the strict zero fiber `correspondenceFiber p 0` are homotopic (`AreHomotopic`). -/
private theorem areHomotopic_of_cartesian_cylinders {A E : SSet.{u}} {p : E ⟶ (Δ[1] : SSet.{u})}
    (hp : IsCartesianFibration p)
    (H₁ H₂ : A ⊗ (Δ[1] : SSet.{u}) ⟶ E)
    (hOver₁ : H₁ ≫ p = snd A Δ[1]) (hOver₂ : H₂ ≫ p = snd A Δ[1])
    (hTarget : IntervalCorrespondence.intervalFace A 1 ≫ H₁ =
      IntervalCorrespondence.intervalFace A 1 ≫ H₂)
    (hCart₁ : ∀ x : A _⦋0⦌, IsCartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ H₁))
    (hCart₂ : ∀ x : A _⦋0⦌, IsCartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ H₂)) :
    AreHomotopic
      (pullback.lift (IntervalCorrespondence.intervalFace A 0 ≫ H₁)
        (stdSimplex.isTerminalObj₀.from A)
        (by rw [Category.assoc, hOver₁, lift_snd]; exact (SSet.comp_const _ _).symm))
      (pullback.lift (IntervalCorrespondence.intervalFace A 0 ≫ H₂)
        (stdSimplex.isTerminalObj₀.from A)
        (by rw [Category.assoc, hOver₂, lift_snd]; exact (SSet.comp_const _ _).symm)) := by
  let q : (ihom A).obj E ⟶ (ihom A).obj (Δ[1] : SSet.{u}) := (ihom A).map p
  have hq : IsCartesianFibration q := isCartesianFibration_ihom_map hp A
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration q := hq.innerFibration
  let : E.Quasicategory := SSet.quasicategory_of_innerFibration p
  let : (correspondenceFiber p 0).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
  let e₁ : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj E := curry H₁
  let e₂ : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj E := curry H₂
  let baseEdge : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj (Δ[1] : SSet.{u}) := curry (snd A Δ[1])
  have he₁_over : e₁ ≫ q = baseEdge := by
    dsimp only [e₁, q, baseEdge]
    rw [← curry_natural_right, hOver₁]
  have he₂_over : e₂ ≫ q = baseEdge := by
    dsimp only [e₂, q, baseEdge]
    rw [← curry_natural_right, hOver₂]
  have he₁_cart : IsCartesianEdge q e₁ :=
    (isCartesianEdge_ihom_map_iff hp A e₁).2 fun x ↦ by
      rw [comp_evalAtVertex, uncurry_curry]
      exact hCart₁ x
  have he₂_cart : IsCartesianEdge q e₂ :=
    (isCartesianEdge_ihom_map_iff hp A e₂).2 fun x ↦ by
      rw [comp_evalAtVertex, uncurry_curry]
      exact hCart₂ x
  have hδ0_eq : stdSimplex.δ (0 : Fin 2) ≫ e₁ = stdSimplex.δ (0 : Fin 2) ≫ e₂ := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
    have hFace (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ E) :
        (A ◁ stdSimplex.δ (0 : Fin 2)) ≫ H =
          fst A (Δ[0] : SSet.{u}) ≫ IntervalCorrespondence.intervalFace A 1 ≫ H := by
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [whiskerLeft_snd, Category.assoc, lift_snd]
        have hδ0 : stdSimplex.δ (0 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
          have := edgeEndpointPoint_one (𝟙 (Δ[1] : SSet.{u}))
          rw [Category.comp_id] at this
          exact this.symm
        rw [hδ0, SSet.comp_const, SSet.comp_const]
    rw [hFace H₁, hFace H₂, hTarget]
  let σBase : (Δ[2] : SSet.{u}) ⟶ (ihom A).obj (Δ[1] : SSet.{u}) :=
    stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫ baseEdge
  have hσBase₀ : stdSimplex.δ (0 : Fin 3) ≫ σBase = baseEdge := by
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫ baseEdge = baseEdge
    have h0 : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by
      ext i; fin_cases i <;> rfl
    rw [← Category.assoc, ← stdSimplex.map_comp, h0, CategoryTheory.Functor.map_id, Category.id_comp]
  have hσBase₁ : stdSimplex.δ (1 : Fin 3) ≫ σBase = baseEdge := by
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫ baseEdge = baseEdge
    have h1 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by
      ext i; fin_cases i <;> rfl
    rw [← Category.assoc, ← stdSimplex.map_comp, h1, CategoryTheory.Functor.map_id, Category.id_comp]
  let hMap : (Λ[2, 2] : SSet.{u}) ⟶ (ihom A).obj E :=
    SSet.horn₂₂.isPushout.desc e₁ e₂ hδ0_eq
  have hι₀₂ : SSet.horn₂₂.ι₀₂ ≫ (horn (2 : ℕ) (2 : Fin 3)).ι = stdSimplex.δ (1 : Fin 3) := by
    simp
  have hι₁₂ : SSet.horn₂₂.ι₁₂ ≫ (horn (2 : ℕ) (2 : Fin 3)).ι = stdSimplex.δ (0 : Fin 3) := by
    simp
  have hSq : CommSq hMap (horn (0 + 0 + 2) (Fin.last (0 + 0 + 2))).ι q σBase := by
    refine ⟨?_⟩
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₂.isPushout.inl_desc, he₁_over, ← Category.assoc]
      change _ = (SSet.horn₂₂.ι₀₂ ≫ (horn (2 : ℕ) (2 : Fin 3)).ι) ≫ σBase
      rw [hι₀₂]
      exact hσBase₁.symm
    · rw [← Category.assoc, SSet.horn₂₂.isPushout.inr_desc, he₂_over, ← Category.assoc]
      change _ = (SSet.horn₂₂.ι₁₂ ≫ (horn (2 : ℕ) (2 : Fin 3)).ι) ≫ σBase
      rw [hι₁₂]
      exact hσBase₀.symm
  have hLastEdge : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} 0 ≫ hMap = e₂ := by
    have hEq : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} 0 = SSet.horn₂₂.ι₁₂ := by
      apply (cancel_mono (horn (2 : ℕ) (2 : Fin 3)).ι).1
      rw [hι₁₂]
      change LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} 0 ≫
          (horn (0 + 0 + 2) (Fin.last (0 + 0 + 2))).ι = stdSimplex.δ (0 : Fin 3)
      rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion 0]
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.objEquiv.injective
      ext i; fin_cases i <;> rfl
    rw [hEq, SSet.horn₂₂.isPushout.inr_desc]
  obtain ⟨⟨l⟩⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn q e₂).1 he₂_cart 0 hSq hLastEdge)
  let σ : (Δ[2] : SSet.{u}) ⟶ (ihom A).obj E := l.l
  have hσ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = e₂ := by
    rw [← hι₁₂, Category.assoc]
    change SSet.horn₂₂.ι₁₂ ≫ (horn (0 + 0 + 2) (Fin.last (0 + 0 + 2))).ι ≫ σ = _
    rw [l.fac_left, SSet.horn₂₂.isPushout.inr_desc]
  have hσ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = e₁ := by
    rw [← hι₀₂, Category.assoc]
    change SSet.horn₂₂.ι₀₂ ≫ (horn (0 + 0 + 2) (Fin.last (0 + 0 + 2))).ι ≫ σ = _
    rw [l.fac_left, SSet.horn₂₂.isPushout.inl_desc]
  have hσ_over : σ ≫ q = σBase := l.fac_right
  let u : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj E := stdSimplex.δ (2 : Fin 3) ≫ σ
  have hu_cart : IsCartesianEdge q u :=
    (hq.isCartesianEdge_first_iff_long σ (hσ₀.symm ▸ he₂_cart)).2 (hσ₁.symm ▸ he₁_cart)
  have hu_over : uncurry u ≫ p = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← uncurry_natural_right]
    change uncurry (u ≫ q) = _
    have hq_u : u ≫ q = stdSimplex.δ (2 : Fin 3) ≫ σBase := by
      rw [Category.assoc, hσ_over]
    rw [hq_u]
    change uncurry (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫ curry (snd A Δ[1])) = _
    rw [← Category.assoc, ← stdSimplex.map_comp, uncurry_natural_left, uncurry_curry,
      whiskerLeft_snd]
    have hComp0 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 := by
      ext i; fin_cases i <;> rfl
    rw [hComp0]
    apply NatTrans.ext; funext n; ext x
    rfl
  let uFib : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj (correspondenceFiber p 0) :=
    curry (pullback.lift (uncurry u) (stdSimplex.isTerminalObj₀.from (A ⊗ Δ[1]))
      (by rw [hu_over]; exact (SSet.comp_const _ _).symm))
  have huFib_map : uFib ≫ (ihom A).map (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0))) = u := by
    dsimp only [uFib]
    rw [← curry_natural_right, pullback.lift_fst, curry_uncurry]
  have huFib_comm :
      (ihom A).map (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫ q =
        stdSimplex.isTerminalObj₀.from ((ihom A).obj (correspondenceFiber p 0)) ≫
          curry (SSet.const (stdSimplex.obj₀Equiv.symm 0) : A ⊗ (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    dsimp only [q]
    rw [← CategoryTheory.Functor.map_comp, pullback.condition]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, SSet.comp_const,
      ← Category.id_comp ((ihom A).map _), uncurry_natural_right, SSet.comp_const]
    exact (SSet.comp_const _ _).symm
  have huFib_pb : IsPullback
      ((ihom A).map (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0))))
      (stdSimplex.isTerminalObj₀.from ((ihom A).obj (correspondenceFiber p 0)))
      q
      (curry (SSet.const (stdSimplex.obj₀Equiv.symm 0) : A ⊗ (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
    refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ huFib_comm)
      (PullbackCone.IsLimit.mk huFib_comm ?_ ?_ ?_ ?_)
    · intro s
      have hs : uncurry s.fst ≫ p = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        rw [← uncurry_natural_right]
        change uncurry (s.fst ≫ q) = _
        rw [s.condition, uncurry_natural_left, uncurry_curry, SSet.comp_const]
      exact curry (pullback.lift (uncurry s.fst) (stdSimplex.isTerminalObj₀.from _)
        (by rw [hs]; exact (SSet.comp_const _ _).symm))
    · intro s
      rw [← curry_natural_right, pullback.lift_fst, curry_uncurry]
    · intro s
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · intro s m hm _
      apply uncurry_injective
      apply pullback.hom_ext
      · rw [uncurry_curry, pullback.lift_fst, ← hm, uncurry_natural_right]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have huFib_cart : IsCartesianEdge (stdSimplex.isTerminalObj₀.from _) uFib :=
    isCartesianEdge_of_isPullback huFib_pb uFib (huFib_map.symm ▸ hu_cart)
  have huFib_iso : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv uFib))) := by
    let : ((ihom A).obj (correspondenceFiber p 0)).Quasicategory :=
      functorSimplicialSet_quasicategory A (correspondenceFiber p 0)
    exact (isCartesianEdge_iff_isIso_homMk_of_isTerminal (stdSimplex.isTerminalObj₀.from _)
      stdSimplex.isTerminalObj₀ (Edge.mk' (SSet.yonedaEquiv uFib))).1 (by
        change IsCartesianEdge _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv uFib))
        rw [Equiv.symm_apply_apply]
        exact huFib_cart)
  have hVertexCurry (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ E) :
      functorSimplicialSetVertexEquiv A E (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ curry H)) =
        IntervalCorrespondence.intervalFace A 0 ≫ H := by
    have hδ1 : stdSimplex.δ (1 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      have := edgeEndpointPoint_zero (𝟙 (Δ[1] : SSet.{u}))
      rw [Category.comp_id] at this
      exact this.symm
    change ((Iso.refl A ⊗ᵢ (stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit)) ≪≫
      ρ_ A).inv ≫ uncurry (stdSimplex.δ (1 : Fin 2) ≫ curry H) = _
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
    congr 1
  refine (areHomotopic_iff_exists_equivalenceEdge _ _).2 ⟨SSet.yonedaEquiv uFib, ?_, ?_, huFib_iso⟩
  · apply (functorSimplicialSetVertexEquiv A (correspondenceFiber p 0)).injective
    rw [Equiv.apply_symm_apply]
    apply pullback.hom_ext
    · have hSrc : stdSimplex.δ (1 : Fin 2) ≫ u = stdSimplex.δ (1 : Fin 2) ≫ e₁ := by
        change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ σ = _
        rw [← Category.assoc, ← stdSimplex.map_comp]
        have hSimp : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
          ext i; fin_cases i; rfl
        rw [hSimp, stdSimplex.map_comp, Category.assoc]
        exact congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) hσ₁
      have hV : functorSimplicialSetVertexEquiv A (correspondenceFiber p 0)
          ((functorSimplicialSet A (correspondenceFiber p 0)).δ 1 (SSet.yonedaEquiv uFib)) ≫
          pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
          functorSimplicialSetVertexEquiv A E
            ((functorSimplicialSet A E).δ 1 (SSet.yonedaEquiv u)) := by
        rw [← huFib_map]
        rfl
      rw [hV, pullback.lift_fst]
      have hY : (functorSimplicialSet A E).δ 1 (SSet.yonedaEquiv u) =
          SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e₁) := by
        rw [← hSrc, SSet.stdSimplex.yonedaEquiv_δ_comp]
        rfl
      rw [hY]
      exact hVertexCurry H₁
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply (functorSimplicialSetVertexEquiv A (correspondenceFiber p 0)).injective
    rw [Equiv.apply_symm_apply]
    apply pullback.hom_ext
    · have hTgt : stdSimplex.δ (0 : Fin 2) ≫ u = stdSimplex.δ (1 : Fin 2) ≫ e₂ := by
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ σ = _
        rw [← Category.assoc, ← stdSimplex.map_comp]
        have hSimp : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
          ext i; fin_cases i; rfl
        rw [hSimp, stdSimplex.map_comp, Category.assoc]
        exact congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) hσ₀
      have hV : functorSimplicialSetVertexEquiv A (correspondenceFiber p 0)
          ((functorSimplicialSet A (correspondenceFiber p 0)).δ 0 (SSet.yonedaEquiv uFib)) ≫
          pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
          functorSimplicialSetVertexEquiv A E
            ((functorSimplicialSet A E).δ 0 (SSet.yonedaEquiv u)) := by
        rw [← huFib_map]
        rfl
      rw [hV, pullback.lift_fst]
      have hY : (functorSimplicialSet A E).δ 0 (SSet.yonedaEquiv u) =
          SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e₂) := by
        rw [← hTgt, SSet.stdSimplex.yonedaEquiv_δ_comp]
        rfl
      rw [hY]
      exact hVertexCurry H₂
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-! ### Section 2: Pullback correspondences and HTT Definition 6.1.1.2 -/

/-- The Cartesian interval correspondence `O_X ×_X Δ¹ ⟶ Δ¹` associated to an edge `f : Δ[1] ⟶ X`,
whose endpoint fibers are the strict arrow fibers `X^{/T}` and `X^{/S}`. -/
@[expose] def arrowPullbackCorrespondence {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IntervalCorrespondence (fixedTargetArrowFiber (edgeEndpointPoint f 0))
      (fixedTargetArrowFiber (edgeEndpointPoint f 1)) :=
  IntervalCorrespondence.ofEdge (arrowEndpoint X 1) f

/-- The Cartesian interval correspondence `O_X ×_X Δ¹ ⟶ Δ¹` associated to an edge `f : Δ[1] ⟶ X`,
with endpoints identified with the join-model overcategories `X_{/T}` and `X_{/S}` via
`overcategoryToFixedTargetArrowFiber`. -/
@[expose] def slicePullbackCorrespondence {X : SSet.{u}} [X.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IntervalCorrespondence (simplicialOvercategory (edgeEndpointPoint f 0))
      (simplicialOvercategory (edgeEndpointPoint f 1)) where
  total := pullback (arrowEndpoint X 1) f
  projection := pullback.snd (arrowEndpoint X 1) f
  source := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 0) ≫
    (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint X 1) f 0).inv
  target := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 1) ≫
    (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint X 1) f 1).inv
  sourceEquivalence := SSet.categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _)
    (SSet.categoricalEquivalences.of_isIso _)
  targetEquivalence := SSet.categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _)
    (SSet.categoricalEquivalences.of_isIso _)

/-- Existence of a pullback functor `f^* : X^{/S} ⟶ X^{/T}` along any edge `f : T → S` when `X`
admits pullbacks (`IsCartesianFibration (arrowEndpoint X 1)`). -/
theorem exists_arrowPullbackFunctor {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1)) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    ∃ g : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⟶
      fixedTargetArrowFiber (edgeEndpointPoint f 0),
      (arrowPullbackCorrespondence f).IsAssociatedRight g :=
  (arrowPullbackCorrespondence f).exists_isAssociatedRight
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint X 1) f) hp)

/-- Existence of a pullback functor `f^* : X_{/S} ⟶ X_{/T}` between join-model overcategories
along any edge `f : T → S` when `X` admits pullbacks. -/
theorem exists_slicePullbackFunctor {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1)) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    ∃ g : simplicialOvercategory (edgeEndpointPoint f 1) ⟶
      simplicialOvercategory (edgeEndpointPoint f 0),
      (slicePullbackCorrespondence f).IsAssociatedRight g :=
  (slicePullbackCorrespondence f).exists_isAssociatedRight
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint X 1) f) hp)

/-- **HTT Definition 6.1.1.2 (for a fixed shape `K`).** An ∞-category `X` has universal `K`-indexed
colimits if it admits pullbacks (`IsCartesianFibration (arrowEndpoint X 1)`) and every pullback
functor `f^* : X^{/S} ⟶ X^{/T}` along an edge `f : T → S` preserves `K`-indexed colimit diagrams. -/
@[expose] def HasUniversalColimitsOfShape (K X : SSet.{u}) : Prop :=
  IsCartesianFibration (arrowEndpoint X 1) ∧
    ∀ (f : (Δ[1] : SSet.{u}) ⟶ X)
      (g : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⟶
        fixedTargetArrowFiber (edgeEndpointPoint f 0)),
      (arrowPullbackCorrespondence f).IsAssociatedRight g →
      ∀ q : simplicialRightCone K ⟶ fixedTargetArrowFiber (edgeEndpointPoint f 1),
        IsColimitDiagram q → IsColimitDiagram (q ≫ g)

/-- **HTT Definition 6.1.1.2.** Colimits in `X` are universal if `X` admits pullbacks and every
pullback functor `f^* : X^{/S} ⟶ X^{/T}` preserves all small colimits (`K`-indexed colimits for
every `K : SSet.{u}`). -/
@[expose] def HasUniversalColimits (X : SSet.{u}) : Prop :=
  ∀ K : SSet.{u}, HasUniversalColimitsOfShape K X

/-- Any pullback functor `g : X_{/S} ⟶ X_{/T}` between join-model overcategories agrees up to
homotopy across `overcategoryToFixedTargetArrowFiber` with any pullback functor
`g' : X^{/S} ⟶ X^{/T}` between strict arrow fibers. -/
theorem areHomotopic_slicePullback_arrowPullback {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1)) (f : (Δ[1] : SSet.{u}) ⟶ X)
    (g : simplicialOvercategory (edgeEndpointPoint f 1) ⟶
      simplicialOvercategory (edgeEndpointPoint f 0))
    (hg : (slicePullbackCorrespondence f).IsAssociatedRight g)
    (g' : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⟶
      fixedTargetArrowFiber (edgeEndpointPoint f 0))
    (hg' : (arrowPullbackCorrespondence f).IsAssociatedRight g') :
    AreHomotopic (g ≫ overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 0))
      (overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 1) ≫ g') := by
  let hp_f : IsCartesianFibration (pullback.snd (arrowEndpoint X 1) f) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint X 1) f) hp
  let u₀ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 0)
  let u₁ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 1)
  obtain ⟨H, hH⟩ := hg
  obtain ⟨G', hG'⟩ := hg'
  let Hhom : simplicialOvercategory (edgeEndpointPoint f 1) ⊗ (Δ[1] : SSet.{u}) ⟶
      pullback (arrowEndpoint X 1) f := H.hom
  let Ghom : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⊗ (Δ[1] : SSet.{u}) ⟶
      pullback (arrowEndpoint X 1) f := G'.hom
  let tgtInc : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⟶ pullback (arrowEndpoint X 1) f :=
    (arrowPullbackCorrespondence f).targetInclusion
  let srcInc : fixedTargetArrowFiber (edgeEndpointPoint f 0) ⟶ pullback (arrowEndpoint X 1) f :=
    (arrowPullbackCorrespondence f).sourceInclusion
  have hHover : Hhom ≫ pullback.snd (arrowEndpoint X 1) f = snd _ Δ[1] := H.over
  have hGover : Ghom ≫ pullback.snd (arrowEndpoint X 1) f = snd _ Δ[1] := G'.over
  have hHatTarget : IntervalCorrespondence.intervalFace _ 1 ≫ Hhom = u₁ ≫ tgtInc :=
    H.atTarget.trans (Category.assoc _ _ _)
  have hHatSource : IntervalCorrespondence.intervalFace _ 0 ≫ Hhom = g ≫ u₀ ≫ srcInc := by
    refine H.atSource.trans ?_
    apply congrArg (g ≫ ·)
    exact Category.assoc u₀
      (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint X 1) f 0).inv
      (pullback.fst (pullback.snd (arrowEndpoint X 1) f)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
  have hGatTarget : IntervalCorrespondence.intervalFace _ 1 ≫ Ghom = tgtInc := G'.atTarget
  have hGatSource : IntervalCorrespondence.intervalFace _ 0 ≫ Ghom = g' ≫ srcInc := G'.atSource
  let H' : simplicialOvercategory (edgeEndpointPoint f 1) ⊗ (Δ[1] : SSet.{u}) ⟶
      pullback (arrowEndpoint X 1) f :=
    (u₁ ▷ Δ[1]) ≫ Ghom
  have hOver' : H' ≫ pullback.snd (arrowEndpoint X 1) f = snd _ Δ[1] := by
    dsimp only [H']
    rw [Category.assoc, hGover, whiskerRight_snd]
  have hTarget : IntervalCorrespondence.intervalFace _ 1 ≫ Hhom =
      IntervalCorrespondence.intervalFace _ 1 ≫ H' := by
    rw [hHatTarget]
    dsimp only [H']
    have hFace : IntervalCorrespondence.intervalFace _ 1 ≫ (u₁ ▷ Δ[1]) =
        u₁ ≫ IntervalCorrespondence.intervalFace _ 1 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, hFace, Category.assoc, hGatTarget]
  have hCart' (x : (simplicialOvercategory (edgeEndpointPoint f 1)) _⦋0⦌) :
      IsCartesianEdge (pullback.snd (arrowEndpoint X 1) f)
        (IntervalCorrespondence.intervalEdge x ≫ H') := by
    dsimp only [H']
    have hEdge : IntervalCorrespondence.intervalEdge x ≫ (u₁ ▷ Δ[1]) =
        IntervalCorrespondence.intervalEdge (u₁.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
    rw [← Category.assoc, hEdge]
    exact hG' (u₁.app (op ⦋0⦌) x)
  have hFib := areHomotopic_of_cartesian_cylinders hp_f Hhom H' hHover hOver' hTarget hH hCart'
  let e₀ := SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint X 1) f 0
  have h1 : pullback.lift (IntervalCorrespondence.intervalFace _ 0 ≫ Hhom)
      (stdSimplex.isTerminalObj₀.from _)
      (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e₀.hom =
      g ≫ u₀ := by
    have hL : pullback.lift (IntervalCorrespondence.intervalFace _ 0 ≫ Hhom)
        (stdSimplex.isTerminalObj₀.from _)
        (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) =
        g ≫ u₀ ≫ e₀.inv := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, hHatSource]; rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hL, Category.assoc, Category.assoc, e₀.inv_hom_id, Category.comp_id]
  have h2 : pullback.lift (IntervalCorrespondence.intervalFace _ 0 ≫ H')
      (stdSimplex.isTerminalObj₀.from _)
      (by rw [Category.assoc, hOver', lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e₀.hom =
      u₁ ≫ g' := by
    have hFace0 : IntervalCorrespondence.intervalFace _ 0 ≫ H' = u₁ ≫ g' ≫ srcInc := by
      dsimp only [H']
      have hFace : IntervalCorrespondence.intervalFace _ 0 ≫ (u₁ ▷ Δ[1]) =
          u₁ ≫ IntervalCorrespondence.intervalFace _ 0 := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [← Category.assoc, hFace, Category.assoc, hGatSource]
    have hL : pullback.lift (IntervalCorrespondence.intervalFace _ 0 ≫ H')
        (stdSimplex.isTerminalObj₀.from _)
        (by rw [Category.assoc, hOver', lift_snd]; exact (SSet.comp_const _ _).symm) =
        u₁ ≫ g' ≫ e₀.inv := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, hFace0]; rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hL, Category.assoc, Category.assoc, e₀.inv_hom_id, Category.comp_id]
  rw [← h1, ← h2]
  exact hFib.comp_right e₀.hom

/-- **HTT Definition 6.1.1.2 (join-model overcategory form).** Under `[X.Quasicategory]`,
`HasUniversalColimitsOfShape K X` holds iff `X` admits pullbacks and every pullback functor
`f^* : X_{/S} ⟶ X_{/T}` between join-model overcategories preserves `K`-indexed colimits. -/
theorem hasUniversalColimitsOfShape_iff_slicePullback {K X : SSet.{u}} [X.Quasicategory] :
    HasUniversalColimitsOfShape K X ↔
      IsCartesianFibration (arrowEndpoint X 1) ∧
        ∀ (f : (Δ[1] : SSet.{u}) ⟶ X)
          (g : simplicialOvercategory (edgeEndpointPoint f 1) ⟶
            simplicialOvercategory (edgeEndpointPoint f 0)),
          (slicePullbackCorrespondence f).IsAssociatedRight g →
          ∀ q : simplicialRightCone K ⟶ simplicialOvercategory (edgeEndpointPoint f 1),
            IsColimitDiagram q → IsColimitDiagram (q ≫ g) := by
  constructor
  · rintro ⟨hp, hUniv⟩
    refine ⟨hp, fun f g hg q hq ↦ ?_⟩
    obtain ⟨g', hg'⟩ := exists_arrowPullbackFunctor hp f
    let u₀ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 0)
    let u₁ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 1)
    have hHom := areHomotopic_slicePullback_arrowPullback hp f g hg g' hg'
    have hqu₁ : IsColimitDiagram (q ≫ u₁) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _) q).2 hq
    have hqu₁g' : IsColimitDiagram ((q ≫ u₁) ≫ g') := hUniv f g' hg' (q ≫ u₁) hqu₁
    have hqu₁g'' : IsColimitDiagram (q ≫ u₁ ≫ g') :=
      isColimitDiagram_of_eq (Category.assoc q u₁ g') hqu₁g'
    have hqgu₀' : IsColimitDiagram (q ≫ g ≫ u₀) :=
      (isColimitDiagram_comp_iff_of_areHomotopic hHom q).2 hqu₁g''
    have hqgu₀ : IsColimitDiagram ((q ≫ g) ≫ u₀) :=
      isColimitDiagram_of_eq (Category.assoc q g u₀).symm hqgu₀'
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _) (q ≫ g)).1 hqgu₀
  · rintro ⟨hp, hSlice⟩
    refine ⟨hp, fun f g' hg' q' hq' ↦ ?_⟩
    obtain ⟨g, hg⟩ := exists_slicePullbackFunctor hp f
    let u₀ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 0)
    let u₁ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 1)
    have hHom := areHomotopic_slicePullback_arrowPullback hp f g hg g' hg'
    obtain ⟨v₁, _, hv₁u₁⟩ := (SSet.categoricalEquivalences_iff_exists_inverse u₁).1
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _)
    have hv₁u₁' : AreHomotopic (v₁ ≫ u₁) (𝟙 _) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv₁u₁
    have hq'v₁ : IsColimitDiagram (q' ≫ v₁) := by
      have hComp : AreHomotopic (q' ≫ v₁ ≫ u₁) q' := by
        simpa only [Category.comp_id] using hv₁u₁'.comp_left q'
      have h1 : IsColimitDiagram (q' ≫ v₁ ≫ u₁) :=
        (isColimitDiagram_iff_of_areHomotopic hComp).2 hq'
      have h1' : IsColimitDiagram ((q' ≫ v₁) ≫ u₁) :=
        isColimitDiagram_of_eq (Category.assoc q' v₁ u₁).symm h1
      exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _) (q' ≫ v₁)).1 h1'
    have hq'v₁g : IsColimitDiagram ((q' ≫ v₁) ≫ g) := hSlice f g hg (q' ≫ v₁) hq'v₁
    have hq'v₁gu₀ : IsColimitDiagram (((q' ≫ v₁) ≫ g) ≫ u₀) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _) ((q' ≫ v₁) ≫ g)).2 hq'v₁g
    have hEq1 : AreHomotopic (((q' ≫ v₁) ≫ g) ≫ u₀) (q' ≫ (v₁ ≫ u₁) ≫ g') := by
      simpa only [Category.assoc] using hHom.comp_left (q' ≫ v₁)
    have hEq2 : AreHomotopic (q' ≫ (v₁ ≫ u₁) ≫ g') (q' ≫ g') := by
      simpa only [Category.assoc, Category.id_comp] using (hv₁u₁'.comp_right g').comp_left q'
    exact (isColimitDiagram_iff_of_areHomotopic (hEq1.trans hEq2)).1 hq'v₁gu₀

/-- **HTT Definition 6.1.1.2 (global join-model overcategory form).** -/
theorem hasUniversalColimits_iff_slicePullback {X : SSet.{u}} [X.Quasicategory] :
    HasUniversalColimits X ↔
      IsCartesianFibration (arrowEndpoint X 1) ∧
        ∀ (f : (Δ[1] : SSet.{u}) ⟶ X)
          (g : simplicialOvercategory (edgeEndpointPoint f 1) ⟶
            simplicialOvercategory (edgeEndpointPoint f 0)),
          (slicePullbackCorrespondence f).IsAssociatedRight g →
          ∀ (K : SSet.{u}) (q : simplicialRightCone K ⟶ simplicialOvercategory (edgeEndpointPoint f 1)),
            IsColimitDiagram q → IsColimitDiagram (q ≫ g) := by
  constructor
  · intro h
    refine ⟨(h (Δ[0] : SSet.{u})).1, fun f g hg K q hq ↦
      ((hasUniversalColimitsOfShape_iff_slicePullback.1 (h K)).2 f g hg q hq)⟩
  · rintro ⟨hp, h⟩ K
    exact hasUniversalColimitsOfShape_iff_slicePullback.2 ⟨hp, fun f g hg q hq ↦ h f g hg K q hq⟩

/-! ### Section 3: Square transposition and fat-cone / pullback-cylinder correspondence -/

/-- Transpose an arrow-category edge `F : Δ[1] ⟶ O_X` by swapping the two `Δ[1]` factors of its
square `Δ[1] ⊗ Δ[1] ⟶ X`. -/
@[expose] def arrowTranspose {X : SSet.{u}} (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) :
    (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X :=
  curry ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ uncurry F)

theorem arrowTranspose_involutive {X : SSet.{u}} (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) :
    arrowTranspose (arrowTranspose F) = F := by
  dsimp only [arrowTranspose]
  rw [uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp,
    curry_uncurry]

private def swapHorn22 : (Λ[2, 2] : SSet.{u}) ≅ (Λ[2, 2] : SSet.{u}) where
  hom := SSet.horn₂₂.isPushout.desc SSet.horn₂₂.ι₁₂ SSet.horn₂₂.ι₀₂ SSet.horn₂₂.isPushout.w.symm
  inv := SSet.horn₂₂.isPushout.desc SSet.horn₂₂.ι₁₂ SSet.horn₂₂.ι₀₂ SSet.horn₂₂.isPushout.w.symm
  hom_inv_id := by
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₂.isPushout.inl_desc, SSet.horn₂₂.isPushout.inr_desc,
        Category.comp_id]
    · rw [← Category.assoc, SSet.horn₂₂.isPushout.inr_desc, SSet.horn₂₂.isPushout.inl_desc,
        Category.comp_id]
  inv_hom_id := by
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₂.isPushout.inl_desc, SSet.horn₂₂.isPushout.inr_desc,
        Category.comp_id]
    · rw [← Category.assoc, SSet.horn₂₂.isPushout.inr_desc, SSet.horn₂₂.isPushout.inl_desc,
        Category.comp_id]

private theorem cospanConeProductIso_braiding :
    cospanConeProductIso.{u}.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ swapHorn22.{u}.hom) ≫
      cospanConeProductIso.{u}.hom := by
  have hApp : ∀ {A B : SSet.{u}} {φ ψ : A ⟶ B}, φ = ψ → ∀ x : A _⦋0⦌,
      φ.app (op ⦋0⦌) x = ψ.app (op ⦋0⦌) x := by
    intro A B φ ψ h x; rw [h]
  have hExt1 : ∀ {A : SSet.{u}} (f g : A ⟶ (Δ[1] : SSet.{u})),
      (∀ x : A _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) → f = g := by
    intro A f g h0
    apply NatTrans.ext; funext n; ext x
    rcases n with ⟨n⟩
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    exact congrArg (fun p ↦ ((SSet.stdSimplex.objEquiv p).toOrderHom 0 : ℕ))
      ((ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ n i).op) x).symm.trans
        ((h0 _).trans (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ n i).op) x)))
  have hExt : ∀ {A : SSet.{u}} (f g : A ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]),
      (∀ x : A _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) → f = g := by
    intro A f g h0
    apply CartesianMonoidalCategory.hom_ext
    · exact hExt1 _ _ fun x ↦ congrArg ((fst (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌)) (h0 x)
    · exact hExt1 _ _ fun x ↦ congrArg ((snd (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌)) (h0 x)
  have hPtExt : ∀ (p q : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌),
      (fst (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) p = (fst (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) q →
      (snd (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) p = (snd (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) q →
      p = q := by
    intro p q h1 h2
    apply SSet.yonedaEquiv.symm.injective
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact h1
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact h2
  have hInr : productSquareCospan.{u} ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
      swapHorn22.{u}.hom ≫ productSquareCospan.{u} := by
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, productSquareCospan_first, ← Category.assoc,
        show SSet.horn₂₂.ι₀₂ ≫ swapHorn22.{u}.hom = SSet.horn₂₂.ι₁₂ from
          SSet.horn₂₂.isPushout.inl_desc _ _ _,
        productSquareCospan_second]
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    · rw [← Category.assoc, productSquareCospan_second, ← Category.assoc,
        show SSet.horn₂₂.ι₁₂ ≫ swapHorn22.{u}.hom = SSet.horn₂₂.ι₀₂ from
          SSet.horn₂₂.isPushout.inr_desc _ _ _,
        productSquareCospan_first]
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
  let mkPt (a b : Fin 2) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ :=
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm a))
      (SSet.const (stdSimplex.obj₀Equiv.symm b)) : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)
  have hMkFst (a b : Fin 2) :
      (fst (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) (mkPt a b) = stdSimplex.obj₀Equiv.symm a :=
    hApp (lift_fst (SSet.const (stdSimplex.obj₀Equiv.symm a))
      (SSet.const (stdSimplex.obj₀Equiv.symm b))) (stdSimplex.obj₀Equiv.symm 0)
  have hMkSnd (a b : Fin 2) :
      (snd (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) (mkPt a b) = stdSimplex.obj₀Equiv.symm b :=
    hApp (lift_snd (SSet.const (stdSimplex.obj₀Equiv.symm a))
      (SSet.const (stdSimplex.obj₀Equiv.symm b))) (stdSimplex.obj₀Equiv.symm 0)
  have h01 : (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
      cospanConeProductIso.{u}.hom).app (op ⦋0⦌)
      (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = mkPt 0 1 := by
    rw [productSquareCospan_eq]
    have hEq := hApp productSquareCospan_first.{u} (stdSimplex.obj₀Equiv.symm 0)
    change productSquareCospan.{u}.app (op ⦋0⦌)
      (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _ at hEq
    rw [hEq]
    apply hPtExt
    · rw [hMkFst]
      exact hApp (by simp [SSet.ι₁] :
        (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ fst _ _ = 𝟙 _) _
    · rw [hMkSnd]
      exact hApp (by simp [SSet.ι₁] :
        (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ snd _ _ =
          SSet.const (stdSimplex.obj₀Equiv.symm 1)) _
  have h10 : (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
      cospanConeProductIso.{u}.hom).app (op ⦋0⦌)
      (SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = mkPt 1 0 := by
    rw [productSquareCospan_eq]
    have hEq := hApp productSquareCospan_second.{u} (stdSimplex.obj₀Equiv.symm 0)
    change productSquareCospan.{u}.app (op ⦋0⦌)
      (SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _ at hEq
    rw [hEq]
    apply hPtExt
    · rw [hMkFst]
      exact hApp (lift_fst (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u}))) _
    · rw [hMkSnd]
      exact hApp (lift_snd (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u}))) _
  have h11 : (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
      cospanConeProductIso.{u}.hom).app (op ⦋0⦌)
      (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = mkPt 1 1 := by
    rw [productSquareCospan_eq]
    have hEq := hApp productSquareCospan_first.{u} (stdSimplex.obj₀Equiv.symm 1)
    change productSquareCospan.{u}.app (op ⦋0⦌)
      (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = _ at hEq
    rw [hEq]
    apply hPtExt
    · rw [hMkFst]
      exact hApp (by simp [SSet.ι₁] :
        (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ fst _ _ = 𝟙 _) _
    · rw [hMkSnd]
      exact hApp (by simp [SSet.ι₁] :
        (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ snd _ _ =
          SSet.const (stdSimplex.obj₀Equiv.symm 1)) _
  have hPtCases (p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
      p = mkPt 0 0 ∨ p = mkPt 0 1 ∨ p = mkPt 1 0 ∨ p = mkPt 1 1 := by
    have hEq (a b : Fin 2)
        (ha : stdSimplex.obj₀Equiv ((fst (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) p) = a)
        (hb : stdSimplex.obj₀Equiv ((snd (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) p) = b) :
        p = mkPt a b := by
      apply hPtExt
      · rw [hMkFst, ← ha, Equiv.symm_apply_apply]
      · rw [hMkSnd, ← hb, Equiv.symm_apply_apply]
    match ha : stdSimplex.obj₀Equiv ((fst (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) p),
          hb : stdSimplex.obj₀Equiv ((snd (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) p) with
    | ⟨0, _⟩, ⟨0, _⟩ => left; exact hEq 0 0 ha hb
    | ⟨0, _⟩, ⟨1, _⟩ => right; left; exact hEq 0 1 ha hb
    | ⟨1, _⟩, ⟨0, _⟩ => right; right; left; exact hEq 1 0 ha hb
    | ⟨1, _⟩, ⟨1, _⟩ => right; right; right; exact hEq 1 1 ha hb
  have hInj := (ConcreteCategory.bijective_of_isIso (cospanConeProductIso.{u}.hom.app (op ⦋0⦌))).1
  have hInl : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
      cospanConeProductIso.{u}.hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
    have hNe : ∀ y : (Λ[2, 2] : SSet.{u}) _⦋0⦌,
        (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
          cospanConeProductIso.{u}.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ≠
        (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
          cospanConeProductIso.{u}.hom).app (op ⦋0⦌) y := by
      intro y hy
      have hEq0 : (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2]).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2]).app
          (op ⦋0⦌) y := hInj hy
      let proj : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ⟶ Δ[1] :=
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Λ[2, 2]) ≫
          (simplicialJoinStdIso 0 0).hom
      have hProj := congrArg (proj.app (op ⦋0⦌)) hEq0
      have hL : (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
          proj).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 := by
        have hM : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
            proj = stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) := by
          change (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Λ[2, 2])) ≫
            (simplicialJoinStdIso 0 0).hom = _
          rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
          exact simplicialJoinStdIso_inl 0 0
        rw [hM]; rfl
      have hR : (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
          proj).app (op ⦋0⦌) y = stdSimplex.obj₀Equiv.symm 1 := by
        have hM : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
            proj = stdSimplex.isTerminalObj₀.from Λ[2, 2] ≫
              stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) := by
          change (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Λ[2, 2])) ≫
            (simplicialJoinStdIso 0 0).hom = _
          rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]
          change stdSimplex.isTerminalObj₀.from Λ[2, 2] ≫
            (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom) = _
          exact congrArg (stdSimplex.isTerminalObj₀.from Λ[2, 2] ≫ ·) (simplicialJoinStdIso_inr 0 0)
        rw [hM]
        have hy0 : (stdSimplex.isTerminalObj₀.from Λ[2, 2]).app (op ⦋0⦌) y =
            stdSimplex.obj₀Equiv.symm 0 :=
          stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
        change (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)).app (op ⦋0⦌)
          ((stdSimplex.isTerminalObj₀.from Λ[2, 2]).app (op ⦋0⦌) y) = _
        rw [hy0]; rfl
      have h01' : stdSimplex.obj₀Equiv.symm (0 : Fin 2) = stdSimplex.obj₀Equiv.symm 1 :=
        hL.symm.trans (hProj.trans hR)
      exact absurd (stdSimplex.obj₀Equiv.symm.injective h01') (by decide)
    have hV : (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
        cospanConeProductIso.{u}.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = mkPt 0 0 := by
      rcases hPtCases ((LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
          cospanConeProductIso.{u}.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) with
        h | h | h | h
      · exact h
      · exact absurd (h.trans h01.symm) (hNe _)
      · exact absurd (h.trans h10.symm) (hNe _)
      · exact absurd (h.trans h11.symm) (hNe _)
    apply hExt; intro x
    have hx : x = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
    subst hx
    exact hV
  have hInl0 : (LeanFormalizations.Quasicategories.simplicialJoinInl
      (Δ[0] : SSet.{u}) Λ[2, 2] ≫ cospanConeProductIso.{u}.hom).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = mkPt 0 0 := by
    rw [hInl]
  apply hExt
  intro x
  have hxCases :
      x = (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2]).app
            (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ∨
      ∃ y : (Λ[2, 2] : SSet.{u}) _⦋0⦌,
        x = (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2]).app
          (op ⦋0⦌) y := by
    rcases hPtCases (cospanConeProductIso.{u}.hom.app (op ⦋0⦌) x) with h | h | h | h
    · left; exact hInj (h.trans hInl0.symm)
    · right; exact ⟨_, hInj (h.trans h01.symm)⟩
    · right; exact ⟨_, hInj (h.trans h10.symm)⟩
    · right; exact ⟨_, hInj (h.trans h11.symm)⟩
  rcases hxCases with rfl | ⟨b, rfl⟩
  · have hL : (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
        cospanConeProductIso.{u}.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ swapHorn22.{u}.hom) ≫
        cospanConeProductIso.{u}.hom := by
      rw [← Category.assoc, hInl, ← Category.assoc,
        LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp, hInl]
      apply CartesianMonoidalCategory.hom_ext <;> simp
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  · have hR : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
        cospanConeProductIso.{u}.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ swapHorn22.{u}.hom) ≫
        cospanConeProductIso.{u}.hom := by
      rw [← Category.assoc, productSquareCospan_eq, hInr, ← Category.assoc,
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
        productSquareCospan_eq]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) b

/-- Transposing a square `Δ[1] ⊗ Δ[1] ⟶ X` preserves and reflects being a pullback square. -/
theorem isLimitDiagram_arrowCoherentSquare_transpose {X : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) :
    IsLimitDiagram (arrowCoherentSquare (arrowTranspose F)) ↔
      IsLimitDiagram (arrowCoherentSquare F) := by
  have hSq : arrowCoherentSquare (arrowTranspose F) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ swapHorn22.{u}.hom) ≫ arrowCoherentSquare F := by
    rw [arrowCoherentSquare_eq, arrowCoherentSquare_eq, arrowTranspose, uncurry_curry,
      ← Category.assoc, ← Category.assoc, cospanConeProductIso_braiding]
    simp only [Category.assoc]
  let p : (Λ[2, 2] : SSet.{u}) ⟶ X :=
    simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ arrowCoherentSquare F
  let g : simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ⟶ X :=
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ swapHorn22.{u}.hom) ≫ arrowCoherentSquare F
  have hSq' : arrowCoherentSquare (arrowTranspose F) = g := hSq
  rw [hSq']
  have hcomp : simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ g = swapHorn22.{u}.hom ≫ p := by
    change (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ swapHorn22.{u}.hom)) ≫ arrowCoherentSquare F = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc]
    rfl
  let eOver : simplicialOvercategory p ≅ simplicialOvercategory (swapHorn22.{u}.hom ≫ p) :=
    { hom := simplicialOvercategoryChange (r := swapHorn22.{u}.hom ≫ p) p swapHorn22.{u}.hom (𝟙 X)
        (by simp)
      inv := simplicialOvercategoryChange (r := p) (swapHorn22.{u}.hom ≫ p) swapHorn22.{u}.inv (𝟙 X)
        (by rw [Category.comp_id, ← Category.assoc, swapHorn22.inv_hom_id, Category.id_comp])
      hom_inv_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T x
        change (x ≫ _) ≫ _ = x
        apply (simplicialOvercategoryHomEquiv p T.unop).injective; apply Subtype.ext
        simp only [simplicialOvercategoryHomEquiv_change, Category.comp_id, ← Category.assoc,
          ← simplicialJoinBifunctor.map_comp]
        have hId : (𝟙 T.unop ×ₘ swapHorn22.{u}.inv) ≫ (𝟙 T.unop ×ₘ swapHorn22.{u}.hom) =
            𝟙 (T.unop, (Λ[2, 2] : SSet.{u})) := by
          apply Prod.ext
          · exact Category.id_comp _
          · exact swapHorn22.inv_hom_id
        rw [hId, simplicialJoinBifunctor.map_id, Category.id_comp]
      inv_hom_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T x
        change (x ≫ _) ≫ _ = x
        apply (simplicialOvercategoryHomEquiv (swapHorn22.{u}.hom ≫ p) T.unop).injective
        apply Subtype.ext
        simp only [simplicialOvercategoryHomEquiv_change, Category.comp_id, ← Category.assoc,
          ← simplicialJoinBifunctor.map_comp]
        have hId : (𝟙 T.unop ×ₘ swapHorn22.{u}.hom) ≫ (𝟙 T.unop ×ₘ swapHorn22.{u}.inv) =
            𝟙 (T.unop, (Λ[2, 2] : SSet.{u})) := by
          apply Prod.ext
          · exact Category.id_comp _
          · exact swapHorn22.hom_inv_id
        rw [hId, simplicialJoinBifunctor.map_id, Category.id_comp] }
  have hc : eOver.hom.app (op ⦋0⦌)
      ((simplicialOvercategoryVertexEquiv p).symm ⟨arrowCoherentSquare F, rfl⟩) =
      (simplicialOvercategoryVertexEquiv (swapHorn22.{u}.hom ≫ p)).symm ⟨g, hcomp⟩ := by
    apply (simplicialOvercategoryVertexEquiv (swapHorn22.{u}.hom ≫ p)).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    have h1 : SSet.yonedaEquiv.symm
        (eOver.hom.app (op ⦋0⦌)
          ((simplicialOvercategoryVertexEquiv p).symm ⟨arrowCoherentSquare F, rfl⟩)) =
        SSet.yonedaEquiv.symm
          ((simplicialOvercategoryVertexEquiv p).symm ⟨arrowCoherentSquare F, rfl⟩) ≫ eOver.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialOvercategoryVertexEquiv_apply, h1, simplicialOvercategoryHomEquiv_change,
      Category.comp_id]
    have hf : SSet.yonedaEquiv.symm
        ((simplicialOvercategoryVertexEquiv p).symm ⟨arrowCoherentSquare F, rfl⟩) =
        (simplicialOvercategoryHomEquiv p Δ[0]).symm ⟨arrowCoherentSquare F, rfl⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact simplicialOvercategoryVertexEquiv_symm_apply p ⟨arrowCoherentSquare F, rfl⟩
    rw [hf, Equiv.apply_symm_apply]
    rfl
  dsimp only [IsLimitDiagram, IsInfinityLimit]
  have hiso : LeanFormalizations.Quasicategories.IsFinal (simplicialOvercategory p)
      ((simplicialOvercategoryVertexEquiv p).symm ⟨arrowCoherentSquare F, rfl⟩) ↔
      LeanFormalizations.Quasicategories.IsFinal (simplicialOvercategory (swapHorn22.{u}.hom ≫ p))
        (eOver.hom.app (op ⦋0⦌)
          ((simplicialOvercategoryVertexEquiv p).symm ⟨arrowCoherentSquare F, rfl⟩)) := by
    refine ⟨fun h ↦ LeanFormalizations.Quasicategories.IsFinal.map_iso h eOver, fun h ↦ ?_⟩
    have h' := LeanFormalizations.Quasicategories.IsFinal.map_iso h eOver.symm
    rwa [Iso.symm_hom, Iso.hom_inv_id_app_apply] at h'
  have hEq : ∀ {q₁ q₂ : (Λ[2, 2] : SSet.{u}) ⟶ X} (hq : q₁ = q₂)
      (h1 : simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ g = q₁)
      (h2 : simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ g = q₂),
      LeanFormalizations.Quasicategories.IsFinal (simplicialOvercategory q₁)
        ((simplicialOvercategoryVertexEquiv q₁).symm ⟨g, h1⟩) ↔
      LeanFormalizations.Quasicategories.IsFinal (simplicialOvercategory q₂)
        ((simplicialOvercategoryVertexEquiv q₂).symm ⟨g, h2⟩) := by
    rintro _ _ rfl _ _; rfl
  exact (hEq hcomp rfl hcomp).trans (hc ▸ hiso.symm)

/-- Uncurrying the vertex `(arrowVertexEquiv X).symm f : Δ[0] ⟶ O_X` recovers `fst Δ[1] Δ[0] ≫ f`. -/
private theorem uncurry_arrowVertexEquiv_symm {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    uncurry (SSet.const ((arrowVertexEquiv X).symm f) : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) =
      fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ f := by
  let e := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso isTerminalTensorUnit
  have h1 : (SSet.const ((arrowVertexEquiv X).symm f) : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) =
      e.hom ≫ (SSet.unitHomEquiv _).symm ((arrowVertexEquiv X).symm f) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    have hE : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj X))
        (e.inv ≫ SSet.const ((arrowVertexEquiv X).symm f)) =
        (arrowVertexEquiv X).symm f := by
      rfl
    have := congrArg (e.hom ≫ ·) ((SSet.unitHomEquiv _).symm_apply_eq.2 hE.symm)
    rw [← Category.assoc, e.hom_inv_id, Category.id_comp] at this
    exact congrArg SSet.yonedaEquiv this.symm
  rw [h1, uncurry_natural_left]
  dsimp only [arrowVertexEquiv, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk]
  rw [Equiv.apply_symm_apply]
  change ((Δ[1] : SSet.{u}) ◁ e.hom) ≫ uncurry (curry' f) = _
  have hU : uncurry (curry' f) = (ρ_ (Δ[1] : SSet.{u})).hom ≫ f := by
    rw [← uncurry'_curry' f]
    exact (Iso.hom_inv_id_assoc (ρ_ (Δ[1] : SSet.{u})) (uncurry (curry' f))).symm
  rw [hU, ← Category.assoc]
  congr 1

/-- Evaluating a vertex `v : Δ[0] ⟶ O_X` along `arrowEndpoint X i` gives the `i`-endpoint of
`arrowVertexEquiv X (yonedaEquiv v)`. -/
private theorem arrowEndpoint_of_point {X : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X)
    (i : Fin 2) :
    v ≫ arrowEndpoint X i = edgeEndpointPoint (arrowVertexEquiv X (SSet.yonedaEquiv v)) i := by
  have hv : v = SSet.const ((arrowVertexEquiv X).symm (arrowVertexEquiv X (SSet.yonedaEquiv v))) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.symm_apply_apply]
  conv_lhs => rw [hv]
  rw [← curry_uncurry (SSet.const _), curry_arrowEndpoint, uncurry_arrowVertexEquiv_symm]
  fin_cases i <;> dsimp
  · rw [edgeEndpointPoint_zero, ← Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    apply SSet.stdSimplex.objEquiv.injective
    ext j; fin_cases j; rfl
  · rw [edgeEndpointPoint_one, ← Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    apply SSet.stdSimplex.objEquiv.injective
    ext j; fin_cases j; rfl

/-- The edge `f : Δ[1] ⟶ X` at the apex of a transformation `α : fatJoin A Δ[0] ⟶ O_X`. -/
@[expose] def fatConeApexEdge {A X : SSet.{u}}
    (α : fatJoin A (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) : (Δ[1] : SSet.{u}) ⟶ X :=
  arrowVertexEquiv X (SSet.yonedaEquiv (fatJoinInr A (Δ[0] : SSet.{u}) ≫ α))

/-- Given `α : fatJoin A Δ[0] ⟶ O_X`, the induced diagram `A ⟶ X^{/f(i)}` at endpoint `i : Fin 2`
(`0` for source `p`, `1` for target `q`). -/
@[expose] def fatConeEndpointSlice {A X : SSet.{u}}
    (α : fatJoin A (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) (i : Fin 2) :
    A ⟶ fixedTargetArrowFiber (edgeEndpointPoint (fatConeApexEdge α) i) :=
  ((fatOvercategoryHomEquiv (edgeEndpointPoint (fatConeApexEdge α) i) A).symm
    ⟨α ≫ arrowEndpoint X i, by
      rw [← Category.assoc]
      exact arrowEndpoint_of_point (fatJoinInr A (Δ[0] : SSet.{u}) ≫ α) i⟩) ≫
    (fatOvercategoryFixedTargetIso (edgeEndpointPoint (fatConeApexEdge α) i)).hom

/-- The source projection `fixedTargetSource` of `fatConeEndpointSlice α i` recovers the base
restriction `fatJoinInl A Δ[0] ≫ α ≫ arrowEndpoint X i`. -/
theorem fatConeEndpointSlice_source {A X : SSet.{u}}
    (α : fatJoin A (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) (i : Fin 2) :
    fatConeEndpointSlice α i ≫ fixedTargetSource (edgeEndpointPoint (fatConeApexEdge α) i) =
      fatJoinInl A (Δ[0] : SSet.{u}) ≫ α ≫ arrowEndpoint X i := by
  dsimp only [fatConeEndpointSlice, fixedTargetSource]
  rw [Category.assoc, fatOvercategoryFixedTargetIso_hom_source,
    fatOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]

/-- Explicit uncurried formula for `fatConeEndpointSlice α i ≫ pullback.fst`. -/
private theorem uncurry_fatConeEndpointSlice_fst {A X : SSet.{u}}
    (α : fatJoin A (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) (i : Fin 2) :
    uncurry (fatConeEndpointSlice α i ≫ pullback.fst (arrowEndpoint X 1) _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i))
        (lift (lift (snd (Δ[1] : SSet.{u}) A) (stdSimplex.isTerminalObj₀.from _))
          (fst (Δ[1] : SSet.{u}) A) ≫ fatJoinCylinder A (Δ[0] : SSet.{u})) ≫
        uncurry α := by
  dsimp only [fatConeEndpointSlice]
  rw [Category.assoc, fatOvercategoryFixedTargetIso_hom_fst, Equiv.apply_symm_apply]
  change lift (lift (snd (Δ[1] : SSet.{u}) A) (stdSimplex.isTerminalObj₀.from _))
    (fst (Δ[1] : SSet.{u}) A) ≫ fatJoinCylinder A (Δ[0] : SSet.{u}) ≫ (α ≫ arrowEndpoint X i) = _
  have hE : α ≫ arrowEndpoint X i = leftCylinderEndpoint i _ ≫ uncurry α := by
    rw [← curry_uncurry α, curry_arrowEndpoint, uncurry_curry]
  rw [hE, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Given `α : fatJoin A Δ[0] ⟶ O_X`, construct the pullback cylinder
`A ⊗ Δ[1] ⟶ pullback (arrowEndpoint X 1) (fatConeApexEdge α)` over `Δ[1]`. -/
private def fatConeTransToPullbackCyl {A X : SSet.{u}}
    (α : fatJoin A (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) :
    A ⊗ (Δ[1] : SSet.{u}) ⟶ pullback (arrowEndpoint X 1) (fatConeApexEdge α) :=
  let raw : (Δ[1] : SSet.{u}) ⊗ (A ⊗ Δ[1]) ⟶ X :=
    lift (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ snd A Δ[1])
      (lift (lift (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ fst A Δ[1])
          (stdSimplex.isTerminalObj₀.from _))
        (fst (Δ[1] : SSet.{u}) (A ⊗ Δ[1])) ≫ fatJoinCylinder A (Δ[0] : SSet.{u})) ≫
      uncurry α
  pullback.lift (curry raw) (snd A Δ[1]) (by
    rw [curry_arrowEndpoint 1 raw]
    dsimp only [raw]
    have hCyl : leftCylinderEndpoint 1 (A ⊗ (Δ[1] : SSet.{u})) ≫
        lift (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ snd A Δ[1])
          (lift (lift (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ fst A Δ[1])
              (stdSimplex.isTerminalObj₀.from _))
            (fst (Δ[1] : SSet.{u}) (A ⊗ Δ[1])) ≫ fatJoinCylinder A (Δ[0] : SSet.{u})) =
        lift (snd A Δ[1]) (stdSimplex.isTerminalObj₀.from (A ⊗ Δ[1]) ≫ fatJoinInr A Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftCylinderEndpoint]
      · simp only [Category.assoc, lift_snd]
        have hι₁ : leftCylinderEndpoint 1 (A ⊗ (Δ[1] : SSet.{u})) ≫
            lift (lift (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ fst A Δ[1])
              (stdSimplex.isTerminalObj₀.from _)) (fst (Δ[1] : SSet.{u}) (A ⊗ Δ[1])) =
            lift (fst A Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · apply CartesianMonoidalCategory.hom_ext
            · simp [leftCylinderEndpoint, SSet.ι₁]
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp [leftCylinderEndpoint, SSet.ι₁, SSet.comp_const]
        rw [← Category.assoc, hι₁, Category.assoc, ι₁_fatJoinCylinder, lift_snd_assoc]
    rw [← Category.assoc, hCyl]
    have hApex : lift (snd A Δ[1]) (stdSimplex.isTerminalObj₀.from (A ⊗ Δ[1]) ≫ fatJoinInr A Δ[0]) ≫
        uncurry α = snd A Δ[1] ≫ fatConeApexEdge α := by
      have hSplit : lift (snd A (Δ[1] : SSet.{u}))
          (stdSimplex.isTerminalObj₀.from (A ⊗ Δ[1]) ≫ fatJoinInr A Δ[0]) =
          lift (snd A Δ[1]) (stdSimplex.isTerminalObj₀.from (A ⊗ Δ[1])) ≫
            ((Δ[1] : SSet.{u}) ◁ fatJoinInr A (Δ[0] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [hSplit, Category.assoc, ← uncurry_natural_left]
      have hV : fatJoinInr A (Δ[0] : SSet.{u}) ≫ α =
          SSet.const ((arrowVertexEquiv X).symm (fatConeApexEdge α)) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        exact (Equiv.symm_apply_apply (arrowVertexEquiv X) _).symm
      rw [hV, uncurry_arrowVertexEquiv_symm, ← Category.assoc, lift_fst]
    exact hApex)

private theorem fatConeTransToPullbackCyl_over {A X : SSet.{u}}
    (α : fatJoin A (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) :
    fatConeTransToPullbackCyl α ≫ pullback.snd (arrowEndpoint X 1) (fatConeApexEdge α) =
      snd A Δ[1] :=
  pullback.lift_snd _ _ _

private theorem fatConeTransToPullbackCyl_face {A X : SSet.{u}}
    (α : fatJoin A (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) (i : Fin 2) :
    IntervalCorrespondence.intervalFace A i ≫ fatConeTransToPullbackCyl α =
      fatConeEndpointSlice α i ≫
        (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint X 1) (fatConeApexEdge α) i).inv ≫
        pullback.fst _ _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, fatConeTransToPullbackCyl, pullback.lift_fst]
    have hRHS : fatConeEndpointSlice α i ≫
        (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint X 1) (fatConeApexEdge α) i).inv ≫
        pullback.fst _ _ ≫ pullback.fst (arrowEndpoint X 1) (fatConeApexEdge α) =
        fatConeEndpointSlice α i ≫ pullback.fst (arrowEndpoint X 1) _ := by
      congr 1
      rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
    rw [Category.assoc, Category.assoc, hRHS]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_fatConeEndpointSlice_fst, ← Category.assoc]
    congr 1
  · rw [Category.assoc, fatConeTransToPullbackCyl_over, lift_snd, Category.assoc, Category.assoc,
      pullback.condition, SSet.comp_const]
    exact (SSet.comp_const _ _).symm

private theorem fatConeTransToPullbackCyl_edge {A X : SSet.{u}}
    (α : fatJoin A (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) (x : A _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ fatConeTransToPullbackCyl α ≫
        pullback.fst (arrowEndpoint X 1) (fatConeApexEdge α) =
      arrowTranspose (fatConeRadialEdge (SSet.const x) ≫ α) := by
  dsimp only [fatConeTransToPullbackCyl, arrowTranspose]
  rw [pullback.lift_fst]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc, uncurry_natural_left,
    ← Category.assoc]
  congr 1

/-- Given a cylinder `H : A ⊗ Δ[1] ⟶ pullback (arrowEndpoint X 1) f` over `Δ[1]`, construct the
fat-cone transformation `α : fatJoin A Δ[0] ⟶ O_X` whose apex edge is `f` and whose radial edges
are transposes of the vertical edges `intervalEdge x ≫ H ≫ pullback.fst`. -/
private def pullbackCylToFatConeTrans {A X : SSet.{u}} {f : (Δ[1] : SSet.{u}) ⟶ X}
    (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ pullback (arrowEndpoint X 1) f)
    (hOver : H ≫ pullback.snd (arrowEndpoint X 1) f = snd A Δ[1]) :
    fatJoin A (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X :=
  let h : (Δ[1] : SSet.{u}) ⊗ (A ⊗ Δ[1]) ⟶ X := uncurry (H ≫ pullback.fst (arrowEndpoint X 1) f)
  let base : A ⟶ (ihom Δ[1]).obj X :=
    curry (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (lift (snd Δ[1] A) (fst Δ[1] A)) ≫ h)
  let cyl : (A ⊗ (Δ[0] : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X :=
    curry (lift (snd (Δ[1] : SSet.{u}) ((A ⊗ Δ[0]) ⊗ Δ[1]) ≫ snd (A ⊗ Δ[0]) Δ[1])
      (lift (snd (Δ[1] : SSet.{u}) ((A ⊗ Δ[0]) ⊗ Δ[1]) ≫ fst (A ⊗ Δ[0]) Δ[1] ≫ fst A Δ[0])
        (fst (Δ[1] : SSet.{u}) ((A ⊗ Δ[0]) ⊗ Δ[1]))) ≫ h)
  let apex : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X :=
    SSet.const ((arrowVertexEquiv X).symm f)
  fatJoin.desc base cyl apex
    (by
      dsimp only [base, cyl]
      rw [← curry_natural_left, ← curry_natural_left]
      congr 1
    )
    (by
      dsimp only [cyl, apex]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_arrowVertexEquiv_symm,
        ← Category.assoc]
      have h1 : (Δ[1] ◁ SSet.ι₁) ≫
          lift (snd (Δ[1] : SSet.{u}) ((A ⊗ Δ[0]) ⊗ Δ[1]) ≫ snd (A ⊗ Δ[0]) Δ[1])
            (lift (snd (Δ[1] : SSet.{u}) ((A ⊗ Δ[0]) ⊗ Δ[1]) ≫ fst (A ⊗ Δ[0]) Δ[1] ≫ fst A Δ[0])
              (fst (Δ[1] : SSet.{u}) ((A ⊗ Δ[0]) ⊗ Δ[1]))) =
          lift (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[0]) ≫ fst A Δ[0]) (fst (Δ[1] : SSet.{u}) (A ⊗ Δ[0])) ≫
            leftCylinderEndpoint 1 (A ⊗ Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁, leftCylinderEndpoint, SSet.comp_const]
        · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, leftCylinderEndpoint]
      rw [h1, Category.assoc]
      dsimp only [h]
      rw [← curry_arrowEndpoint 1, curry_uncurry, Category.assoc, pullback.condition,
        ← Category.assoc H, hOver, ← Category.assoc, lift_snd, ← Category.assoc, whiskerLeft_fst])

private theorem pullbackCylToFatConeTrans_apexEdge {A X : SSet.{u}} {f : (Δ[1] : SSet.{u}) ⟶ X}
    (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ pullback (arrowEndpoint X 1) f)
    (hOver : H ≫ pullback.snd (arrowEndpoint X 1) f = snd A Δ[1]) :
    fatConeApexEdge (pullbackCylToFatConeTrans H hOver) = f := by
  dsimp only [fatConeApexEdge, pullbackCylToFatConeTrans]
  rw [fatJoin.inr_desc, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]

private theorem pullbackCylToFatConeTrans_radialEdge {A X : SSet.{u}} {f : (Δ[1] : SSet.{u}) ⟶ X}
    (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ pullback (arrowEndpoint X 1) f)
    (hOver : H ≫ pullback.snd (arrowEndpoint X 1) f = snd A Δ[1]) (x : A _⦋0⦌) :
    fatConeRadialEdge (SSet.const x) ≫ pullbackCylToFatConeTrans H hOver =
      arrowTranspose (IntervalCorrespondence.intervalEdge x ≫ H ≫ pullback.fst (arrowEndpoint X 1) f) := by
  dsimp only [fatConeRadialEdge, pullbackCylToFatConeTrans, arrowTranspose]
  rw [Category.assoc, fatJoin.cylinder_desc]
  apply uncurry_injective
  have hT : uncurry (IntervalCorrespondence.intervalEdge x ≫ H ≫ pullback.fst (arrowEndpoint X 1) f) =
      ((Δ[1] : SSet.{u}) ◁ IntervalCorrespondence.intervalEdge x) ≫
        uncurry (H ≫ pullback.fst (arrowEndpoint X 1) f) := by
    rw [← uncurry_natural_left]
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc, hT,
    ← Category.assoc]
  congr 1

private theorem pullbackCylToFatConeTrans_roundtrip {A X : SSet.{u}} {f : (Δ[1] : SSet.{u}) ⟶ X}
    (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ pullback (arrowEndpoint X 1) f)
    (hOver : H ≫ pullback.snd (arrowEndpoint X 1) f = snd A Δ[1]) :
    fatConeTransToPullbackCyl (pullbackCylToFatConeTrans H hOver) ≫
        pullback.fst (arrowEndpoint X 1) _ =
      H ≫ pullback.fst (arrowEndpoint X 1) f := by
  dsimp only [fatConeTransToPullbackCyl]
  rw [pullback.lift_fst]
  apply uncurry_injective
  rw [uncurry_curry]
  have hCyl : lift (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ snd A Δ[1])
      (lift (lift (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ fst A Δ[1])
          (stdSimplex.isTerminalObj₀.from _))
        (fst (Δ[1] : SSet.{u}) (A ⊗ Δ[1])) ≫ fatJoinCylinder A (Δ[0] : SSet.{u})) ≫
      uncurry (pullbackCylToFatConeTrans H hOver) =
      lift (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ snd A Δ[1])
        (lift (lift (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ fst A Δ[1])
            (stdSimplex.isTerminalObj₀.from _))
          (fst (Δ[1] : SSet.{u}) (A ⊗ Δ[1]))) ≫
        uncurry (fatJoinCylinder A (Δ[0] : SSet.{u}) ≫ pullbackCylToFatConeTrans H hOver) := by
    rw [uncurry_natural_left, ← Category.assoc]
    congr 1
  rw [hCyl]
  dsimp only [pullbackCylToFatConeTrans]
  rw [fatJoin.cylinder_desc, uncurry_curry, ← Category.assoc]
  convert Category.id_comp (uncurry (H ≫ pullback.fst (arrowEndpoint X 1) f))
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

/-! ### Section 4: HTT Lemma 6.1.3.3 (Five equivalent criteria for universal colimits) -/

/-- Canonical isomorphism `K▷ ⋆ Δ⁰ ≅ K ⋆ Δ¹` (`(K ⋆ Δ⁰) ⋆ Δ⁰ ≅ K ⋆ (Δ⁰ ⋆ Δ⁰) ≅ K ⋆ Δ¹`). -/
@[expose] def rightConeJoinPointIso (K : SSet.{u}) :
    simplicialJoin (simplicialRightCone K) (Δ[0] : SSet.{u}) ≅ simplicialJoin K (Δ[1] : SSet.{u}) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator K (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl K).prod (simplicialJoinStdIso 0 0))

/-- The base inclusion `K▷ ↪ K▷ ⋆ Δ⁰ ≅ K ⋆ Δ¹` is `K ⋆ {0} ↪ K ⋆ Δ¹`. -/
theorem simplicialJoinInl_rightConeJoinPointIso (K : SSet.{u}) :
    simplicialJoinInl (simplicialRightCone K) (Δ[0] : SSet.{u}) ≫
      (rightConeJoinPointIso K).hom =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) := by
  change (LeanFormalizations.Quasicategories.simplicialJoinInl
        (LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator K
        (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom) ≫
      simplicialJoinBifunctor.map (𝟙 K ×ₘ (simplicialJoinStdIso 0 0).hom) = _
  rw [LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator K Δ[0] Δ[0]]
  change simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInl Δ[0] Δ[0]) ≫
    simplicialJoinBifunctor.map (𝟙 K ×ₘ (simplicialJoinStdIso 0 0).hom) = _
  rw [← simplicialJoinBifunctor.map_comp]
  congr 1
  apply Prod.ext
  · exact Category.id_comp _
  · dsimp
    rw [simplicialJoinStdIso_inl 0 0]
    congr 1
    ext i; fin_cases i; rfl

/-- The apex inclusion `Δ⁰ ↪ K▷ ⋆ Δ⁰ ≅ K ⋆ Δ¹` is `{1} ↪ K ⋆ Δ¹`. -/
theorem simplicialJoinInr_rightConeJoinPointIso (K : SSet.{u}) :
    simplicialJoinInr (simplicialRightCone K) (Δ[0] : SSet.{u}) ≫
      (rightConeJoinPointIso K).hom =
      stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K (Δ[1] : SSet.{u}) := by
  change (LeanFormalizations.Quasicategories.simplicialJoinInr
        (LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator K
        (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom) ≫
      simplicialJoinBifunctor.map (𝟙 K ×ₘ (simplicialJoinStdIso 0 0).hom) = _
  have h1 : LeanFormalizations.Quasicategories.simplicialJoinInr
        (LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator K
        (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom =
      LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        LeanFormalizations.Quasicategories.simplicialJoinInr K
          (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) := by
    rw [← LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator K Δ[0] Δ[0],
      ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.id_comp]
  rw [h1]
  change (simplicialJoinInr Δ[0] Δ[0] ≫ simplicialJoinInr K (simplicialJoin Δ[0] Δ[0])) ≫
    simplicialJoinBifunctor.map (𝟙 K ×ₘ (simplicialJoinStdIso 0 0).hom) = _
  rw [Category.assoc, simplicialJoinInr_naturality, ← Category.assoc, simplicialJoinStdIso_inr 0 0]
  congr 2
  ext i; fin_cases i; rfl

/-- The overcategory diagram `K▷ ⟶ X_{/p({1})}` associated to `p : K ⋆ Δ¹ ⟶ X`. -/
@[expose] def joinIntervalOvercategoryDiagram {K X : SSet.{u}}
    (p : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ X) :
    simplicialRightCone K ⟶
      simplicialOvercategory (stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K Δ[1] ≫ p) :=
  (simplicialOvercategoryHomEquiv
    (stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K Δ[1] ≫ p) (simplicialRightCone K)).symm
    ⟨(rightConeJoinPointIso K).hom ≫ p, by
      rw [← Category.assoc, simplicialJoinInr_rightConeJoinPointIso, Category.assoc]⟩

/-- The projection `X_{/p({1})} ⟶ X` sends `joinIntervalOvercategoryDiagram p` to `p|_{K ⋆ {0}}`. -/
theorem joinIntervalOvercategoryDiagram_projection {K X : SSet.{u}}
    (p : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ X) :
    joinIntervalOvercategoryDiagram p ≫
      simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K Δ[1] ≫ p) =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ p := by
  dsimp only [joinIntervalOvercategoryDiagram]
  rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  change (simplicialJoinInl (simplicialRightCone K) (Δ[0] : SSet.{u}) ≫
      (rightConeJoinPointIso K).hom) ≫ p = _
  rw [simplicialJoinInl_rightConeJoinPointIso]
  rfl

/-- **HTT Lemma 6.1.3.3, `(1) ⇔ (2)` (for a fixed shape `K`).**
Universal `K`-indexed colimits hold iff Cartesian transformations on fat cones `K▷ ⋄ Δ⁰` reflect
slice colimit diagrams from target to source. (Requires only that `X` admits pullbacks.) -/
theorem hasUniversalColimitsOfShape_iff_fatCone {K X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1)) :
    HasUniversalColimitsOfShape K X ↔
      ∀ α : fatJoin (simplicialRightCone K) (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X,
        IsCartesianTransformation α →
        IsColimitDiagram (fatConeEndpointSlice α 1) →
        IsColimitDiagram (fatConeEndpointSlice α 0) := by
  constructor
  · intro hUniv α hCart hq
    let f := fatConeApexEdge α
    let hp_f : IsCartesianFibration (pullback.snd (arrowEndpoint X 1) f) :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint X 1) f) hp
    obtain ⟨g, hg⟩ := exists_arrowPullbackFunctor hp f
    obtain ⟨G, hG⟩ := hg
    let Ghom : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⊗ (Δ[1] : SSet.{u}) ⟶
        pullback (arrowEndpoint X 1) f := G.hom
    have hGover : Ghom ≫ pullback.snd (arrowEndpoint X 1) f = snd _ Δ[1] := G.over
    have hGatTarget : IntervalCorrespondence.intervalFace _ 1 ≫ Ghom =
        (arrowPullbackCorrespondence f).targetInclusion := G.atTarget
    have hGatSource : IntervalCorrespondence.intervalFace _ 0 ≫ Ghom =
        g ≫ (arrowPullbackCorrespondence f).sourceInclusion := G.atSource
    let q' := fatConeEndpointSlice α 1
    let p' := fatConeEndpointSlice α 0
    -- Compare the cylinder `H₁ := fatConeTransToPullbackCyl α` with `H₂ := (q' ▷ Δ[1]) ≫ Ghom`:
    let H₁ := fatConeTransToPullbackCyl α
    let H₂ : simplicialRightCone K ⊗ (Δ[1] : SSet.{u}) ⟶ pullback (arrowEndpoint X 1) f :=
      (q' ▷ Δ[1]) ≫ Ghom
    have hOver₁ : H₁ ≫ pullback.snd (arrowEndpoint X 1) f = snd _ Δ[1] :=
      fatConeTransToPullbackCyl_over α
    have hOver₂ : H₂ ≫ pullback.snd (arrowEndpoint X 1) f = snd _ Δ[1] := by
      dsimp only [H₂]; rw [Category.assoc, hGover, whiskerRight_snd]
    have hTarget : IntervalCorrespondence.intervalFace _ 1 ≫ H₁ =
        IntervalCorrespondence.intervalFace _ 1 ≫ H₂ := by
      rw [fatConeTransToPullbackCyl_face α 1]
      dsimp only [H₂]
      have hFace : IntervalCorrespondence.intervalFace _ 1 ≫ (q' ▷ Δ[1]) =
          q' ≫ IntervalCorrespondence.intervalFace _ 1 := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [← Category.assoc _ (q' ▷ Δ[1]), hFace, Category.assoc, hGatTarget]
      rfl
    have hCart₁ (x : (simplicialRightCone K) _⦋0⦌) :
        IsCartesianEdge (pullback.snd (arrowEndpoint X 1) f)
          (IntervalCorrespondence.intervalEdge x ≫ H₁) := by
      apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint X 1) f)
      rw [Category.assoc, fatConeTransToPullbackCyl_edge α x,
        isCartesianEdge_arrowTarget_iff_isLimitDiagram,
        isLimitDiagram_arrowCoherentSquare_transpose]
      exact (isCartesianTransformation_fatRightCone_iff α).1 hCart (SSet.const x)
    have hCart₂ (x : (simplicialRightCone K) _⦋0⦌) :
        IsCartesianEdge (pullback.snd (arrowEndpoint X 1) f)
          (IntervalCorrespondence.intervalEdge x ≫ H₂) := by
      dsimp only [H₂]
      have hEdge : IntervalCorrespondence.intervalEdge x ≫ (q' ▷ Δ[1]) =
          IntervalCorrespondence.intervalEdge (q'.app (op ⦋0⦌) x) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
      rw [← Category.assoc, hEdge]
      exact hG (q'.app (op ⦋0⦌) x)
    have hFib := areHomotopic_of_cartesian_cylinders hp_f H₁ H₂ hOver₁ hOver₂ hTarget hCart₁ hCart₂
    let e₀ := SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint X 1) f 0
    have h1 : pullback.lift (IntervalCorrespondence.intervalFace _ 0 ≫ H₁)
        (stdSimplex.isTerminalObj₀.from _)
        (by rw [Category.assoc, hOver₁, lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e₀.hom =
        p' := by
      have hL : pullback.lift (IntervalCorrespondence.intervalFace _ 0 ≫ H₁)
          (stdSimplex.isTerminalObj₀.from _)
          (by rw [Category.assoc, hOver₁, lift_snd]; exact (SSet.comp_const _ _).symm) =
          p' ≫ e₀.inv := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, fatConeTransToPullbackCyl_face α 0, Category.assoc]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hL, Category.assoc, e₀.inv_hom_id, Category.comp_id]
    have h2 : pullback.lift (IntervalCorrespondence.intervalFace _ 0 ≫ H₂)
        (stdSimplex.isTerminalObj₀.from _)
        (by rw [Category.assoc, hOver₂, lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e₀.hom =
        q' ≫ g := by
      have hFace0 : IntervalCorrespondence.intervalFace _ 0 ≫ H₂ =
          q' ≫ g ≫ (arrowPullbackCorrespondence f).sourceInclusion := by
        dsimp only [H₂]
        have hFace : IntervalCorrespondence.intervalFace _ 0 ≫ (q' ▷ Δ[1]) =
            q' ≫ IntervalCorrespondence.intervalFace _ 0 := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, hFace, Category.assoc, hGatSource]
        rfl
      have hL : pullback.lift (IntervalCorrespondence.intervalFace _ 0 ≫ H₂)
          (stdSimplex.isTerminalObj₀.from _)
          (by rw [Category.assoc, hOver₂, lift_snd]; exact (SSet.comp_const _ _).symm) =
          q' ≫ g ≫ e₀.inv := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, hFace0]; rfl
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hL, Category.assoc, Category.assoc, e₀.inv_hom_id, Category.comp_id]
    have hpHom : AreHomotopic p' (q' ≫ g) := by
      rw [← h1, ← h2]
      exact hFib.comp_right e₀.hom
    exact (isColimitDiagram_iff_of_areHomotopic hpHom).2 (hUniv.2 f g ⟨G, hG⟩ q' hq)
  · intro hFat
    refine ⟨hp, fun f g ⟨G, hG⟩ q hq ↦ ?_⟩
    let Ghom : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⊗ (Δ[1] : SSet.{u}) ⟶
        pullback (arrowEndpoint X 1) f := G.hom
    have hGover : Ghom ≫ pullback.snd (arrowEndpoint X 1) f = snd _ Δ[1] := G.over
    have hGatTarget : IntervalCorrespondence.intervalFace _ 1 ≫ Ghom =
        (arrowPullbackCorrespondence f).targetInclusion := G.atTarget
    have hGatSource : IntervalCorrespondence.intervalFace _ 0 ≫ Ghom =
        g ≫ (arrowPullbackCorrespondence f).sourceInclusion := G.atSource
    let H : simplicialRightCone K ⊗ (Δ[1] : SSet.{u}) ⟶ pullback (arrowEndpoint X 1) f :=
      (q ▷ Δ[1]) ≫ Ghom
    have hOver : H ≫ pullback.snd (arrowEndpoint X 1) f = snd _ Δ[1] := by
      dsimp only [H]; rw [Category.assoc, hGover, whiskerRight_snd]
    let α := pullbackCylToFatConeTrans H hOver
    have hApex : fatConeApexEdge α = f := pullbackCylToFatConeTrans_apexEdge H hOver
    have hCart : IsCartesianTransformation α := by
      refine (isCartesianTransformation_fatRightCone_iff α).2 fun v ↦ ?_
      have hv : v = SSet.const (SSet.yonedaEquiv v) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      rw [hv, pullbackCylToFatConeTrans_radialEdge H hOver,
        isLimitDiagram_arrowCoherentSquare_transpose,
        ← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
      have hEdge : IntervalCorrespondence.intervalEdge (SSet.yonedaEquiv v) ≫ H =
          IntervalCorrespondence.intervalEdge (q.app (op ⦋0⦌) (SSet.yonedaEquiv v)) ≫ Ghom := by
        dsimp only [H]
        rw [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
      have hCartPb : IsCartesianEdge (pullback.snd (arrowEndpoint X 1) f)
          (IntervalCorrespondence.intervalEdge (SSet.yonedaEquiv v) ≫ H) := by
        rw [hEdge]
        exact hG (q.app (op ⦋0⦌) (SSet.yonedaEquiv v))
      -- Transport `IsCartesianEdge` along `pullback.fst`:
      rw [← Category.assoc]
      exact hp.isCartesianEdge_of_isLocallyCartesianEdge
        ((isLocallyCartesianEdge_iff_of_isPullback
          (IsPullback.of_hasPullback (arrowEndpoint X 1) f)
          (IntervalCorrespondence.intervalEdge (SSet.yonedaEquiv v) ≫ H)).1
          hCartPb.isLocallyCartesianEdge)
    -- Identify `fatConeEndpointSlice α 1` with `q` and `fatConeEndpointSlice α 0` with `q ≫ g` (up to `hApex`)!
    have hSliceEq (i : Fin 2) :
        fatConeEndpointSlice α i ≫ pullback.fst (arrowEndpoint X 1) _ =
          IntervalCorrespondence.intervalFace _ i ≫ H ≫ pullback.fst (arrowEndpoint X 1) f := by
      have h1 := congrArg (· ≫ pullback.fst (arrowEndpoint X 1) (fatConeApexEdge α))
        (fatConeTransToPullbackCyl_face α i)
      rw [Category.assoc, pullbackCylToFatConeTrans_roundtrip H hOver] at h1
      have h2 : fatConeEndpointSlice α i ≫
          (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint X 1) (fatConeApexEdge α) i).inv ≫
          pullback.fst _ _ ≫ pullback.fst (arrowEndpoint X 1) (fatConeApexEdge α) =
          fatConeEndpointSlice α i ≫ pullback.fst (arrowEndpoint X 1) _ := by
        congr 1
        rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
      rw [Category.assoc, Category.assoc, Category.assoc, h2] at h1
      exact h1.symm
    have hEqToHomFst {e₁ e₂ : (Δ[1] : SSet.{u}) ⟶ X} (he : e₁ = e₂) (i : Fin 2) :
        eqToHom (congrArg (fun e ↦ fixedTargetArrowFiber (edgeEndpointPoint e i)) he) ≫
          pullback.fst (arrowEndpoint X 1) (edgeEndpointPoint e₂ i) =
        pullback.fst (arrowEndpoint X 1) (edgeEndpointPoint e₁ i) := by
      subst he; exact Category.id_comp _
    have h1_eq : fatConeEndpointSlice α 1 =
        q ≫ eqToHom (congrArg (fun e ↦ fixedTargetArrowFiber (edgeEndpointPoint e 1)) hApex.symm) := by
      apply pullback.hom_ext
      · rw [hSliceEq 1]
        have hFace : IntervalCorrespondence.intervalFace _ 1 ≫ H =
            q ≫ (arrowPullbackCorrespondence f).targetInclusion := by
          dsimp only [H]
          have hF : IntervalCorrespondence.intervalFace _ 1 ≫ (q ▷ Δ[1]) =
              q ≫ IntervalCorrespondence.intervalFace _ 1 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
          rw [← Category.assoc, hF, Category.assoc, hGatTarget]
          rfl
        rw [← Category.assoc, hFace, Category.assoc]
        dsimp only [arrowPullbackCorrespondence, IntervalCorrespondence.ofEdge,
          IntervalCorrespondence.targetInclusion]
        rw [Category.assoc, Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc, hEqToHomFst hApex.symm 1]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have h0_eq : fatConeEndpointSlice α 0 =
        (q ≫ g) ≫ eqToHom (congrArg (fun e ↦ fixedTargetArrowFiber (edgeEndpointPoint e 0)) hApex.symm) := by
      apply pullback.hom_ext
      · rw [hSliceEq 0]
        have hFace : IntervalCorrespondence.intervalFace _ 0 ≫ H =
            q ≫ g ≫ (arrowPullbackCorrespondence f).sourceInclusion := by
          dsimp only [H]
          have hF : IntervalCorrespondence.intervalFace _ 0 ≫ (q ▷ Δ[1]) =
              q ≫ IntervalCorrespondence.intervalFace _ 0 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
          rw [← Category.assoc, hF, Category.assoc, hGatSource]
          rfl
        rw [← Category.assoc, hFace, Category.assoc, Category.assoc]
        dsimp only [arrowPullbackCorrespondence, IntervalCorrespondence.ofEdge,
          IntervalCorrespondence.sourceInclusion]
        rw [Category.assoc, Category.assoc, Category.assoc,
          ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc,
          hEqToHomFst hApex.symm 0]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hq' : IsColimitDiagram (fatConeEndpointSlice α 1) := by
      rw [h1_eq]
      exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso _) q).2 hq
    have hp' : IsColimitDiagram (fatConeEndpointSlice α 0) := hFat α hCart hq'
    rw [h0_eq] at hp'
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _) (q ≫ g)).1 hp'

/-- **HTT Lemma 6.1.3.3 (shape-by-shape five-way equivalence).**
For an ∞-category `X` admitting pullbacks and `K`-indexed colimits, the following five conditions
are equivalent:
1. `HasUniversalColimitsOfShape K X` (pullback functors `f^* : X^{/S} → X^{/T}` preserve `K`-colimits).
2. Cartesian transformations on `K▷ ⋄ Δ⁰` reflect colimit diagrams from target to source slices.
3. Cartesian transformations on `K ⋆ Δ¹` reflect colimit diagrams from target to source overcategories.
4. Cartesian transformations on `K ⋆ Δ¹` reflect colimit diagrams on `K ⋆ {0}` from target to source.
5. Cartesian transformations on `K▷` reflect colimit diagrams from target to source. -/
theorem universalColimitsOfShape_tfae {K X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c) :
    List.TFAE
      [ HasUniversalColimitsOfShape K X
      , ∀ α : fatJoin (simplicialRightCone K) (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X,
          IsCartesianTransformation α →
          IsColimitDiagram (fatConeEndpointSlice α 1) →
          IsColimitDiagram (fatConeEndpointSlice α 0)
      , ∀ α : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X,
          IsCartesianTransformation α →
          IsColimitDiagram (joinIntervalOvercategoryDiagram (α ≫ arrowEndpoint X 1)) →
          IsColimitDiagram (joinIntervalOvercategoryDiagram (α ≫ arrowEndpoint X 0))
      , ∀ α : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X,
          IsCartesianTransformation α →
          IsColimitDiagram
            (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ α ≫ arrowEndpoint X 1) →
          IsColimitDiagram
            (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ α ≫ arrowEndpoint X 0)
      , ∀ α : simplicialRightCone K ⟶ (ihom Δ[1]).obj X,
          IsCartesianTransformation α →
          IsColimitDiagram (α ≫ arrowEndpoint X 1) →
          IsColimitDiagram (α ≫ arrowEndpoint X 0)
      ] := by
  have h12 : HasUniversalColimitsOfShape K X ↔
      ∀ α : fatJoin (simplicialRightCone K) (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X,
        IsCartesianTransformation α →
        IsColimitDiagram (fatConeEndpointSlice α 1) →
        IsColimitDiagram (fatConeEndpointSlice α 0) :=
    hasUniversalColimitsOfShape_iff_fatCone hp
  have h23 :
      (∀ α : fatJoin (simplicialRightCone K) (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X,
        IsCartesianTransformation α →
        IsColimitDiagram (fatConeEndpointSlice α 1) →
        IsColimitDiagram (fatConeEndpointSlice α 0)) →
      ∀ α : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X,
        IsCartesianTransformation α →
        IsColimitDiagram (joinIntervalOvercategoryDiagram (α ≫ arrowEndpoint X 1)) →
        IsColimitDiagram (joinIntervalOvercategoryDiagram (α ≫ arrowEndpoint X 0)) := by
    intro h2 α hCart hq
    let αFat : fatJoin (simplicialRightCone K) (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X :=
      fatJoinComparison (simplicialRightCone K) (Δ[0] : SSet.{u}) ≫
        (rightConeJoinPointIso K).hom ≫ α
    have hCartFat : IsCartesianTransformation αFat := fun e ↦ by
      simpa only [αFat, Category.assoc] using
        hCart (e ≫ fatJoinComparison (simplicialRightCone K) (Δ[0] : SSet.{u}) ≫
          (rightConeJoinPointIso K).hom)
    have hSrcEq (i : Fin 2) :
        fatConeEndpointSlice αFat i ≫
            fixedTargetSource (edgeEndpointPoint (fatConeApexEdge αFat) i) =
          simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
            α ≫ arrowEndpoint X i := by
      rw [fatConeEndpointSlice_source]
      dsimp only [αFat]
      change (fatJoinInl (simplicialRightCone K) (Δ[0] : SSet.{u}) ≫
          fatJoinComparison (simplicialRightCone K) (Δ[0] : SSet.{u})) ≫
          ((rightConeJoinPointIso K).hom ≫ α) ≫ arrowEndpoint X i = _
      rw [fatJoinInl_comparison]
      change (simplicialJoinInl (simplicialRightCone K) (Δ[0] : SSet.{u}) ≫
          (rightConeJoinPointIso K).hom) ≫ α ≫ arrowEndpoint X i = _
      rw [simplicialJoinInl_rightConeJoinPointIso]
      rfl
    have hqBase : IsColimitDiagram
        (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ α ≫ arrowEndpoint X 1) := by
      rw [← joinIntervalOvercategoryDiagram_projection (α ≫ arrowEndpoint X 1)]
      exact (isColimitDiagram_iff_isColimitDiagram_comp_projection _ _ (hColim _)).1 hq
    have hqFat : IsColimitDiagram (fatConeEndpointSlice αFat 1) :=
      isColimitDiagram_of_isColimitDiagram_comp_fixedTargetSource _ _
        (isColimitDiagram_of_eq (hSrcEq 1).symm hqBase)
    have hpFat : IsColimitDiagram (fatConeEndpointSlice αFat 0) := h2 αFat hCartFat hqFat
    have hpBase : IsColimitDiagram
        (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ α ≫ arrowEndpoint X 0) := by
      have hp' := (isColimitDiagram_iff_isColimitDiagram_comp_fixedTargetSource _ _ hColim).1 hpFat
      exact isColimitDiagram_of_eq (hSrcEq 0) hp'
    rw [← joinIntervalOvercategoryDiagram_projection (α ≫ arrowEndpoint X 0)] at hpBase
    exact isColimitDiagram_of_isColimitDiagram_comp_projection _ _ hpBase
  have h34 :
      (∀ α : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X,
        IsCartesianTransformation α →
        IsColimitDiagram (joinIntervalOvercategoryDiagram (α ≫ arrowEndpoint X 1)) →
        IsColimitDiagram (joinIntervalOvercategoryDiagram (α ≫ arrowEndpoint X 0))) →
      ∀ α : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X,
        IsCartesianTransformation α →
        IsColimitDiagram
          (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ α ≫ arrowEndpoint X 1) →
        IsColimitDiagram
          (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ α ≫ arrowEndpoint X 0) := by
    intro h3 α hCart hq
    rw [← joinIntervalOvercategoryDiagram_projection (α ≫ arrowEndpoint X 1)] at hq
    have hq' := isColimitDiagram_of_isColimitDiagram_comp_projection _ _ hq
    have hp' := h3 α hCart hq'
    rw [← joinIntervalOvercategoryDiagram_projection (α ≫ arrowEndpoint X 0)]
    exact (isColimitDiagram_iff_isColimitDiagram_comp_projection _ _ (hColim _)).1 hp'
  have h45 :
      (∀ α : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X,
        IsCartesianTransformation α →
        IsColimitDiagram
          (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ α ≫ arrowEndpoint X 1) →
        IsColimitDiagram
          (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ α ≫ arrowEndpoint X 0)) →
      ∀ α : simplicialRightCone K ⟶ (ihom Δ[1]).obj X,
        IsCartesianTransformation α →
        IsColimitDiagram (α ≫ arrowEndpoint X 1) →
        IsColimitDiagram (α ≫ arrowEndpoint X 0) := by
    intro h4 α hCart hq
    let r : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ simplicialJoin K (Δ[0] : SSet.{u}) :=
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
    have hr : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ r =
        𝟙 (simplicialJoin K (Δ[0] : SSet.{u})) := by
      dsimp only [r]
      rw [← simplicialJoinBifunctor.map_comp]
      have hId : (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
          (𝟙 K ×ₘ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) = 𝟙 (K, (Δ[0] : SSet.{u})) := by
        apply Prod.ext
        · exact Category.id_comp _
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hId, simplicialJoinBifunctor.map_id]
    have hCartR : IsCartesianTransformation (r ≫ α) := fun e ↦ by
      have hEq : (e ≫ r) ≫ α = e ≫ r ≫ α := Category.assoc e r α
      exact hEq ▸ hCart (e ≫ r)
    have hEqR (i : Fin 2) :
        simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ (r ≫ α) ≫ arrowEndpoint X i =
          α ≫ arrowEndpoint X i := by
      change (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ r) ≫
          (α ≫ arrowEndpoint X i) = _
      rw [hr]
      exact Category.id_comp (α ≫ arrowEndpoint X i)
    have hq' : IsColimitDiagram
        (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ (r ≫ α) ≫ arrowEndpoint X 1) :=
      isColimitDiagram_of_eq (hEqR 1).symm hq
    have hp' := h4 (r ≫ α) hCartR hq'
    exact isColimitDiagram_of_eq (hEqR 0) hp'
  have h52 :
      (∀ α : simplicialRightCone K ⟶ (ihom Δ[1]).obj X,
        IsCartesianTransformation α →
        IsColimitDiagram (α ≫ arrowEndpoint X 1) →
        IsColimitDiagram (α ≫ arrowEndpoint X 0)) →
      ∀ α : fatJoin (simplicialRightCone K) (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X,
        IsCartesianTransformation α →
        IsColimitDiagram (fatConeEndpointSlice α 1) →
        IsColimitDiagram (fatConeEndpointSlice α 0) := by
    intro h5 α hCart hq
    let αBase : simplicialRightCone K ⟶ (ihom Δ[1]).obj X :=
      fatJoinInl (simplicialRightCone K) (Δ[0] : SSet.{u}) ≫ α
    have hCartBase : IsCartesianTransformation αBase := fun e ↦ by
      simpa only [αBase, Category.assoc] using
        hCart (e ≫ fatJoinInl (simplicialRightCone K) (Δ[0] : SSet.{u}))
    have hBaseEq (i : Fin 2) :
        fatConeEndpointSlice α i ≫ fixedTargetSource (edgeEndpointPoint (fatConeApexEdge α) i) =
          αBase ≫ arrowEndpoint X i := by
      rw [fatConeEndpointSlice_source]
      exact (Category.assoc _ _ _).symm
    have hqBase : IsColimitDiagram (αBase ≫ arrowEndpoint X 1) :=
      isColimitDiagram_of_eq (hBaseEq 1)
        ((isColimitDiagram_iff_isColimitDiagram_comp_fixedTargetSource _ _ hColim).1 hq)
    have hpBase : IsColimitDiagram (αBase ≫ arrowEndpoint X 0) := h5 αBase hCartBase hqBase
    exact isColimitDiagram_of_isColimitDiagram_comp_fixedTargetSource _ _
      (isColimitDiagram_of_eq (hBaseEq 0).symm hpBase)
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 4 := h34
  tfae_have 4 → 5 := h45
  tfae_have 5 → 2 := h52
  tfae_finish

/-- **HTT Lemma 6.1.3.3, `(1) ⇔ (5)` (for a fixed shape `K`).**
Under pullbacks and `K`-indexed colimits, `X` has universal `K`-colimits iff every Cartesian
transformation `α : K▷ ⟶ O_X` whose target is a colimit diagram has source a colimit diagram. -/
theorem hasUniversalColimitsOfShape_iff_cartesianTransformation {K X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c) :
    HasUniversalColimitsOfShape K X ↔
      ∀ α : simplicialRightCone K ⟶ (ihom Δ[1]).obj X,
        IsCartesianTransformation α →
        IsColimitDiagram (α ≫ arrowEndpoint X 1) →
        IsColimitDiagram (α ≫ arrowEndpoint X 0) :=
  (universalColimitsOfShape_tfae hp hColim).out 1 5

/-- **HTT Lemma 6.1.3.3 (global five-way equivalence across all small diagram shapes `K`).**
Let `X` be an ∞-category admitting pullbacks and all small colimits. Then the five conditions of
HTT Lemma 6.1.3.3 are equivalent. -/
theorem hasUniversalColimits_tfae {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : ∀ (K : SSet.{u}) (d : K ⟶ X), ∃ c, IsInfinityColimit d c) :
    List.TFAE
      [ HasUniversalColimits X
      , ∀ (K : SSet.{u}) (α : fatJoin (simplicialRightCone K) (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X),
          IsCartesianTransformation α →
          IsColimitDiagram (fatConeEndpointSlice α 1) →
          IsColimitDiagram (fatConeEndpointSlice α 0)
      , ∀ (K : SSet.{u}) (α : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X),
          IsCartesianTransformation α →
          IsColimitDiagram (joinIntervalOvercategoryDiagram (α ≫ arrowEndpoint X 1)) →
          IsColimitDiagram (joinIntervalOvercategoryDiagram (α ≫ arrowEndpoint X 0))
      , ∀ (K : SSet.{u}) (α : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X),
          IsCartesianTransformation α →
          IsColimitDiagram
            (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ α ≫ arrowEndpoint X 1) →
          IsColimitDiagram
            (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ α ≫ arrowEndpoint X 0)
      , ∀ (K : SSet.{u}) (α : simplicialRightCone K ⟶ (ihom Δ[1]).obj X),
          IsCartesianTransformation α →
          IsColimitDiagram (α ≫ arrowEndpoint X 1) →
          IsColimitDiagram (α ≫ arrowEndpoint X 0)
      ] := by
  tfae_have 1 ↔ 2 := forall_congr' fun K ↦ (universalColimitsOfShape_tfae hp (hColim K)).out 1 2
  tfae_have 2 ↔ 3 := forall_congr' fun K ↦ (universalColimitsOfShape_tfae hp (hColim K)).out 2 3
  tfae_have 3 ↔ 4 := forall_congr' fun K ↦ (universalColimitsOfShape_tfae hp (hColim K)).out 3 4
  tfae_have 4 ↔ 5 := forall_congr' fun K ↦ (universalColimitsOfShape_tfae hp (hColim K)).out 4 5
  tfae_finish

/-- **HTT Lemma 6.1.3.3, `(1) ⇔ (5)` (global form).** -/
theorem hasUniversalColimits_iff_cartesianTransformation {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : ∀ (K : SSet.{u}) (d : K ⟶ X), ∃ c, IsInfinityColimit d c) :
    HasUniversalColimits X ↔
      ∀ (K : SSet.{u}) (α : simplicialRightCone K ⟶ (ihom Δ[1]).obj X),
        IsCartesianTransformation α →
        IsColimitDiagram (α ≫ arrowEndpoint X 1) →
        IsColimitDiagram (α ≫ arrowEndpoint X 0) :=
  (hasUniversalColimits_tfae hp hColim).out 1 5

/-! ### Section 5: HTT Lemma 6.1.3.6 (Strictness of initial objects under universal colimits) -/

/-- A vertex `c : X _⦋0⦌` is initial in `X` iff the corresponding cone on `⊥_ SSet` is a colimit
diagram. -/
theorem isInitial_iff_isColimitDiagram_empty {X : SSet.{u}} (c : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial X c ↔
      IsColimitDiagram
        ((simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
          (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X)) := by
  let t : X ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from X
  have hRel := isRelativeInitial_iff_isRelativeColimit_empty t c
  rw [← isColimitDiagram_iff_isRelativeColimit_of_isTerminal stdSimplex.isTerminalObj₀ t] at hRel
  rw [← hRel, IsRelativeInitial, isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection]
  let ptT : (Δ[0] : SSet.{u}) ⟶ Δ[0] := SSet.const (t.app (op ⦋0⦌) c)
  have hTermUnder : IsTerminal (simplicialUndercategory ptT) := by
    refine IsTerminal.ofUniqueHom
      (fun Y ↦ (simplicialUndercategoryHomEquiv ptT Y).symm
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
      fun Y z ↦ ?_
    apply (simplicialUndercategoryHomEquiv ptT Y).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let : IsIso (simplicialUndercategoryProjection ptT) :=
    isIso_of_isTerminal hTermUnder stdSimplex.isTerminalObj₀ _
  let eFst : pullback t (simplicialUndercategoryProjection ptT) ≅ X :=
    asIso (pullback.fst t (simplicialUndercategoryProjection ptT))
  let arrIso : Arrow.mk (relativeInitialComparison t c) ≅
      Arrow.mk (simplicialUndercategoryProjection (SSet.const c)) :=
    Arrow.isoMk (Iso.refl _) eFst (by
      dsimp only [Arrow.mk_hom, Iso.refl_hom, eFst, asIso_hom]
      rw [Category.id_comp, relativeInitialComparison_fst])
  exact (trivialKanFibrations.arrow_mk_iso_iff arrIso).symm

/-- **HTT Lemma 6.1.3.6.** Let `X` be an ∞-category admitting pullbacks in which empty colimits
are universal (in particular, `HasUniversalColimits X`). If `f : Δ[1] ⟶ X` is any morphism whose
target vertex is initial in `X`, then its source vertex is also initial in `X`. -/
theorem isInitial_of_edge_to_isInitial {X : SSet.{u}} [X.Quasicategory]
    (hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hTarget : LeanFormalizations.Quasicategories.IsInitial X
      (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    LeanFormalizations.Quasicategories.IsInitial X
      (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  let e₀ := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})
  let y := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let x := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hColimEmpty : ∀ d : (⊥_ SSet.{u}) ⟶ X, ∃ c, IsInfinityColimit d c := by
    intro d
    have hd : simplicialJoinInl (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ≫ e₀.inv ≫ SSet.const y = d :=
      initialIsInitial.hom_ext _ _
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨e₀.inv ≫ SSet.const y, hd⟩, ?_⟩
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact (isInitial_iff_isColimitDiagram_empty y).1 hTarget
  have h5 := (hasUniversalColimitsOfShape_iff_cartesianTransformation hUniv.1 hColimEmpty).1 hUniv
  let α : simplicialJoin (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X :=
    e₀.inv ≫ SSet.const ((arrowVertexEquiv X).symm f)
  have hCart : IsCartesianTransformation α := by
    rw [isCartesianTransformation_iff_cartesianEdges]
    intro e
    have hConst : e ≫ α = SSet.const ((arrowVertexEquiv X).symm f) := by
      dsimp only [α]
      rw [← Category.assoc, SSet.comp_const]
    rw [hConst]
    exact hUniv.1.isCartesianEdge_const _
  have hEnd (i : Fin 2) : α ≫ arrowEndpoint X i =
      e₀.inv ≫ SSet.const (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
    dsimp only [α]
    rw [Category.assoc, arrowEndpoint_of_point, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  have hTargetColim : IsColimitDiagram (α ≫ arrowEndpoint X 1) :=
    isColimitDiagram_of_eq (hEnd 1).symm ((isInitial_iff_isColimitDiagram_empty y).1 hTarget)
  have hSourceColim : IsColimitDiagram (α ≫ arrowEndpoint X 0) := h5 α hCart hTargetColim
  exact (isInitial_iff_isColimitDiagram_empty x).2 (isColimitDiagram_of_eq (hEnd 0) hSourceColim)

/-- **HTT Lemma 6.1.3.6 (global `HasUniversalColimits` corollary).** -/
theorem HasUniversalColimits.isInitial_of_edge_to_isInitial {X : SSet.{u}} [X.Quasicategory]
    (hUniv : HasUniversalColimits X)
    (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hTarget : LeanFormalizations.Quasicategories.IsInitial X
      (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    LeanFormalizations.Quasicategories.IsInitial X
      (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
  HigherToposTheory.isInitial_of_edge_to_isInitial (hUniv (⊥_ SSet.{u})) f hTarget

end

end HigherToposTheory
