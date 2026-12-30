module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.GroupoidObjects

import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter5.AdjointCompactObjects
import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.PresheafEquivalenceCriterion
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter6.CechShiftedSquares
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.ReflectiveTopos
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter5.IndAmbientArrows
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.CechMonomorphism
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

/-!
# Every ∞-topos is a semitopos (HTT Remark 6.2.3.2)

Formalization of [HTT Remark 6.2.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=604)
(Jacob Lurie, *Higher Topos Theory*, April 9, 2017, printed p. 586, PDF p. 604): every ∞-topos
`X` (`IsInfinityTopos.{u, v} X`, HTT Definition 6.1.0.4) is a semitopos (HTT Definition 6.2.3.1):

1. **Presentability (`isPresentableQuasicategory_of_isInfinityTopos`)**:
   `IsPresentableQuasicategory.{u, max (u + 1) v} X` — `X` is locally `u`-small (via its fully
   faithful right adjoint into `PresheafAmbient.presheaves.{u, v} C` and HTT Example 5.4.1.8),
   admits all `u`-small colimits (`IsInfinityTopos.admitsSmallColimits`), and is `κ`-accessible
   (`IsKappaAccessibleQuasicategory`, HTT Proposition 5.4.2.2(3)) at the localization continuity
   rank `κ`. Every presheaf is the colimit of its canonical Yoneda density diagram
   (`PresheafAmbient.isColimitDiagram_densityCone`), decomposed by HTT Corollary 4.2.3.10 into a
   `κ`-filtered colimit of `κ`-small colimits of representables (`SmallSubcomplex`); each stage is
   `κ`-compact by HTT Corollary 5.3.4.15 (`IsKappaCompactObject.of_isColimitDiagram`) and
   completely compact representables (`isCompletelyCompact_ambientYoneda`), and the reflector `L`
   preserves `κ`-compactness by HTT Lemma 5.5.1.4
   (`IsQuasicategoryLeftAdjoint.isKappaCompactObject_image`). These generators span an essentially
   `u`-small full subcategory by HTT Proposition 5.4.1.7.

2. **Universal small colimits (`hasSmallUniversalColimits_of_isInfinityTopos`)**:
   `HasSmallUniversalColimits.{max (u + 1) v, u} X` — lifted from
   `functorSpaces_hasSmallUniversalColimits` along `PresheafAmbient.ambientLift.{u, v}` and
   descended along the left exact reflective localization by HTT Lemma 6.1.3.15
   (`IsQuasicategoryLeftAdjoint.hasUniversalColimits_smallShapes_of_leftExact`).

3. **Effectiveness of Čech nerves (`isEffectiveGroupoid_of_isCechNerve` /
   `effectiveCechNerves_of_isInfinityTopos`)**:
   In any quasicategory admitting `N(Δ)ᵒᵖ`-indexed colimits and universal `N(Δ)ᵒᵖ`-indexed
   colimits, every Čech nerve `W` of a morphism `f : a → b` has an effective underlying groupoid
   `IsEffectiveGroupoid W.forget`. By HTT Proposition 6.2.3.4
   (`CechTruncation.isTruncation_of_isCechNerveOf`), the induced map `p₀ : |W.forget| → b` from a
   geometric realization is a monomorphism, so `minSquare p₀` is Cartesian
   (`isMonomorphism_iff_isCartesianEdge_minSquare`). Extending `minSquare p₀` to a Cartesian
   transformation over `W.forget → |W.forget| → b` produces a Čech nerve
   (`isCechNerve_source_of_isCartesianTransformation`) that is simultaneously a geometric
   realization and homotopic on `N(Δ)ᵒᵖ` to `W.forget`; transporting along this equivalence
   cylinder yields a Čech nerve and geometric realization with underlying simplicial object
   literally equal to `W.forget`.

All declarations are scoped in `HigherToposTheory.InfinityToposIsSemitopos` so this module is
completely standalone on `origin/main` with zero namespace collisions.

> **Scope note (accessibility):** `SlicePresentability.lean` defines
> `IsPresentableQuasicategory` via compact-generation accessibility
> (`IsKappaAccessibleQuasicategory`, HTT 5.4.2.2(3)), whereas printed HTT 5.4.2.1 defines
> accessibility via Ind-presentations. For ∞-topoi in `SSet.{u + 1}` the statement with the
> printed definition is `IsInfinityTopos.isIndAccessible_and_universal_and_effective` in
> `HigherToposTheory.Chapter6.LiteralPresentability`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Cardinal CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory.InfinityToposIsSemitopos

noncomputable section

/-! ### Section 1: Semitopos definition (HTT Definition 6.2.3.1, scoped) -/

/-- **HTT Definition 6.2.3.1 (scoped).** An ∞-category `X : SSet.{v}` is a *semitopos* (at
smallness universe `u`) if:
1. `X` is presentable (`IsPresentableQuasicategory.{u, v} X`),
2. `u`-small colimits in `X` are universal (`HasSmallUniversalColimits.{v, u} X`), and
3. for every morphism `f : a → b` in `X`, the underlying groupoid of every Čech nerve of `f` is
   effective (`IsEffectiveGroupoid V.forget`). -/
structure IsSemitopos (X : SSet.{v}) : Prop where
  /-- Clause (1): `X` is a presentable ∞-category. -/
  isPresentable : IsPresentableQuasicategory.{u, v} X
  /-- Clause (2): `u`-small colimits in `X` are universal. -/
  hasSmallUniversalColimits : HasSmallUniversalColimits.{v, u} X
  /-- Clause (3): every Čech nerve of a morphism in `X` has an effective underlying groupoid. -/
  effectiveCechNerves :
    ∀ {a b : X _⦋0⦌} (f : SSet.Edge a b) (V : AugmentedSimplicialObjectIn X),
      IsCechNerveOf V f → IsEffectiveGroupoid V.forget

/-- Definitional unfolding of `IsSemitopos`. -/
theorem isSemitopos_iff (X : SSet.{v}) :
    IsSemitopos.{u, v} X ↔
      IsPresentableQuasicategory.{u, v} X ∧
      HasSmallUniversalColimits.{v, u} X ∧
      ∀ {a b : X _⦋0⦌} (f : SSet.Edge a b) (V : AugmentedSimplicialObjectIn X),
        IsCechNerveOf V f → IsEffectiveGroupoid V.forget :=
  ⟨fun h ↦ ⟨h.isPresentable, h.hasSmallUniversalColimits, h.effectiveCechNerves⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every semitopos admits all `u`-small colimits. -/
theorem IsSemitopos.admitsSmallColimits {X : SSet.{v}} (h : IsSemitopos.{u, v} X) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} X :=
  h.isPresentable.2

/-- Every semitopos admits pullbacks (its arrow-target projection is a Cartesian fibration). -/
theorem IsSemitopos.isCartesianFibration_arrowTarget {X : SSet.{v}} (h : IsSemitopos.{u, v} X) :
    IsCartesianFibration (arrowEndpoint X 1) := by
  have : FunctorToTypes.Small.{u} (Δ[0] : SSet.{v}) := fun _ ↦
    small_of_injective (f := SSet.stdSimplex.objEquiv) SSet.stdSimplex.objEquiv.injective
  exact (h.hasSmallUniversalColimits (Δ[0] : SSet.{v})).1

/-- Every Čech nerve of a morphism in a semitopos has an effective underlying groupoid. -/
theorem IsSemitopos.isEffectiveGroupoid_of_isCechNerve {X : SSet.{v}} (h : IsSemitopos.{u, v} X)
    {a b : X _⦋0⦌} {f : SSet.Edge a b} {V : AugmentedSimplicialObjectIn X}
    (hV : IsCechNerveOf V f) : IsEffectiveGroupoid V.forget :=
  h.effectiveCechNerves f V hV

/-! ### Section 2: Effectiveness of Čech nerves from universal `N(Δ)ᵒᵖ`-colimits (Clause 3) -/

section Clause3

private theorem small_simplexCategoryNerve_op_general :
    FunctorToTypes.Small.{u} (simplexCategoryNerve.{v}).op := by
  intro d
  change Small.{u} (ComposableArrows (AsSmall.{v} SimplexCategory) d.unop.len)
  let φ : ComposableArrows (AsSmall.{v} SimplexCategory) d.unop.len →
      ComposableArrows SimplexCategory d.unop.len :=
    fun x ↦ x ⋙ AsSmall.down
  refine small_of_injective (f := φ) ?_
  intro x y h
  refine CategoryTheory.Functor.ext (fun i ↦ ULift.ext (congrArg (fun z ↦ z.obj i) h)) ?_
  intro i j f
  have hmap := CategoryTheory.Functor.congr_hom h f
  have hup := congrArg AsSmall.up.map hmap
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at hup
  exact hup

private theorem isCartesianTransformation_of_isCartesianEdge_aux {C : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1))
    {α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hα : IsCartesianEdge (arrowEndpoint C 1) α) : IsCartesianTransformation α := by
  rw [isCartesianTransformation_iff_cartesianEdges]
  intro e
  rcases stdSimplex_one_edge_cases e with h | rfl
  · exact hp.isCartesianEdge_comp_of_apply_eq e h α
  · rwa [Category.id_comp]

private theorem minSquare_comp_arrowEndpoint_one {C : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    minSquare f ≫ arrowEndpoint C 1 = f := by
  rw [minSquare, curry_arrowEndpoint]
  have h1 : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ MonomorphismCriteria.squareMin = 𝟙 Δ[1] := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  rw [← Category.assoc, h1, Category.id_comp]

private theorem minSquare_comp_arrowEndpoint_zero {C : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    minSquare f ≫ arrowEndpoint C 0 =
      SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)) := by
  rw [minSquare, curry_arrowEndpoint]
  have h0 : leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ MonomorphismCriteria.squareMin =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  rw [← Category.assoc, h0]
  have hδ : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  rw [hδ, Category.assoc]
  have hpt : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)) =
      stdSimplex.δ (1 : Fin 2) ≫ f := Equiv.symm_apply_apply _ _
  rw [← hpt, SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.yonedaEquiv_const]

private theorem arrowVertexEquiv_δ_one_minSquare {C : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ minSquare f)) =
      SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)) := by
  rw [arrowVertexEquiv_δ_comp, minSquare, uncurry_curry, ← Category.assoc]
  have h0 : lift (𝟙 (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2)) ≫
      MonomorphismCriteria.squareMin =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  rw [h0, Category.assoc]
  have hpt : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)) =
      stdSimplex.δ (1 : Fin 2) ≫ f := Equiv.symm_apply_apply _ _
  rw [← hpt, SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.yonedaEquiv_const]

private theorem isEquivalenceEdge_const {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsEquivalenceEdge (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C) := by
  have hdeg : SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C) = C.σ 0 x := by
    have hmap : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
      ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = C.map (SimplexCategory.σ 0).op x
    rw [hmap]
  unfold IsEquivalenceEdge
  refine isIso_homMk_of_edge_eq (SSet.Edge.id x) _ hdeg.symm ?_
  rw [SSet.HomotopyCategory.homMk_id]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_outer_of_inner_of_apexEquivalence {K C : SSet.{u}}
    [C.Quasicategory]
    (Ψ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C)
    (h₀ : IsColimitDiagram (simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Ψ))
    (hApex : IsEquivalenceEdge (CechTruncation.apexEdge Ψ)) :
    IsColimitDiagram
      (simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Ψ) := by
  let a : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≅
      simplicialJoin K (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.simplicialJoinAssociator K (Δ[0] : SSet.{u}) Δ[0]
  have a₁ : simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ a.hom =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator K Δ[0] Δ[0]
  have a₂ : simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      a.hom = simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator K Δ[0] Δ[0]
  have a₃ : simplicialJoinBifunctor.map (simplicialJoinInr K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      a.hom = simplicialJoinInr K (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator K Δ[0] Δ[0]
  let Q : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 K ×ₘ (simplicialJoinStdIso 0 0).inv) ≫ a.inv ≫ Ψ
  have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl,
      CosimplicialObject.δ]
    congr 1; ext i : 3; fin_cases i; rfl
  have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr,
      CosimplicialObject.δ]
    congr 1; ext i : 3; fin_cases i; rfl
  have hQ₀ : joinIntervalConeInclusion K 0 ≫ Q =
      simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Ψ := by
    change simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Q = _
    dsimp only [Q]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, hδ₁, ← a₁,
      Category.assoc, Iso.hom_inv_id_assoc]
  have hQ₁ : joinIntervalConeInclusion K 1 ≫ Q =
      simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Ψ := by
    change simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Q = _
    dsimp only [Q]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, hδ₀, ← a₂,
      Category.assoc, Iso.hom_inv_id_assoc]
  have hQr : simplicialJoinInr K (Δ[1] : SSet.{u}) ≫ Q = CechTruncation.apexEdge Ψ := by
    dsimp only [Q, CechTruncation.apexEdge]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, ← a₃, Category.assoc,
      Iso.hom_inv_id_assoc]
  have hIso : IsIso (SSet.HomotopyCategory.homMk
      (SSet.Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u}) ≫ Q)))) := by
    rw [hQr]
    exact hApex
  have hiff := colimitCones_iff_of_apexEquivalence Q hIso
  rw [hQ₀, hQ₁] at hiff
  exact hiff.1 h₀

/-- **Effectiveness of Čech nerves from universal `N(Δ)ᵒᵖ`-colimits.**
In any quasicategory `C` admitting `N(Δ)ᵒᵖ`-indexed colimits and universal `N(Δ)ᵒᵖ`-indexed
colimits, every Čech nerve `W` of a morphism `f : a → b` has an effective underlying groupoid. -/
theorem isEffectiveGroupoid_of_isCechNerve {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {a b : C _⦋0⦌} {f : SSet.Edge a b} {W : AugmentedSimplicialObjectIn C}
    (hW : IsCechNerveOf W f) : IsEffectiveGroupoid W.forget := by
  let N := (simplexCategoryNerve.{u}).op
  obtain ⟨c, hc⟩ := hColim W.forget
  let q : simplicialRightCone N ⟶ C := (simplicialUndercategoryVertexEquiv W.forget c).val
  have hqBase : simplicialJoinInl N Δ[0] ≫ q = W.forget :=
    (simplicialUndercategoryVertexEquiv W.forget c).property
  have hqCol : IsColimitDiagram q := (isInfinityColimit_iff_isColimitDiagram W.forget c).1 hc
  have hSameBase : simplicialJoinInl N Δ[0] ≫ augmentedSimplicialObjectConeEquiv C W =
      simplicialJoinInl N Δ[0] ≫ q := by
    rw [augmentedSimplicialObjectConeEquiv_inl, hqBase]
  obtain ⟨Φ, hΦin, hΦout⟩ := CechTruncation.exists_of_isColimitDiagram hqCol
    (augmentedSimplicialObjectConeEquiv C W) hSameBase
  have hTrunc := CechTruncation.isTruncation_of_isCechNerveOf hU hColim hW
    (hΦin.symm ▸ hqCol) hΦout
  have hMono : IsMonomorphism (SSet.Edge.mk' (SSet.yonedaEquiv (CechTruncation.apexEdge Φ))) :=
    (CechTruncation.isTruncatedObject_apex_iff Φ).1 hTrunc.1
  let p₀ : (Δ[1] : SSet.{u}) ⟶ C := CechTruncation.apexEdge Φ
  have hMinCart : IsCartesianEdge (arrowEndpoint C 1) (minSquare p₀) := by
    have h := (isMonomorphism_iff_isCartesianEdge_minSquare hU.1
      (SSet.Edge.mk' (SSet.yonedaEquiv p₀))).1 hMono
    rwa [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] at h
  let α₀ : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    (simplicialJoinStdIso 0 0).hom ≫ minSquare p₀
  have hα₀ : IsCartesianTransformation α₀ :=
    (isCartesianTransformation_of_isCartesianEdge_aux hU.1 hMinCart).precomp _
  have hα₀t : α₀ ≫ arrowEndpoint C 1 =
      simplicialJoinBifunctor.map (simplicialJoinInr N Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ := by
    dsimp only [α₀]
    rw [Category.assoc, minSquare_comp_arrowEndpoint_one]
    dsimp only [p₀, CechTruncation.apexEdge]
    rw [Iso.hom_inv_id_assoc]
    rfl
  have : Mono (simplicialJoinInr N (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.mono_inr N Δ[0]
  obtain ⟨β, hβ, hβt, hβα₀⟩ :=
    exists_isCartesianTransformation_extend hU.1 (simplicialJoinInr N Δ[0]) Φ hα₀ hα₀t
  let β_out : simplicialJoin N (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    simplicialJoinBifunctor.map (simplicialJoinInl N Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ β
  let β_in : simplicialJoin N (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    simplicialJoinInl (simplicialJoin N Δ[0]) Δ[0] ≫ β
  let V' : AugmentedSimplicialObjectIn C :=
    (augmentedSimplicialObjectConeEquiv C).symm (β_out ≫ arrowEndpoint C 0)
  have hV'Cone : augmentedSimplicialObjectConeEquiv C V' = β_out ≫ arrowEndpoint C 0 :=
    Equiv.apply_symm_apply _ _
  have hV'Cech : IsCechNerve V' :=
    isCechNerve_source_of_isCartesianTransformation (hβ.precomp _) hW.1
      (by dsimp only [β_out]; rw [Category.assoc, hβt]; exact hΦout)
  have hβinCol : IsColimitDiagram (β_in ≫ arrowEndpoint C 0) :=
    (hasUniversalColimitsOfShape_iff_cartesianTransformation hU.1 hColim).1 hU β_in
      (hβ.precomp _) (by
        dsimp only [β_in]; rw [Category.assoc, hβt]
        exact (congrArg IsColimitDiagram hΦin).mpr hqCol)
  have hApexEq : CechTruncation.apexEdge (β ≫ arrowEndpoint C 0) =
      SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ p₀)) := by
    dsimp only [CechTruncation.apexEdge]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), hβα₀]
    dsimp only [α₀]
    rw [← Category.assoc, Iso.inv_hom_id_assoc, minSquare_comp_arrowEndpoint_zero]
  have hV'Col : IsColimitDiagram (augmentedSimplicialObjectConeEquiv C V') := by
    rw [hV'Cone]
    have h := isColimitDiagram_outer_of_inner_of_apexEquivalence (β ≫ arrowEndpoint C 0)
      (by simpa only [β_in, Category.assoc] using hβinCol)
      (by rw [hApexEq]; exact isEquivalenceEdge_const _)
    simpa only [β_out, Category.assoc] using h
  -- Compare `V'.forget` and `W.forget` via the equivalence cylinder `simplicialJoinInl ≫ β_in`.
  let γ : N ⟶ (ihom (Δ[1] : SSet.{u})).obj C := simplicialJoinInl N Δ[0] ≫ β_in
  have hγ₀ : γ ≫ arrowEndpoint C 0 = V'.forget := by
    rw [← augmentedSimplicialObjectConeEquiv_inl V', hV'Cone]
    dsimp only [γ, β_in, β_out, N]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
    congr 1
    exact (simplicialJoinInl_naturality
      (simplicialJoinInl (simplexCategoryNerve.{u}).op Δ[0]) (𝟙 (Δ[0] : SSet.{u}))).symm
  have hγ₁ : γ ≫ arrowEndpoint C 1 = W.forget := by
    dsimp only [γ, β_in]
    rw [Category.assoc, Category.assoc, hβt, ← Category.assoc]
    exact (congrArg (simplicialJoinInl N Δ[0] ≫ ·) hΦin).trans hqBase
  have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl,
      CosimplicialObject.δ]
    congr 1; ext i : 3; fin_cases i; rfl
  have hβinApex : simplicialJoinInr N Δ[0] ≫ β_in = stdSimplex.δ (1 : Fin 2) ≫ minSquare p₀ := by
    dsimp only [β_in]
    rw [← Category.assoc,
      ← simplicialJoinInl_naturality (simplicialJoinInr N Δ[0]) (𝟙 (Δ[0] : SSet.{u})),
      Category.assoc, hβα₀]
    dsimp only [α₀]
    rw [← hδ₁, Category.assoc, Iso.inv_hom_id_assoc]
  have hγEquiv : ∀ k : N _⦋0⦌,
      IsEquivalenceEdge (arrowVertexEquiv C (γ.app (op ⦋0⦌) k)) := by
    intro k
    let ek : (Δ[1] : SSet.{u}) ⟶ simplicialJoin N (Δ[0] : SSet.{u}) :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u}))
    have hcart : IsCartesianEdge (arrowEndpoint C 1) (ek ≫ β_in) :=
      (isCartesianTransformation_iff_cartesianEdges β_in).1 (hβ.precomp _) ek
    have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr,
        CosimplicialObject.δ]
      congr 1; ext i : 3; fin_cases i; rfl
    have htgt : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ ek ≫ β_in)) =
        SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ p₀)) := by
      dsimp only [ek]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ β_in =
          stdSimplex.δ (1 : Fin 2) ≫ minSquare p₀ := by
        rw [← Category.assoc (stdSimplex.δ (0 : Fin 2)),
          ← Category.assoc (stdSimplex.δ (0 : Fin 2)), hδ₀,
          simplicialJoinInr_naturality, Category.id_comp, hβinApex]
      rw [h1, arrowVertexEquiv_δ_one_minSquare]
    have hsrc : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ ek ≫ β_in) = γ.app (op ⦋0⦌) k := by
      dsimp only [ek, γ]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ β_in =
          SSet.const k ≫ simplicialJoinInl N Δ[0] ≫ β_in := by
        rw [← Category.assoc (stdSimplex.δ (1 : Fin 2)),
          ← Category.assoc (stdSimplex.δ (1 : Fin 2)), hδ₁,
          simplicialJoinInl_naturality, Category.assoc]
      rw [h1, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rw [← hsrc]
    exact isEquivalenceEdge_source_of_isCartesianEdge hcart (by rw [htgt]; exact isEquivalenceEdge_const _)
  -- Build the equivalence cylinder `H : N ⊗ Δ[1] ⟶ C` from `V'.forget` to `W.forget`.
  let H : N ⊗ (Δ[1] : SSet.{u}) ⟶ C := (β_ N (Δ[1] : SSet.{u})).hom ≫ uncurry γ
  have hH₀ : SSet.ι₀ ≫ H = V'.forget := by
    dsimp only [H]
    rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint,
      curry_uncurry, hγ₀]
  have hH₁ : SSet.ι₁ ≫ H = W.forget := by
    dsimp only [H]
    rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint,
      curry_uncurry, hγ₁]
  have hHinvPt : ∀ k : N _⦋0⦌,
      IsIso (SSet.HomotopyCategory.homMk
        (SSet.Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ H)))) := by
    intro k
    have hEq : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ H =
        arrowVertexEquiv C (γ.app (op ⦋0⦌) k) := by
      have hConst : γ.app (op ⦋0⦌) k = SSet.yonedaEquiv ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ N) ≫ γ) := by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      rw [hConst]
      have hCurry : (SSet.const k : (Δ[0] : SSet.{u}) ⟶ N) ≫ γ =
          curry (((Δ[1] : SSet.{u}) ◁ (SSet.const k : (Δ[0] : SSet.{u}) ⟶ N)) ≫ uncurry γ) := by
        conv_lhs => rw [← curry_uncurry γ]
        rw [curry_natural_left]
      rw [hCurry, arrowVertexEquiv_yonedaEquiv_curry, ← Category.assoc (lift (𝟙 _) _), lift_whiskerLeft]
      dsimp only [H]
      rw [← Category.assoc]
      congr 1
    rw [hEq]
    exact hγEquiv k
  have hHinv : Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv (curry H))).InvStruct :=
    (isIso_homMk_iff_nonempty_invStruct _).1
      ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff H).2 hHinvPt)
  have : Mono (simplicialJoinInl N (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.mono_inl N Δ[0]
  obtain ⟨E, hE₀, hEbase, hEinv⟩ :=
    LeanFormalizations.Quasicategories.exists_equivalenceCylinder_extension_of_mono
      (simplicialJoinInl N (Δ[0] : SSet.{u})) (augmentedSimplicialObjectConeEquiv C V') H
      (by rw [hH₀, augmentedSimplicialObjectConeEquiv_inl]) hHinv
  let V'' : AugmentedSimplicialObjectIn C :=
    (augmentedSimplicialObjectConeEquiv C).symm (SSet.ι₁ ≫ E)
  have hV''Cone : augmentedSimplicialObjectConeEquiv C V'' = SSet.ι₁ ≫ E :=
    Equiv.apply_symm_apply _ _
  have hEinvPt : ∀ t, Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const t) (𝟙 (Δ[1] : SSet.{u})) ≫ E))).InvStruct := fun t ↦
    (isIso_homMk_iff_nonempty_invStruct _).1
      ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff E).1
        ((isIso_homMk_iff_nonempty_invStruct _).2 hEinv) t)
  have hHomCone : AreHomotopic (augmentedSimplicialObjectConeEquiv C V')
      (augmentedSimplicialObjectConeEquiv C V'') := by
    rw [hV''Cone, ← hE₀]
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_eq_of_cylinder E hEinvPt)
  have hHomV : AreHomotopic V' V'' := by
    have h1 := hHomCone.comp_left simplicialObjectAugmentationIso.inv
    simpa only [augmentedSimplicialObjectConeEquiv_apply, Iso.inv_hom_id_assoc] using h1
  refine ⟨V'', ⟨?_, ?_⟩, hV'Cech.of_areHomotopic hHomV⟩
  · rw [← augmentedSimplicialObjectConeEquiv_inl V'', hV''Cone,
      ← SSet.ι₁_comp_assoc, hEbase, hH₁]
  · exact (isColimitDiagram_iff_of_areHomotopic hHomCone).1 hV'Col

/-- Every quasicategory admitting `u`-small colimits and universal `u`-small colimits satisfies
clause (3) of HTT Definition 6.2.3.1 (effectiveness of Čech nerves). -/
theorem effectiveCechNerves_of_smallUniversalColimits {X : SSet.{v}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, v} X)
    (hUniv : HasSmallUniversalColimits.{v, u} X)
    {a b : X _⦋0⦌} (f : SSet.Edge a b) (V : AugmentedSimplicialObjectIn X)
    (hV : IsCechNerveOf V f) : IsEffectiveGroupoid V.forget := by
  have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{v}).op :=
    small_simplexCategoryNerve_op_general.{u, v}
  refine isEffectiveGroupoid_of_isCechNerve (hUniv (simplexCategoryNerve.{v}).op) ?_ hV
  intro d
  obtain ⟨c, hcBase, hcCol⟩ := hColim d
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hcBase⟩,
    (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

end Clause3

/-! ### Section 3: Universal small colimits in any `IsInfinityTopos.{u, v}` (Clause 2) -/

section Clause2

private def uliftOpIso_aux (A : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}.obj A).op ≅ SSet.uliftFunctor.{v, u}.obj A.op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

private theorem isFinal_iff_of_iso_aux {X Y : SSet.{u}} (e : X ≅ Y) (x : X _⦋0⦌) :
    IsFinal Y (e.hom.app (op ⦋0⦌) x) ↔ IsFinal X x :=
  ⟨fun h ↦ by
    have h' := h.map_iso e.symm
    change IsFinal X (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x)) at h'
    rwa [Iso.hom_inv_id_app_apply] at h',
   fun h ↦ h.map_iso e⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isFinal_ulift_iff {X : SSet.{u}} (x : X _⦋0⦌) :
    IsFinal ((SSet.uliftFunctor.{v, u}).obj X) (ULift.up x) ↔ IsFinal X x := by
  rw [isFinal_iff_isInitial_op, isFinal_iff_isInitial_op]
  have h : (uliftOpIso_aux.{u, v} X).hom.app (op ⦋0⦌) (opObjEquiv.symm (ULift.up x)) =
      ULift.up (opObjEquiv.symm x) := rfl
  rw [← IndAmbient.isInitial_lift_iff.{u, v} (opObjEquiv.symm x), ← h]
  exact (isFinal_iff_of_iso_aux (opFunctor.mapIso (uliftOpIso_aux.{u, v} X)) _).symm

private theorem yonedaEquiv_symm_map {A : SSet.{u}} {d e : SimplexCategoryᵒᵖ}
    (f : d ⟶ e) (z : A.obj d) :
    SSet.yonedaEquiv.symm (A.map f z) = stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm z := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have hNat := ConcreteCategory.congr_hom ((SSet.yonedaEquiv.symm z).naturality f)
    (stdSimplex.objEquiv.symm (𝟙 d.unop))
  have hId : (SSet.yonedaEquiv.symm z).app d (stdSimplex.objEquiv.symm (𝟙 d.unop)) = z :=
    Equiv.apply_symm_apply SSet.yonedaEquiv z
  have hMap : (stdSimplex.obj d.unop).map f (stdSimplex.objEquiv.symm (𝟙 d.unop)) =
      SSet.yonedaEquiv (stdSimplex.map f.unop) := by
    apply stdSimplex.objEquiv.injective
    change f.unop ≫ 𝟙 d.unop = 𝟙 e.unop ≫ f.unop
    rw [Category.comp_id, Category.id_comp]
  change A.map f z = (SSet.yonedaEquiv.symm z).app e (SSet.yonedaEquiv (stdSimplex.map f.unop))
  rw [← hMap]
  conv_lhs => rw [← hId]
  exact hNat.symm

private theorem equiv_trans_symm_cancel {α β γ : Type*} (e₁ : α ≃ β) (e₂ : β ≃ γ) (c : γ) :
    e₂ (e₁ ((e₁.trans e₂).symm c)) = c :=
  (e₁.trans e₂).apply_symm_apply c

private def uliftStdJoinIso (d : SimplexCategory) (K : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}).obj (LeanFormalizations.Quasicategories.simplicialJoin (stdSimplex.obj d) K) ≅
      LeanFormalizations.Quasicategories.simplicialJoin (stdSimplex.obj d) ((SSet.uliftFunctor.{v, u}).obj K) :=
  uliftJoinIso.{u, v} (stdSimplex.obj d) K ≪≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
      ((uliftStdIso.{u, v} d).prod (Iso.refl _))

private theorem uliftStdJoinIso_inr (d : SimplexCategory) (K : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}).map (LeanFormalizations.Quasicategories.simplicialJoinInr (stdSimplex.obj d) K) ≫
      (uliftStdJoinIso.{u, v} d K).hom =
      LeanFormalizations.Quasicategories.simplicialJoinInr (stdSimplex.obj d) ((SSet.uliftFunctor.{v, u}).obj K) := by
  rw [uliftStdJoinIso, Iso.trans_hom, ← Category.assoc, uliftJoinIso_inr]
  exact (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (uliftStdIso d).hom (𝟙 _)).trans
    (Category.id_comp _)

private theorem uliftStdJoinIso_naturality {d e : SimplexCategory} (f : d ⟶ e) (K : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}).map
        (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.map f ×ₘ 𝟙 K)) ≫
      (uliftStdJoinIso.{u, v} e K).hom =
    (uliftStdJoinIso.{u, v} d K).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.map f ×ₘ 𝟙 ((SSet.uliftFunctor.{v, u}).obj K)) := by
  simp only [uliftStdJoinIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, uliftJoinIso_naturality, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

private def uliftOvercategoryEquiv {K X : SSet.{u}} (p : K ⟶ X) (d : SimplexCategory) :
    ((SSet.uliftFunctor.{v, u}).obj (simplicialOvercategory p)).obj (op d) ≃
      (simplicialOvercategory ((SSet.uliftFunctor.{v, u}).map p)).obj (op d) := by
  let L := SSet.uliftFunctor.{v, u}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, v}
  let i := uliftStdJoinIso.{u, v} d K
  refine Equiv.ulift.trans
    ((SSet.yonedaEquiv.symm.trans (simplicialOvercategoryHomEquiv p (stdSimplex.obj d))).trans
      ((Equiv.subtypeEquiv (ff.homEquiv.trans (i.homCongr (Iso.refl _))) ?_).trans
        (SSet.yonedaEquiv.symm.trans (simplicialOvercategoryHomEquiv (L.map p) (stdSimplex.obj d))).symm))
  intro g
  change LeanFormalizations.Quasicategories.simplicialJoinInr (stdSimplex.obj d) K ≫ g = p ↔
    LeanFormalizations.Quasicategories.simplicialJoinInr (stdSimplex.obj d) (L.obj K) ≫
      i.inv ≫ L.map g ≫ 𝟙 _ = L.map p
  rw [Category.comp_id, ← uliftStdJoinIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp]
  exact ⟨congrArg L.map, ff.map_injective⟩

set_option backward.isDefEq.respectTransparency false in
private def uliftOvercategoryIso {K X : SSet.{u}} (p : K ⟶ X) :
    (SSet.uliftFunctor.{v, u}).obj (simplicialOvercategory p) ≅
      simplicialOvercategory ((SSet.uliftFunctor.{v, u}).map p) := by
  refine NatIso.ofComponents (fun d ↦ (uliftOvercategoryEquiv.{u, v} p d.unop).toIso) ?_
  intro d e f
  let L := SSet.uliftFunctor.{v, u}
  let a := uliftStdJoinIso.{u, v} e.unop K
  let b := uliftStdJoinIso.{u, v} d.unop K
  let k := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.map f.unop ×ₘ 𝟙 K)
  let k' := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.map f.unop ×ₘ 𝟙 (L.obj K))
  have h : a.inv ≫ L.map k = k' ≫ b.inv := by
    apply (cancel_mono b.hom).mp
    rw [Category.assoc, uliftStdJoinIso_naturality, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialOvercategoryHomEquiv (L.map p) (stdSimplex.obj e.unop)).injective
  apply Subtype.ext
  have hL : SSet.yonedaEquiv.symm (((L.obj (simplicialOvercategory p)).map f) x).down =
      stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm x.down :=
    yonedaEquiv_symm_map f x.down
  have hR : SSet.yonedaEquiv.symm ((simplicialOvercategory (L.map p)).map f
        ((uliftOvercategoryEquiv.{u, v} p d.unop) x)) =
      stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm ((uliftOvercategoryEquiv.{u, v} p d.unop) x) :=
    yonedaEquiv_symm_map f _
  change ((simplicialOvercategoryHomEquiv (L.map p) (stdSimplex.obj e.unop))
      (SSet.yonedaEquiv.symm (uliftOvercategoryEquiv.{u, v} p e.unop
        (((L.obj (simplicialOvercategory p)).map f) x)))).val =
    ((simplicialOvercategoryHomEquiv (L.map p) (stdSimplex.obj e.unop))
      (SSet.yonedaEquiv.symm ((simplicialOvercategory (L.map p)).map f
        ((uliftOvercategoryEquiv.{u, v} p d.unop) x)))).val
  rw [hR, simplicialOvercategoryHomEquiv_naturality]
  dsimp only [uliftOvercategoryEquiv, Equiv.trans_apply, Equiv.ulift_apply]
  erw [equiv_trans_symm_cancel, equiv_trans_symm_cancel]
  change a.inv ≫ L.map ((simplicialOvercategoryHomEquiv p (stdSimplex.obj e.unop))
      (SSet.yonedaEquiv.symm (((L.obj (simplicialOvercategory p)).map f) x).down)).val =
    k' ≫ b.inv ≫ L.map ((simplicialOvercategoryHomEquiv p (stdSimplex.obj d.unop))
      (SSet.yonedaEquiv.symm x.down)).val
  rw [hL, simplicialOvercategoryHomEquiv_naturality]
  change a.inv ≫ L.map (k ≫ ((simplicialOvercategoryHomEquiv p (stdSimplex.obj d.unop))
      (SSet.yonedaEquiv.symm x.down)).val) =
    k' ≫ b.inv ≫ L.map ((simplicialOvercategoryHomEquiv p (stdSimplex.obj d.unop))
      (SSet.yonedaEquiv.symm x.down)).val
  rw [Functor.map_comp, ← Category.assoc, h, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_ulift_iff {K X : SSet.{u}}
    (c : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) :
    IsLimitDiagram ((uliftStdJoinIso.{u, v} ⦋0⦌ K).inv ≫ (SSet.uliftFunctor.{v, u}).map c) ↔
      IsLimitDiagram c := by
  let L := SSet.uliftFunctor.{v, u}
  let p : K ⟶ X := LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c
  let c' : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{max u v}) (L.obj K) ⟶ L.obj X :=
    (uliftStdJoinIso.{u, v} ⦋0⦌ K).inv ≫ L.map c
  have hc' : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] (L.obj K) ≫ c' = L.map p := by
    dsimp only [c', p]
    rw [← uliftStdJoinIso_inr.{u, v} ⦋0⦌ K, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
  let x : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let y : (simplicialOvercategory (L.map p)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (L.map p)).symm ⟨c', hc'⟩
  have hx : (simplicialOvercategoryVertexEquiv p x).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hy : (simplicialOvercategoryVertexEquiv (L.map p) y).val = c' :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hxy : (uliftOvercategoryIso.{u, v} p).hom.app (op ⦋0⦌) (ULift.up x) = y := by
    apply (simplicialOvercategoryVertexEquiv (L.map p)).injective
    apply Subtype.ext
    rw [hy]
    change ((simplicialOvercategoryHomEquiv (L.map p) Δ[0])
      (SSet.yonedaEquiv.symm (uliftOvercategoryEquiv.{u, v} p ⦋0⦌ (ULift.up x)))).val = c'
    dsimp only [uliftOvercategoryEquiv, Equiv.trans_apply, Equiv.ulift_apply]
    erw [equiv_trans_symm_cancel]
    change (uliftStdJoinIso.{u, v} ⦋0⦌ K).inv ≫ L.map ((simplicialOvercategoryVertexEquiv p x).val) = c'
    rw [hx]
  change IsLimitDiagram c' ↔ IsLimitDiagram c
  rw [← hy, ← hx, ← isInfinityLimit_iff_isLimitDiagram, ← isInfinityLimit_iff_isLimitDiagram]
  change IsFinal (simplicialOvercategory (L.map p)) y ↔ IsFinal (simplicialOvercategory p) x
  rw [← hxy, ← isFinal_ulift_iff.{u, v} x]
  exact isFinal_iff_of_iso_aux (uliftOvercategoryIso.{u, v} p) (ULift.up x)

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_precomp_iso_iff {K K' X : SSet.{u}}
    (e : K ≅ K') (q : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K' ⟶ X) :
    IsLimitDiagram (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ e.hom) ≫ q) ↔
      IsLimitDiagram q := by
  let p' : K' ⟶ X := LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K' ≫ q
  let p : K ⟶ X := e.hom ≫ p'
  let q' : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X :=
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ e.hom) ≫ q
  have hq' : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ q' = p := by
    dsimp only [q', p, p']
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc]
  let eqv (d : SimplexCategory) :
      (simplicialOvercategory p').obj (op d) ≃ (simplicialOvercategory p).obj (op d) :=
    (SSet.yonedaEquiv.symm.trans (simplicialOvercategoryHomEquiv p' (stdSimplex.obj d))).trans
      ((Equiv.subtypeEquiv
        ((LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
          ((Iso.refl (stdSimplex.obj d)).prod e.symm)).homCongr (Iso.refl X)) (fun g ↦ by
          change LeanFormalizations.Quasicategories.simplicialJoinInr (stdSimplex.obj d) K' ≫ g = p' ↔
            LeanFormalizations.Quasicategories.simplicialJoinInr (stdSimplex.obj d) K ≫
              LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ e.hom) ≫ g ≫ 𝟙 _ = e.hom ≫ p'
          rw [Category.comp_id, ← Category.assoc,
            LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc]
          exact ⟨fun h ↦ congrArg (e.hom ≫ ·) h, fun h ↦ (cancel_epi e.hom).1 h⟩)).trans
        (SSet.yonedaEquiv.symm.trans (simplicialOvercategoryHomEquiv p (stdSimplex.obj d))).symm)
  let isoOver : simplicialOvercategory p' ≅ simplicialOvercategory p :=
    NatIso.ofComponents (fun d ↦ (eqv d.unop).toIso)
      (fun {d₁ d₂} f ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        apply SSet.yonedaEquiv.symm.injective
        apply (simplicialOvercategoryHomEquiv p (stdSimplex.obj d₂.unop)).injective
        apply Subtype.ext
        have hL : SSet.yonedaEquiv.symm ((simplicialOvercategory p').map f x) =
            stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm x := yonedaEquiv_symm_map f x
        have hR : SSet.yonedaEquiv.symm ((simplicialOvercategory p).map f (eqv d₁.unop x)) =
            stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm (eqv d₁.unop x) :=
          yonedaEquiv_symm_map f _
        change ((simplicialOvercategoryHomEquiv p (stdSimplex.obj d₂.unop))
            (SSet.yonedaEquiv.symm (eqv d₂.unop ((simplicialOvercategory p').map f x)))).val =
          ((simplicialOvercategoryHomEquiv p (stdSimplex.obj d₂.unop))
            (SSet.yonedaEquiv.symm ((simplicialOvercategory p).map f (eqv d₁.unop x)))).val
        rw [hR, simplicialOvercategoryHomEquiv_naturality]
        dsimp only [eqv, Equiv.trans_apply]
        erw [equiv_trans_symm_cancel, equiv_trans_symm_cancel]
        change simplicialJoinBifunctor.map (𝟙 _ ×ₘ e.hom) ≫
            ((simplicialOvercategoryHomEquiv p' (stdSimplex.obj d₂.unop))
              (SSet.yonedaEquiv.symm ((simplicialOvercategory p').map f x))).val =
          simplicialJoinBifunctor.map (stdSimplex.map f.unop ×ₘ 𝟙 K) ≫
            simplicialJoinBifunctor.map (𝟙 _ ×ₘ e.hom) ≫
              ((simplicialOvercategoryHomEquiv p' (stdSimplex.obj d₁.unop))
                (SSet.yonedaEquiv.symm x)).val
        rw [hL, simplicialOvercategoryHomEquiv_naturality, ← Category.assoc, ← Category.assoc,
          ← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp, Category.id_comp,
          Category.comp_id, Category.id_comp, Category.comp_id])
  let x' : (simplicialOvercategory p') _⦋0⦌ := (simplicialOvercategoryVertexEquiv p').symm ⟨q, rfl⟩
  let x : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨q', hq'⟩
  have hx' : (simplicialOvercategoryVertexEquiv p' x').val = q :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hx : (simplicialOvercategoryVertexEquiv p x).val = q' :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hMap : isoOver.hom.app (op ⦋0⦌) x' = x := by
    apply (simplicialOvercategoryVertexEquiv p).injective
    apply Subtype.ext
    rw [hx]
    change ((simplicialOvercategoryHomEquiv p Δ[0]) (SSet.yonedaEquiv.symm (eqv ⦋0⦌ x'))).val = q'
    dsimp only [eqv, Equiv.trans_apply]
    erw [equiv_trans_symm_cancel]
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ e.hom) ≫
      (simplicialOvercategoryVertexEquiv p' x').val = q'
    rw [hx']
  change IsLimitDiagram q' ↔ IsLimitDiagram q
  rw [← hx, ← hx', ← isInfinityLimit_iff_isLimitDiagram, ← isInfinityLimit_iff_isLimitDiagram]
  change IsFinal (simplicialOvercategory p) x ↔ IsFinal (simplicialOvercategory p') x'
  rw [← hMap]
  exact isFinal_iff_of_iso_aux isoOver x'

private theorem stdSimplex_hom_ext_of_vertices {K : SSet.{u}} {n : ℕ} {φ ψ : K ⟶ Δ[n]}
    (h : ∀ x : K _⦋0⦌, φ.app (op ⦋0⦌) x = ψ.app (op ⦋0⦌) x) : φ = ψ := by
  apply SSet.hom_ext
  rintro ⟨m⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  have hφ := ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.const ⦋0⦌ m i).op) x
  have hψ := ConcreteCategory.congr_hom (ψ.naturality (SimplexCategory.const ⦋0⦌ m i).op) x
  have h0 : φ.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ m i).op x) =
      ψ.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ m i).op x) := h _
  change (K.map (SimplexCategory.const ⦋0⦌ m i).op ≫ φ.app (op ⦋0⦌)) x =
      (K.map (SimplexCategory.const ⦋0⦌ m i).op ≫ ψ.app (op ⦋0⦌)) x at h0
  rw [hφ, hψ] at h0
  exact congrArg (fun z ↦ (stdSimplex.objEquiv z).toOrderHom 0) h0

set_option backward.isDefEq.respectTransparency false in
private theorem uliftJoinStdIso_zero_one_comm :
    (SSet.uliftFunctor.{v, u + 1}).map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).hom ≫
        (uliftStdIso.{u + 1, v} ⦋2⦌).hom =
      (uliftJoinIso.{u + 1, v} (Δ[0] : SSet.{u + 1}) Δ[1]).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((uliftStdIso.{u + 1, v} ⦋0⦌).hom ×ₘ (uliftStdIso.{u + 1, v} ⦋1⦌).hom) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{max (u + 1) v} 0 1).hom := by
  let L := SSet.uliftFunctor.{v, u + 1}
  have hinl : L.map (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[1]) ≫
      (L.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).hom ≫
        (uliftStdIso.{u + 1, v} ⦋2⦌).hom) =
      L.map (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[1]) ≫
      ((uliftJoinIso.{u + 1, v} (Δ[0] : SSet.{u + 1}) Δ[1]).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((uliftStdIso.{u + 1, v} ⦋0⦌).hom ×ₘ (uliftStdIso.{u + 1, v} ⦋1⦌).hom) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{max (u + 1) v} 0 1).hom) := by
    rw [← Category.assoc, ← Functor.map_comp,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    rw [← Category.assoc, ← Category.assoc, uliftJoinIso_inl,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply stdSimplex_hom_ext_of_vertices
    intro x
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
    funext i; fin_cases i; rfl
  have hinr : L.map (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1]) ≫
      (L.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).hom ≫
        (uliftStdIso.{u + 1, v} ⦋2⦌).hom) =
      L.map (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1]) ≫
      ((uliftJoinIso.{u + 1, v} (Δ[0] : SSet.{u + 1}) Δ[1]).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((uliftStdIso.{u + 1, v} ⦋0⦌).hom ×ₘ (uliftStdIso.{u + 1, v} ⦋1⦌).hom) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{max (u + 1) v} 0 1).hom) := by
    rw [← Category.assoc, ← Functor.map_comp,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    rw [← Category.assoc, ← Category.assoc, uliftJoinIso_inr,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply stdSimplex_hom_ext_of_vertices
    intro x
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
    funext i; fin_cases i
    generalize hxv : (stdSimplex.objEquiv x.down).toOrderHom 0 = k
    fin_cases k <;> rfl
  apply stdSimplex_hom_ext_of_vertices
  rintro ⟨x⟩
  have hMem : (∃ a : (Δ[0] : SSet.{u + 1}) _⦋0⦌,
      (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌) a = x) ∨
    (∃ b : (Δ[1] : SSet.{u + 1}) _⦋0⦌,
      (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌) b = x) := by
    have hinj := ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).app
      (op ⦋0⦌)).toEquiv.injective
    generalize hkDef : stdSimplex.obj₀Equiv
      ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).hom.app (op ⦋0⦌) x) = k
    have hk : (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).hom.app (op ⦋0⦌) x =
        stdSimplex.obj₀Equiv.symm k := by
      rw [← hkDef, Equiv.symm_apply_apply]
    fin_cases k
    · left; refine ⟨stdSimplex.obj₀Equiv.symm 0, hinj ?_⟩
      change (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).hom.app (op ⦋0⦌) _ =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).hom.app (op ⦋0⦌) x
      rw [hk]
      have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl.{u + 1} 0 1) (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0)
      exact h0.trans (by apply stdSimplex.objEquiv.injective; ext i : 3; fin_cases i; rfl)
    · right; refine ⟨stdSimplex.obj₀Equiv.symm 0, hinj ?_⟩
      change (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).hom.app (op ⦋0⦌) _ =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).hom.app (op ⦋0⦌) x
      rw [hk]
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u + 1} 0 1) (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0)
      exact h1.trans (by apply stdSimplex.objEquiv.injective; ext i : 3; fin_cases i; rfl)
    · right; refine ⟨stdSimplex.obj₀Equiv.symm 1, hinj ?_⟩
      change (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).hom.app (op ⦋0⦌) _ =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).hom.app (op ⦋0⦌) x
      rw [hk]
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u + 1} 0 1) (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 1)
      exact h2.trans (by apply stdSimplex.objEquiv.injective; ext i : 3; fin_cases i; rfl)
  rcases hMem with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · let a' : (L.obj (Δ[0] : SSet.{u + 1})) _⦋0⦌ := ULift.up a
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hinl (op ⦋0⦌)) a'
  · let b' : (L.obj (Δ[1] : SSet.{u + 1})) _⦋0⦌ := ULift.up b
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hinr (op ⦋0⦌)) b'

private def uliftHorn22Iso :
    (SSet.uliftFunctor.{v, u + 1}).obj (Λ[2, 2] : SSet.{u + 1}) ≅ (Λ[2, 2] : SSet.{max (u + 1) v}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem cospanConeTriangle_ulift
    (leg : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 2])
    (leg' : (Δ[1] : SSet.{max (u + 1) v}) ⟶ Λ[2, 2])
    (hleg : (uliftStdIso.{u + 1, v} ⦋1⦌).inv ≫
      (SSet.uliftFunctor.{v, u + 1}).map leg ≫ (uliftHorn22Iso.{u, v}).hom = leg') :
    cospanConeTriangle leg' ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{max (u + 1) v}) ×ₘ (uliftHorn22Iso.{u, v}).inv) ≫
      (uliftStdJoinIso.{u + 1, v} ⦋0⦌ Λ[2, 2]).inv =
      (uliftStdIso.{u + 1, v} ⦋2⦌).inv ≫
        (SSet.uliftFunctor.{v, u + 1}).map (cospanConeTriangle leg) := by
  let L := SSet.uliftFunctor.{v, u + 1}
  let eH := uliftHorn22Iso.{u, v}
  let e1 : L.obj (Δ[1] : SSet.{u + 1}) ≅ (Δ[1] : SSet.{max (u + 1) v}) := uliftStdIso.{u + 1, v} ⦋1⦌
  have hStd : (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{max (u + 1) v} 0 1).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        ((uliftStdIso.{u + 1, v} ⦋0⦌).inv ×ₘ e1.inv) ≫
      (uliftJoinIso.{u + 1, v} (Δ[0] : SSet.{u + 1}) Δ[1]).inv =
      (uliftStdIso.{u + 1, v} ⦋2⦌).inv ≫
        L.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv := by
    apply (cancel_mono (L.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).hom)).1
    rw [Category.assoc, Category.assoc, Category.assoc (uliftStdIso.{u + 1, v} ⦋2⦌).inv,
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
    apply (cancel_mono (uliftStdIso.{u + 1, v} ⦋2⦌).hom).1
    rw [Iso.inv_hom_id, Category.assoc, Category.assoc, Category.assoc,
      uliftJoinStdIso_zero_one_comm.{u, v}, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
      ← Functor.map_comp, prod_comp, Iso.inv_hom_id, Iso.inv_hom_id,
      show (𝟙 (Δ[0] : SSet.{max (u + 1) v}) ×ₘ 𝟙 (Δ[1] : SSet.{max (u + 1) v})) = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  change (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{max (u + 1) v} 0 1).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ leg') ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eH.inv) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        ((uliftStdIso.{u + 1, v} ⦋0⦌).inv ×ₘ 𝟙 (L.obj Λ[2, 2])) ≫
      (uliftJoinIso.{u + 1, v} Δ[0] Λ[2, 2]).inv =
    (uliftStdIso.{u + 1, v} ⦋2⦌).inv ≫
      L.map ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ leg))
  have hMap :
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ leg') ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eH.inv) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        ((uliftStdIso.{u + 1, v} ⦋0⦌).inv ×ₘ 𝟙 (L.obj Λ[2, 2])) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        ((uliftStdIso.{u + 1, v} ⦋0⦌).inv ×ₘ e1.inv) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (L.map (𝟙 Δ[0]) ×ₘ L.map leg) := by
    rw [← hleg, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    congr 1
  have hNatJoin :
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (L.map (𝟙 Δ[0]) ×ₘ L.map leg) ≫
        (uliftJoinIso.{u + 1, v} Δ[0] Λ[2, 2]).inv =
      (uliftJoinIso.{u + 1, v} Δ[0] Δ[1]).inv ≫
        L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ leg)) := by
    apply (cancel_mono (uliftJoinIso.{u + 1, v} Δ[0] Λ[2, 2]).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
      uliftJoinIso_naturality, Iso.inv_hom_id_assoc]
  calc (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{max (u + 1) v} 0 1).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ leg') ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eH.inv) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((uliftStdIso.{u + 1, v} ⦋0⦌).inv ×ₘ 𝟙 (L.obj Λ[2, 2])) ≫
        (uliftJoinIso.{u + 1, v} Δ[0] Λ[2, 2]).inv
      = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{max (u + 1) v} 0 1).inv ≫
          (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ leg') ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eH.inv) ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              ((uliftStdIso.{u + 1, v} ⦋0⦌).inv ×ₘ 𝟙 (L.obj Λ[2, 2]))) ≫
          (uliftJoinIso.{u + 1, v} Δ[0] Λ[2, 2]).inv := by
        rw [Category.assoc, Category.assoc]
    _ = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{max (u + 1) v} 0 1).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            ((uliftStdIso.{u + 1, v} ⦋0⦌).inv ×ₘ e1.inv) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (L.map (𝟙 Δ[0]) ×ₘ L.map leg) ≫ (uliftJoinIso.{u + 1, v} Δ[0] Λ[2, 2]).inv) := by
        rw [hMap, Category.assoc]
    _ = ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{max (u + 1) v} 0 1).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            ((uliftStdIso.{u + 1, v} ⦋0⦌).inv ×ₘ e1.inv) ≫
          (uliftJoinIso.{u + 1, v} Δ[0] Δ[1]).inv) ≫
          L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ leg)) := by
        rw [hNatJoin, ← Category.assoc, ← Category.assoc,
          Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{max (u + 1) v} 0 1).inv]
    _ = (uliftStdIso.{u + 1, v} ⦋2⦌).inv ≫
          L.map ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ leg)) := by
        rw [hStd, Category.assoc, ← Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem cospanConeProductIso_ulift :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{max (u + 1) v}) ×ₘ (uliftHorn22Iso.{u, v}).inv) ≫
      (uliftStdJoinIso.{u + 1, v} ⦋0⦌ Λ[2, 2]).inv ≫
      (SSet.uliftFunctor.{v, u + 1}).map cospanConeProductIso.hom =
      cospanConeProductIso.hom ≫
        ((uliftStdIso.{u + 1, v} ⦋1⦌).inv ⊗ₘ (uliftStdIso.{u + 1, v} ⦋1⦌).inv) ≫
        Functor.LaxMonoidal.μ (SSet.uliftFunctor.{v, u + 1}) (Δ[1] : SSet.{u + 1}) Δ[1] := by
  let L := SSet.uliftFunctor.{v, u + 1}
  let eH := uliftHorn22Iso.{u, v}
  let e1 : L.obj (Δ[1] : SSet.{u + 1}) ≅ (Δ[1] : SSet.{max (u + 1) v}) := uliftStdIso.{u + 1, v} ⦋1⦌
  let μIso : L.obj (Δ[1] : SSet.{u + 1}) ⊗ L.obj Δ[1] ≅ L.obj (Δ[1] ⊗ Δ[1]) :=
    asIso (Functor.LaxMonoidal.μ L (Δ[1] : SSet.{u + 1}) Δ[1])
  have hμFst : μIso.inv ≫ fst _ _ = L.map (fst (Δ[1] : SSet.{u + 1}) Δ[1]) := by
    rw [← Functor.Monoidal.μ_fst L (Δ[1] : SSet.{u + 1}) Δ[1]]
    exact μIso.inv_hom_id_assoc _
  have hμSnd : μIso.inv ≫ snd _ _ = L.map (snd (Δ[1] : SSet.{u + 1}) Δ[1]) := by
    rw [← Functor.Monoidal.μ_snd L (Δ[1] : SSet.{u + 1}) Δ[1]]
    exact μIso.inv_hom_id_assoc _
  have hTri (i : Fin 2) :
      (uliftStdIso.{u + 1, v} ⦋2⦌).inv ≫ L.map (squareTriangle.{u + 1} i) =
        squareTriangle.{max (u + 1) v} i ≫ (e1.inv ⊗ₘ e1.inv) ≫ μIso.hom := by
    apply (cancel_mono μIso.inv).1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        μIso.hom_inv_id_assoc, hμFst, ← Functor.map_comp, tensorHom_fst,
        ← Category.assoc (squareTriangle.{max (u + 1) v} i)]
      apply SSet.yonedaEquiv.injective; apply ULift.down_injective
      apply stdSimplex.ext; intro j; fin_cases i <;> fin_cases j <;> rfl
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        μIso.hom_inv_id_assoc, hμSnd, ← Functor.map_comp, tensorHom_snd,
        ← Category.assoc (squareTriangle.{max (u + 1) v} i)]
      apply SSet.yonedaEquiv.injective; apply ULift.down_injective
      apply stdSimplex.ext; intro j; fin_cases i <;> fin_cases j <;> rfl
  apply LeanFormalizations.Quasicategories.isPushout_cospanCone.hom_ext
  · calc cospanConeTriangle SSet.horn₂₂.ι₀₂ ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eH.inv) ≫
          (uliftStdJoinIso.{u + 1, v} ⦋0⦌ Λ[2, 2]).inv ≫ L.map cospanConeProductIso.hom
        = (cospanConeTriangle SSet.horn₂₂.ι₀₂ ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eH.inv) ≫
            (uliftStdJoinIso.{u + 1, v} ⦋0⦌ Λ[2, 2]).inv) ≫ L.map cospanConeProductIso.hom := by
          rw [Category.assoc, Category.assoc]
      _ = (uliftStdIso.{u + 1, v} ⦋2⦌).inv ≫ L.map (squareTriangle.{u + 1} 0) := by
          rw [cospanConeTriangle_ulift.{u, v} SSet.horn₂₂.ι₀₂ SSet.horn₂₂.ι₀₂ (by
            apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext
            intro j; fin_cases j <;> rfl), Category.assoc, ← Functor.map_comp,
            cospanConeProductIso_triangleZero]
      _ = cospanConeTriangle SSet.horn₂₂.ι₀₂ ≫
            cospanConeProductIso.hom ≫ (e1.inv ⊗ₘ e1.inv) ≫ μIso.hom := by
          rw [hTri 0, ← cospanConeProductIso_triangleZero, Category.assoc]
  · calc cospanConeTriangle SSet.horn₂₂.ι₁₂ ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eH.inv) ≫
          (uliftStdJoinIso.{u + 1, v} ⦋0⦌ Λ[2, 2]).inv ≫ L.map cospanConeProductIso.hom
        = (cospanConeTriangle SSet.horn₂₂.ι₁₂ ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eH.inv) ≫
            (uliftStdJoinIso.{u + 1, v} ⦋0⦌ Λ[2, 2]).inv) ≫ L.map cospanConeProductIso.hom := by
          rw [Category.assoc, Category.assoc]
      _ = (uliftStdIso.{u + 1, v} ⦋2⦌).inv ≫ L.map (squareTriangle.{u + 1} 1) := by
          rw [cospanConeTriangle_ulift.{u, v} SSet.horn₂₂.ι₁₂ SSet.horn₂₂.ι₁₂ (by
            apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext
            intro j; fin_cases j <;> rfl), Category.assoc, ← Functor.map_comp,
            cospanConeProductIso_triangleOne]
      _ = cospanConeTriangle SSet.horn₂₂.ι₁₂ ≫
            cospanConeProductIso.hom ≫ (e1.inv ⊗ₘ e1.inv) ≫ μIso.hom := by
          rw [hTri 1, ← cospanConeProductIso_triangleOne, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem arrowCoherentSquare_ulift {X : SSet.{u + 1}}
    (F₀ : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{max (u + 1) v}) ×ₘ (uliftHorn22Iso.{u, v}).inv) ≫
      (uliftStdJoinIso.{u + 1, v} ⦋0⦌ Λ[2, 2]).inv ≫
      (SSet.uliftFunctor.{v, u + 1}).map (arrowCoherentSquare F₀) =
      arrowCoherentSquare ((uliftStdIso.{u + 1, v} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{v, u + 1}).map F₀ ≫ IndAmbient.liftArrows.{u + 1, v} X) := by
  let L := SSet.uliftFunctor.{v, u + 1}
  let eH := uliftHorn22Iso.{u, v}
  let e1 : L.obj (Δ[1] : SSet.{u + 1}) ≅ (Δ[1] : SSet.{max (u + 1) v}) := uliftStdIso.{u + 1, v} ⦋1⦌
  let μIso : L.obj (Δ[1] : SSet.{u + 1}) ⊗ L.obj Δ[1] ≅ L.obj (Δ[1] ⊗ Δ[1]) :=
    asIso (Functor.LaxMonoidal.μ L (Δ[1] : SSet.{u + 1}) Δ[1])
  have hμFst : μIso.inv ≫ fst _ _ = L.map (fst (Δ[1] : SSet.{u + 1}) Δ[1]) := by
    rw [← Functor.Monoidal.μ_fst L (Δ[1] : SSet.{u + 1}) Δ[1]]
    exact μIso.inv_hom_id_assoc _
  have hμSnd : μIso.inv ≫ snd _ _ = L.map (snd (Δ[1] : SSet.{u + 1}) Δ[1]) := by
    rw [← Functor.Monoidal.μ_snd L (Δ[1] : SSet.{u + 1}) Δ[1]]
    exact μIso.inv_hom_id_assoc _
  have hUnc : uncurry (e1.inv ≫ L.map F₀ ≫ IndAmbient.liftArrows.{u + 1, v} X) =
      (e1.inv ⊗ₘ e1.inv) ≫ μIso.hom ≫ L.map (uncurry F₀) := by
    change uncurry (e1.inv ≫ L.map F₀ ≫
      simplicialULiftExpComparison.{u + 1, v} Δ[1] X ≫ (MonoidalClosed.pre e1.inv).app (L.obj X)) = _
    rw [← Category.assoc (L.map F₀), ← Category.assoc e1.inv, uncurry_pre_app,
      uncurry_natural_left, uncurry_natural_left,
      simplicialULiftExpComparison, uncurry_curry]
    have hF : L.map ((Δ[1] : SSet.{u + 1}) ◁ F₀) ≫ L.map ((ihom.ev Δ[1]).app X) =
        L.map (uncurry F₀) := by
      rw [← Functor.map_comp]; rfl
    have hμNat : (L.obj (Δ[1] : SSet.{u + 1}) ◁ L.map F₀) ≫
        Functor.LaxMonoidal.μ L (Δ[1] : SSet.{u + 1}) ((ihom (Δ[1] : SSet.{u + 1})).obj X) =
        μIso.hom ≫ L.map ((Δ[1] : SSet.{u + 1}) ◁ F₀) :=
      Functor.LaxMonoidal.μ_natural_right L (Δ[1] : SSet.{u + 1}) F₀
    rw [← Category.assoc (L.obj Δ[1] ◁ L.map F₀) (Functor.LaxMonoidal.μ L _ _),
      hμNat, Category.assoc μIso.hom, hF, ← Category.assoc (e1.inv ▷ _), ← tensorHom_def]
  have hBraiding :
      (β_ (Δ[1] : SSet.{max (u + 1) v}) Δ[1]).hom ≫ (e1.inv ⊗ₘ e1.inv) ≫ μIso.hom =
        (e1.inv ⊗ₘ e1.inv) ≫ μIso.hom ≫ L.map (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom := by
    apply (cancel_mono μIso.inv).1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, μIso.hom_inv_id_assoc,
        Category.assoc, Category.assoc, hμFst, Category.assoc μIso.hom, ← Functor.map_comp,
        braiding_hom_fst, ← hμSnd, μIso.hom_inv_id_assoc, tensorHom_fst, tensorHom_snd,
        braiding_hom_fst_assoc]
    · rw [Category.assoc, Category.assoc, Category.assoc, μIso.hom_inv_id_assoc,
        Category.assoc, Category.assoc, hμSnd, Category.assoc μIso.hom, ← Functor.map_comp,
        braiding_hom_snd, ← hμFst, μIso.hom_inv_id_assoc, tensorHom_snd, tensorHom_fst,
        braiding_hom_snd_assoc]
  calc LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eH.inv) ≫
        (uliftStdJoinIso.{u + 1, v} ⦋0⦌ Λ[2, 2]).inv ≫ L.map (arrowCoherentSquare F₀)
      = (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eH.inv) ≫
          (uliftStdJoinIso.{u + 1, v} ⦋0⦌ Λ[2, 2]).inv ≫ L.map cospanConeProductIso.hom) ≫
          L.map (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ L.map (uncurry F₀) := by
        rw [arrowCoherentSquare_eq, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
    _ = cospanConeProductIso.hom ≫
          ((e1.inv ⊗ₘ e1.inv) ≫ μIso.hom ≫ L.map (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom) ≫
          L.map (uncurry F₀) := by
        rw [cospanConeProductIso_ulift.{u, v}, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
        rfl
    _ = cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{max (u + 1) v}) Δ[1]).hom ≫
          (e1.inv ⊗ₘ e1.inv) ≫ μIso.hom ≫ L.map (uncurry F₀) := by
        rw [← hBraiding, Category.assoc, Category.assoc]
    _ = arrowCoherentSquare (e1.inv ≫ L.map F₀ ≫ IndAmbient.liftArrows.{u + 1, v} X) := by
        rw [← hUnc, arrowCoherentSquare_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem hasSmallUniversalColimits_ulift {X : SSet.{u + 1}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X) :
    HasSmallUniversalColimits.{max (u + 1) v, u} ((SSet.uliftFunctor.{v, u + 1}).obj X) := by
  let L := SSet.uliftFunctor.{v, u + 1}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u + 1, v}
  have : (L.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : FunctorToTypes.Small.{u} (Δ[0] : SSet.{u + 1}) := fun _ ↦
    small_of_injective (f := SSet.stdSimplex.objEquiv) SSet.stdSimplex.objEquiv.injective
  have hCartX : IsCartesianFibration (arrowEndpoint X 1) := (hUniv Δ[0]).1
  let eH := uliftHorn22Iso.{u, v}
  have hCartLX : IsCartesianFibration (arrowEndpoint (L.obj X) 1) := by
    rw [isCartesianFibration_arrowTarget_iff_cospanLimits]
    intro d
    let d₀ : (Λ[2, 2] : SSet.{u + 1}) ⟶ X := ff.preimage (eH.hom ≫ d)
    obtain ⟨c₀, hc₀⟩ := (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hCartX) d₀
    let q₀ : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u + 1}) Λ[2, 2] ⟶ X :=
      (simplicialOvercategoryVertexEquiv d₀ c₀).val
    have hq₀Lim : IsLimitDiagram q₀ := (isInfinityLimit_iff_isLimitDiagram d₀ c₀).1 hc₀
    have hq₀Base : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Λ[2, 2] ≫ q₀ = d₀ :=
      (simplicialOvercategoryVertexEquiv d₀ c₀).property
    let qL : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{max (u + 1) v}) Λ[2, 2] ⟶ L.obj X :=
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eH.inv) ≫
        (uliftStdJoinIso.{u + 1, v} ⦋0⦌ Λ[2, 2]).inv ≫ L.map q₀
    have hqLBase : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Λ[2, 2] ≫ qL = d := by
      dsimp only [qL]
      rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
        Category.assoc, ← uliftStdJoinIso_inr.{u + 1, v} ⦋0⦌ Λ[2, 2], Category.assoc,
        Iso.hom_inv_id_assoc, ← Functor.map_comp, hq₀Base]
      dsimp only [d₀]
      rw [ff.map_preimage, Iso.inv_hom_id_assoc]
    have hqLLim : IsLimitDiagram qL :=
      (isLimitDiagram_precomp_iso_iff eH.symm _).2 ((isLimitDiagram_ulift_iff.{u + 1, v} q₀).2 hq₀Lim)
    refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨qL, hqLBase⟩,
      (isInfinityLimit_iff_isLimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  have hColimLX : ∀ (K : SSet.{max (u + 1) v}) [FunctorToTypes.Small.{u} K] (d : K ⟶ L.obj X),
      ∃ c, IsInfinityColimit d c := by
    intro K hK d
    have : FunctorToTypes.Small.{u + 1} K := fun m ↦ by
      let : Small.{u} (K.obj m) := hK m
      exact Small.mk' ((equivShrink (K.obj m)).trans Equiv.ulift.{u + 1}.symm)
    let K₀ := FunctorToTypes.shrink.{u + 1} K
    let eK : L.obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{u + 1, v} K
    have : FunctorToTypes.Small.{u} K₀ := fun m ↦
      let : Small.{u} (K.obj m) := hK m
      small_of_injective ((eK.app m).toEquiv.injective.comp ULift.up_injective)
    let d₀ : K₀ ⟶ X := ff.preimage (eK.hom ≫ d)
    obtain ⟨c₀, hc₀Base, hc₀Col⟩ := hColim d₀
    let cL : simplicialRightCone K ⟶ L.obj X :=
      simplicialJoinBifunctor.map (eK.inv ×ₘ 𝟙 Δ[0]) ≫ IndAmbient.liftCone.{u + 1, v} c₀
    have hcLBase : simplicialRightConeDiagram.app K ≫ cL = d := by
      dsimp only [cL]
      change simplicialJoinInl K Δ[0] ≫ _ = d
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      change eK.inv ≫ simplicialRightConeDiagram.app (L.obj K₀) ≫ IndAmbient.liftCone.{u + 1, v} c₀ = d
      rw [IndAmbient.liftCone_diagram, hc₀Base]
      dsimp only [d₀]
      rw [ff.map_preimage, Iso.inv_hom_id_assoc]
    have hcLCol : IsColimitDiagram cL :=
      (isColimitDiagram_precomp_iso_iff eK.symm _).2
        ((IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, v} c₀).2 hc₀Col)
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨cL, hcLBase⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  have hColimX' : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ c, IsInfinityColimit d c := by
    intro K _ d
    obtain ⟨c, hcBase, hcCol⟩ := hColim d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hcBase⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  refine ((hasSmallUniversalColimits_tfae hCartLX hColimLX).out 1 5).2 ?_
  intro K hK α hα hTarget
  have : FunctorToTypes.Small.{u + 1} K := fun m ↦ by
    let : Small.{u} (K.obj m) := hK m
    exact Small.mk' ((equivShrink (K.obj m)).trans Equiv.ulift.{u + 1}.symm)
  let K₀ := FunctorToTypes.shrink.{u + 1} K
  let eK : L.obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{u + 1, v} K
  have : FunctorToTypes.Small.{u} K₀ := fun m ↦
    let : Small.{u} (K.obj m) := hK m
    small_of_injective ((eK.app m).toEquiv.injective.comp ULift.up_injective)
  have : IsIso (IndAmbient.liftArrows.{u + 1, v} X) := IndAmbient.isIso_liftArrows.{u + 1, v} X
  let eArr : L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) ≅
      (ihom (Δ[1] : SSet.{max (u + 1) v})).obj (L.obj X) :=
    asIso (IndAmbient.liftArrows.{u + 1, v} X)
  let α₀ : simplicialRightCone K₀ ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    ff.preimage ((uliftJoinStdIso.{u + 1, v} K₀ ⦋0⦌).hom ≫
      simplicialJoinBifunctor.map (eK.hom ×ₘ 𝟙 Δ[0]) ≫ α ≫ eArr.inv)
  have hLiftα : IndAmbient.liftCone.{u + 1, v} α₀ ≫ eArr.hom =
      simplicialJoinBifunctor.map (eK.hom ×ₘ 𝟙 Δ[0]) ≫ α := by
    dsimp only [IndAmbient.liftCone, α₀]
    change ((uliftJoinStdIso.{u + 1, v} K₀ ⦋0⦌).inv ≫ L.map (ff.preimage _)) ≫ eArr.hom = _
    rw [ff.map_preimage, Iso.inv_hom_id_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hLiftEp (i : Fin 2) :
      IndAmbient.liftCone.{u + 1, v} (α₀ ≫ arrowEndpoint X i) =
        simplicialJoinBifunctor.map (eK.hom ×ₘ 𝟙 Δ[0]) ≫ α ≫ arrowEndpoint (L.obj X) i := by
    dsimp only [IndAmbient.liftCone]
    rw [Functor.map_comp, ← IndAmbient.liftArrows_endpoint X i]
    change (uliftJoinStdIso.{u + 1, v} K₀ ⦋0⦌).inv ≫ L.map α₀ ≫ eArr.hom ≫ arrowEndpoint (L.obj X) i = _
    rw [← Category.assoc (L.map α₀), ← Category.assoc (uliftJoinStdIso.{u + 1, v} K₀ ⦋0⦌).inv]
    change (IndAmbient.liftCone.{u + 1, v} α₀ ≫ eArr.hom) ≫ arrowEndpoint (L.obj X) i = _
    rw [hLiftα, Category.assoc]
  have hTarget₀ : IsColimitDiagram (α₀ ≫ arrowEndpoint X 1) := by
    rw [← IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, v}, hLiftEp 1]
    exact (isColimitDiagram_precomp_iso_iff eK _).2 hTarget
  have hα₀ : IsCartesianTransformation α₀ := by
    intro e
    let eL : (Δ[1] : SSet.{max (u + 1) v}) ⟶ simplicialRightCone K :=
      (uliftStdIso.{u + 1, v} ⦋1⦌).inv ≫ L.map e ≫ (uliftJoinStdIso.{u + 1, v} K₀ ⦋0⦌).hom ≫
        simplicialJoinBifunctor.map (eK.hom ×ₘ 𝟙 Δ[0])
    have hCartL : IsLimitDiagram (arrowCoherentSquare (eL ≫ α)) := hα eL
    have hLiftMap : L.map α₀ ≫ IndAmbient.liftArrows.{u + 1, v} X =
        (uliftJoinStdIso.{u + 1, v} K₀ ⦋0⦌).hom ≫
          simplicialJoinBifunctor.map (eK.hom ×ₘ 𝟙 Δ[0]) ≫ α := by
      dsimp only [α₀]
      change L.map (ff.preimage _) ≫ eArr.hom = _
      rw [ff.map_preimage]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have heα : eL ≫ α =
        (uliftStdIso.{u + 1, v} ⦋1⦌).inv ≫ L.map (e ≫ α₀) ≫ IndAmbient.liftArrows.{u + 1, v} X := by
      dsimp only [eL]
      rw [Functor.map_comp, Category.assoc (L.map e), hLiftMap]
      simp only [Category.assoc]
    rw [heα, ← arrowCoherentSquare_ulift.{u, v} (e ≫ α₀)] at hCartL
    exact (isLimitDiagram_ulift_iff.{u + 1, v} _).1
      ((isLimitDiagram_precomp_iso_iff eH.symm _).1 hCartL)
  have hCrit5 := ((hasSmallUniversalColimits_tfae hCartX hColimX').out 1 5).1 hUniv
  have hSource₀ : IsColimitDiagram (α₀ ≫ arrowEndpoint X 0) :=
    hCrit5 K₀ α₀ hα₀ hTarget₀
  have hSourceL : IsColimitDiagram (IndAmbient.liftCone.{u + 1, v} (α₀ ≫ arrowEndpoint X 0)) :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, v} _).2 hSource₀
  rw [hLiftEp 0] at hSourceL
  exact (isColimitDiagram_precomp_iso_iff eK _).1 hSourceL

/-- **Universal `u`-small colimits in any ∞-topos (Clause 2 of HTT Remark 6.2.3.2).** -/
theorem hasSmallUniversalColimits_of_isInfinityTopos {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : HasSmallUniversalColimits.{max (u + 1) v, u} X := by
  have : X.Quasicategory := hX.quasicategory_ambient
  obtain ⟨C, hC, L, R, hAdj, hR, hL, -⟩ := hX
  have : C.Quasicategory := hC
  have : (PresheafAmbient.presheaves.{u, v} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  have hPresUniv : HasSmallUniversalColimits.{max (u + 1) v, u}
      (PresheafAmbient.presheaves.{u, v} C) :=
    hasSmallUniversalColimits_ulift.{u, v}
      (fun d ↦ exists_colimitDiagram_functorSpaces d)
      (functorSpaces_hasSmallUniversalColimits _)
  have hPresColim : ∀ (K : SSet.{max (u + 1) v}) [FunctorToTypes.Small.{u} K]
      (d : K ⟶ PresheafAmbient.presheaves.{u, v} C), ∃ c, IsInfinityColimit d c := by
    intro K _ d
    obtain ⟨c, hcBase, hcCol⟩ := admitsSmallColimits_presheaves C d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hcBase⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  exact hAdj.hasUniversalColimits_smallShapes_of_leftExact hR hL hPresColim hPresUniv

end Clause2

/-! ### Section 4: Presentability of any `IsInfinityTopos.{u, v}` (Clause 1) -/

section Clause1

private theorem exists_homotopyInverse_aux {A B : SSet.{w}} [A.Quasicategory] [B.Quasicategory]
    {e : A ⟶ B} (he : categoricalEquivalences e) :
    ∃ g : B ⟶ A, AreHomotopic (e ≫ g) (𝟙 A) ∧ AreHomotopic (g ≫ e) (𝟙 B) := by
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨g, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

private theorem isLocallySmallQuasicategory_ulift {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsLocallySmallQuasicategory.{u, u + 1} X) :
    IsLocallySmallQuasicategory.{u, max (u + 1) v} ((SSet.uliftFunctor.{v, u + 1}).obj X) := by
  let L := SSet.uliftFunctor.{v, u + 1}
  have : (L.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  intro x y
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  obtain ⟨K, hKs, hKk, f, hf⟩ := hX x y
  have : FunctorToTypes.Small.{u} K := hKs
  have : K.KanComplex := hKk
  have : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  refine ⟨L.obj K, IndAmbient.small_lift.{u + 1, v, u} K, (kanComplex_ulift_iff K).2 hKk,
    L.map f ≫ (liftRightMappingIso.{u + 1, v} x y).hom, ?_⟩
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u + 1, v} f).2 hf)
    (simplicialGeometricWeakEquivalences.of_isIso _)

/-- Every ∞-topos is locally `u`-small (via its fully faithful right adjoint into presheaves). -/
theorem isLocallySmallQuasicategory_of_isInfinityTopos {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : IsLocallySmallQuasicategory.{u, max (u + 1) v} X := by
  have : X.Quasicategory := hX.quasicategory_ambient
  obtain ⟨C, hC, L, R, hAdj, hR, -⟩ := hX
  have : C.Quasicategory := hC
  have : (PresheafAmbient.presheaves.{u, v} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  have hPLoc : IsLocallySmallQuasicategory.{u, max (u + 1) v}
      (PresheafAmbient.presheaves.{u, v} C) :=
    isLocallySmallQuasicategory_ulift.{u, v} (locallySmall_printedPresheaves C)
  intro x y
  obtain ⟨K, hKs, hKk, f, hf⟩ := hPLoc (R.app (op ⦋0⦌) x) (R.app (op ⦋0⦌) y)
  have hMapInv :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap R).1 hR x y
  have : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  have : (rightMappingSpace (R.app (op ⦋0⦌) x) (R.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  obtain ⟨g, hg1, hg2⟩ := hMapInv
  exact ⟨K, hKs, hKk, f ≫ g, simplicialGeometricWeakEquivalences.comp_mem _ _ hf
    (simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨rightMappingSpaceMap R x y, hg2, hg1⟩)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isKappaCompactObject_of_isCompletelyCompact {C : SSet.{w}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hC : HasSmallKappaFilteredColimits.{w, u, u} C κ)
    {x : C _⦋0⦌} (hx : IsCompletelyCompact.{u, w} x) :
    IsKappaCompactObject.{w, u, u} κ x := by
  refine ⟨hC, fun {K} _ _ c hc ↦ ?_⟩
  have h := (isCompletelyCompact_iff_covariantYoneda x).1 hx c hc
  rw [compactTestCone, ← Category.assoc]
  exact h

/-- A `u`-small encoding of all `κ`-small simplicial sets equipped with a diagram into a `u`-small
simplicial set `C : SSet.{u}`. Because `κ.out : Type u`, this type lives in `Type u`. -/
private structure SmallShapeDiagram (C : SSet.{u}) (κ : Cardinal.{u}) : Type u where
  obj : SimplexCategoryᵒᵖ → Set κ.out
  map : ∀ {m n : SimplexCategoryᵒᵖ}, (m ⟶ n) → (obj m → obj n)
  map_id : ∀ (m : SimplexCategoryᵒᵖ) (x : obj m), map (𝟙 m) x = x
  map_comp : ∀ {m n p : SimplexCategoryᵒᵖ} (f : m ⟶ n) (g : n ⟶ p) (x : obj m),
    map (f ≫ g) x = map g (map f x)
  diag : ∀ (m : SimplexCategoryᵒᵖ), obj m → C.obj m
  diag_nat : ∀ {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (x : obj m),
    diag n (map f x) = C.map f (diag m x)

private def SmallShapeDiagram.toSSet {C : SSet.{u}} {κ : Cardinal.{u}}
    (α : SmallShapeDiagram C κ) : SSet.{u} where
  obj m := α.obj m
  map f := TypeCat.ofHom (α.map f)
  map_id m := by
    apply ConcreteCategory.hom_ext
    intro x
    exact α.map_id m x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact α.map_comp f g x

private def SmallShapeDiagram.toMap {C : SSet.{u}} {κ : Cardinal.{u}}
    (α : SmallShapeDiagram C κ) : α.toSSet ⟶ C where
  app m := TypeCat.ofHom (α.diag m)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact α.diag_nat f x

private abbrev SmallKappaDiagram (C : SSet.{u}) (κ : Cardinal.{u}) : Type u :=
  { α : SmallShapeDiagram C κ // HasCardinalLT α.toSSet.N κ }

private theorem hasCardinalLT_simplices_of_N {K : SSet.{w}} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hK : HasCardinalLT K.N κ) (m : SimplexCategoryᵒᵖ) :
    HasCardinalLT (K.obj m) κ := by
  let : Fact κ.IsRegular := ⟨hκ⟩
  rcases m with ⟨m⟩
  induction m using SimplexCategory.rec with
  | _ n =>
    refine (hasCardinalLT_sigma (fun s : K.N ↦ ⦋n⦌ ⟶ ⦋s.dim⦌) κ hK
      (fun _ ↦ hasCardinalLT_of_finite _ κ hκ.aleph0_le)).of_surjective
        (fun ⟨s, f⟩ ↦ K.map f.op s.simplex) ?_
    intro x
    obtain ⟨m', f, _, y, hy⟩ := K.exists_nonDegenerate x
    exact ⟨⟨SSet.N.mk y.1 y.2, f⟩, hy.symm⟩

private theorem small_of_hasCardinalLT_N {K : SSet.{w}} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hK : HasCardinalLT K.N κ) : FunctorToTypes.Small.{u} K := by
  intro m
  have h := hasCardinalLT_simplices_of_N hκ hK m
  rw [HasCardinalLT] at h
  have hle : #(ULift.{u} (K.obj m)) ≤ #(ULift.{w} κ.out) := by
    simpa [Cardinal.mk_uLift, Cardinal.mk_out] using h.le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hle
  exact small_of_injective (f := fun x : K.obj m ↦ (e (ULift.up x)).down)
    (fun x y hxy ↦ ULift.up.inj (e.injective (ULift.down_injective hxy)))

private theorem exists_smallKappaDiagram_iso {C : SSet.{u}} {K : SSet.{max (u + 1) v}}
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hK : HasCardinalLT K.N κ)
    (g : K ⟶ (SSet.uliftFunctor.{v, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj C)) :
    ∃ (α : SmallKappaDiagram C κ)
      (e : K ≅ (SSet.uliftFunctor.{v, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj α.1.toSSet)),
      e.hom ≫ (SSet.uliftFunctor.{v, u + 1}).map
        ((SSet.uliftFunctor.{u + 1, u}).map α.1.toMap) = g := by
  have hEmb (m : SimplexCategoryᵒᵖ) : Nonempty (K.obj m ↪ κ.out) := by
    have h := hasCardinalLT_simplices_of_N hκ hK m
    rw [HasCardinalLT] at h
    have hle : #(ULift.{u} (K.obj m)) ≤ #(ULift.{max (u + 1) v} κ.out) := by
      simpa [Cardinal.mk_uLift, Cardinal.mk_out] using h.le
    obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hle
    exact ⟨⟨fun x ↦ (f (ULift.up x)).down,
      fun x y hxy ↦ ULift.up.inj (f.injective (ULift.down_injective hxy))⟩⟩
  let emb (m : SimplexCategoryᵒᵖ) : K.obj m ↪ κ.out := Classical.choice (hEmb m)
  let eqv (m : SimplexCategoryᵒᵖ) : K.obj m ≃ Set.range (emb m) :=
    Equiv.ofInjective (emb m) (emb m).injective
  let α : SmallShapeDiagram C κ :=
    { obj := fun m ↦ Set.range (emb m)
      map := fun {m n} f x ↦ eqv n (K.map f ((eqv m).symm x))
      map_id := fun m x ↦ by simp
      map_comp := fun f g x ↦ by simp [Functor.map_comp]
      diag := fun m x ↦ ((g.app m ((eqv m).symm x)).down).down
      diag_nat := fun {m n} f x ↦ by
        simp only [Equiv.symm_apply_apply]
        have hnat := ConcreteCategory.congr_hom (g.naturality f) ((eqv m).symm x)
        exact congrArg (fun z ↦ z.down.down) hnat }
  let e : K ≅ (SSet.uliftFunctor.{v, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj α.toSSet) :=
    NatIso.ofComponents
      (fun m ↦ Equiv.toIso
        { toFun := fun x ↦ ULift.up (ULift.up (eqv m x))
          invFun := fun x ↦ (eqv m).symm x.down.down
          left_inv := fun x ↦ (eqv m).symm_apply_apply x
          right_inv := fun x ↦ by
            rcases x with ⟨⟨y⟩⟩
            exact congrArg ULift.up (congrArg ULift.up ((eqv m).apply_symm_apply y)) })
      (fun {m n} f ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        change ULift.up (ULift.up (eqv n (K.map f x))) =
          ULift.up (ULift.up (eqv n (K.map f ((eqv m).symm (eqv m x)))))
        rw [(eqv m).symm_apply_apply])
  have hαSmall : HasCardinalLT α.toSSet.N κ :=
    (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff α.toSSet κ).1
      ((LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff
        ((SSet.uliftFunctor.{u + 1, u}).obj α.toSSet) κ).1
        (LeanFormalizations.Quasicategories.IsKappaSmall.of_mono hK e.inv))
  refine ⟨⟨α, hαSmall⟩, e, ?_⟩
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro x
  change ULift.up (ULift.up ((g.app m ((eqv m).symm (eqv m x))).down.down)) = g.app m x
  rw [(eqv m).symm_apply_apply]
  rfl

private theorem isIso_apex_of_same_base_colimit {K C : SSet.{w}} [C.Quasicategory]
    {c₁ c₂ : simplicialRightCone K ⟶ C}
    (hBase : simplicialRightConeDiagram.app K ≫ c₁ = simplicialRightConeDiagram.app K ≫ c₂)
    (hc₁ : IsColimitDiagram c₁) (hc₂ : IsColimitDiagram c₂) :
    Nonempty (SSet.HomotopyCategory.mk (c₁.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
      SSet.HomotopyCategory.mk (c₂.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
  let d := simplicialRightConeDiagram.app K ≫ c₁
  have : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  let v₁ := (simplicialUndercategoryVertexEquiv d).symm ⟨c₁, rfl⟩
  let v₂ := (simplicialUndercategoryVertexEquiv d).symm ⟨c₂, hBase.symm⟩
  have hv₁ : IsInfinityColimit d v₁ := (isInfinityColimit_iff_isColimitDiagram d v₁).2
    (by rwa [Equiv.apply_symm_apply])
  have hv₂ : IsInfinityColimit d v₂ := (isInfinityColimit_iff_isColimitDiagram d v₂).2
    (by rwa [Equiv.apply_symm_apply])
  obtain ⟨hI₁⟩ := (IsInfinityColimit.isHInitial hv₁).isInitial_homotopyCategory
  obtain ⟨hI₂⟩ := (IsInfinityColimit.isHInitial hv₂).isInitial_homotopyCategory
  let e : SSet.HomotopyCategory.mk v₁ ≅ SSet.HomotopyCategory.mk v₂ := hI₁.uniqueUpToIso hI₂
  let ρ := simplicialUndercategoryProjection d
  have hApex (c : simplicialRightCone K ⟶ C) (hc : simplicialRightConeDiagram.app K ≫ c = d) :
      ρ.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩) =
        c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
    rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
      simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) = _
    rw [SSet.yonedaEquiv_comp]
    rfl
  exact ⟨eqToIso (congrArg SSet.HomotopyCategory.mk (hApex c₁ rfl).symm) ≪≫
    (SSet.mapHomotopyCategory ρ).mapIso e ≪≫
    eqToIso (congrArg SSet.HomotopyCategory.mk (hApex c₂ hBase.symm))⟩

private theorem small_smallSubcomplex {I : SSet.{w}} [hI : FunctorToTypes.Small.{u} I]
    (κ : Cardinal.{u}) : Small.{u} (SmallSubcomplex I κ) := by
  let φ : SmallSubcomplex I κ → (m : SimplexCategoryᵒᵖ) → Set (I.obj m) :=
    fun A m ↦ A.val.obj m
  have : ∀ m : SimplexCategoryᵒᵖ, Small.{u} (Set (I.obj m)) := fun m ↦ by
    let : Small.{u} (I.obj m) := hI m
    exact small_of_injective (f := fun s : Set (I.obj m) ↦ (equivShrink (I.obj m)) '' s)
      (Set.image_injective.mpr (equivShrink (I.obj m)).injective)
  refine small_of_injective (f := φ) ?_
  intro A B h
  apply Subtype.ext
  apply Subfunctor.ext
  funext m
  exact congrFun h m

private theorem small_nerve_of_small {P : Type w} [PartialOrder P] [Small.{u} P] :
    FunctorToTypes.Small.{u} (nerve P) := by
  rintro ⟨m⟩
  induction m using SimplexCategory.rec with
  | _ n =>
    change Small.{u} (ComposableArrows P n)
    refine small_of_injective (f := fun (x : ComposableArrows P n) (i : Fin (n + 1)) ↦ x.obj i) ?_
    intro x y h
    exact ComposableArrows.ext (fun i ↦ congrFun h i) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem exists_equivalenceCylinder_of_areHomotopic {A Q : SSet.{w}} [Q.Quasicategory]
    {f g : A ⟶ Q} (h : AreHomotopic f g) :
    ∃ H : A ⊗ (Δ[1] : SSet.{w}) ⟶ Q,
      SSet.ι₀ ≫ H = f ∧ SSet.ι₁ ≫ H = g ∧
      Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv (curry H))).InvStruct := by
  obtain ⟨E, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq f g).1 h)
  let j : (Δ[1] : SSet.{w}) ⟶ SSet.coherentIso.{w} :=
    SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge
  have hPoint0 : j.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = SSet.coherentIso.x₀ := by
    have hj : stdSimplex.δ (1 : Fin 2) ≫ j = SSet.const SSet.coherentIso.x₀ := by
      dsimp only [j]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]
    have hv := congrArg SSet.yonedaEquiv hj
    simpa only [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const] using hv
  have hPoint1 : j.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = SSet.coherentIso.x₁ := by
    have hj : stdSimplex.δ (0 : Fin 2) ≫ j = SSet.const SSet.coherentIso.x₁ := by
      dsimp only [j]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]
    have hv := congrArg SSet.yonedaEquiv hj
    simpa only [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const] using hv
  refine ⟨(A ◁ j) ≫ E, ?_, ?_, ?_⟩
  · rw [← Category.assoc, SSet.ι₀, CartesianMonoidalCategory.lift_whiskerLeft, SSet.const_comp,
      hPoint0]
    exact h₀
  · rw [← Category.assoc, SSet.ι₁, CartesianMonoidalCategory.lift_whiskerLeft, SSet.const_comp,
      hPoint1]
    exact h₁
  · exact (LeanFormalizations.Quasicategories.nonempty_invStruct_iff_exists_coherentIso_extension _).2
      ⟨curry E, (curry_natural_left j E).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every ∞-topos is `κ`-accessible (HTT Proposition 5.4.2.2(3)) at the regularity rank `κ` of
its accessible left exact localization presentation. -/
theorem isKappaAccessibleQuasicategory_of_isInfinityTopos {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) :
    ∃ κ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{max (u + 1) v, u, u} X κ := by
  have : X.Quasicategory := hX.quasicategory_ambient
  have hXColim : PresheafAmbient.AdmitsSmallColimits.{u, max (u + 1) v} X := hX.admitsSmallColimits
  have hXLoc : IsLocallySmallQuasicategory.{u, max (u + 1) v} X :=
    isLocallySmallQuasicategory_of_isInfinityTopos hX
  obtain ⟨C, hC, L, R, hAdj, hR, -, κ, hκCont⟩ := hX
  have : C.Quasicategory := hC
  let P := PresheafAmbient.presheaves.{u, v} C
  have : P.Quasicategory := by obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  have hκReg : κ.IsRegular := hκCont.isRegular
  have hPColim : PresheafAmbient.AdmitsSmallColimits.{u, max (u + 1) v} P :=
    admitsSmallColimits_presheaves C
  have hPFilt : HasSmallKappaFilteredColimits.{max (u + 1) v, u, u} P κ :=
    ⟨inferInstance, hκReg, fun _ d ↦ hPColim d⟩
  have hXFilt : HasSmallKappaFilteredColimits.{max (u + 1) v, u, u} X κ :=
    ⟨inferInstance, hκReg, fun _ d ↦ hXColim d⟩
  -- `R` preserves `u`-small `κ`-filtered colimits.
  have hRCont : IsSmallKappaContinuous.{max (u + 1) v, u, u} R κ :=
    ⟨hXFilt, inferInstance, fun {K} _ hK c hc ↦
      hAdj.isColimitDiagram_comp_right hR (fun d ↦ hPColim d)
        (fun c' hc' ↦ hκCont.preserves_colimit hK c' hc') c hc⟩
  -- Every lifted representable vertex is `κ`-compact in `P`.
  have hRepComp : ∀ a : ((SSet.uliftFunctor.{v, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj C)) _⦋0⦌,
      IsKappaCompactObject.{max (u + 1) v, u, u} κ
        ((PresheafAmbient.yoneda.{u, v} C).app (op ⦋0⦌) a) := by
    rintro ⟨⟨a⟩⟩
    exact isKappaCompactObject_of_isCompletelyCompact hPFilt
      (isCompletelyCompact_ambientYoneda.{u, v} C a)
  -- Helper: any `κ`-small colimit of representables in `P` has `κ`-compact image under `L` in `X`.
  have hStageComp : ∀ {A : SSet.{max (u + 1) v}} (hA : HasCardinalLT A.N κ)
      (g : A ⟶ (SSet.uliftFunctor.{v, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj C))
      (q : simplicialRightCone A ⟶ P),
      simplicialRightConeDiagram.app A ≫ q = g ≫ PresheafAmbient.yoneda.{u, v} C →
      IsColimitDiagram q →
      IsKappaCompactObject.{max (u + 1) v, u, u} κ
        (L.app (op ⦋0⦌) (q.app (op ⦋0⦌) (simplicialRightConeVertex A))) := by
    intro A hA g q hqBase hqCol
    have hPComp : IsKappaCompactObject.{max (u + 1) v, u, u} κ (colimitConeApex q) := by
      rw [← isKappaCompactObject_lift_iff.{max (u + 1) v, u, u, max (u + 1) v}]
      refine IsKappaCompactObject.of_isColimitDiagram
        (hasSmallKappaFilteredColimits_lift_iff.2 hPFilt)
        ((hasCardinalLT_lift_iff A.N κ).2 hA) q hqCol fun a ↦ ?_
      rw [isKappaCompactObject_lift_iff, hqBase]
      exact hRepComp (g.app (op ⦋0⦌) a)
    have hApexEq : colimitConeApex q = q.app (op ⦋0⦌) (simplicialRightConeVertex A) := by
      unfold colimitConeApex simplicialRightConeVertex
      exact SSet.yonedaEquiv_comp (simplicialRightConePoint.app A) q
    rw [← hApexEq]
    exact hAdj.isKappaCompactObject_image hRCont hPComp
  -- Build a `u`-small set `S ⊆ X _⦋0⦌` of `κ`-compact generators covering all `κ`-small colimits
  -- of representables in `P` mapped by `L`.
  let liftD (α : SmallKappaDiagram C κ) :
      (SSet.uliftFunctor.{v, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj α.1.toSSet) ⟶
        (SSet.uliftFunctor.{v, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj C) :=
    (SSet.uliftFunctor.{v, u + 1}).map ((SSet.uliftFunctor.{u + 1, u}).map α.1.toMap)
  have hAlphaSmall (α : SmallKappaDiagram C κ) :
      FunctorToTypes.Small.{u}
        ((SSet.uliftFunctor.{v, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj α.1.toSSet)) :=
    fun _ ↦ Small.mk' (Equiv.ulift.trans Equiv.ulift)
  have hAlphaCol (α : SmallKappaDiagram C κ) :
      ∃ q : simplicialRightCone _ ⟶ P,
        simplicialRightConeDiagram.app _ ≫ q = liftD α ≫ PresheafAmbient.yoneda.{u, v} C ∧
        IsColimitDiagram q := by
    have := hAlphaSmall α
    exact hPColim (liftD α ≫ PresheafAmbient.yoneda.{u, v} C)
  choose qα hqαBase hqαCol using hAlphaCol
  let gen (α : SmallKappaDiagram C κ) : X _⦋0⦌ :=
    L.app (op ⦋0⦌) ((qα α).app (op ⦋0⦌) (simplicialRightConeVertex _))
  let S : Set (X _⦋0⦌) := Set.range gen
  have hSSmall : Small.{u} S := small_range gen
  have hSComp : ∀ z ∈ S, IsKappaCompactObject.{max (u + 1) v, u, u} κ z := by
    rintro z ⟨α, rfl⟩
    have hαN : HasCardinalLT
        ((SSet.uliftFunctor.{v, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj α.1.toSSet)).N κ := by
      let fN : ((SSet.uliftFunctor.{v, u + 1}).obj
          ((SSet.uliftFunctor.{u + 1, u}).obj α.1.toSSet)).N → α.1.toSSet.N :=
        fun s ↦ SSet.N.mk s.simplex.down.down
          ((LeanFormalizations.Quasicategories.nonDegenerate_ulift_iff _ _).1
            ((LeanFormalizations.Quasicategories.nonDegenerate_ulift_iff _ _).1 s.nonDegenerate))
      refine α.2.of_injective fN ?_
      intro s t h
      obtain ⟨n, s, rfl⟩ := s.mk_surjective
      obtain ⟨m, t, rfl⟩ := t.mk_surjective
      have hn : n = m := congrArg (fun z : α.1.toSSet.N ↦ z.dim) h
      subst m
      have hs : s.1.down.down = t.1.down.down :=
        (SSet.S.ext_iff _ _).1 ((SSet.N.ext_iff _ _).1 h)
      have hst : s = t := Subtype.ext (ULift.ext (ULift.ext hs))
      subst t
      rfl
    exact hStageComp hαN (liftD α) (qα α) (hqαBase α) (hqαCol α)
  -- By HTT Proposition 5.4.1.7, the full subcategory on `S` is essentially `u`-small.
  let FS := fullSubcategory X (fun z ↦ SSet.HomotopyCategory.objEquiv z ∈ S)
  have hEssSmall : IsEssentiallySmallQuasicategory.{u} FS.toSSet :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall X).1 hXLoc S hSSmall
  obtain ⟨B, hBSmall, hBQuasi, eB, heB⟩ := hEssSmall
  have : B.Quasicategory := hBQuasi
  let f : B ⟶ X := eB ≫ FS.ι
  have hfFF : SimplicialMap.IsFullyFaithful f :=
    isFullyFaithful_comp
      ((SimplicialMap.isGeometricEquivalence_iff eB).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences eB heB)).1
      (isFullyFaithful_fullSubcategory_ι _)
  have hfComp : ∀ b : B _⦋0⦌, IsKappaCompactObject.{max (u + 1) v, u, u} κ (f.app (op ⦋0⦌) b) := by
    intro b
    have hmem : (eB.app (op ⦋0⦌) b).val ∈ S :=
      (mem_fullSubcategory_obj_zero _ _).1 (eB.app (op ⦋0⦌) b).property
    exact hSComp _ hmem
  -- Check that `P` is `κ`-closed (every `κ`-small diagram has a colimit).
  have hPKappaClosed : IsKappaClosed.{max (u + 1) v, u} P κ := by
    refine ⟨inferInstance, hκReg, fun {K} hK p ↦ ?_⟩
    have : FunctorToTypes.Small.{u} K := small_of_hasCardinalLT_N hκReg hK
    obtain ⟨c, hcBase, hcCol⟩ := hPColim p
    refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hcBase⟩,
      (isInfinityColimit_iff_isColimitDiagram p _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  -- Prepare the counit isomorphism `L (R x) ≅ x` in `X.HomotopyCategory`.
  obtain ⟨Aord⟩ := hAdj.nonempty_adjunction
  obtain ⟨ffR⟩ := hR.ordinary
  have := ffR.full
  have := ffR.faithful
  -- Prepare the essential-image factorization of `f : B ⟶ X`.
  let Fsat := essentialImageSubcategory f
  have : Fsat.toSSet.Quasicategory := fullSubcategory_quasicategory _
  have hToEss : categoricalEquivalences (toEssentialImage f) :=
    categoricalEquivalences_toEssentialImage hfFF
  obtain ⟨invF, hInvLeft, hInvRight⟩ := exists_homotopyInverse_aux hToEss
  refine ⟨κ, hXFilt, B, hBQuasi, hBSmall, f, hfFF, hfComp, fun x ↦ ?_⟩
  -- Decompose `R x` via the canonical Yoneda density diagram and its `κ`-small subcomplexes.
  let y := R.app (op ⦋0⦌) x
  let I := PresheafAmbient.densityIndex.{u, v} C y
  have hISmall : FunctorToTypes.Small.{u} I := PresheafAmbient.densityIndex_small.{u, v} C y
  let pDens : I ⟶ P :=
    PointwiseKanExtension.linkProjection (PresheafAmbient.yoneda.{u, v} C) (SSet.const y) ≫
      PresheafAmbient.yoneda.{u, v} C
  let cDens : simplicialRightCone I ⟶ P := PresheafAmbient.densityCone.{u, v} C y
  have hcDensBase : simplicialRightConeDiagram.app I ≫ cDens = pDens :=
    PointwiseKanExtension.linkEvaluation_inl _ _
  have hcDensCol : IsColimitDiagram cDens := PresheafAmbient.isColimitDiagram_densityCone.{u, v} C y
  have hcDensApex : cDens.app (op ⦋0⦌) (simplicialRightConeVertex I) = y := by
    have hpt := PointwiseKanExtension.linkEvaluation_inr (PresheafAmbient.yoneda.{u, v} C)
      (SSet.const (X := (Δ[0] : SSet.{max (u + 1) v})) y)
    exact (SSet.yonedaEquiv_comp (simplicialRightConePoint.app I) cDens).symm.trans
      ((congrArg SSet.yonedaEquiv hpt).trans (SSet.yonedaEquiv_const y))
  -- Apply `exists_smallSubcomplexDecompositionExtension` and HTT Corollary 4.2.3.10.
  let F := DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily I κ)
  obtain ⟨r, hrPrefix, hrStage⟩ :=
    exists_smallSubcomplexDecompositionExtension hPKappaClosed pDens
  let K : SSet.{max (u + 1) v} := nerve (SmallSubcomplex I κ)
  have : Small.{u} (SmallSubcomplex I κ) := small_smallSubcomplex κ
  have hKSmall : FunctorToTypes.Small.{u} K := small_nerve_of_small
  have hKFilt : IsKappaFiltered K κ := SmallSubcomplex.isKappaFiltered_nerve hκReg
  let dP : K ⟶ P := DiagramDecomposition.nerveInclusion F ≫ r
  have hLiftConds := smallSubcomplexFamily_simplexLiftConditions I hκReg
  have hRightAnod : IsRightAnodyne (DiagramDecomposition.nerveInclusion F) :=
    DiagramDecomposition.isRightAnodyne_nerveInclusion F hLiftConds.1 hLiftConds.2
  have hExistsColP : ∃ c : (simplicialUndercategory pDens) _⦋0⦌,
      (simplicialUndercategoryProjection pDens).app (op ⦋0⦌) c = y ∧ SimplicialMap.IsHInitial c := by
    let v := (simplicialUndercategoryVertexEquiv pDens).symm ⟨cDens, hcDensBase⟩
    refine ⟨v, ?_, (isInfinityColimit_iff_isHInitial pDens v).1
      ((isInfinityColimit_iff_isColimitDiagram pDens v).2 (by rwa [Equiv.apply_symm_apply]))⟩
    dsimp only [v]
    rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
      simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    change SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ cDens) = y
    rw [SSet.yonedaEquiv_comp]
    exact hcDensApex
  obtain ⟨cN, hcNApex, hcNHInit⟩ :=
    (DiagramDecomposition.exists_colimit_at_iff F pDens r hrPrefix hrStage hRightAnod y).1 hExistsColP
  let cP : simplicialRightCone K ⟶ P := (simplicialUndercategoryVertexEquiv dP cN).val
  have hcPBase : simplicialRightConeDiagram.app K ≫ cP = dP :=
    (simplicialUndercategoryVertexEquiv dP cN).property
  have hcPCol : IsColimitDiagram cP :=
    (isInfinityColimit_iff_isColimitDiagram dP cN).1
      ((isInfinityColimit_iff_isHInitial dP cN).2 hcNHInit)
  have hcPApex : cP.app (op ⦋0⦌) (simplicialRightConeVertex K) = y := by
    have h1 : (simplicialUndercategoryProjection dP).app (op ⦋0⦌) cN =
        cP.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
      have h2 := simplicialUndercategoryProjection_homEquiv dP (SSet.yonedaEquiv.symm cN)
      have h3 := congrArg SSet.yonedaEquiv h2
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h3
      exact h3.trans (by
        change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ cP) = _
        rw [SSet.yonedaEquiv_comp]; rfl)
    exact h1.symm.trans hcNApex
  -- Push forward by `L : P ⟶ X`.
  let dX : K ⟶ X := dP ≫ L
  let cX : simplicialRightCone K ⟶ X := cP ≫ L
  have hcXBase : simplicialRightConeDiagram.app K ≫ cX = dX := by
    dsimp only [cX, dX]; rw [← Category.assoc, hcPBase]
  have hcXCol : IsColimitDiagram cX := hAdj.isColimitDiagram_comp cP hcPCol
  -- Every vertex `dX(A)` lies in `Fsat = essentialImageSubcategory f`.
  have hdXMem : ∀ k : K _⦋0⦌,
      ∃ b : B _⦋0⦌, Nonempty (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b) ≅
        SSet.HomotopyCategory.mk (dX.app (op ⦋0⦌) k)) := by
    intro k
    let A : SmallSubcomplex I κ := nerveEquiv k
    have hkEq : nerveEquiv.symm A = k := Equiv.symm_apply_apply _ _
    let qStage : simplicialRightCone (F.obj A).left ⟶ P := DiagramDecomposition.coneMap F A ≫ r
    have hqStageCol : IsColimitDiagram qStage := hrStage A
    have hqStageBase : simplicialRightConeDiagram.app (F.obj A).left ≫ qStage =
        (F.obj A).hom ≫ pDens := by
      dsimp only [qStage]
      rw [← Category.assoc, DiagramDecomposition.simplicialRightConeDiagram_coneMap,
        Category.assoc, hrPrefix]
    have hqStageApex : qStage.app (op ⦋0⦌) (simplicialRightConeVertex (F.obj A).left) =
        dP.app (op ⦋0⦌) k := by
      dsimp only [qStage, dP]
      have hv := DiagramDecomposition.coneMap_vertex F A
      change r.app (op ⦋0⦌) ((DiagramDecomposition.coneMap F A).app (op ⦋0⦌)
          (simplicialRightConeVertex (F.obj A).left)) =
        r.app (op ⦋0⦌) ((DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) k)
      rw [hv, ← hkEq]
      rfl
    -- Identify `(F.obj A).left = A.val.toSSet` and its diagram into `ulift C` with some `α`.
    let gA : (F.obj A).left ⟶
        (SSet.uliftFunctor.{v, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj C) :=
      (F.obj A).hom ≫
        PointwiseKanExtension.linkProjection (PresheafAmbient.yoneda.{u, v} C) (SSet.const y)
    obtain ⟨α, eA, heA⟩ := exists_smallKappaDiagram_iso hκReg A.property gA
    let qStage' : simplicialRightCone
        ((SSet.uliftFunctor.{v, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj α.1.toSSet)) ⟶ P :=
      simplicialRightConeFunctor.map eA.inv ≫ qStage
    have hqStage'Col : IsColimitDiagram qStage' :=
      (isColimitDiagram_precomp_iso_iff eA.symm qStage).2 hqStageCol
    have hqStage'Base : simplicialRightConeDiagram.app _ ≫ qStage' =
        simplicialRightConeDiagram.app _ ≫ qα α := by
      dsimp only [qStage']
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality eA.inv, Category.assoc]
      change eA.inv ≫ simplicialRightConeDiagram.app (F.obj A).left ≫ qStage =
        simplicialRightConeDiagram.app _ ≫ qα α
      rw [hqStageBase, hqαBase α]
      dsimp only [pDens, gA, liftD] at heA ⊢
      rw [← Category.assoc (F.obj A).hom, ← heA, ← Category.assoc, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]
    have hqStage'Apex :
        qStage'.app (op ⦋0⦌) (simplicialRightConeVertex _) = dP.app (op ⦋0⦌) k := by
      have hpt : simplicialRightConePoint.app _ ≫ qStage' =
          simplicialRightConePoint.app (F.obj A).left ≫ qStage := by
        dsimp only [qStage']
        rw [← Category.assoc, ← simplicialRightConePoint.naturality eA.inv]
        change (𝟙 Δ[0] ≫ simplicialRightConePoint.app (F.obj A).left) ≫ qStage = _
        rw [Category.id_comp]
      have h2 := congrArg SSet.yonedaEquiv hpt
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h2
      exact h2.trans hqStageApex
    obtain ⟨isoP⟩ := isIso_apex_of_same_base_colimit hqStage'Base hqStage'Col (hqαCol α)
    have isoX : SSet.HomotopyCategory.mk (gen α) ≅
        SSet.HomotopyCategory.mk (dX.app (op ⦋0⦌) k) := by
      have hLiso := (SSet.mapHomotopyCategory L).mapIso isoP.symm
      exact hLiso ≪≫ eqToIso (congrArg (fun z ↦ SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) z))
        hqStage'Apex)
    -- Lift `gen α ∈ S` along the categorical equivalence `eB : B ⟶ FS.toSSet`.
    have hEssB := (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse eB).1 heB
    let vS : FS.toSSet _⦋0⦌ := ⟨gen α, (mem_fullSubcategory_obj_zero _ _).2 (Set.mem_range_self α)⟩
    obtain ⟨b0, ⟨isoB⟩⟩ := hEssB.1.mem_essImage (SSet.HomotopyCategory.mk vS)
    let b := SSet.HomotopyCategory.objEquiv b0
    have hbEq : SSet.HomotopyCategory.mk b = b0 := SSet.HomotopyCategory.objEquiv.symm_apply_apply b0
    have isoB' : SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b) ≅
        SSet.HomotopyCategory.mk (gen α) := by
      exact (SSet.mapHomotopyCategory FS.ι).mapIso
        (eqToIso (congrArg (SSet.mapHomotopyCategory eB).obj hbEq) ≪≫ isoB)
    exact ⟨b, ⟨isoB' ≪≫ isoX⟩⟩
  -- Factor `dX : K ⟶ X` through `Fsat = essentialImageSubcategory f` and pull back along `invF`.
  have hdXRange : Subcomplex.range dX ≤ Fsat := by
    intro m z hz
    rw [mem_fullSubcategory_obj]
    intro a
    rcases hz with ⟨k, rfl⟩
    have h1 : X.map a.op (dX.app m k) = dX.app (op ⦋0⦌) (K.map a.op k) :=
      (ConcreteCategory.congr_hom (dX.naturality a.op) k).symm
    rw [h1]
    obtain ⟨b, ⟨iso⟩⟩ := hdXMem (K.map a.op k)
    exact ⟨SSet.HomotopyCategory.mk b, ⟨iso⟩⟩
  let d₀ : K ⟶ Fsat.toSSet := Subcomplex.lift dX hdXRange
  have hd₀ : d₀ ≫ Fsat.ι = dX := Subcomplex.lift_ι dX hdXRange
  let dB : K ⟶ B := d₀ ≫ invF
  have hHomBase : AreHomotopic (dB ≫ f) dX := by
    have h2 : AreHomotopic (d₀ ≫ invF ≫ toEssentialImage f) d₀ := by
      have h' := hInvRight.comp_left d₀
      rwa [Category.comp_id] at h'
    have h3 := h2.comp_right Fsat.ι
    rw [hd₀] at h3
    have hEq : (d₀ ≫ invF ≫ toEssentialImage f) ≫ Fsat.ι = dB ≫ f := by
      dsimp only [dB]
      rw [Category.assoc, Category.assoc, toEssentialImage_ι, Category.assoc]
    rwa [hEq] at h3
  -- Extend the homotopy `dX ≃ dB ≫ f` along `simplicialRightConeDiagram.app K` to get `c'`.
  obtain ⟨H, hH₀, hH₁, hHinv⟩ := exists_equivalenceCylinder_of_areHomotopic hHomBase.symm
  have : Mono (simplicialRightConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_inl K Δ[0]
  obtain ⟨E, hE₀, hEbase, hEinv⟩ :=
    LeanFormalizations.Quasicategories.exists_equivalenceCylinder_extension_of_mono
      (simplicialRightConeDiagram.app K) cX H (hH₀.trans hcXBase.symm) hHinv
  let c' : simplicialRightCone K ⟶ X := SSet.ι₁ ≫ E
  have hc'Base : simplicialRightConeDiagram.app K ≫ c' = dB ≫ f := by
    dsimp only [c']
    rw [← SSet.ι₁_comp_assoc, hEbase, hH₁]
  have hEinvPt : ∀ t, Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const t) (𝟙 (Δ[1] : SSet.{max (u + 1) v})) ≫ E))).InvStruct := fun t ↦
    (isIso_homMk_iff_nonempty_invStruct _).1
      ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff E).1
        ((isIso_homMk_iff_nonempty_invStruct _).2 hEinv) t)
  have hHomCones : AreHomotopic cX c' :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (hE₀ ▸ functionSpaceIsoClass_eq_of_cylinder E hEinvPt)
  have hc'Col : IsColimitDiagram c' := (isColimitDiagram_iff_of_areHomotopic hHomCones).1 hcXCol
  have hApexIso1 : Nonempty (SSet.HomotopyCategory.mk (c'.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
      SSet.HomotopyCategory.mk (cX.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
    let e := SSet.Edge.mk' (SSet.yonedaEquiv (lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) ≫ E))
    have heIso : IsIso (SSet.HomotopyCategory.homMk e) :=
      (isIso_homMk_iff_nonempty_invStruct _).2 (hEinvPt (simplicialRightConeVertex K))
    have hSrc : X.δ 1 (SSet.yonedaEquiv (lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) ≫ E)) =
        cX.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) ≫ E) =
          SSet.const (simplicialRightConeVertex K) ≫ cX := by
        rw [← hE₀, ← Category.assoc, ← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₀]
        · simp only [SSet.ι₀, Category.assoc, lift_snd, Category.comp_id, SSet.comp_const]
          exact stdSimplex.δ_one_eq_const
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h2
      exact h2.trans ((SSet.yonedaEquiv_comp _ cX).trans (by rw [SSet.yonedaEquiv_const]))
    have hTgt : X.δ 0 (SSet.yonedaEquiv (lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) ≫ E)) =
        c'.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ (lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) ≫ E) =
          SSet.const (simplicialRightConeVertex K) ≫ c' := by
        dsimp only [c']
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁]
        · simp only [SSet.ι₁, Category.assoc, lift_snd, Category.comp_id, SSet.comp_const]
          exact stdSimplex.δ_zero_eq_const
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h2
      exact h2.trans ((SSet.yonedaEquiv_comp _ c').trans (by rw [SSet.yonedaEquiv_const]))
    exact ⟨(eqToIso (congrArg SSet.HomotopyCategory.mk hTgt)).symm ≪≫
      (@asIso _ _ _ _ (SSet.HomotopyCategory.homMk e) heIso).symm ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk hSrc)⟩
  have hApexIso2 : SSet.HomotopyCategory.mk (cX.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
      SSet.HomotopyCategory.mk x := by
    have hcXApex : cX.app (op ⦋0⦌) (simplicialRightConeVertex K) = L.app (op ⦋0⦌) y :=
      congrArg (L.app (op ⦋0⦌)) hcPApex
    rw [hcXApex]
    have : IsIso Aord.counit := Aord.counit_isIso_of_R_fully_faithful
    exact (asIso Aord.counit).app (SSet.HomotopyCategory.mk x)
  obtain ⟨iso1⟩ := hApexIso1
  exact ⟨K, hKSmall, hKFilt, dB, c', hc'Base, hc'Col, ⟨iso1 ≪≫ hApexIso2⟩⟩

/-- **Presentability of any ∞-topos (Clause 1 of HTT Remark 6.2.3.2).**
Every `IsInfinityTopos.{u, v} X` satisfies `IsPresentableQuasicategory.{u, max (u + 1) v} X`. -/
theorem isPresentableQuasicategory_of_isInfinityTopos {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : IsPresentableQuasicategory.{u, max (u + 1) v} X :=
  ⟨⟨isLocallySmallQuasicategory_of_isInfinityTopos hX,
    isKappaAccessibleQuasicategory_of_isInfinityTopos hX⟩,
    hX.admitsSmallColimits⟩

end Clause1

/-! ### Section 5: HTT Remark 6.2.3.2 & stability under categorical equivalence -/

/-- **Clause (3) for every ∞-topos.** Every Čech nerve of a morphism in an ∞-topos has an
effective underlying groupoid. -/
theorem effectiveCechNerves_of_isInfinityTopos {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X)
    {a b : X _⦋0⦌} (f : SSet.Edge a b) (V : AugmentedSimplicialObjectIn X)
    (hV : IsCechNerveOf V f) : IsEffectiveGroupoid V.forget := by
  have : X.Quasicategory := hX.quasicategory_ambient
  exact effectiveCechNerves_of_smallUniversalColimits hX.admitsSmallColimits
    (hasSmallUniversalColimits_of_isInfinityTopos hX) f V hV

/-- **HTT Remark 6.2.3.2.** Every ∞-topos is a semitopos: it is presentable, small colimits are
universal, and every Čech nerve of a morphism has an effective underlying groupoid. -/
theorem isSemitopos_of_isInfinityTopos {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : IsSemitopos.{u, max (u + 1) v} X where
  isPresentable := isPresentableQuasicategory_of_isInfinityTopos hX
  hasSmallUniversalColimits := hasSmallUniversalColimits_of_isInfinityTopos hX
  effectiveCechNerves := fun f V hV ↦ effectiveCechNerves_of_isInfinityTopos hX f V hV

/-- Universal `u`-small colimits are invariant under categorical equivalences between
quasicategories admitting `u`-small colimits. -/
theorem hasSmallUniversalColimits_of_categoricalEquivalences {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] {e : X ⟶ Y} (he : categoricalEquivalences e)
    (hColimX : PresheafAmbient.AdmitsSmallColimits.{u, v} X)
    (hUnivX : HasSmallUniversalColimits.{v, u} X) :
    HasSmallUniversalColimits.{v, u} Y := by
  obtain ⟨g, hg1, hg2⟩ := exists_homotopyInverse_aux he
  have hAdj : IsQuasicategoryLeftAdjoint e g :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id hg1 hg2
  have hgCat : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2
      ⟨e, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hg2,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hg1⟩
  have hgFF : SimplicialMap.IsFullyFaithful g :=
    ((SimplicialMap.isGeometricEquivalence_iff g).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences g hgCat)).1
  have heLE : IsLeftExact e :=
    isLeftExact_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he)
  have hColimX' : ∀ (K : SSet.{v}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ c, IsInfinityColimit d c := by
    intro K _ d
    obtain ⟨c, hcBase, hcCol⟩ := hColimX d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hcBase⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  exact hAdj.hasUniversalColimits_smallShapes_of_leftExact hgFF heLE hColimX' hUnivX

/-- **Stability of semitopoi under categorical equivalence.** If `e : X ⟶ Y` is a categorical
equivalence between quasicategories and `X` is a semitopos, then `Y` is a semitopos. -/
theorem IsSemitopos.of_categoricalEquivalences {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] {e : X ⟶ Y} (he : categoricalEquivalences e)
    (hX : IsSemitopos.{u, v} X) : IsSemitopos.{u, v} Y := by
  have hPresY : IsPresentableQuasicategory.{u, v} Y :=
    hX.isPresentable.of_categoricalEquivalences he
  have hUnivY : HasSmallUniversalColimits.{v, u} Y :=
    hasSmallUniversalColimits_of_categoricalEquivalences he hX.admitsSmallColimits
      hX.hasSmallUniversalColimits
  exact ⟨hPresY, hUnivY, fun f V hV ↦
    effectiveCechNerves_of_smallUniversalColimits hPresY.2 hUnivY f V hV⟩

/-- Being a semitopos is invariant under categorical equivalence of quasicategories. -/
theorem isSemitopos_iff_of_categoricalEquivalences {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] {e : X ⟶ Y} (he : categoricalEquivalences e) :
    IsSemitopos.{u, v} X ↔ IsSemitopos.{u, v} Y := by
  obtain ⟨g, hg1, hg2⟩ := exists_homotopyInverse_aux he
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2
      ⟨e, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hg2,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hg1⟩
  exact ⟨IsSemitopos.of_categoricalEquivalences he, IsSemitopos.of_categoricalEquivalences hg⟩

/-! ### Section 6: Concrete ∞-topos instantiations -/

/-- The ∞-category of presheaves `PresheafAmbient.presheaves.{u, v} C` on any small ∞-category `C`
is an ∞-topos. -/
theorem isInfinityTopos_presheaves (C : SSet.{u}) [hC : C.Quasicategory] :
    IsInfinityTopos.{u, v} (PresheafAmbient.presheaves.{u, v} C) := by
  have hId : AreHomotopic (𝟙 (PresheafAmbient.presheaves.{u, v} C) ≫ 𝟙 _) (𝟙 _) := by
    rw [Category.comp_id]; exact .refl _
  refine ⟨C, hC, 𝟙 _, 𝟙 _, isQuasicategoryLeftAdjoint_of_areHomotopic_id hId hId,
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1,
    isLeftExact_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.of_isIso _),
    Cardinal.aleph0, inferInstance, inferInstance, Cardinal.isRegular_aleph0,
    fun _ p ↦ admitsSmallColimits_presheaves C p, fun {K} _ _ c hc ↦ ?_⟩
  exact (congrArg (IsColimitDiagram (K := K))
    ((congrArg (c ≫ ·) (Category.comp_id _)).trans (Category.comp_id c))).mpr hc

/-- The ∞-category of spaces `spaces.{u}` is a semitopos (HTT Remark 6.2.3.2 applied to
`isInfinityTopos_spaces`). -/
theorem isSemitopos_spaces : IsSemitopos.{u, u + 1} spaces.{u} :=
  isSemitopos_of_isInfinityTopos isInfinityTopos_spaces

/-- Every presheaf ∞-category `PresheafAmbient.presheaves.{u, v} C` on a small ∞-category `C` is
a semitopos. -/
theorem isSemitopos_presheaves (C : SSet.{u}) [C.Quasicategory] :
    IsSemitopos.{u, max (u + 1) v} (PresheafAmbient.presheaves.{u, v} C) :=
  isSemitopos_of_isInfinityTopos (isInfinityTopos_presheaves.{u, v} C)

/-- Every printed presheaf ∞-category `printedPresheaves C` on a small ∞-category `C` is a
semitopos. -/
theorem isSemitopos_printedPresheaves (C : SSet.{u}) [C.Quasicategory] :
    IsSemitopos.{u, u + 1} (printedPresheaves C) :=
  (isSemitopos_presheaves.{u, u + 1} C).of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (uliftFunctorSelfIso.{u + 1} (printedPresheaves C)).hom)

end

end HigherToposTheory.InfinityToposIsSemitopos
