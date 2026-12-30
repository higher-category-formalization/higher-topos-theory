module

public import HigherToposTheory.Chapter6.InfinitySubobjects
import all HigherToposTheory.Chapter6.InfinitySubobjects
import all HigherToposTheory.Chapter6.CechMonomorphism
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import HigherToposTheory.Chapter6.CechNerveExistence

/-!
# Effective epimorphisms through `(-1)`-truncations and colimit covers

[HTT §6.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=605) (April 9, 2017):
Corollary 6.2.3.5 (PDF p. 605, printed p. 587) and Lemma 6.2.3.13 (PDF p. 608, printed p. 590).

- **HTT Corollary 6.2.3.5**: `isFinal_iff_isEffectiveEpimorphism`. Let `q` be a
  `(-1)`-truncation of `f : c → d` in `C_{/d}`, in the form of the universal property of HTT
  Proposition 6.2.3.4 (a `(-1)`-truncated object `q` such that a `(-1)`-truncated `q'` receives a
  map from `q` exactly when it receives one from `f`; one exists by
  `exists_isTruncatedObject_overcategory_of_universal`). Then
  `q` is final in `C_{/d}` exactly when some, equivalently every, Čech nerve of `f` is a
  simplicial resolution (`IsEffectiveEpimorphism f`). The form for the realized Čech groupoid
  `V → d` of Proposition 6.2.3.4 is `CechTruncation.isFinal_apex_iff_isEffectiveEpimorphism`.
  The paragraph after the corollary, which compares effective epimorphisms with effective
  groupoids, is not part of the item and is not formalized.
- Tools for the corollary:
  - `isFinal_iff_forall_nonempty_edge_of_isTruncatedObject`: a `(-1)`-truncated object is final
    exactly when every object maps to it.
  - `exists_overcategoryVertex_eq`: every object of `C_{/x}` is a morphism into `x`, and
    `isFinal_iff_nonempty_edge_overcategoryVertex_id`: a `(-1)`-truncated object of `C_{/x}` is
    final exactly when the identity of `x` maps to it.
  - `CechTruncation.isColimitDiagram_outer_iff_isEquivalenceEdge_apexEdge`: the outer cone of
    `U• → V → X` is a colimit diagram exactly when `V → X` is an equivalence. The forward
    direction is `CechTruncation.isEquivalenceEdge_apexEdge_of_isColimitDiagram` (Book #1037);
    the backward one is the private `isColimitDiagram_outer_of_isEquivalenceEdge` of
    `Chapter6/InfinitySubobjects` (Book #1064), reached through `import all`.
- **HTT Lemma 6.2.3.13**: `isEffectiveEpimorphism_of_forall_joinConeLeg_factors`. Let
  `p : K ⋆ Δ⁰ ⟶ C` be a colimit diagram with cone point `X` and legs `joinConeLeg p x`. A map
  `φ : c → X` through which every leg factors in the homotopy category is an effective
  epimorphism. The printed statement is the case of the induced map from the
  coproduct of the `p(x)`; the coproduct property itself is not used. The legs are exposed
  (`joinConeLegMap`, `joinConeLeg_edge`), so a caller can check the factorization hypothesis for a
  concrete map without `import all`.
  The key step is `InfinityMonoOver.le_of_forall_pullback_joinConeLeg_le`: with universal
  `K`-indexed colimits, a monomorphism into `X` lies below another as soon as this holds after
  pulling back along every leg. This follows the printed proof, with the lift of the 2-simplex of
  subobjects replaced by two successive Cartesian transformations over `K ⋆ Δ⁰`, as in
  `InfinityMonoOver.le_of_pullback_le`.

**Hypotheses in place of "semitopos"**, as in row 6.2.3.4: universal `N(Δ)ᵒᵖ`-indexed colimits
(which include pullbacks) and all `N(Δ)ᵒᵖ`-indexed colimits; for Lemma 6.2.3.13 also universal
`K`-indexed colimits and all `K`-indexed colimits. No Čech nerve is assumed: the morphisms in
question have Čech nerves built from pullbacks (`exists_isCechNerveOf_of_hasPullbacks`, hub
#3148). Corollary 6.2.3.5 uses one directly; Lemma 6.2.3.13 uses one through HTT Proposition
6.2.3.10, which builds it itself. Effectiveness of groupoids is not used.

Private Book declarations reached through `import all`: from `Chapter6/InfinitySubobjects`,
`isColimitDiagram_outer_of_isEquivalenceEdge`, `IsMonoPullbackSquare`, `pullbackVertex`,
`pullbackEdge`, `pullbackSourceEdge`, their lemmas, `exists_lift_of_isPullbackSquare` and
`isMonomorphism_congr`; `CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv` and
`CechTruncation.δ_one_comp_simplicialJoinStdIso_inv` (`Chapter6/CechMonomorphism`);
`arrowEndpoint_of_point` (`Chapter6/UniversalColimits`); `isIso_homMk_of_edge_eq`
(`Chapter5/FactorizationSystems`); and `isHomotopyTruncated_neg_two_of_neg_one_of_nonempty`
(`Chapter5/TruncatedMorphisms`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Final `(-1)`-truncated objects -/

/-- A `(-1)`-truncated object `q` of an ∞-category is final exactly when every object maps to
it: its mapping spaces are empty or contractible. -/
theorem isFinal_iff_forall_nonempty_edge_of_isTruncatedObject {D : SSet.{u}} [D.Quasicategory]
    {q : D _⦋0⦌} (hq : IsTruncatedObject (-1) q) :
    LeanFormalizations.Quasicategories.IsFinal D q ↔ ∀ y : D _⦋0⦌, Nonempty (SSet.Edge y q) := by
  rw [← isTruncatedObject_neg_two_iff_isFinal]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have : (rightMappingSpace y q).KanComplex := rightMappingSpace_kanComplex y q
    obtain ⟨t, -⟩ := (isHomotopyTruncated_neg_two_iff (X := rightMappingSpace y q)).1 (h y)
    exact (nonempty_rightMappingSpace_iff_nonempty_edge y q).1 ⟨SSet.yonedaEquiv t⟩
  · have : (rightMappingSpace y q).KanComplex := rightMappingSpace_kanComplex y q
    exact isHomotopyTruncated_neg_two_of_neg_one_of_nonempty (hq y)
      ((nonempty_rightMappingSpace_iff_nonempty_edge y q).2 (h y))

/-- Every object of `C_{/x}` is a morphism into `x`. -/
theorem exists_overcategoryVertex_eq {C : SSet.{u}} {x : C _⦋0⦌}
    (y : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    ∃ (c : C _⦋0⦌) (g : SSet.Edge c x), overcategoryVertex g = y := by
  let φ := simplicialOvercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) y
  have htgt : C.δ 0 (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ φ.val)) = x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, φ.property, SSet.yonedaEquiv_const]
  refine ⟨_, SSet.Edge.mk _ rfl htgt, ?_⟩
  apply (simplicialOvercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex]
  change _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ φ.val)) = _
  rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]

/-- A `(-1)`-truncated object of `C_{/x}` is final exactly when the identity of `x` maps to it. -/
theorem isFinal_iff_nonempty_edge_overcategoryVertex_id {C : SSet.{u}} [C.Quasicategory]
    {x : C _⦋0⦌} {q : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (hq : IsTruncatedObject (-1) q) :
    LeanFormalizations.Quasicategories.IsFinal _ q ↔
      Nonempty (SSet.Edge (overcategoryVertex (SSet.Edge.id x)) q) := by
  have := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  rw [isFinal_iff_forall_nonempty_edge_of_isTruncatedObject hq]
  refine ⟨fun h ↦ h _, fun ⟨e⟩ y ↦ ?_⟩
  obtain ⟨c, g, rfl⟩ := exists_overcategoryVertex_eq y
  obtain ⟨e'⟩ := nonempty_edge_overcategoryVertex_of_comp_eq (m := g) (n := SSet.Edge.id x)
    (homMk g) (by rw [SSet.HomotopyCategory.homMk_id, Category.comp_id])
  exact ⟨e'.comp e⟩

/-! ### Colimit cones moved along an equivalence -/

/-- Let `Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` have a colimit diagram as inner cone, with cone point `V`. Its
outer cone, with cone point `X`, is a colimit diagram exactly when the edge `V → X` is an
equivalence. The forward direction is `isEquivalenceEdge_apexEdge_of_isColimitDiagram`; the
backward one is proved in `Chapter6/InfinitySubobjects`. -/
theorem CechTruncation.isColimitDiagram_outer_iff_isEquivalenceEdge_apexEdge {K C : SSet.{u}}
    [C.Quasicategory]
    {Ψ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C}
    (h₀ : IsColimitDiagram (simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Ψ)) :
    IsColimitDiagram
        (simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Ψ) ↔
      IsEquivalenceEdge (CechTruncation.apexEdge Ψ) :=
  ⟨CechTruncation.isEquivalenceEdge_apexEdge_of_isColimitDiagram h₀,
    isColimitDiagram_outer_of_isEquivalenceEdge h₀⟩

/-! ### HTT Corollary 6.2.3.5 -/

/-- **HTT Corollary 6.2.3.5, for the realized Čech groupoid.** Let `C` have universal
`N(Δ)ᵒᵖ`-indexed colimits and all `N(Δ)ᵒᵖ`-indexed colimits, let `W` be a Čech nerve of
`f : U → X`, and let `Φ` be a diagram `U• → V → X` whose inner cone is a colimit diagram and whose
outer cone is the cone of `W`. The object `V → X` of `C_{/X}` (the `(-1)`-truncation of `f`, by
HTT Proposition 6.2.3.4) is final exactly when `f` is an effective epimorphism. -/
theorem CechTruncation.isFinal_apex_iff_isEffectiveEpimorphism {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {W : AugmentedSimplicialObjectIn C} {c d : C _⦋0⦌} {f : SSet.Edge c d} (hW : IsCechNerveOf W f)
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ))
    (hout : simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ =
      augmentedSimplicialObjectConeEquiv C W) :
    LeanFormalizations.Quasicategories.IsFinal _ (CechTruncation.apex Φ) ↔
      IsEffectiveEpimorphism f := by
  have htr := (CechTruncation.isTruncation_of_isCechNerveOf hU hColim hW hΦ hout).1
  let p₀ := CechTruncation.apexEdgeToTarget Φ
  have hp₀ : IsMonomorphism p₀ :=
    (isMonomorphism_congr (e := SSet.Edge.mk' (SSet.yonedaEquiv (CechTruncation.apexEdge Φ)))
      (e' := p₀) rfl).1 ((CechTruncation.isTruncatedObject_apex_iff Φ).1 htr)
  let M : InfinityMonoOver (CechTruncation.target Φ) := ⟨_, p₀, hp₀⟩
  rw [isFinal_iff_nonempty_edge_overcategoryVertex_id htr,
    CechTruncation.apex_eq_overcategoryVertex, hW.isEffectiveEpimorphism_iff,
    IsSimplicialResolution, ← hout,
    CechTruncation.isColimitDiagram_outer_iff_isEquivalenceEdge_apexEdge hΦ]
  change Nonempty (SSet.Edge (overcategoryVertex (InfinityMonoOver.id _).hom)
    (overcategoryVertex M.hom)) ↔ _
  rw [← InfinityMonoOver.le_iff_nonempty_edge]
  refine ⟨fun h ↦ isIso_homMk_of_edge_eq p₀ _ rfl (InfinityMonoOver.isIso_of_id_le hU.1 M h),
    fun h ↦ ?_⟩
  obtain ⟨g, -, hg⟩ := (isIso_homMk_of_edge_eq
    (SSet.Edge.mk' (SSet.yonedaEquiv (CechTruncation.apexEdge Φ))) p₀ rfl h).out
  exact ⟨g, hg.trans (SSet.HomotopyCategory.homMk_id _).symm⟩

/-- A Čech nerve of `f` and the induced diagram `U• → V → X` of HTT Proposition 6.2.3.4, whose
inner cone is a colimit diagram and whose outer cone is the cone of the Čech nerve. -/
private theorem exists_cechDiagram {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    ∃ (W : AugmentedSimplicialObjectIn C)
      (Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
        (Δ[0] : SSet.{u}) ⟶ C), IsCechNerveOf W f ∧
      IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ) ∧
      simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ =
        augmentedSimplicialObjectConeEquiv C W := by
  obtain ⟨W, hW⟩ := exists_isCechNerveOf_of_hasPullbacks hU.1 f
  let N := augmentedSimplicialObjectConeEquiv C W
  let L := simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ N
  obtain ⟨v, hv⟩ := hColim L
  let ψ := (simplicialUndercategoryVertexEquiv L v).val
  have hψ : IsColimitDiagram ψ := (isInfinityColimit_iff_isColimitDiagram L v).1 hv
  obtain ⟨Φ, hΦin, hΦout⟩ := CechTruncation.exists_of_isColimitDiagram hψ N
    (simplicialUndercategoryVertexEquiv L v).property.symm
  exact ⟨W, Φ, hW, hΦin ▸ hψ, hΦout⟩

/-- **Every morphism has a `(-1)`-truncation in the overcategory.** Let `C` have universal
`N(Δ)ᵒᵖ`-indexed colimits and all `N(Δ)ᵒᵖ`-indexed colimits. For `f : c → d` there is a
`(-1)`-truncated object `q` of `C_{/d}` such that a `(-1)`-truncated `q'` receives a map from `q`
exactly when it receives one from `f`: the realized Čech groupoid of `f` (HTT Proposition
6.2.3.4). -/
theorem exists_isTruncatedObject_overcategory_of_universal {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    ∃ q : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
      IsTruncatedObject (-1) q ∧
        ∀ {q' : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌},
          IsTruncatedObject (-1) q' →
            (Nonempty (SSet.Edge q q') ↔ Nonempty (SSet.Edge (overcategoryVertex f) q')) := by
  obtain ⟨W, Φ, hW, hΦ, hΦout⟩ := exists_cechDiagram hU hColim f
  obtain ⟨htr, hiff⟩ := CechTruncation.isTruncation_of_isCechNerveOf hU hColim hW hΦ hΦout
  obtain ⟨hd, hbase⟩ :=
    CechTruncation.base_degreeVertex_zero_eq_overcategoryVertex_of_isCechNerveOf hW hΦout
  subst hd
  have hbase' : CechTruncation.base Φ (CechTruncation.degreeVertex 0) = overcategoryVertex f :=
    hbase.trans (congrArg overcategoryVertex (SSet.Edge.ext rfl))
  exact ⟨_, htr, fun hq' ↦ by rw [← hbase']; exact hiff hq'⟩

/-- **HTT Corollary 6.2.3.5.** Let `C` have universal `N(Δ)ᵒᵖ`-indexed colimits and all
`N(Δ)ᵒᵖ`-indexed colimits, and let `f : c → d` be a morphism; it has a Čech nerve, built from
pullbacks (`exists_isCechNerveOf_of_hasPullbacks`). Let `q` be a `(-1)`-truncation
of `f` in `C_{/d}`: `q` is `(-1)`-truncated, and a `(-1)`-truncated `q'` receives a map from `q`
exactly when it receives one from `f`. Then `q` is final in `C_{/d}` exactly when `f` is an
effective epimorphism, that is, when its Čech nerve is a simplicial resolution. -/
theorem isFinal_iff_isEffectiveEpimorphism {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {c d : C _⦋0⦌} {f : SSet.Edge c d}
    {q : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (hq : IsTruncatedObject (-1) q)
    (hfq : ∀ {q' : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌},
      IsTruncatedObject (-1) q' →
        (Nonempty (SSet.Edge q q') ↔ Nonempty (SSet.Edge (overcategoryVertex f) q'))) :
    LeanFormalizations.Quasicategories.IsFinal _ q ↔ IsEffectiveEpimorphism f := by
  obtain ⟨W, Φ, hW, hΦ, hΦout⟩ := exists_cechDiagram hU hColim f
  obtain ⟨htr, hiff⟩ := CechTruncation.isTruncation_of_isCechNerveOf hU hColim hW hΦ hΦout
  obtain ⟨hd, hbase⟩ :=
    CechTruncation.base_degreeVertex_zero_eq_overcategoryVertex_of_isCechNerveOf hW hΦout
  subst hd
  have hbase' : CechTruncation.base Φ (CechTruncation.degreeVertex 0) = overcategoryVertex f :=
    hbase.trans (congrArg overcategoryVertex (SSet.Edge.ext rfl))
  have := quasicategory_simplicialOvercategory
    (SSet.const (CechTruncation.target Φ) : (Δ[0] : SSet.{u}) ⟶ C)
  rw [← CechTruncation.isFinal_apex_iff_isEffectiveEpimorphism hU hColim hW hΦ hΦout,
    isFinal_iff_forall_nonempty_edge_of_isTruncatedObject hq,
    isFinal_iff_forall_nonempty_edge_of_isTruncatedObject htr]
  obtain ⟨e₁⟩ : Nonempty (SSet.Edge q (CechTruncation.apex Φ)) := (hfq htr).2 (by
    rw [← hbase']; exact CechTruncation.nonempty_edge_base_apex Φ _)
  obtain ⟨e₂⟩ : Nonempty (SSet.Edge (CechTruncation.apex Φ) q) := (hiff hq).2 (by
    rw [hbase']; exact (hfq hq).1 ⟨SSet.Edge.id q⟩)
  exact ⟨fun h y ↦ (h y).map fun g ↦ g.comp e₁, fun h y ↦ (h y).map fun g ↦ g.comp e₂⟩

/-! ### Legs of a colimit cone and HTT Lemma 6.2.3.13 -/

/-- The edge `{x} ⋆ Δ⁰ → K ⋆ Δ⁰` from a vertex `x` of `K` to the cone point. -/
abbrev joinConeLegMap {K : SSet.{u}} (x : K _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ simplicialJoin K (Δ[0] : SSet.{u}) :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) ×ₘ 𝟙 (Δ[0] : SSet.{u}))

/-- The leg `p(x) → p(∞)` of a cone `p : K ⋆ Δ⁰ ⟶ C` at a vertex `x` of `K`, as an edge into the
cone point. -/
@[expose] def joinConeLeg {K C : SSet.{u}} (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (x : K _⦋0⦌) :
    SSet.Edge ((simplicialJoinInl K Δ[0] ≫ p).app _ x)
      (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ p)) :=
  SSet.Edge.mk (SSet.yonedaEquiv (joinConeLegMap x ≫ p))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, CechTruncation.δ_one_comp_joinEdge,
      Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, CechTruncation.δ_zero_comp_joinEdge])

/-- The underlying simplex of the leg at `x` is the image of the edge `{x} ⋆ Δ⁰ → K ⋆ Δ⁰`. -/
theorem joinConeLeg_edge {K C : SSet.{u}} (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (x : K _⦋0⦌) : (joinConeLeg p x).edge = SSet.yonedaEquiv (joinConeLegMap x ≫ p) :=
  rfl

/-- The leg at `x`, as a map `Δ¹ ⟶ C`, is `p` restricted to the edge `{x} ⋆ Δ⁰ → K ⋆ Δ⁰`. -/
theorem yonedaEquiv_symm_joinConeLeg_edge {K C : SSet.{u}}
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (x : K _⦋0⦌) :
    SSet.yonedaEquiv.symm (joinConeLeg p x).edge = joinConeLegMap x ≫ p :=
  Equiv.symm_apply_apply _ _

/-- **Subobjects are detected on the legs of a universal colimit cone.** Let `C` have universal
`K`-indexed colimits and all `K`-indexed colimits, and let `p : K ⋆ Δ⁰ ⟶ C` be a colimit diagram
with cone point `X`. If two monomorphisms `m, m'` into `X` satisfy `f_x^* m ≤ f_x^* m'` for the
leg `f_x : p(x) → X` at every vertex `x` of `K`, then `m ≤ m'`.

Let `w` be the base change of `m'` along `m`. Pull `p` back along `m` (a colimit diagram by
universality) and then along `w`. At each vertex `x` the component of the second pullback is a
monomorphism with a section, because `f_x^* m ≤ f_x^* m'`, hence an equivalence. Equivalences
descend along universal colimits, so `w` is an equivalence. This is the argument of
`InfinityMonoOver.le_of_pullback_le` with the vertex `[0]` of `N(Δ)ᵒᵖ` replaced by every vertex
of `K`. -/
theorem InfinityMonoOver.le_of_forall_pullback_joinConeLeg_le {K C : SSet.{u}}
    [C.Quasicategory] (hUK : HasUniversalColimitsOfShape K C)
    (hColimK : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hp : IsColimitDiagram p)
    {m m' : InfinityMonoOver (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ p))}
    (hle : ∀ x : K _⦋0⦌, InfinityMonoOver.pullback hUK.1 (joinConeLeg p x) m ≤
      InfinityMonoOver.pullback hUK.1 (joinConeLeg p x) m') : m ≤ m' := by
  have hcart := hUK.1
  -- Pull `p` back along `m`.
  let vm := (arrowVertexEquiv C).symm (SSet.yonedaEquiv.symm m.hom.edge)
  have hvm (i : Fin 2) : SSet.const vm ≫ arrowEndpoint C i =
      edgeEndpointPoint (SSet.yonedaEquiv.symm m.hom.edge) i := by
    rw [arrowEndpoint_of_point, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  obtain ⟨β₁, hβ₁, hβ₁t, hβ₁a, hβ₁s⟩ := exists_isCartesianTransformation_isColimitDiagram hUK
    hColimK hp (SSet.const vm) (by
      rw [hvm, edgeEndpointPoint_one, SSet.Edge.δ_zero_yonedaEquiv_symm, Equiv.symm_apply_apply])
  have hF₁ (x : K _⦋0⦌) : IsMonoPullbackSquare (joinConeLegMap x ≫ β₁) (joinConeLeg p x) m.hom := by
    refine ⟨(isCartesianTransformation_iff_cartesianEdges β₁).1 hβ₁ _, ?_, ?_⟩
    · rw [Category.assoc, hβ₁t, yonedaEquiv_symm_joinConeLeg_edge]
    · rw [← Category.assoc, CechTruncation.δ_zero_comp_joinEdge, hβ₁a, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply]
  -- The base change `w` of `m'` along `m`.
  obtain ⟨Fw, hFw⟩ := exists_isMonoPullbackSquare hcart m.hom m'.hom
  let vw := pullbackVertex Fw
  -- Pull the source of `β₁` back along `w`.
  obtain ⟨β₂, hβ₂, hβ₂t, hβ₂a⟩ := exists_isCartesianTransformation_of_apex hcart
    (β₁ ≫ arrowEndpoint C 0) (SSet.const vw) (by
      rw [← Category.assoc, hβ₁a, hvm, edgeEndpointPoint_zero, SSet.Edge.δ_one_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, SSet.const_comp, pullbackVertex_target hFw])
  have hdesc := isEquivalenceEdge_apex_of_isCartesianTransformation hUK hColimK hβ₂
    (by rw [hβ₂t]; exact hβ₁s) (fun x ↦ by
      let k₁ := pullbackSourceEdge (hF₁ x)
      have hF₂ : IsMonoPullbackSquare (joinConeLegMap x ≫ β₂) k₁ (pullbackEdge hFw) := by
        refine ⟨(isCartesianTransformation_iff_cartesianEdges β₂).1 hβ₂ _, ?_, ?_⟩
        · rw [Category.assoc, hβ₂t, pullbackSourceEdge_edge, Equiv.symm_apply_apply]
          simp only [Category.assoc]
        · rw [← Category.assoc, CechTruncation.δ_zero_comp_joinEdge, hβ₂a, SSet.yonedaEquiv_const,
            pullbackEdge_edge,
            Equiv.symm_apply_apply, stdSimplex.yonedaEquiv_δ_comp]
      have hm₀ : (⟨_, pullbackEdge (hF₁ x), isMonomorphism_pullbackEdge (hF₁ x)
          m.isMonomorphism⟩ : InfinityMonoOver _) ≤ InfinityMonoOver.pullback hcart _ m :=
        (InfinityMonoOver.le_pullback_iff hcart _ m _).2 ⟨_, pullback_square (hF₁ x)⟩
      obtain ⟨ψ', hψ'⟩ := (InfinityMonoOver.le_pullback_iff hcart _ m' _).1 (hm₀.trans (hle x))
      obtain ⟨ψ₂, hψ₂⟩ := exists_lift_of_isPullbackSquare hFw (homMk k₁) ψ'
        (by rw [hψ', pullback_square (hF₁ x)])
      obtain ⟨χ, hχ⟩ := exists_lift_of_isPullbackSquare hF₂ (𝟙 _) ψ₂
        (by rw [hψ₂, Category.id_comp])
      have hw₀ : IsIso (homMk (pullbackEdge hF₂)) :=
        InfinityMonoOver.isIso_of_id_le hcart
          ⟨_, pullbackEdge hF₂, isMonomorphism_pullbackEdge hF₂
            (isMonomorphism_pullbackEdge hFw m'.isMonomorphism)⟩
          ⟨χ, by simpa [InfinityMonoOver.id] using hχ⟩
      refine isIso_homMk_of_edge_eq _ _ ?_ hw₀
      rw [SSet.Edge.mk'_edge, pullbackEdge_edge, ← Category.assoc,
        CechTruncation.δ_one_comp_joinEdge, Category.assoc,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])
  rw [hβ₂a, SSet.yonedaEquiv_const] at hdesc
  have hw : IsIso (homMk (pullbackEdge hFw)) := isIso_homMk_of_edge_eq _ _
    (by rw [SSet.Edge.mk'_edge, pullbackEdge_edge, stdSimplex.yonedaEquiv_δ_comp]) hdesc
  exact ⟨inv (homMk (pullbackEdge hFw)) ≫ homMk (pullbackSourceEdge hFw),
    by rw [Category.assoc, pullback_square hFw, IsIso.inv_hom_id_assoc]⟩

/-- **HTT Lemma 6.2.3.13, for any map through which the legs factor.** Let `C` have universal
`N(Δ)ᵒᵖ`-indexed and `K`-indexed colimits and all colimits of these two shapes, and let
`p : K ⋆ Δ⁰ ⟶ C` be a colimit diagram with cone point `X`. If every leg `p(x) → X` factors through
`φ : c → X` in the homotopy category, then `φ` is an effective epimorphism. The printed statement
is the case where `c` is the coproduct of the `p(x)` and `φ` the induced map, whose restriction to
the summand `p(x)` is the leg at `x`.

By HTT Proposition 6.2.3.10 it suffices that `φ^*` is injective on subobjects of `X`. If
`φ^* S = φ^* S'`, then `f_x^* S = f_x^* S'` for every leg `f_x` (`InfinitySubobject.pullback_comp`),
so `S = S'` by `InfinityMonoOver.le_of_forall_pullback_joinConeLeg_le`. -/
theorem isEffectiveEpimorphism_of_forall_joinConeLeg_factors {K C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    (hUK : HasUniversalColimitsOfShape K C) (hColimK : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hp : IsColimitDiagram p) {c : C _⦋0⦌}
    {φ : SSet.Edge c (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ p))}
    (hφ : ∀ x : K _⦋0⦌, ∃ i : HomotopyCategory.mk ((simplicialJoinInl K Δ[0] ≫ p).app _ x) ⟶
      HomotopyCategory.mk c, i ≫ homMk φ = homMk (joinConeLeg p x)) :
    IsEffectiveEpimorphism φ := by
  refine isEffectiveEpimorphism_of_injective_pullback hU hColim fun S S' hSS' ↦ ?_
  obtain ⟨m, rfl⟩ := InfinitySubobject.mk_surjective S
  obtain ⟨m', rfl⟩ := InfinitySubobject.mk_surjective S'
  have hleg (x : K _⦋0⦌) : InfinitySubobject.pullback hU.1 (joinConeLeg p x)
      (InfinitySubobject.mk m) = InfinitySubobject.pullback hU.1 (joinConeLeg p x)
      (InfinitySubobject.mk m') := by
    obtain ⟨i, hi⟩ := hφ x
    obtain ⟨ie, rfl⟩ : ∃ e : SSet.Edge ((simplicialJoinInl K Δ[0] ≫ p).app _ x) c, homMk e = i :=
      exists_edge_of_homotopyCategory_hom i
    rw [InfinitySubobject.pullback_comp hU.1 hi]
    exact congrArg (InfinitySubobject.pullback hU.1 ie) hSS'
  have hmm' (x : K _⦋0⦌) := InfinitySubobject.mk_eq_mk.1
    (by simpa only [InfinitySubobject.pullback_mk] using hleg x)
  exact InfinitySubobject.mk_eq_mk.2
    ⟨InfinityMonoOver.le_of_forall_pullback_joinConeLeg_le hUK hColimK hp fun x ↦ (hmm' x).1,
      InfinityMonoOver.le_of_forall_pullback_joinConeLeg_le hUK hColimK hp fun x ↦ (hmm' x).2⟩

end

end HigherToposTheory
