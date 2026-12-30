module

public import HigherToposTheory.Chapter6.CechTruncationLocalization
public import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
public import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.LiteralPresentability
public import HigherToposTheory.Chapter6.SemitoposSlices
public import HigherToposTheory.Chapter6.ToposFibrations
import all HigherToposTheory.Chapter6.SemitoposSlices

/-!
# Effective epimorphisms and the `(-1)`-truncation `τ≤−1(f)` in a semitopos

[HTT Corollary 6.2.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=605)
(April 9, 2017, printed p. 587): *let `X` be a semitopos and `f : U → X` a morphism. Then `f` is
an effective epimorphism if and only if `τ≤−1(f)` is a final object of `X_{/X}`.*

`Chapter6/EffectiveEpimorphismCriteria` proves the corollary with `τ≤−1(f)` given by a
nonemptiness form of its universal property, and with hypotheses on `N(Δ)ᵒᵖ`-indexed colimits in
place of a semitopos. This module states it with the printed data.

- `isLocalizationMorphism_truncatedObjectProperty_neg_one_iff`: for an edge `e : a → b` of a
  quasicategory, `e` exhibits `b` as a `(-1)`-truncation of `a` in the sense of the Book
  (`IsLocalizationMorphism (truncatedObjectProperty (-1) _)`, HTT Definition 5.2.7.6 and
  Proposition 5.5.6.18) exactly when `b` is `(-1)`-truncated and every `(-1)`-truncated object that
  receives a map from `a` receives one from `b`. This is the comparison between the two forms of
  the universal property. Its forward direction rests on
  `nonempty_vertex_iff_of_iso_toSimplicialGeometricHomotopyCategory`: simplicial sets that are
  isomorphic in the homotopy category of spaces are inhabited together.
- `isFinal_iff_isEffectiveEpimorphism_of_isLocalizationMorphism`: Corollary 6.2.3.5 for a
  localization morphism `e : f → q` onto a `(-1)`-truncated object of `C_{/d}`, under the colimit
  hypotheses of `isFinal_iff_isEffectiveEpimorphism`.
- `exists_isLocalizationMorphism_truncation_overcategoryVertex`: such a localization morphism
  exists for every `f`, so `τ≤−1(f)` is defined.
- `IsSemitopos.isFinal_iff_isEffectiveEpimorphism` and
  `IsSemitopos.exists_isLocalizationMorphism_truncation`: the printed statement, for a semitopos in
  the sense of HTT Definition 6.2.3.1 (`IsSemitopos`). The colimit hypotheses are supplied by
  `IsSemitopos.hasUniversalColimitsOfShape_simplexCategoryNerve_op` and
  `IsSemitopos.exists_isInfinityColimit_simplexCategoryNerve_op`.
- `IsInfinityTopos.isFinal_truncation_iff_isEffectiveEpimorphism`: the case of an ∞-topos
  (HTT Remark 6.2.3.2).

[HTT Remark 6.2.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=605): the inverse image
of a geometric morphism of ∞-topoi preserves effective epimorphisms.
`GeometricMorphism.isEffectiveEpimorphism_map_inverseImage` states this for
`GeometricMorphism` (HTT Definition 6.3.1.1), from
`IsQuasicategoryLeftAdjoint.isEffectiveEpimorphism_map`.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Nonemptiness under isomorphisms in the homotopy category of spaces -/

/-- Simplicial sets that are isomorphic in the homotopy category of spaces are inhabited
together: an isomorphism there induces a bijection on simplicial components. -/
theorem nonempty_vertex_iff_of_iso_toSimplicialGeometricHomotopyCategory {A B : SSet.{u}}
    (i : toSimplicialGeometricHomotopyCategory.obj A ≅
      toSimplicialGeometricHomotopyCategory.obj B) :
    Nonempty (A _⦋0⦌) ↔ Nonempty (B _⦋0⦌) := by
  let P := Localization.lift π₀Functor
    simplicialGeometricWeakEquivalences_invertedBy_components.{u}
    toSimplicialGeometricHomotopyCategory
  let fac : toSimplicialGeometricHomotopyCategory ⋙ P ≅ π₀Functor :=
    Localization.fac π₀Functor simplicialGeometricWeakEquivalences_invertedBy_components.{u}
      toSimplicialGeometricHomotopyCategory
  let j : π₀Functor.obj A ≅ π₀Functor.obj B := (fac.app A).symm ≪≫ P.mapIso i ≪≫ fac.app B
  have key (X : SSet.{u}) : Nonempty (X _⦋0⦌) ↔ Nonempty (π₀Functor.obj X) :=
    ⟨fun ⟨x⟩ ↦ ⟨π₀.mk x⟩, fun ⟨c⟩ ↦ (π₀.mk_surjective c).nonempty⟩
  rw [key, key]
  exact ⟨fun ⟨c⟩ ↦ ⟨j.hom c⟩, fun ⟨c⟩ ↦ ⟨j.inv c⟩⟩

/-- If precomposition with an edge `e : a → b` of a quasicategory is an isomorphism
`Map(b, q) → Map(a, q)` in the homotopy category of spaces, then `b` maps to `q` exactly when `a`
does. -/
theorem nonempty_edge_iff_of_isIso_homotopyHomPrecompose {D : SSet.{u}} [D.Quasicategory]
    {a b q : D _⦋0⦌} (e : SSet.Edge a b)
    (h : IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
      (SimplicialMap.homotopyEnrichmentVertex D q))) :
    Nonempty (SSet.Edge b q) ↔ Nonempty (SSet.Edge a q) := by
  let eB := toSimplicialGeometricHomotopyCategory.mapIso (rightMappingSpaceIso b q) ≪≫
    rightMappingSpaceHomotopyIso b q
  let eA := toSimplicialGeometricHomotopyCategory.mapIso (rightMappingSpaceIso a q) ≪≫
    rightMappingSpaceHomotopyIso a q
  rw [← nonempty_rightMappingSpace_iff_nonempty_edge,
    ← nonempty_rightMappingSpace_iff_nonempty_edge]
  exact nonempty_vertex_iff_of_iso_toSimplicialGeometricHomotopyCategory
    (eB ≪≫ asIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
      (SimplicialMap.homotopyEnrichmentVertex D q)) ≪≫ eA.symm)

/-! ### The two forms of the universal property of a `(-1)`-truncation -/

/-- **`(-1)`-truncations by nonemptiness.** An edge `e : a → b` of a quasicategory exhibits `b`
as a `(-1)`-truncation of `a` (a localization morphism for the `(-1)`-truncated objects, HTT
Definition 5.2.7.6) exactly when `b` is `(-1)`-truncated and every `(-1)`-truncated object that
receives a map from `a` receives one from `b`. -/
theorem isLocalizationMorphism_truncatedObjectProperty_neg_one_iff {D : SSet.{u}}
    [D.Quasicategory] {a b : D _⦋0⦌} (e : SSet.Edge a b) :
    IsLocalizationMorphism (truncatedObjectProperty (-1) D) (SSet.yonedaEquiv.symm e.edge) ↔
      IsTruncatedObject (-1) b ∧ ∀ z : D _⦋0⦌, IsTruncatedObject (-1) z →
        Nonempty (SSet.Edge a z) → Nonempty (SSet.Edge b z) := by
  rw [isLocalizationMorphism_iff_isIso_precompose_edge]
  refine ⟨fun ⟨hb, h⟩ ↦ ⟨hb, fun z hz ↦
      (nonempty_edge_iff_of_isIso_homotopyHomPrecompose e (h z hz)).2⟩,
    fun ⟨hb, h⟩ ↦ ⟨hb, fun z hz ↦
      isIso_homotopyHomPrecompose_of_isTruncatedObject_neg_one e hz
        ⟨fun ⟨g⟩ ↦ ⟨e.comp g⟩, h z hz⟩⟩⟩

/-! ### HTT Corollary 6.2.3.5 for a localization morphism -/

/-- **HTT Corollary 6.2.3.5, for a `(-1)`-truncation given by a localization morphism.** Let `C`
have universal `N(Δ)ᵒᵖ`-indexed colimits and all `N(Δ)ᵒᵖ`-indexed colimits, let `f : c → d` be a
morphism, and let `e : f → q` exhibit `q` as a `(-1)`-truncation of `f` in `C_{/d}`. Then `q` is a
final object of `C_{/d}` exactly when `f` is an effective epimorphism. -/
theorem isFinal_iff_isEffectiveEpimorphism_of_isLocalizationMorphism {C : SSet.{u}}
    [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {c d : C _⦋0⦌} {f : SSet.Edge c d}
    {q : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (e : SSet.Edge (overcategoryVertex f) q)
    (he : IsLocalizationMorphism
      (truncatedObjectProperty (-1)
        (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)))
      (SSet.yonedaEquiv.symm e.edge)) :
    LeanFormalizations.Quasicategories.IsFinal _ q ↔ IsEffectiveEpimorphism f := by
  have := quasicategory_simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
  obtain ⟨hq, h⟩ := (isLocalizationMorphism_truncatedObjectProperty_neg_one_iff e).1 he
  exact isFinal_iff_isEffectiveEpimorphism hU hColim hq
    fun {q'} hq' ↦ ⟨fun ⟨g⟩ ↦ ⟨e.comp g⟩, h q' hq'⟩

/-- **Existence of `τ≤−1(f)`.** Let `C` have universal `N(Δ)ᵒᵖ`-indexed colimits and all
`N(Δ)ᵒᵖ`-indexed colimits. Every morphism `f : c → d` has a `(-1)`-truncation in `C_{/d}`: an
object `q` with a localization morphism `f → q` for the `(-1)`-truncated objects of `C_{/d}`. It
is the realized Čech groupoid of `f` (HTT Proposition 6.2.3.4). -/
theorem exists_isLocalizationMorphism_truncation_overcategoryVertex {C : SSet.{u}}
    [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    ∃ (q : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
      (e : SSet.Edge (overcategoryVertex f) q),
      IsLocalizationMorphism
        (truncatedObjectProperty (-1)
          (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)))
        (SSet.yonedaEquiv.symm e.edge) := by
  have := quasicategory_simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
  obtain ⟨q, hq, h⟩ := exists_isTruncatedObject_overcategory_of_universal hU hColim f
  obtain ⟨e⟩ := (h hq).1 ⟨SSet.Edge.id q⟩
  exact ⟨q, e, (isLocalizationMorphism_truncatedObjectProperty_neg_one_iff e).2
    ⟨hq, fun _ hz ↦ (h hz).2⟩⟩

/-! ### Semitopoi -/

/-- In a semitopos, `N(Δ)ᵒᵖ`-indexed colimits are universal. -/
theorem IsSemitopos.hasUniversalColimitsOfShape_simplexCategoryNerve_op {X : SSet.{v}}
    (hX : IsSemitopos.{u, v} X) :
    HasUniversalColimitsOfShape (simplexCategoryNerve.{v}).op X :=
  hX.hasSmallUniversalColimits (simplexCategoryNerve.{v}).op

/-- A semitopos has all `N(Δ)ᵒᵖ`-indexed colimits. -/
theorem IsSemitopos.exists_isInfinityColimit_simplexCategoryNerve_op {X : SSet.{v}}
    (hX : IsSemitopos.{u, v} X) (d : (simplexCategoryNerve.{v}).op ⟶ X) :
    ∃ c, IsInfinityColimit d c := by
  obtain ⟨q, hq, hc⟩ := hX.isPresentable.2 (K := (simplexCategoryNerve.{v}).op) d
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

/-- **HTT Corollary 6.2.3.5.** Let `X` be a semitopos and `f : c → d` a morphism of `X`, and let
`e : f → q` exhibit `q` as the `(-1)`-truncation `τ≤−1(f)` of `f` in `X_{/d}`. Then `f` is an
effective epimorphism if and only if `τ≤−1(f)` is a final object of `X_{/d}`. -/
theorem IsSemitopos.isFinal_iff_isEffectiveEpimorphism {X : SSet.{v}} [X.Quasicategory]
    (hX : IsSemitopos.{u, v} X) {c d : X _⦋0⦌} {f : SSet.Edge c d}
    {q : (HigherToposTheory.simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{v}) ⟶ X)) _⦋0⦌}
    (e : SSet.Edge (overcategoryVertex f) q)
    (he : IsLocalizationMorphism
      (truncatedObjectProperty (-1)
        (HigherToposTheory.simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{v}) ⟶ X)))
      (SSet.yonedaEquiv.symm e.edge)) :
    LeanFormalizations.Quasicategories.IsFinal _ q ↔ IsEffectiveEpimorphism f :=
  isFinal_iff_isEffectiveEpimorphism_of_isLocalizationMorphism
    hX.hasUniversalColimitsOfShape_simplexCategoryNerve_op
    hX.exists_isInfinityColimit_simplexCategoryNerve_op e he

/-- In a semitopos, every morphism `f : c → d` has a `(-1)`-truncation `τ≤−1(f)` in `X_{/d}`. -/
theorem IsSemitopos.exists_isLocalizationMorphism_truncation {X : SSet.{v}} [X.Quasicategory]
    (hX : IsSemitopos.{u, v} X) {c d : X _⦋0⦌} (f : SSet.Edge c d) :
    ∃ (q : (HigherToposTheory.simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{v}) ⟶ X)) _⦋0⦌)
      (e : SSet.Edge (overcategoryVertex f) q),
      IsLocalizationMorphism
        (truncatedObjectProperty (-1)
          (HigherToposTheory.simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{v}) ⟶ X)))
        (SSet.yonedaEquiv.symm e.edge) :=
  exists_isLocalizationMorphism_truncation_overcategoryVertex
    hX.hasUniversalColimitsOfShape_simplexCategoryNerve_op
    hX.exists_isInfinityColimit_simplexCategoryNerve_op f

/-- **HTT Corollary 6.2.3.5 in an ∞-topos.** A morphism `f : c → d` of an ∞-topos `X` is an
effective epimorphism if and only if its `(-1)`-truncation in `X_{/d}` is a final object. -/
theorem IsInfinityTopos.isFinal_truncation_iff_isEffectiveEpimorphism
    {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X) {c d : X _⦋0⦌}
    {f : SSet.Edge c d}
    {q : (HigherToposTheory.simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{max (u + 1) v}) ⟶ X)) _⦋0⦌}
    (e : SSet.Edge (overcategoryVertex f) q)
    (he : IsLocalizationMorphism
      (truncatedObjectProperty (-1)
        (HigherToposTheory.simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{max (u + 1) v}) ⟶ X)))
      (SSet.yonedaEquiv.symm e.edge)) :
    LeanFormalizations.Quasicategories.IsFinal _ q ↔ IsEffectiveEpimorphism f :=
  have := hX.quasicategory
  hX.isSemitopos.isFinal_iff_isEffectiveEpimorphism e he

/-! ### HTT Remark 6.2.3.6 for geometric morphisms -/

/-- **HTT Remark 6.2.3.6.** Let `g` be a geometric morphism of ∞-topoi from `X` to `Y`. Its
inverse image `g^* : Y → X` carries effective epimorphisms to effective epimorphisms. -/
theorem GeometricMorphism.isEffectiveEpimorphism_map_inverseImage
    {X Y : SSet.{max (u + 1) v}} (g : GeometricMorphism.{u, v} X Y) {c d : Y _⦋0⦌}
    {f : SSet.Edge c d} (hf : IsEffectiveEpimorphism f) :
    IsEffectiveEpimorphism (f.map g.inverseImage) :=
  g.adjunction.isEffectiveEpimorphism_map g.leftExact hf

end

end HigherToposTheory
