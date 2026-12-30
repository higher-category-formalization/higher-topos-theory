module

import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianMate
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundaryComparison

/-!
# Reflected boundary comparison in `Disc(spaces/x)` from `HemisphereIdentityComparison`

HTT Remark 6.5.1.5 (April 2017, printed p. 660, PDF p. 678). Once a
`HemisphereIdentityComparison` compares the native boundary representable map
with the strict chart restriction `M.restriction`, projecting along
`triangleBoundaryProjection σ` identifies the unreflected original boundary
`triangleBoundaryEdge σ i τ P υ` with `(strictRestrictionEdge p q i).map CX`
up to isomorphism in `HomotopyCategory (pointSlice spaces x)`.

Combining this square with `OriginalTriangleBoundary.exists_reflectedComparison`
and full faithfulness of `truncatedObjects 0 (pointSlice spaces x)` yields:

1. **Intrinsic 0-truncation reflection**: `B.boundary` itself is the
   `0`-truncation reflection of `(strictRestrictionEdge p q i).map CX` along
   explicit `0`-truncation localization units `η₀, θ₀` transported from
   `B.sourceUnit` and `υ.unit.map Qσ`.
2. **Comparison with arbitrary 0-truncation units in `Disc(spaces/x)`**:
   for any `0`-truncation units `(η, θ)` of the strict hemisphere source and
   target in `pointSlice spaces x`, there is a reflected strict boundary `δ`
   and an isomorphism in `Arrow (HomotopyCategory (truncatedObjects 0 (pointSlice spaces x)))`
   between `B.discEdge` and `discreteEdge δ` compatible with both unit squares.
3. **End-to-end Cartesian-source assembly**: on `B.comparison = T.edge` for
   `(F, Hc, hHc)` with `jointEnd` final, reduces the full `Disc(spaces/x)`
   reflected boundary isomorphism solely to the absolute-equator lower
   marked restriction equality.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

local notation "⟪" e "⟫" => HomotopyCategory.homMk e

section DiscreteComparison

/-- An edge between `0`-truncated vertices whose ambient homotopy class is an
isomorphism is also an isomorphism in `Disc(C) = truncatedObjects 0 C`. -/
theorem discreteEdge_isIso_of_ambient {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b)
    (ha : IsTruncatedObject 0 a) (hb : IsTruncatedObject 0 b)
    (he : IsIso ⟪e⟫) :
    IsIso ⟪discreteEdge e ha hb⟫ := by
  have hInv : Nonempty (discreteEdge e ha hb).InvStruct := by
    apply discreteBoundary_invStruct
    have hEq : (discreteEdge e ha hb).map (truncatedObjects 0 C).ι = e :=
      Edge.ext (discreteEdge_map e ha hb)
    rwa [hEq]
  exact (isIso_homMk_iff_nonempty_invStruct _).2 hInv

/-- A commuting square of homotopy classes between `0`-truncated vertices in `C`
lifts to a commuting square in `HomotopyCategory (truncatedObjects 0 C)`. -/
theorem discreteEdge_square_of_ambient {C : SSet.{u}} [C.Quasicategory]
    {a b c d : C _⦋0⦌}
    (ha : IsTruncatedObject 0 a) (hb : IsTruncatedObject 0 b)
    (hc : IsTruncatedObject 0 c) (hd : IsTruncatedObject 0 d)
    (f : Edge a b) (g : Edge c d) (s : Edge a c) (t : Edge b d)
    (h : ⟪f⟫ ≫ ⟪t⟫ = ⟪s⟫ ≫ ⟪g⟫) :
    ⟪discreteEdge f ha hb⟫ ≫ ⟪discreteEdge t hb hd⟫ =
      ⟪discreteEdge s ha hc⟫ ≫ ⟪discreteEdge g hc hd⟫ := by
  obtain ⟨hFF⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 C)).ordinary
  apply hFF.map_injective
  simp only [Functor.map_comp, mapHomotopyCategory_map_homMk]
  have hf : (discreteEdge f ha hb).map (truncatedObjects 0 C).ι = f :=
    Edge.ext (discreteEdge_map f ha hb)
  have hg : (discreteEdge g hc hd).map (truncatedObjects 0 C).ι = g :=
    Edge.ext (discreteEdge_map g hc hd)
  have hs : (discreteEdge s ha hc).map (truncatedObjects 0 C).ι = s :=
    Edge.ext (discreteEdge_map s ha hc)
  have ht : (discreteEdge t hb hd).map (truncatedObjects 0 C).ι = t :=
    Edge.ext (discreteEdge_map t hb hd)
  rw [hf, hg, hs, ht]
  exact h

/-- A commuting square in `C.HomotopyCategory` with invertible vertical sides
between `0`-truncated vertices defines an arrow isomorphism in
`HomotopyCategory (truncatedObjects 0 C)`. -/
def discreteArrowIso_of_ambient {C : SSet.{u}} [C.Quasicategory]
    {a b c d : C _⦋0⦌}
    (ha : IsTruncatedObject 0 a) (hb : IsTruncatedObject 0 b)
    (hc : IsTruncatedObject 0 c) (hd : IsTruncatedObject 0 d)
    (f : Edge a b) (g : Edge c d) (s : Edge a c) (t : Edge b d)
    (hs : IsIso ⟪s⟫) (ht : IsIso ⟪t⟫)
    (h : ⟪f⟫ ≫ ⟪t⟫ = ⟪s⟫ ≫ ⟪g⟫) :
    Arrow.mk ⟪discreteEdge f ha hb⟫ ≅ Arrow.mk ⟪discreteEdge g hc hd⟫ :=
  let : IsIso ⟪discreteEdge s ha hc⟫ := discreteEdge_isIso_of_ambient s ha hc hs
  let : IsIso ⟪discreteEdge t hb hd⟫ := discreteEdge_isIso_of_ambient t hb hd ht
  Arrow.isoMk (asIso ⟪discreteEdge s ha hc⟫) (asIso ⟪discreteEdge t hb hd⟫)
    (discreteEdge_square_of_ambient ha hb hc hd f g s t h).symm

end DiscreteComparison

section StrictReflection

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
  [Fibration p] [Fibration q] (i : ℕ)
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
  (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))

local notation "eσ" => triangleEdgeInSlice σ
local notation "Qσ" => triangleBoundaryProjection σ
local notation "aσ" => strictChartVertex J' (strictHemisphereSource p q i)
local notation "bσ" => strictChartVertex J' (strictHemisphereTarget p q i)
local notation "cσ" => strictChartVertex J' (strictSourceProduct p q i)
local notation "dσ" => strictChartVertex J' (strictEvaluatedEquator p i)

private theorem homMk_ofEq_isIso {C : SSet.{u}} [C.Quasicategory]
    {a b a' b' : C _⦋0⦌} (e : Edge a b) (ha : a = a') (hb : b = b') (he : IsIso ⟪e⟫) :
    IsIso ⟪e.ofEq ha hb⟫ := by
  subst a' b'
  have h : e.ofEq rfl rfl = e := Edge.ext rfl
  rwa [h]

private theorem homMk_ofEq_square {C : SSet.{u}} [C.Quasicategory]
    {a b c d c' d' : C _⦋0⦌}
    (u : Edge a b) (v : Edge c d) (v' : Edge c' d')
    (s : Edge a c) (t : Edge b d)
    (hc : c = c') (hd : d = d')
    (hv : v.edge = v'.edge)
    (hsq : ⟪u⟫ ≫ ⟪t⟫ = ⟪s⟫ ≫ ⟪v⟫) :
    ⟪u⟫ ≫ ⟪t.ofEq rfl hd⟫ = ⟪s.ofEq rfl hc⟫ ≫ ⟪v'⟫ := by
  subst c' d'
  have hs : s.ofEq rfl rfl = s := Edge.ext rfl
  have ht : t.ofEq rfl rfl = t := Edge.ext rfl
  have hv' : v = v' := Edge.ext hv
  rw [hs, ht, ← hv']
  exact hsq

set_option maxHeartbeats 800000 in
/-- Projecting a `HemisphereIdentityComparison` along `triangleBoundaryProjection σ`
produces invertible comparison edges identifying `triangleBoundaryEdge σ i τ P υ`
with `(strictRestrictionEdge p q i).map CX` in `HomotopyCategory (pointSlice spaces x)`. -/
theorem hemisphereIdentityComparison_projectedSquare
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (hJ' : J' ≫ Qσ = CX)
    (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap eσ i τ P υ) M.restriction) :
    ∃ (s : Edge ((Qσ).app _ (overcategoryVertex P.evaluation))
          (strictChartVertex CX (strictHemisphereSource p q i)))
      (t : Edge ((Qσ).app _ (overcategoryVertex υ.evaluation))
          (strictChartVertex CX (strictHemisphereTarget p q i))),
      IsIso ⟪s⟫ ∧ IsIso ⟪t⟫ ∧
      ⟪triangleBoundaryEdge σ i τ P υ⟫ ≫ ⟪t⟫ =
        ⟪s⟫ ≫ ⟪(strictRestrictionEdge p q i).map CX⟫ := by
  have ha : (Qσ).app _ aσ = strictChartVertex CX (strictHemisphereSource p q i) :=
    congrArg (fun K : nerve X ⟶ pointSlice spaces.{u} x =>
      strictChartVertex K (strictHemisphereSource p q i)) hJ'
  have hb : (Qσ).app _ bσ = strictChartVertex CX (strictHemisphereTarget p q i) :=
    congrArg (fun K : nerve X ⟶ pointSlice spaces.{u} x =>
      strictChartVertex K (strictHemisphereTarget p q i)) hJ'
  let s₀ := (representedEdge W.source).map Qσ
  let t₀ := (representedEdge W.target).map Qσ
  have hs₀ : IsIso ⟪s₀⟫ := by
    let : IsIso ⟪representedEdge W.source⟫ := representedEdge_isIso W.source W.source_equivalence
    dsimp only [s₀]
    rw [← mapHomotopyCategory_map_homMk]
    infer_instance
  have ht₀ : IsIso ⟪t₀⟫ := by
    let : IsIso ⟪representedEdge W.target⟫ := representedEdge_isIso W.target W.target_equivalence
    dsimp only [t₀]
    rw [← mapHomotopyCategory_map_homMk]
    infer_instance
  have hPrism : projectedRepresentedClass Qσ
      (nativeBoundaryRepresentableMap eσ i τ P υ ≫ W.target) =
      projectedRepresentedClass Qσ (W.source ≫ M.restriction) := by
    simpa only [projectedRepresentedClass, Category.comp_id] using
      (W.prism.whisker (chartIdentity (overcategoryVertex P.evaluation)) (𝟙 _)).projectedPointClass_eq Qσ
  rw [projectedRepresentedClass_comp, projectedRepresentedClass_comp] at hPrism
  have hSq₀ : ⟪triangleBoundaryEdge σ i τ P υ⟫ ≫ ⟪t₀⟫ =
      ⟪s₀⟫ ≫ ⟪(representedEdge M.restriction).map Qσ⟫ := hPrism
  have hRestrEdge : ((representedEdge M.restriction).map Qσ).edge =
      ((strictRestrictionEdge p q i).map CX).edge := by
    rw [M.restriction_edge]
    exact chartEdge_projects σ hJ' (strictRestrictionEdge p q i)
  refine ⟨s₀.ofEq rfl ha, t₀.ofEq rfl hb,
    homMk_ofEq_isIso s₀ rfl ha hs₀, homMk_ofEq_isIso t₀ rfl hb ht₀, ?_⟩
  exact homMk_ofEq_square (triangleBoundaryEdge σ i τ P υ)
    ((representedEdge M.restriction).map Qσ) ((strictRestrictionEdge p q i).map CX)
    s₀ t₀ ha hb hRestrEdge hSq₀

set_option maxHeartbeats 800000 in
/-- Intrinsic `0`-truncation reflection: from a `HemisphereIdentityComparison`
and an `OriginalTriangleBoundary`, the original boundary `B.boundary` is itself
the `0`-truncation reflection of `(strictRestrictionEdge p q i).map CX` along
explicit `0`-truncation units transported from `B.sourceUnit` and `υ.unit.map Qσ`. -/
theorem exists_intrinsicStrictTruncationUnits_of_hemisphereIdentityComparison
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (hJ' : J' ≫ Qσ = CX)
    (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap eσ i τ P υ) M.restriction) :
    ∃ (s : Edge ((Qσ).app _ (overcategoryVertex P.evaluation))
          (strictChartVertex CX (strictHemisphereSource p q i)))
      (t : Edge ((Qσ).app _ (overcategoryVertex υ.evaluation))
          (strictChartVertex CX (strictHemisphereTarget p q i)))
      (η₀ : Edge (strictChartVertex CX (strictHemisphereSource p q i))
          (F.app _ ((sphereSliceProjection g).app _ τ.object)))
      (θ₀ : Edge (strictChartVertex CX (strictHemisphereTarget p q i))
          ((Qσ).app _ υ.object)),
      IsIso ⟪s⟫ ∧ IsIso ⟪t⟫ ∧
      IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
        (SSet.yonedaEquiv.symm η₀.edge) ∧
      IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
        (SSet.yonedaEquiv.symm θ₀.edge) ∧
      ⟪s⟫ ≫ ⟪η₀⟫ = ⟪B.sourceUnit⟫ ∧
      ⟪t⟫ ≫ ⟪θ₀⟫ = ⟪υ.unit.map Qσ⟫ ∧
      ⟪η₀⟫ ≫ ⟪B.boundary⟫ = ⟪(strictRestrictionEdge p q i).map CX⟫ ≫ ⟪θ₀⟫ := by
  obtain ⟨s, t, hs, ht, hSq⟩ :=
    hemisphereIdentityComparison_projectedSquare σ p q i J' M CX hJ' W
  let : IsIso ⟪s⟫ := hs
  let : IsIso ⟪t⟫ := ht
  obtain ⟨sInv, hsInv⟩ := exists_edge_of_homotopyCategory_hom (inv ⟪s⟫)
  obtain ⟨tInv, htInv⟩ := exists_edge_of_homotopyCategory_hom (inv ⟪t⟫)
  have hsInvIso : IsIso ⟪sInv⟫ := hsInv.symm ▸ inferInstance
  have htInvIso : IsIso ⟪tInv⟫ := htInv.symm ▸ inferInstance
  obtain ⟨η₀, hη₀⟩ := exists_edge_of_homotopyCategory_hom (⟪sInv⟫ ≫ ⟪B.sourceUnit⟫)
  obtain ⟨θ₀, hθ₀⟩ := exists_edge_of_homotopyCategory_hom (⟪tInv⟫ ≫ ⟪υ.unit.map Qσ⟫)
  obtain ⟨αs⟩ := compStruct_of_homMk_comp_eq hη₀.symm
  obtain ⟨αt⟩ := compStruct_of_homMk_comp_eq hθ₀.symm
  have hη₀Loc := isLocalizationMorphism_of_equivalence_comp
    (truncatedObjectProperty 0 (pointSlice spaces.{u} x)) αs hsInvIso B.sourceIsLocalization
  have hθ₀Loc := isLocalizationMorphism_of_equivalence_comp
    (truncatedObjectProperty 0 (pointSlice spaces.{u} x)) αt htInvIso
    (OriginalTriangleBoundary.targetIsLocalization σ υ)
  have hsη : ⟪s⟫ ≫ ⟪η₀⟫ = ⟪B.sourceUnit⟫ := by
    rw [hη₀, hsInv, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have htθ : ⟪t⟫ ≫ ⟪θ₀⟫ = ⟪υ.unit.map Qσ⟫ := by
    rw [hθ₀, htInv, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have hRefl : ⟪η₀⟫ ≫ ⟪B.boundary⟫ = ⟪(strictRestrictionEdge p q i).map CX⟫ ≫ ⟪θ₀⟫ := by
    apply (cancel_epi ⟪s⟫).1
    rw [← Category.assoc, hsη, B.homMk_unitSquare, ← htθ, ← Category.assoc, hSq, Category.assoc]
  exact ⟨s, t, η₀, θ₀, hs, ht, hη₀Loc, hθ₀Loc, hsη, htθ, hRefl⟩

set_option maxHeartbeats 800000 in
/-- Comparison with arbitrary `0`-truncation units in `Disc(spaces/x)`:
given a `HemisphereIdentityComparison` and any `0`-truncation localization units
`(η, θ)` of the strict hemisphere source and target in `pointSlice spaces x`,
there exists a reflected strict boundary `δ` together with comparison
isomorphisms in `pointSlice spaces x` and an arrow isomorphism in
`HomotopyCategory (truncatedObjects 0 (pointSlice spaces x))` between
`B.discEdge` and `discreteEdge δ`. -/
theorem exists_reflectedStrictBoundaryComparison_of_hemisphereIdentityComparison
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (hJ' : J' ≫ Qσ = CX)
    (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap eσ i τ P υ) M.restriction)
    {A' B' : (pointSlice spaces.{u} x) _⦋0⦌}
    (η : Edge (strictChartVertex CX (strictHemisphereSource p q i)) A')
    (θ : Edge (strictChartVertex CX (strictHemisphereTarget p q i)) B')
    (hη : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
      (SSet.yonedaEquiv.symm η.edge))
    (hθ : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
      (SSet.yonedaEquiv.symm θ.edge)) :
    let hA' : IsTruncatedObject 0 A' :=
      ((isLocalizationMorphism_iff_isIso_precompose_edge _ η).1 hη).1
    let hB' : IsTruncatedObject 0 B' :=
      ((isLocalizationMorphism_iff_isIso_precompose_edge _ θ).1 hθ).1
    ∃ (s : Edge ((Qσ).app _ (overcategoryVertex P.evaluation))
          (strictChartVertex CX (strictHemisphereSource p q i)))
      (t : Edge ((Qσ).app _ (overcategoryVertex υ.evaluation))
          (strictChartVertex CX (strictHemisphereTarget p q i)))
      (δ : Edge A' B')
      (s' : Edge (F.app _ ((sphereSliceProjection g).app _ τ.object)) A')
      (t' : Edge ((Qσ).app _ υ.object) B'),
      IsIso ⟪s⟫ ∧ IsIso ⟪t⟫ ∧
      IsIso ⟪s'⟫ ∧ IsIso ⟪t'⟫ ∧
      ⟪η⟫ ≫ ⟪δ⟫ = ⟪(strictRestrictionEdge p q i).map CX⟫ ≫ ⟪θ⟫ ∧
      ⟪B.sourceUnit⟫ ≫ ⟪s'⟫ = ⟪s⟫ ≫ ⟪η⟫ ∧
      ⟪υ.unit.map Qσ⟫ ≫ ⟪t'⟫ = ⟪t⟫ ≫ ⟪θ⟫ ∧
      ⟪B.boundary⟫ ≫ ⟪t'⟫ = ⟪s'⟫ ≫ ⟪δ⟫ ∧
      Nonempty (Arrow.mk ⟪B.discEdge⟫ ≅ Arrow.mk ⟪discreteEdge δ hA' hB'⟫) := by
  intro hA' hB'
  obtain ⟨s, t, hs, ht, hSq⟩ :=
    hemisphereIdentityComparison_projectedSquare σ p q i J' M CX hJ' W
  obtain ⟨δ, _, ⟨h₁⟩, ⟨h₂⟩, _⟩ := exists_reflectedUnitSquare
    (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
    η θ hη hθ ((strictRestrictionEdge p q i).map CX)
  have hδ : ⟪η⟫ ≫ ⟪δ⟫ = ⟪(strictRestrictionEdge p q i).map CX⟫ ≫ ⟪θ⟫ :=
    (HomotopyCategory.homMk_comp_homMk h₂).trans (HomotopyCategory.homMk_comp_homMk h₁).symm
  obtain ⟨s', t', hs', ht', hsu, htu, hBsq⟩ :=
    B.exists_reflectedComparison η θ ((strictRestrictionEdge p q i).map CX) δ hη hθ hδ s t hs ht hSq
  have hDisc : Arrow.mk ⟪B.discEdge⟫ ≅ Arrow.mk ⟪discreteEdge δ hA' hB'⟫ :=
    discreteArrowIso_of_ambient B.sourceTruncated (OriginalTriangleBoundary.targetTruncated σ υ)
      hA' hB' B.boundary δ s' t' hs' ht' hBsq
  exact ⟨s, t, δ, s', t', hs, ht, hs', ht', hδ, hsu, htu, hBsq, ⟨hDisc⟩⟩

set_option maxHeartbeats 2800000 in
/-- End-to-end Cartesian-source reflected boundary assembly: on `B.comparison = T.edge`
for `(F, Hc, hHc)` with `jointEnd` final, conditional solely on the absolute-equator
lower marked restriction equality, produces both the intrinsic `0`-truncation
reflection realizing `B.boundary` as the `0`-truncation of
`(strictRestrictionEdge p q i).map CX` and the arrow isomorphism in
`Disc(spaces/x)` against every choice of `0`-truncation units `(η, θ)` on the
strict hemisphere source and target. -/
theorem exists_cartesianSource_reflectedBoundary_of_jointFinal
    [Y.KanComplex] [Z.KanComplex]
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ i aσ s)))
    (υ : SphereTruncation (overcategoryVertex eσ) i)
    (F : pullbackRightFunctor f) (Hc : pullbackRightCylinder f F)
    (hHc : ∀ c, IsCartesianEdge (pullbackInterval f).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (hθ : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
      (SSet.yonedaEquiv.symm (originalSphereUnit τ (typedSlicePullback f F)).edge))
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (hJ' : J' ≫ Qσ = CX)
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)))
    (equator : HomotopyCategory.mk dσ ≅ HomotopyCategory.mk (overcategoryVertex υ.evaluation)) :
    let γ := fixedSphereTransportClass σ p q i J' (P := P) M.product M.product_categorical s
    ∃ (T : OriginalCartesianSourceClass f F Hc
        ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))
        ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
        (originalProductCartesianSquare σ P))
      (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
      (_hB : B.comparison = T.edge)
      (_hγ : IsIso γ)
      (T_tgt : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice eσ i)
      (tAbs t : fatHemisphereTargetInSlice eσ i ⟶
        pointRepresentable (overcategoryVertex υ.evaluation)),
      let η := transportMateComponent σ p q i B CX CY J' hJ' sphere (asIso γ)
      (∀ (T' : OriginalCartesianSourceClass f F Hc
          ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))
          ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
          (originalProductCartesianSquare σ P))
        (B' : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)),
        B'.comparison = T'.edge →
        transportMateComponent σ p q i B' CX CY J' hJ' sphere (asIso γ) = η) ∧
      categoricalEquivalences tAbs.left ∧
      nativeJoinedLeg eσ i ≫ tAbs = evaluatedSphereToRepresentable eσ i υ ∧
      categoricalEquivalences t.left ∧
      thinToFatTargetInSlice eσ i ≫ t = (targetRepresentableComparisonData eσ i υ).val ∧
      (projectedPointClass Qσ ((s ≫ fatHemisphereRestrictionInSlice eσ i) ≫ tAbs) =
        projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T_tgt) ≫ tAbs) →
        projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T_tgt) ≫ t) ≫
            ⟪υ.unit.map Qσ⟫ =
          projectedRepresentedClass Qσ M.product ≫
            eqToHom (congrArg HomotopyCategory.mk
              (strictMateComponent_source σ p q (i := i) CX J' hJ').symm) ≫
            η.hom ≫ (mapHomotopyCategory (typedSlicePullback f F)).map sphere.hom ≫
            ⟪originalSphereUnit τ (typedSlicePullback f F)⟫ ≫
            ⟪B.boundary⟫ ∧
        (∃ (s_src : Edge ((Qσ).app _ (overcategoryVertex P.evaluation))
              (strictChartVertex CX (strictHemisphereSource p q i)))
          (t_src : Edge ((Qσ).app _ (overcategoryVertex υ.evaluation))
              (strictChartVertex CX (strictHemisphereTarget p q i)))
          (η₀ : Edge (strictChartVertex CX (strictHemisphereSource p q i))
              ((typedSlicePullback f F).app _ ((sphereSliceProjection g).app _ τ.object)))
          (θ₀ : Edge (strictChartVertex CX (strictHemisphereTarget p q i))
              ((Qσ).app _ υ.object)),
          IsIso ⟪s_src⟫ ∧ IsIso ⟪t_src⟫ ∧
          IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
            (SSet.yonedaEquiv.symm η₀.edge) ∧
          IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
            (SSet.yonedaEquiv.symm θ₀.edge) ∧
          ⟪s_src⟫ ≫ ⟪η₀⟫ = ⟪B.sourceUnit⟫ ∧
          ⟪t_src⟫ ≫ ⟪θ₀⟫ = ⟪υ.unit.map Qσ⟫ ∧
          ⟪η₀⟫ ≫ ⟪B.boundary⟫ = ⟪(strictRestrictionEdge p q i).map CX⟫ ≫ ⟪θ₀⟫) ∧
        ∀ {A' B' : (pointSlice spaces.{u} x) _⦋0⦌}
          (η_u : Edge (strictChartVertex CX (strictHemisphereSource p q i)) A')
          (θ_u : Edge (strictChartVertex CX (strictHemisphereTarget p q i)) B')
          (hη_u : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
            (SSet.yonedaEquiv.symm η_u.edge))
          (hθ_u : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
            (SSet.yonedaEquiv.symm θ_u.edge)),
          let hA' : IsTruncatedObject 0 A' :=
            ((isLocalizationMorphism_iff_isIso_precompose_edge _ η_u).1 hη_u).1
          let hB' : IsTruncatedObject 0 B' :=
            ((isLocalizationMorphism_iff_isIso_precompose_edge _ θ_u).1 hθ_u).1
          ∃ (δ : Edge A' B')
            (s' : Edge ((typedSlicePullback f F).app _ ((sphereSliceProjection g).app _ τ.object)) A')
            (t' : Edge ((Qσ).app _ υ.object) B'),
            IsIso ⟪s'⟫ ∧ IsIso ⟪t'⟫ ∧
            ⟪η_u⟫ ≫ ⟪δ⟫ = ⟪(strictRestrictionEdge p q i).map CX⟫ ≫ ⟪θ_u⟫ ∧
            ⟪B.boundary⟫ ≫ ⟪t'⟫ = ⟪s'⟫ ≫ ⟪δ⟫ ∧
            Nonempty (Arrow.mk ⟪B.discEdge⟫ ≅ Arrow.mk ⟪discreteEdge δ hA' hB'⟫)) := by
  intro γ
  obtain ⟨T, B, hB, hγ, _, _, T_tgt, tAbs, t, hUniq, _, _, _, _, hAbs, htAbs, htCat, htNat, hImp⟩ :=
    exists_cartesianSource_hemisphereIdentityComparison_of_jointFinal σ p q i J' M s hs υ
      F Hc hHc hθ CX CY hJ' sphere equator
  refine ⟨T, B, hB, hγ, T_tgt, tAbs, t, hUniq, hAbs, htAbs, htCat, htNat, ?_⟩
  intro hLower
  obtain ⟨hUnit, _, W, _, _, _, _⟩ := hImp hLower
  refine ⟨hUnit,
    exists_intrinsicStrictTruncationUnits_of_hemisphereIdentityComparison σ p q i J' M B CX hJ' W,
    ?_⟩
  intro A' B' η_u θ_u hη_u hθ_u
  obtain ⟨_, _, δ, s', t', _, _, hs', ht', hδ, _, _, hBsq, hDisc⟩ :=
    exists_reflectedStrictBoundaryComparison_of_hemisphereIdentityComparison σ p q i J' M B CX hJ' W
      η_u θ_u hη_u hθ_u
  exact ⟨δ, s', t', hs', ht', hδ, hBsq, hDisc⟩

end StrictReflection

end

end HigherToposTheory.RelativeHomotopyBoundary
