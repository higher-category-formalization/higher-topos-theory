module

public import HigherToposTheory.Chapter1.EnrichedFinality
public import HigherToposTheory.Chapter2.HFinalContractibility
public import HigherToposTheory.Chapter2.LowKanTruncation
public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter6.CechShiftedSquares

/-!
# Localization-morphism corollary of Čech truncation (HTT Proposition 6.2.3.4)

[HTT Proposition 6.2.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=604)
(April 9, 2017, printed p. 586) exhibits the induced map `p₀ : V → X` from the colimit of a Čech
nerve `U•` of `p : U₀ → X` as a `(-1)`-truncation of `p` in `C_{/X}`: `p₀` is `(-1)`-truncated in
`C_{/X}`, and for every `(-1)`-truncated object `q` of `C_{/X}` precomposition with the canonical
edge `η : p → p₀` of `C_{/X}` is an equivalence of mapping spaces `Map_{C/X}(p₀, q) → Map_{C/X}(p, q)`.

`CechTruncation.isTruncation_of_isCechNerveOf` (`Chapter6/CechShiftedSquares`) establishes that
`apex Φ` is `(-1)`-truncated and that `Nonempty (SSet.Edge (apex Φ) q) ↔ Nonempty (SSet.Edge (base Φ (degreeVertex 0)) q)`
for every `(-1)`-truncated object `q` of `C_{/X}`. This module upgrades that nonemptiness
equivalence to the actual Book localization-morphism predicate `IsLocalizationMorphism`
([HTT Definition 5.2.7.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=385)) on the literal
Čech edge `CechTruncation.baseToApexEdge Φ (degreeVertex 0)` in `C_{/X}`:

1. `isInitialLocalizedObj` shows that every localization functor preserves initial objects (dual to
   `isTerminalLocalizedObj`).
2. `isIso_of_isHomotopyTruncated_neg_one_of_nonempty_iff` shows that any morphism in
   `SimplicialGeometricHomotopyCategory` between two `(-1)`-truncated Kan complexes with matching
   vertex nonemptiness is an isomorphism: when both are empty both become initial, and when both are
   inhabited both become terminal (`isHomotopyTruncated_neg_one_iff`,
   `nonempty_isTerminal_toSimplicialGeometricHomotopyCategory_obj_iff`).
3. `isIso_homotopyHomPrecompose_of_isTruncatedObject_neg_one` transports this along
   `EnrichedHomotopyAdjunction.rightMappingSpaceHomotopyIso` to `homotopyHomPrecompose`.
4. `CechTruncation.baseToApexEdge` names the literal edge
   `(simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 Δ[0]) ≫ overDiagram Φ`
   already underlying `CechTruncation.nonempty_edge_base_apex`, and
   `CechTruncation.isLocalizationMorphism_baseToApexEdge_of_isCechNerveOf` concludes
   `IsLocalizationMorphism (truncatedObjectProperty (-1) _) (baseToApexMap Φ (degreeVertex 0))` via
   `LocalizationUnitCriterion.isLocalizationMorphism_iff_isIso_precompose_edge`.

The exact Čech edge formula and two-branch geometric-homotopy inversion architecture follow the
recipe posted by Yonoha in
[Hub #3087#issuecomment-7941308874](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3087#issuecomment-7941308874).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u v₁ v₂ w₁ w₂

namespace HigherToposTheory

noncomputable section

/-- Every localization functor sends an initial object to an initial object.
Dual to `isTerminalLocalizedObj`. -/
def isInitialLocalizedObj {C : Type v₁} {D₁ : Type v₂} [Category.{w₁} C] [Category.{w₂} D₁]
    (L : C ⥤ D₁) (W : MorphismProperty C) [L.IsLocalization W]
    {I : C} (hI : IsInitial I) : IsInitial (L.obj I) := by
  let K : D₁ ⥤ D₁ := (Functor.const D₁).obj (L.obj I)
  let τ : L ⋙ K ⟶ L :=
    { app X := L.map (hI.to X)
      naturality X Y f := by
        change 𝟙 _ ≫ L.map (hI.to Y) = L.map (hI.to X) ≫ L.map f
        rw [Category.id_comp, ← L.map_comp]
        exact congrArg L.map (hI.hom_ext _ _) }
  let t : K ⟶ 𝟭 D₁ := Localization.liftNatTrans L W (L ⋙ K) L K (𝟭 D₁) τ
  have ht : t.app (L.obj I) = 𝟙 _ := by
    simp only [t, Localization.liftNatTrans_app]
    change 𝟙 _ ≫ L.map (hI.to I) ≫ 𝟙 _ = 𝟙 _
    rw [Category.id_comp, Category.comp_id, hI.hom_ext (hI.to I) (𝟙 I), L.map_id]
  refine IsInitial.ofUniqueHom (fun d ↦ t.app d) (fun d f ↦ ?_)
  have h := t.naturality f
  change 𝟙 _ ≫ t.app d = t.app (L.obj I) ≫ f at h
  rw [ht, Category.id_comp, Category.id_comp] at h
  exact h.symm

/-- A simplicial set with no vertices is initial in `SimplicialGeometricHomotopyCategory`. -/
def isInitial_toSimplicialGeometricHomotopyCategory_of_not_nonempty {A : SSet.{u}}
    (hA : ¬ Nonempty (A _⦋0⦌)) :
    IsInitial (toSimplicialGeometricHomotopyCategory.obj A) :=
  isInitialLocalizedObj toSimplicialGeometricHomotopyCategory simplicialGeometricWeakEquivalences
    (SSet.isInitialOfNotNonempty hA)

/-- An inhabited `(-1)`-truncated Kan complex is terminal in
`SimplicialGeometricHomotopyCategory`. -/
theorem nonempty_isTerminal_toSimplicialGeometricHomotopyCategory_of_isHomotopyTruncated_neg_one
    {A : SSet.{u}} [A.KanComplex] (hA : IsHomotopyTruncated (-1) A) (hne : Nonempty (A _⦋0⦌)) :
    Nonempty (IsTerminal (toSimplicialGeometricHomotopyCategory.obj A)) := by
  rw [nonempty_isTerminal_toSimplicialGeometricHomotopyCategory_obj_iff,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  rw [isIso_toKanHomotopyCategory_map_iff_of_kan]
  rcases isHomotopyTruncated_neg_one_iff.1 hA with hInit | hInv
  · exact (not_isEmpty_iff.2 hne (nonempty_isInitial_iff_isEmpty.1 hInit)).elim
  · exact hInv

/-- Any morphism in `SimplicialGeometricHomotopyCategory` between two `(-1)`-truncated Kan
complexes with matching vertex nonemptiness is an isomorphism. -/
theorem isIso_of_isHomotopyTruncated_neg_one_of_nonempty_iff {A B : SSet.{u}}
    [A.KanComplex] [B.KanComplex]
    (hA : IsHomotopyTruncated (-1) A) (hB : IsHomotopyTruncated (-1) B)
    (hiff : Nonempty (A _⦋0⦌) ↔ Nonempty (B _⦋0⦌))
    (φ : toSimplicialGeometricHomotopyCategory.obj A ⟶
      toSimplicialGeometricHomotopyCategory.obj B) : IsIso φ := by
  by_cases hne : Nonempty (A _⦋0⦌)
  · obtain ⟨tA⟩ :=
      nonempty_isTerminal_toSimplicialGeometricHomotopyCategory_of_isHomotopyTruncated_neg_one hA hne
    obtain ⟨tB⟩ :=
      nonempty_isTerminal_toSimplicialGeometricHomotopyCategory_of_isHomotopyTruncated_neg_one hB
        (hiff.1 hne)
    exact isIso_of_isTerminal tA tB φ
  · have iA := isInitial_toSimplicialGeometricHomotopyCategory_of_not_nonempty hne
    have iB := isInitial_toSimplicialGeometricHomotopyCategory_of_not_nonempty
      (fun hb ↦ hne (hiff.2 hb))
    exact isIso_of_isInitial iA iB φ

/-- Precomposition with an edge `e : a → b` in a quasicategory into a `(-1)`-truncated object `q`
is an isomorphism in `SimplicialGeometricHomotopyCategory` as soon as `b` maps to `q` iff `a`
does. -/
theorem isIso_homotopyHomPrecompose_of_isTruncatedObject_neg_one {D : SSet.{u}} [D.Quasicategory]
    {a b q : D _⦋0⦌} (e : SSet.Edge a b) (hq : IsTruncatedObject (-1) q)
    (hiff : Nonempty (SSet.Edge b q) ↔ Nonempty (SSet.Edge a q)) :
    IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
      (SimplicialMap.homotopyEnrichmentVertex D q)) := by
  have : (rightMappingSpace b q).KanComplex := rightMappingSpace_kanComplex b q
  have : (rightMappingSpace a q).KanComplex := rightMappingSpace_kanComplex a q
  let eB := toSimplicialGeometricHomotopyCategory.mapIso (rightMappingSpaceIso b q) ≪≫
    rightMappingSpaceHomotopyIso b q
  let eA := toSimplicialGeometricHomotopyCategory.mapIso (rightMappingSpaceIso a q) ≪≫
    rightMappingSpaceHomotopyIso a q
  let φ : toSimplicialGeometricHomotopyCategory.obj (rightMappingSpace b q) ⟶
      toSimplicialGeometricHomotopyCategory.obj (rightMappingSpace a q) :=
    eB.hom ≫ homotopyHomPrecompose (homotopyEnrichmentEdge e)
      (SimplicialMap.homotopyEnrichmentVertex D q) ≫ eA.inv
  have hne : Nonempty ((rightMappingSpace b q) _⦋0⦌) ↔
      Nonempty ((rightMappingSpace a q) _⦋0⦌) := by
    rw [nonempty_rightMappingSpace_iff_nonempty_edge,
      nonempty_rightMappingSpace_iff_nonempty_edge]
    exact hiff
  have hφ : IsIso φ :=
    isIso_of_isHomotopyTruncated_neg_one_of_nonempty_iff (hq b) (hq a) hne φ
  have hmid : IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
      (SimplicialMap.homotopyEnrichmentVertex D q) ≫ eA.inv) :=
    IsIso.of_isIso_comp_left eB.hom _
  exact IsIso.of_isIso_comp_right _ eA.inv

namespace CechTruncation

variable {K C : SSet.{u}}

private theorem δ_zero_comp_simplicialJoinStdIso_inv :
    stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr,
    CosimplicialObject.δ]
  congr 1; ext i : 3; fin_cases i; rfl

private theorem δ_one_comp_simplicialJoinStdIso_inv :
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl,
    CosimplicialObject.δ]
  congr 1; ext i : 3; fin_cases i; rfl

/-- The literal `1`-simplex `Δ[1] ⟶ C_{/X}` from `base Φ k` to `apex Φ` extracted from
`overDiagram Φ`. -/
@[expose]
def baseToApexMap
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C)
    (k : K _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C) :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map
      ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    overDiagram Φ

private theorem δ_yonedaEquiv {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) :
    X.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (stdSimplex.δ i ≫ f) := by
  have hnat := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op)
    (ULift.up (𝟙 ⦋1⦌) : (Δ[1] : SSet.{u}) _⦋1⦌)
  refine hnat.symm.trans ?_
  change f.app (op ⦋0⦌) (ULift.up (SimplexCategory.δ i ≫ 𝟙 ⦋1⦌)) =
    f.app (op ⦋0⦌) (ULift.up (𝟙 ⦋0⦌ ≫ SimplexCategory.δ i))
  rw [Category.comp_id, Category.id_comp]

/-- The literal edge in `C_{/X}` from `base Φ k` to `apex Φ` underlying
`CechTruncation.nonempty_edge_base_apex`. -/
@[expose]
def baseToApexEdge
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C)
    (k : K _⦋0⦌) : SSet.Edge (base Φ k) (apex Φ) :=
  SSet.Edge.mk (SSet.yonedaEquiv (baseToApexMap Φ k))
    (by
      rw [δ_yonedaEquiv, baseToApexMap, ← Category.assoc, δ_one_comp_simplicialJoinStdIso_inv,
        ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      change SSet.yonedaEquiv (SSet.const k ≫ simplicialJoinInl K Δ[0] ≫ overDiagram Φ) =
        base Φ k
      rw [SSet.const_comp, SSet.yonedaEquiv_const])
    (by
      rw [δ_yonedaEquiv, baseToApexMap, ← Category.assoc, δ_zero_comp_simplicialJoinStdIso_inv,
        ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp])

/-- The `1`-simplex underlying `baseToApexEdge Φ k` is literally `baseToApexMap Φ k`. -/
@[simp]
theorem yonedaEquiv_symm_baseToApexEdge
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C)
    (k : K _⦋0⦌) :
    SSet.yonedaEquiv.symm (baseToApexEdge Φ k).edge = baseToApexMap Φ k :=
  Equiv.symm_apply_apply SSet.yonedaEquiv (baseToApexMap Φ k)

/-- **HTT Proposition 6.2.3.4(2), mapping-space equivalence.** For any diagram
`Φ : (N(Δ)ᵒᵖ ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` in a quasicategory whose inner cone is a colimit diagram, and any
`(-1)`-truncated object `q` of `C_{/X}`, precomposition with the literal Čech edge
`baseToApexEdge Φ (degreeVertex 0) : base Φ [0] → apex Φ` is an isomorphism in
`SimplicialGeometricHomotopyCategory`. -/
theorem isIso_homotopyHomPrecompose_baseToApexEdge [C.Quasicategory]
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ))
    {q : (simplicialOvercategory (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (hq : IsTruncatedObject (-1) q) :
    IsIso (homotopyHomPrecompose
      (homotopyEnrichmentEdge (baseToApexEdge Φ (degreeVertex 0)))
      (SimplicialMap.homotopyEnrichmentVertex _ q)) := by
  have := quasicategory_simplicialOvercategory (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)
  exact isIso_homotopyHomPrecompose_of_isTruncatedObject_neg_one
    (baseToApexEdge Φ (degreeVertex 0)) hq (nonempty_edge_apex_iff hΦ hq)

/-- Monomorphism form of `isIso_homotopyHomPrecompose_baseToApexEdge`. -/
theorem isIso_homotopyHomPrecompose_baseToApexEdge_overcategoryVertex [C.Quasicategory]
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ))
    {e : C _⦋0⦌} {q : SSet.Edge e (target Φ)} (hq : IsMonomorphism q) :
    IsIso (homotopyHomPrecompose
      (homotopyEnrichmentEdge (baseToApexEdge Φ (degreeVertex 0)))
      (SimplicialMap.homotopyEnrichmentVertex _ (overcategoryVertex q))) :=
  isIso_homotopyHomPrecompose_baseToApexEdge hΦ
    ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) q).1 hq)

/-- **HTT Proposition 6.2.3.4, localization-morphism corollary.** Under the hypotheses of
`CechTruncation.isTruncation_of_isCechNerveOf`, the literal Čech edge
`baseToApexEdge Φ (degreeVertex 0) : p → p₀` in `C_{/X}` is a localization morphism for the
full subcategory of `(-1)`-truncated objects of `C_{/X}` (`HTT Definition 5.2.7.6`). -/
theorem isLocalizationMorphism_baseToApexEdge_of_isCechNerveOf [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {W : AugmentedSimplicialObjectIn C} {c d : C _⦋0⦌} {p : SSet.Edge c d} (hW : IsCechNerveOf W p)
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ))
    (hout : simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ =
      augmentedSimplicialObjectConeEquiv C W) :
    IsLocalizationMorphism
      (truncatedObjectProperty (-1)
        (simplicialOvercategory (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)))
      (SSet.yonedaEquiv.symm (baseToApexEdge Φ (degreeVertex 0)).edge) := by
  have := quasicategory_simplicialOvercategory (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)
  obtain ⟨htr, hiff⟩ := isTruncation_of_isCechNerveOf hU hColim hW hΦ hout
  rw [isLocalizationMorphism_iff_isIso_precompose_edge]
  refine ⟨htr, fun q hq ↦ ?_⟩
  exact isIso_homotopyHomPrecompose_of_isTruncatedObject_neg_one
    (baseToApexEdge Φ (degreeVertex 0)) hq (hiff hq)

/-- Equivalent form of `isLocalizationMorphism_baseToApexEdge_of_isCechNerveOf` stated directly on
the raw `1`-simplex `baseToApexMap Φ (degreeVertex 0)`. -/
theorem isLocalizationMorphism_baseToApexMap_of_isCechNerveOf [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {W : AugmentedSimplicialObjectIn C} {c d : C _⦋0⦌} {p : SSet.Edge c d} (hW : IsCechNerveOf W p)
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ))
    (hout : simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ =
      augmentedSimplicialObjectConeEquiv C W) :
    IsLocalizationMorphism
      (truncatedObjectProperty (-1)
        (simplicialOvercategory (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)))
      (baseToApexMap Φ (degreeVertex 0)) := by
  rw [← yonedaEquiv_symm_baseToApexEdge]
  exact isLocalizationMorphism_baseToApexEdge_of_isCechNerveOf hU hColim hW hΦ hout

end CechTruncation

end

end HigherToposTheory
