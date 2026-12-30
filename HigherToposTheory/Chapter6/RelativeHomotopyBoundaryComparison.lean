module

public import HigherToposTheory.Chapter6.RelativeHomotopyOriginalBoundary
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary

/-!
# Comparison through the original boundary units

An isomorphism on unreflected boundary arrows induces one on the
reflected arrows by the supplied localization units in the original slice.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

local notation "⟪" e "⟫" => HomotopyCategory.homMk e

/-- Reading the composite on the identity probe gives a literal triangle
for the two maps of representables. -/
theorem representedEdge_comp {D : SSet.{u}} {a b c : D _⦋0⦌}
    (F : pointRepresentable a ⟶ pointRepresentable b)
    (G : pointRepresentable b ⟶ pointRepresentable c) :
    Nonempty (Edge.CompStruct (representedEdge F) (representedEdge G) (representedEdge (F ≫ G))) := by
  obtain ⟨m, hm, ht⟩ := representedMap_value_triangle G (representedEdge F)
  have h : (SSet.const (overcategoryVertex m) : (Δ[0] : SSet.{u}) ⟶ pointSlice D c) =
      SSet.const (overcategoryVertex (representedEdge (F ≫ G))) := by
    rw [hm, representedEdge_value F, representedEdge_value (F ≫ G)]
    exact Category.assoc _ _ _
  have hv := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hv
  have hh := congrArg (fun v ↦ ((simplicialOvercategoryVertexEquiv (pointClass c)) v).val) hv
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
    simplicialOvercategoryVertexEquiv_overcategoryVertex] at hh
  have he : m = representedEdge (F ≫ G) := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    apply (cancel_epi joinPointIso.hom).1
    exact hh
  rwa [he] at ht

/-- A commuting square of represented boundary maps induces the square
on their actual edges, with the same comparison maps on its sides. -/
theorem representedEdge_square {D : SSet.{u}} {a b a' b' : D _⦋0⦌}
    (F : pointRepresentable a ⟶ pointRepresentable b)
    (F' : pointRepresentable a' ⟶ pointRepresentable b')
    (s : pointRepresentable a ⟶ pointRepresentable a')
    (t : pointRepresentable b ⟶ pointRepresentable b')
    (h : F ≫ t = s ≫ F') :
    ⟪representedEdge F⟫ ≫ ⟪representedEdge t⟫ =
      ⟪representedEdge s⟫ ≫ ⟪representedEdge F'⟫ := by
  rw [HomotopyCategory.homMk_comp_homMk (representedEdge_comp F t).some,
    HomotopyCategory.homMk_comp_homMk (representedEdge_comp s F').some, h]

section NativePoint

variable {D : SSet.{u}} [D.Quasicategory] {x y : D _⦋0⦌} (e : Edge x y) (i : ℕ)

/-- The source family comparison used to evaluate the original boundary. -/
def nativeBoundarySourceComparison (τ : SphereTruncation y (i + 1))
    (P : BoundarySourceProduct e τ) :
    pointRepresentable (overcategoryVertex P.evaluation) ⟶
      Over.mk (hemisphereSourceEvaluation e i ≫ (nativeBaseIso e).inv) :=
  (sourceRepresentableComparisonData e i τ P).val

private def targetPointFamily {a : (boundarySlice e) _⦋0⦌} :
    pointRepresentable a ⟶ targetOver e i :=
  Over.homMk ((pointRepresentable a).hom ≫ (nativeBaseIso e).hom ≫ hemisphereTargetPoint e i) (by
    change (_ ≫ (nativeBaseIso e).hom ≫ hemisphereTargetPoint e i) ≫
      (hemisphereTargetEvaluation e i ≫ (nativeBaseIso e).inv) = _
    simp only [Category.assoc]
    rw [← Category.assoc (hemisphereTargetPoint e i), hemisphereTargetPoint_evaluation,
      Category.id_comp, Iso.hom_inv_id, Category.comp_id])

/-- The represented constant upper hemisphere and equator, read at a
vertex of the original boundary slice. -/
def nativeBoundaryTargetPoint (υ : SphereTruncation (overcategoryVertex e) i)
    (a : (boundarySlice e) _⦋0⦌) : Edge a (overcategoryVertex υ.evaluation) :=
  representedEdge (targetPointFamily e i ≫ (targetRepresentableComparisonData e i υ).val)

/-- A source edge realizing the constant lower lift is sent to the
specified constant upper hemisphere and equator by the actual boundary. -/
theorem nativeBoundary_point_triangle (τ : SphereTruncation y (i + 1))
    (P : BoundarySourceProduct e τ) (υ : SphereTruncation (overcategoryVertex e) i)
    {a : (boundarySlice e) _⦋0⦌}
    (s : pointRepresentable a ⟶ pointRepresentable (overcategoryVertex P.evaluation))
    (hs : (s ≫ nativeBoundarySourceComparison e i τ P).left =
      (pointRepresentable a).hom ≫ (nativeBaseIso e).hom ≫ hemisphereSourcePoint e i) :
    Nonempty (Edge.CompStruct (representedEdge s) (nativeBoundaryEdge e i τ P υ)
      (nativeBoundaryTargetPoint e i υ a)) := by
  let m := nativeBoundaryRepresentableMap e i τ P υ
  let r : sourceOver e i ⟶ targetOver e i := Over.homMk (hemisphereRestriction e i) (by
    change _ ≫ (hemisphereTargetEvaluation e i ≫ (nativeBaseIso e).inv) =
      hemisphereSourceEvaluation e i ≫ (nativeBaseIso e).inv
    rw [← Category.assoc, hemisphereRestriction_evaluation])
  have h : s ≫ m = targetPointFamily e i ≫ (targetRepresentableComparisonData e i υ).val := by
    apply Over.OverMorphism.ext
    rw [show s ≫ m = (s ≫ nativeBoundarySourceComparison e i τ P) ≫
      r ≫ (targetRepresentableComparisonData e i υ).val by
        unfold m nativeBoundaryRepresentableMap nativeBoundarySourceComparison
        exact (Category.assoc _ _ _).symm]
    simp only [Over.comp_left, Over.homMk_left, targetPointFamily, r]
    rw [Over.comp_left] at hs
    rw [hs]
    simp only [Category.assoc, reassoc_of% hemisphereRestriction_point e i]
  simpa only [nativeBoundaryEdge, nativeBoundaryTargetPoint, ← h] using representedEdge_comp s m

end NativePoint

private theorem reflection_square_natural {D : SSet.{u}} [D.Quasicategory]
    (L : ObjectProperty D.HomotopyCategory) {a b a' b' c d c' d' : D _⦋0⦌}
    (η : Edge a a') (θ : Edge b b') (η' : Edge c c') (θ' : Edge d d')
    (k : Edge a b) (k' : Edge c d) (δ : Edge a' b') (δ' : Edge c' d')
    (s : Edge a c) (t : Edge b d) (s' : Edge a' c') (t' : Edge b' d')
    (hη : IsLocalizationMorphism L (SSet.yonedaEquiv.symm η.edge))
    (hd' : L (HomotopyCategory.mk d'))
    (hδ : ⟪η⟫ ≫ ⟪δ⟫ = ⟪k⟫ ≫ ⟪θ⟫)
    (hδ' : ⟪η'⟫ ≫ ⟪δ'⟫ = ⟪k'⟫ ≫ ⟪θ'⟫)
    (hs : ⟪η⟫ ≫ ⟪s'⟫ = ⟪s⟫ ≫ ⟪η'⟫)
    (ht : ⟪θ⟫ ≫ ⟪t'⟫ = ⟪t⟫ ≫ ⟪θ'⟫)
    (h : ⟪k⟫ ≫ ⟪t⟫ = ⟪s⟫ ≫ ⟪k'⟫) :
    ⟪δ⟫ ≫ ⟪t'⟫ = ⟪s'⟫ ≫ ⟪δ'⟫ := by
  apply (bijective_precompose_localizationUnit L η hη hd').1
  dsimp only
  rw [← Category.assoc, hδ, Category.assoc, ht, ← Category.assoc, h,
    Category.assoc, ← hδ', ← Category.assoc, ← hs, Category.assoc]

section

variable {C : SSet.{u}} [C.Quasicategory]
  {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  {σ : Edge.CompStruct f g h} {i : ℕ}
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
  {F : pointSlice C y ⟶ pointSlice C x}

attribute [local instance] quasicategory_simplicialOvercategory

/-- The constant point in the original source slice, retaining the
original target evaluation. -/
def triangleBoundaryTargetPoint
    (a : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌) :
    Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) a)
      ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex υ.evaluation)) :=
  (nativeBoundaryTargetPoint (triangleEdgeInSlice σ) i υ a).map (triangleBoundaryProjection σ)

/-- The constant-family triangle survives projection to the actual
original source slice. -/
theorem triangleBoundary_point_triangle
    {a : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌}
    (s : pointRepresentable a ⟶ pointRepresentable (overcategoryVertex P.evaluation))
    (hs : (s ≫ nativeBoundarySourceComparison (triangleEdgeInSlice σ) i τ P).left =
      (pointRepresentable a).hom ≫ (nativeBaseIso (triangleEdgeInSlice σ)).hom ≫
        hemisphereSourcePoint (triangleEdgeInSlice σ) i) :
    Nonempty (Edge.CompStruct ((representedEdge s).map (triangleBoundaryProjection σ))
      (triangleBoundaryEdge σ i τ P υ) (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a)) :=
  ⟨(nativeBoundary_point_triangle (triangleEdgeInSlice σ) i τ P υ s hs).some.map
    (triangleBoundaryProjection σ)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Read the boundary comparison in the original source slice from a
commuting comparison on the represented families in the iterated slice. -/
theorem triangleBoundaryEdge_compare_represented
    {a b : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌}
    (r : pointRepresentable a ⟶ pointRepresentable b)
    (s : pointRepresentable (overcategoryVertex P.evaluation) ⟶ pointRepresentable a)
    (t : pointRepresentable (overcategoryVertex υ.evaluation) ⟶ pointRepresentable b)
    (h : nativeBoundaryRepresentableMap (triangleEdgeInSlice σ) i τ P υ ≫ t = s ≫ r) :
    ⟪triangleBoundaryEdge σ i τ P υ⟫ ≫
      ⟪(representedEdge t).map (triangleBoundaryProjection σ)⟫ =
    ⟪(representedEdge s).map (triangleBoundaryProjection σ)⟫ ≫
      ⟪(representedEdge r).map (triangleBoundaryProjection σ)⟫ := by
  let Q := mapHomotopyCategory (triangleBoundaryProjection σ)
  have w := congrArg Q.map (representedEdge_square _ r s t h)
  simpa only [Q, Functor.map_comp, mapHomotopyCategory_map_homMk, triangleBoundaryEdge,
    nativeBoundaryEdge] using w

/-- The original reflected edge is related to the original restriction
by the literal source and target units. -/
theorem OriginalTriangleBoundary.homMk_unitSquare (B : OriginalTriangleBoundary σ τ P υ F) :
    ⟪B.sourceUnit⟫ ≫ ⟪B.boundary⟫ =
      ⟪triangleBoundaryEdge σ i τ P υ⟫ ≫ ⟪υ.unit.map (triangleBoundaryProjection σ)⟫ :=
  (HomotopyCategory.homMk_comp_homMk B.sourceTriangle).trans
    (HomotopyCategory.homMk_comp_homMk B.targetTriangle).symm

/-- An isomorphism of the unreflected arrows induces a comparison through
both supplied units and hence through the actual original boundary edge.
The comparison squares for the units come from their universal property. -/
theorem OriginalTriangleBoundary.exists_reflectedComparison
    (B : OriginalTriangleBoundary σ τ P υ F) {a b a' b' : (pointSlice C x) _⦋0⦌}
    (η : Edge a a') (θ : Edge b b') (r : Edge a b) (δ : Edge a' b')
    (hη : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice C x))
      (SSet.yonedaEquiv.symm η.edge))
    (hθ : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice C x))
      (SSet.yonedaEquiv.symm θ.edge))
    (hδ : ⟪η⟫ ≫ ⟪δ⟫ = ⟪r⟫ ≫ ⟪θ⟫)
    (s : Edge _ a) (t : Edge _ b) (hs : IsIso ⟪s⟫) (ht : IsIso ⟪t⟫)
    (hr : ⟪triangleBoundaryEdge σ i τ P υ⟫ ≫ ⟪t⟫ = ⟪s⟫ ≫ ⟪r⟫) :
    ∃ (s' : Edge _ a') (t' : Edge _ b'),
      IsIso ⟪s'⟫ ∧ IsIso ⟪t'⟫ ∧
      ⟪B.sourceUnit⟫ ≫ ⟪s'⟫ = ⟪s⟫ ≫ ⟪η⟫ ∧
      ⟪υ.unit.map (triangleBoundaryProjection σ)⟫ ≫ ⟪t'⟫ = ⟪t⟫ ≫ ⟪θ⟫ ∧
      ⟪B.boundary⟫ ≫ ⟪t'⟫ = ⟪s'⟫ ≫ ⟪δ⟫ := by
  let L := truncatedObjectProperty 0 (pointSlice C x)
  let υ₀ := υ.unit.map (triangleBoundaryProjection σ)
  have hυ₀ := OriginalTriangleBoundary.targetIsLocalization σ υ
  obtain ⟨s', _, s₂, s₁, _⟩ := exists_reflectedUnitSquare L B.sourceUnit η B.sourceIsLocalization hη s
  obtain ⟨t', _, t₂, t₁, _⟩ := exists_reflectedUnitSquare L υ₀ θ hυ₀ hθ t
  have hs' := (HomotopyCategory.homMk_comp_homMk s₁.some).trans
    (HomotopyCategory.homMk_comp_homMk s₂.some).symm
  have ht' := (HomotopyCategory.homMk_comp_homMk t₁.some).trans
    (HomotopyCategory.homMk_comp_homMk t₂.some).symm
  have hb' := (isLocalizationMorphism_iff_isIso_precompose_edge L θ).1 hθ |>.1
  exact ⟨s', t', isIso_reflectedUnitSquare L _ _ _ _ B.sourceIsLocalization hη hs hs',
    isIso_reflectedUnitSquare L _ _ _ _ hυ₀ hθ ht ht', hs', ht',
    reflection_square_natural L B.sourceUnit υ₀ η θ _ r B.boundary δ s t s' t'
      B.sourceIsLocalization hb' B.homMk_unitSquare hδ hs' ht' hr⟩

end

end

end HigherToposTheory.RelativeHomotopyBoundary
