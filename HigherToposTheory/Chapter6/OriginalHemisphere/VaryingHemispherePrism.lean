module

import all HigherToposTheory.Chapter6.OriginalHemisphere.VaryingHemisphereProbeBase
import all HigherToposTheory.Chapter6.OriginalHemisphere.RepresentedBoundaryPrism
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-! The native comparison extends over varying probes in the literal
iterated slice. The represented comparison uses the entire prism. -/

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

set_option backward.isDefEq.respectTransparency false

private abbrev ProbeInterval := SSet.coherentIso.{u}

namespace HemisphereProbeTransport

variable {C : SSet.{u}} {x y : C _⦋0⦌} {e : Edge x y} {i : ℕ}
  (R : HemisphereProbeTransport e i)

/-- Regard the whole fat source as a family over the thin base using the
chosen retraction. -/
abbrev sourceOverBase : Over (boundarySlice e) :=
  Over.mk (fatHemisphereSourceEvaluation e i ≫ R.base)

/-- Include all probes that already lie over the embedded thin base. -/
def includeSource : fatHemisphereSourceInSlice e i ⟶ R.sourceOverBase :=
  let p := fatHemisphereSourceEvaluation e i
  let j := fatBoundaryBaseMap e
  Over.homMk (pullback.fst p j) (by
    change pullback.fst p j ≫ p ≫ R.base = pullback.snd p j
    rw [← Category.assoc, pullback.condition, Category.assoc, R.base_retract, Category.comp_id])

theorem includeSource_retract : R.includeSource ≫ R.source = 𝟙 _ := by
  let p := fatHemisphereSourceEvaluation e i
  let j := fatBoundaryBaseMap e
  let : Mono j := fatBoundaryBaseMap_mono e
  let : Mono (pullback.fst p j) := inferInstance
  apply Over.OverMorphism.ext
  apply (cancel_mono (pullback.fst p j)).1
  simp only [Over.comp_left, Over.id_left, includeSource, Over.homMk_left]
  have h₁ : endInclusion _ SSet.coherentIso.x₁ ≫ R.sourcePrism =
      R.source.left ≫ pullback.fst p j := R.source_one
  rw [Category.assoc, ← h₁, Category.id_comp]
  calc
    _ = endInclusion (pullback p j) SSet.coherentIso.x₁ ≫
        (pullback.fst p j ▷ ProbeInterval) ≫ R.sourcePrism := by
      exact (congrArg (· ≫ R.sourcePrism)
        (endInclusion_natural (pullback.fst p j) SSet.coherentIso.x₁)).symm.trans
          (Category.assoc _ _ _)
    _ = _ := by rw [R.source_relative, lift_fst_assoc, Category.id_comp]

variable [C.Quasicategory]

theorem includeSource_categorical : categoricalEquivalences R.includeSource.left :=
  categoricalEquivalences_pullback_fst (fatHemisphereSourceEvaluation e i) (fatBoundaryBaseMap e)
    (fatHemisphereSourceEvaluation_rightFibrations e i) (fatBoundaryBaseMap_categorical e)

end HemisphereProbeTransport

set_option maxHeartbeats 1000000 in
/-- One comparison on the whole family of probes over the literal boundary
slice. It restricts to the fixed native prism on the thin locus, while its
terminal end is the transported family followed by the literal restriction
and the same target comparison. -/
theorem exists_nativeBoundaryVaryingPrism
    {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : Edge x y) (i : ℕ) (τ : SphereTruncation y (i + 1)) (P : BoundarySourceProduct e τ)
    (υ : SphereTruncation (overcategoryVertex e) i) (R : HemisphereProbeTransport e i) :
    ∃ (s : pointRepresentable (overcategoryVertex P.evaluation) ⟶ fatHemisphereSourceInSlice e i)
      (t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
      (k : targetOver e i ⟶ nativeTargetCones e i)
      (a : nativeTargetCones e i ⟶ nativeTargetCones e i)
      (G : (fatHemisphereTargetInSlice e i).left ⊗ ProbeInterval ⟶ _)
      (H : R.sourceOverBase.left ⊗ ProbeInterval ⟶ _),
      s = (sourceRepresentableComparisonData e i τ P).val ≫ thinToFatSourceInSlice e i ∧
      categoricalEquivalences s.left ∧ categoricalEquivalences t.left ∧ categoricalEquivalences a.left ∧
      nativeBoundaryRepresentableMap e i τ P υ = s ≫ fatHemisphereRestrictionInSlice e i ≫ t ∧
      nativeTargetIncl e i ≫ k = 𝟙 _ ∧
      ((nativeTargetIncl e i ≫ thinToFatTargetInSlice e i).left ▷ ProbeInterval) ≫ G =
        fst _ _ ≫ (a ≫ evaluatedSphereToRepresentable e i υ).left ∧
      (R.includeSource.left ▷ ProbeInterval) ≫ H = ((fatHemisphereRestrictionInSlice e i).left ▷ ProbeInterval) ≫ G ∧
      endInclusion _ SSet.coherentIso.x₁ ≫ H = (R.source ≫ fatHemisphereRestrictionInSlice e i ≫ t).left ∧
      ((s ≫ R.includeSource).left ▷ ProbeInterval) ≫ H ≫
        (pointRepresentable (overcategoryVertex υ.evaluation)).hom =
          fst _ _ ≫ (pointRepresentable (overcategoryVertex P.evaluation)).hom ∧
      endInclusion _ SSet.coherentIso.x₀ ≫ (((s ≫ R.includeSource).left ▷ ProbeInterval) ≫ H) =
        ((sourceRepresentableComparisonData e i τ P).val ≫ nativeHemisphereRestriction e i ≫
          k ≫ a ≫ evaluatedSphereToRepresentable e i υ).left ∧
      endInclusion _ SSet.coherentIso.x₁ ≫ (((s ≫ R.includeSource).left ▷ ProbeInterval) ≫ H) =
        (nativeBoundaryRepresentableMap e i τ P υ).left ∧
      H ≫ (pointRepresentable (overcategoryVertex υ.evaluation)).hom = fst _ _ ≫ R.sourceOverBase.hom := by
  let n := (sourceRepresentableComparisonData e i τ P).val
  let s := n ≫ thinToFatSourceInSlice e i
  let r := fatHemisphereRestrictionInSlice e i
  let W := pointRepresentable (overcategoryVertex υ.evaluation)
  let j := R.includeSource
  obtain ⟨t, k, a, G, htEq, haEq, ht, hk, hG₀, hG₁, hrel, hGb⟩ :=
    exists_nativeFatTargetComparisonPrism e i υ
  have hsr : s ≫ r = (n ≫ nativeHemisphereRestriction e i) ≫ thinToFatTargetInSlice e i := by
    simp only [s, r, Category.assoc, ← hemisphereRestriction_thinToFatInSlice]
  have hfact : nativeBoundaryRepresentableMap e i τ P υ = s ≫ r ≫ t := by
    change n ≫ nativeHemisphereRestriction e i ≫ (targetRepresentableComparisonData e i υ).val = _
    rw [← Category.assoc s r t, hsr, Category.assoc, ht, Category.assoc]
  let : Mono (fatBoundaryBaseMap e) := fatBoundaryBaseMap_mono e
  let : Mono j.left := by
    simp only [j, HemisphereProbeTransport.includeSource, Over.homMk_left]
    infer_instance
  have hp : categoricalFibrations W.hom :=
    (categoricalFibrations_iff_quasicategoryIsofibrations _).2
      (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection _))
  obtain ⟨H, hH₁, hHj, hHb⟩ := extendComparisonFromTerminal j R.includeSource_categorical hp
    (R.source ≫ r ≫ t) ((r.left ▷ ProbeInterval) ≫ G)
    (by
      rw [← Category.assoc, endInclusion_natural, Category.assoc, hG₁,
        ← Category.assoc j R.source, R.includeSource_retract, Category.id_comp]
      rfl)
    (by rw [Category.assoc, hGb, whiskerRight_fst_assoc, CategoryTheory.Over.w])
  have hHF : ((s ≫ j).left ▷ ProbeInterval) ≫ H = ((s ≫ r).left ▷ ProbeInterval) ≫ G := by
    rw [Over.comp_left, comp_whiskerRight_assoc, hHj, ← comp_whiskerRight_assoc, ← Over.comp_left]
  refine ⟨s, t, k, a, G, H, rfl, categoricalEquivalences.comp_mem _ _
    (sourceRepresentableComparisonData e i τ P).property (thinToFatSourceInSlice_categorical e i),
    htEq, haEq, hfact, hk, hrel, hHj, hH₁, ?_, ?_, ?_, hHb⟩
  · rw [hHb, whiskerRight_fst_assoc, CategoryTheory.Over.w]
  · rw [hHF, ← Category.assoc, endInclusion_natural, Category.assoc, hsr, Over.comp_left,
      Category.assoc, hG₀]
    simp only [Over.comp_left, Category.assoc]
    rfl
  · rw [hHF, ← Category.assoc, endInclusion_natural, Category.assoc, hG₁, hfact]
    simp only [Over.comp_left, Category.assoc]

section Represented

local notation "⟪" e "⟫" => HomotopyCategory.homMk e

variable {D : SSet.{u}} {a b c d : D _⦋0⦌}

/-- A whole prism of represented composites gives the comparison equation
on their represented edges, with all four original edges. -/
theorem representedEdge_square_of_prism
    (m : pointRepresentable a ⟶ pointRepresentable b)
    (s : pointRepresentable a ⟶ pointRepresentable c)
    (t : pointRepresentable b ⟶ pointRepresentable d)
    (r : pointRepresentable c ⟶ pointRepresentable d)
    (H : (pointRepresentable a).left ⊗ ProbeInterval ⟶ (pointRepresentable d).left)
    (h₀ : endInclusion _ SSet.coherentIso.x₀ ≫ H = (m ≫ t).left)
    (h₁ : endInclusion _ SSet.coherentIso.x₁ ≫ H = (s ≫ r).left)
    (hb : H ≫ (pointRepresentable d).hom = fst _ _ ≫ (pointRepresentable a).hom) :
    ⟪representedEdge m⟫ ≫ ⟪representedEdge t⟫ =
      ⟪representedEdge s⟫ ≫ ⟪representedEdge r⟫ := by
  rw [HomotopyCategory.homMk_comp_homMk (representedEdge_comp m t).some,
    HomotopyCategory.homMk_comp_homMk (representedEdge_comp s r).some]
  exact representedEdge_homMk_eq_of_overPrism _ _ H h₀ h₁ hb

/-- Realize both comparison triangles with the literal composite on the
first side as their common diagonal. All four side edges are retained. -/
theorem exists_representedBoundarySquare_of_prism [D.Quasicategory]
    (m : pointRepresentable a ⟶ pointRepresentable b)
    (s : pointRepresentable a ⟶ pointRepresentable c)
    (t : pointRepresentable b ⟶ pointRepresentable d)
    (r : pointRepresentable c ⟶ pointRepresentable d)
    (H : (pointRepresentable a).left ⊗ ProbeInterval ⟶ (pointRepresentable d).left)
    (h₀ : endInclusion _ SSet.coherentIso.x₀ ≫ H = (m ≫ t).left)
    (h₁ : endInclusion _ SSet.coherentIso.x₁ ≫ H = (s ≫ r).left)
    (hb : H ≫ (pointRepresentable d).hom = fst _ _ ≫ (pointRepresentable a).hom) :
    ∃ V : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D,
      SSet.ι₀ ≫ V = SSet.yonedaEquiv.symm (representedEdge m).edge ∧
      leftCylinderEndpoint 1 Δ[1] ≫ V =
        SSet.yonedaEquiv.symm (representedEdge t).edge ∧
      leftCylinderEndpoint 0 Δ[1] ≫ V =
        SSet.yonedaEquiv.symm (representedEdge s).edge ∧
      SSet.ι₁ ≫ V = SSet.yonedaEquiv.symm (representedEdge r).edge ∧
      SimplicialSquareGluing.diagonal ≫ V = SSet.yonedaEquiv.symm (representedEdge (m ≫ t)).edge := by
  obtain ⟨c₀⟩ := representedEdge_comp m t
  obtain ⟨c₁⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    ((representedEdge_square_of_prism m s t r H h₀ h₁ hb).symm.trans
      (HomotopyCategory.homMk_comp_homMk c₀))
  let u := SSet.yonedaEquiv.symm c₀.simplex
  let v := SSet.yonedaEquiv.symm c₁.simplex
  have hu : SSet.stdSimplex.δ 1 ≫ u = SSet.stdSimplex.δ 1 ≫ v := by
    simp only [u, v, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, c₀.d₁, c₁.d₁]
  let V := SimplicialSquareGluing.glue u v hu
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SimplicialSquareGluing.horizontal0_glue, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, c₀.d₂]
  · rw [SimplicialSquareGluing.vertical1_glue, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, c₀.d₀]
  · rw [SimplicialSquareGluing.vertical0_glue, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, c₁.d₂]
  · rw [SimplicialSquareGluing.horizontal1_glue, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, c₁.d₀]
  · rw [SimplicialSquareGluing.diagonal_glue, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, c₀.d₁]

end Represented

section Triangle

variable {C : SSet.{u}} [C.Quasicategory] {x y z : C _⦋0⦌}
  {f : Edge x y} {g : Edge y z} {h : Edge x z}
  {σ : Edge.CompStruct f g h} {i : ℕ}
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}

local notation "⟪" e "⟫" => HomotopyCategory.homMk e

set_option maxHeartbeats 1000000 in
/-- A coherent comparison with the prescribed four edges suffices for
reflection through the two supplied units. The input restriction remains
the literal represented edge in every projected square. -/
theorem OriginalTriangleBoundary.exists_reflectedComparison_of_prism
    {F : pointSlice C y ⟶ pointSlice C x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    {a b : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌}
    (s : pointRepresentable (overcategoryVertex P.evaluation) ⟶ pointRepresentable a)
    (hs : categoricalEquivalences s.left)
    (t : pointRepresentable (overcategoryVertex υ.evaluation) ⟶ pointRepresentable b)
    (ht : categoricalEquivalences t.left)
    (r : pointRepresentable a ⟶ pointRepresentable b)
    (H : (pointRepresentable (overcategoryVertex P.evaluation)).left ⊗ ProbeInterval ⟶
      (pointRepresentable b).left)
    (h₀ : endInclusion _ SSet.coherentIso.x₀ ≫ H =
      (nativeBoundaryRepresentableMap (triangleEdgeInSlice σ) i τ P υ ≫ t).left)
    (h₁ : endInclusion _ SSet.coherentIso.x₁ ≫ H = (s ≫ r).left)
    (hb : H ≫ (pointRepresentable b).hom =
      fst _ _ ≫ (pointRepresentable (overcategoryVertex P.evaluation)).hom)
    {a' b' : (pointSlice C x) _⦋0⦌}
    (η : Edge ((triangleBoundaryProjection σ).app _ a) a')
    (θ : Edge ((triangleBoundaryProjection σ).app _ b) b')
    (δ : Edge a' b')
    (hη : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice C x))
      (SSet.yonedaEquiv.symm η.edge))
    (hθ : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice C x))
      (SSet.yonedaEquiv.symm θ.edge))
    (hδ : ⟪η⟫ ≫ ⟪δ⟫ = ⟪(representedEdge r).map (triangleBoundaryProjection σ)⟫ ≫ ⟪θ⟫) :
    ∃ (s' : Edge _ a') (t' : Edge _ b'), IsIso ⟪s'⟫ ∧ IsIso ⟪t'⟫ ∧
      ⟪B.sourceUnit⟫ ≫ ⟪s'⟫ = ⟪(representedEdge s).map (triangleBoundaryProjection σ)⟫ ≫ ⟪η⟫ ∧
      ⟪υ.unit.map (triangleBoundaryProjection σ)⟫ ≫ ⟪t'⟫ =
        ⟪(representedEdge t).map (triangleBoundaryProjection σ)⟫ ≫ ⟪θ⟫ ∧
      ⟪B.boundary⟫ ≫ ⟪t'⟫ = ⟪s'⟫ ≫ ⟪δ⟫ := by
  let Q := triangleBoundaryProjection σ
  have isoMap {v w : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌}
      (k : pointRepresentable v ⟶ pointRepresentable w) (hk : categoricalEquivalences k.left) :
      IsIso ⟪(representedEdge k).map Q⟫ := by
    let : IsIso ⟪representedEdge k⟫ := representedEdge_isIso k hk
    rw [← mapHomotopyCategory_map_homMk]
    infer_instance
  have h := congrArg (mapHomotopyCategory Q).map
    (representedEdge_square_of_prism _ s t r H h₀ h₁ hb)
  simp only [Functor.map_comp, mapHomotopyCategory_map_homMk] at h
  exact B.exists_reflectedComparison η θ _ δ hη hθ hδ _ _ (isoMap s hs) (isoMap t ht) h

end Triangle

end

end HigherToposTheory.RelativeHomotopyBoundary
