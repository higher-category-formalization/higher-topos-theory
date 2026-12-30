module

public import HigherToposTheory.Chapter4.GeneralLeftKanExtension
public import HigherToposTheory.Chapter4.FiberwiseKanExtensionMaps
public import HigherToposTheory.Chapter5.PresheafAmbient

import HigherToposTheory.Chapter4.FiberwiseKanExtension
import HigherToposTheory.Chapter4.GeneralLeftKanFactorizationChoice
import HigherToposTheory.Chapter4.CocartesianLeftKanExtension
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter5.SmallLeftKanAdjoint

/-!
# Base change and uniqueness of left Kan extensions

Two facts about left Kan extensions in the sense of
[HTT Definition 4.3.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=304)
(April 9, 2017, printed p. 286).

- `isLeftKanExtensionAlong_cylinderMap_of_isPullback` (**base change**): let `δ : A ⟶ B` be a
  coCartesian fibration and let `δ' : A' ⟶ B'` be its pullback along `s : B' ⟶ B`. Restricting a
  left Kan extension along `δ` to the cylinder of `δ'` gives a left Kan extension along `δ'`. The
  proof uses the fiberwise criterion of HTT Proposition 4.3.3.10
  (`LeftExtension.isLeftKan_iff_strictFibers`): the strict fibers of `δ'` are those of `δ`.
- `isIsomorphic_target_of_isLeftKanExtensionAlong` (**uniqueness**): two left Kan extensions of the
  same diagram along a map of `w`-small simplicial sets, into a quasicategory admitting `w`-small
  colimits, have isomorphic targets in the homotopy category of the target diagram quasicategory.
  The proof uses the trivial fibration of HTT Proposition 4.3.2.15 from pointwise Kan diagrams on a
  small inner anodyne replacement of the cylinder.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Precomposition with a categorical equivalence of cylinders -/

/-- A left Kan extension stays left Kan after precomposition with a categorical equivalence of
cylinders over the interval. -/
theorem IsLeftKanExtensionAlong.precomp {K₁ K₁' K₂ K₂' D : SSet.{u}} [D.Quasicategory]
    {δ₁ : K₁ ⟶ K₁'} {δ₂ : K₂ ⟶ K₂'}
    (φ : LeftExtensionCylinder δ₁ ⟶ LeftExtensionCylinder δ₂)
    (hφ : SSet.categoricalEquivalences φ)
    (hover : φ ≫ LeftExtensionCylinder.projection δ₂ = LeftExtensionCylinder.projection δ₁)
    {F : LeftExtensionCylinder δ₂ ⟶ D} (hF : IsLeftKanExtensionAlong F) :
    IsLeftKanExtensionAlong (φ ≫ F) := by
  obtain ⟨w⟩ := hF
  exact ⟨{ shape := w.shape
           quasicategory := w.quasicategory
           projection := w.projection
           fromCylinder := φ ≫ w.fromCylinder
           categoricalEquivalence :=
             SSet.categoricalEquivalences.comp_mem _ _ hφ w.categoricalEquivalence
           overInterval := by rw [Category.assoc, w.overInterval, hover]
           diagram := w.diagram
           fac := by rw [Category.assoc, w.fac]
           isLeftKan := w.isLeftKan }⟩

/-! ### Cylinders of commutative squares -/

namespace LeftExtensionCylinder

variable {A B A' B' : SSet.{u}} {δ : A ⟶ B} {δ' : A' ⟶ B'} {g : A' ⟶ A} {s : B' ⟶ B}

/-- The map of time-one cylinders induced by a commutative square `δ' ≫ s = g ≫ δ`. -/
def map (h : g ≫ δ = δ' ≫ s) : LeftExtensionCylinder δ' ⟶ LeftExtensionCylinder δ :=
  pushout.map SSet.ι₁ δ' SSet.ι₁ δ (g ▷ Δ[1]) s g (SSet.ι₁_comp _) h.symm

@[reassoc (attr := simp)]
theorem prismIn_map (h : g ≫ δ = δ' ≫ s) :
    prismIn δ' ≫ map h = (g ▷ Δ[1]) ≫ prismIn δ := by
  simp [map]

@[reassoc (attr := simp)]
theorem targetIn_map (h : g ≫ δ = δ' ≫ s) :
    targetIn δ' ≫ map h = s ≫ targetIn δ := by
  simp [map]

@[reassoc (attr := simp)]
theorem sourceIn_map (h : g ≫ δ = δ' ≫ s) :
    sourceIn δ' ≫ map h = g ≫ sourceIn δ := by
  rw [sourceIn, Category.assoc, prismIn_map, SSet.ι₀_comp_assoc, ← sourceIn]

@[reassoc (attr := simp)]
theorem map_projection (h : g ≫ δ = δ' ≫ s) :
    map h ≫ projection δ = projection δ' := by
  apply (isPushout δ').hom_ext
  · rw [prismIn_map_assoc, prismIn_projection, prismIn_projection]
    rfl
  · rw [targetIn_map_assoc, targetIn_projection, targetIn_projection, SSet.comp_const]

instance isIso_map (h : g ≫ δ = δ' ≫ s) [IsIso g] [IsIso s] : IsIso (map h) := by
  unfold map
  infer_instance

end LeftExtensionCylinder

/-! ### Base change along a pullback of a coCartesian fibration -/

section BaseChange

open FiberwiseKanMap

variable {A B A' B' : SSet.{u}} {δ : A ⟶ B} {δ' : A' ⟶ B'} {g : A' ⟶ A} {s : B' ⟶ B}

/-- The comparison of strict fibers `δ'⁻¹{b'} ⟶ δ⁻¹{s(b')}` for a commutative square. -/
private def fiberComparison (h : g ≫ δ = δ' ≫ s) (b' : B' _⦋0⦌) :
    Fiber δ' b' ⟶ Fiber δ (s.app (op ⦋0⦌) b') :=
  pullback.lift (fiberIn δ' b' ≫ g) (pullback.snd δ' (point b')) (by
    rw [Category.assoc, h, ← Category.assoc, pullback.condition, Category.assoc, SSet.const_comp])

private theorem isIso_fiberComparison (h : IsPullback g δ' δ s) (b' : B' _⦋0⦌) :
    IsIso (fiberComparison h.w b') := by
  have hpt : point b' ≫ s = point (s.app (op ⦋0⦌) b') := SSet.const_comp _ _
  have hP := (IsPullback.of_hasPullback δ' (point b')).paste_horiz h
  rw [hpt] at hP
  have heq : fiberComparison h.w b' = hP.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [IsPullback.isoPullback_hom_fst]
      exact pullback.lift_fst _ _ _
    · rw [IsPullback.isoPullback_hom_snd]
      exact pullback.lift_snd _ _ _
  rw [heq]
  infer_instance

/-- The comparison of the strict fibers of the identities, both points. -/
private def pointFiberComparison (s : B' ⟶ B) (b' : B' _⦋0⦌) :
    Fiber (𝟙 B') b' ⟶ Fiber (𝟙 B) (s.app (op ⦋0⦌) b') :=
  pullback.lift (fiberIn (𝟙 B') b' ≫ s) (pullback.snd (𝟙 B') (point b')) (by
    rw [Category.comp_id, ← Category.comp_id (fiberIn (𝟙 B') b'), pullback.condition,
      Category.assoc, SSet.const_comp])

private instance (s : B' ⟶ B) (b' : B' _⦋0⦌) : IsIso (pointFiberComparison s b') := by
  have h : pointFiberComparison s b' =
      pullback.snd (𝟙 B') (point b') ≫ inv (pullback.snd (𝟙 B) (point (s.app (op ⦋0⦌) b'))) := by
    rw [IsIso.eq_comp_inv]
    exact pullback.lift_snd _ _ _
  rw [h]
  infer_instance

private theorem fiberComparison_fiberMap (h : g ≫ δ = δ' ≫ s) (b' : B' _⦋0⦌) :
    fiberComparison h b' ≫ fiberMap (Category.comp_id δ) (s.app (op ⦋0⦌) b') =
      fiberMap (Category.comp_id δ') b' ≫ pointFiberComparison s b' := by
  apply pullback.hom_ext
  · rw [Category.assoc, fiberMap_fst, ← Category.assoc, fiberComparison, pullback.lift_fst,
      Category.assoc, pointFiberComparison, Category.assoc, pullback.lift_fst]
    rw [h, ← Category.assoc, ← fiberMap_fst (Category.comp_id δ') b', Category.assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem cylinderComparison_cylinderIn (h : g ≫ δ = δ' ≫ s) (b' : B' _⦋0⦌) :
    LeftExtensionCylinder.map (fiberComparison_fiberMap h b') ≫
        cylinderIn (Category.comp_id δ) (s.app (op ⦋0⦌) b') =
      cylinderIn (Category.comp_id δ') b' ≫ LeftExtensionCylinder.map h := by
  apply (LeftExtensionCylinder.isPushout _).hom_ext
  · rw [LeftExtensionCylinder.prismIn_map_assoc, cylinderIn_prism, cylinderIn_prism_assoc,
      LeftExtensionCylinder.prismIn_map, ← Category.assoc, ← Category.assoc,
      ← comp_whiskerRight, ← comp_whiskerRight, fiberComparison, pullback.lift_fst]
  · rw [LeftExtensionCylinder.targetIn_map_assoc, cylinderIn_target, cylinderIn_target_assoc,
      LeftExtensionCylinder.targetIn_map, ← Category.assoc, pointFiberComparison,
      pullback.lift_fst, Category.assoc]

private theorem isLeftKan_iff_cylinder {K K' D : SSet.{u}} [D.Quasicategory] {δ : K ⟶ K'}
    (H : LeftExtensionCylinder δ ⟶ D) :
    (LeftExtension.cylinderEquiv.symm ⟨H, rfl⟩ :
        LeftExtension δ (LeftExtensionCylinder.sourceIn δ ≫ H)).IsLeftKan ↔
      IsLeftKanExtensionAlong H := by
  change IsLeftKanExtensionAlong _ ↔ _
  rw [← LeftExtension.cylinderEquiv_apply_val, Equiv.apply_symm_apply]

private theorem restrictExtension_toCylinder_cylinderEquiv {X Y S D : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} {δ : X ⟶ Y} (w : δ ≫ q = p) (t : S _⦋0⦌)
    (H : LeftExtensionCylinder δ ⟶ D) :
    (restrictExtension w t (LeftExtension.cylinderEquiv.symm ⟨H, rfl⟩ :
        LeftExtension δ (LeftExtensionCylinder.sourceIn δ ≫ H))).toCylinder =
      cylinderIn w t ≫ H := by
  rw [restrictExtension_toCylinder, ← LeftExtension.cylinderEquiv_apply_val, Equiv.apply_symm_apply]

/-- **Base change of left Kan extensions.** Let `δ : A ⟶ B` be a coCartesian fibration and let
`δ'` be its pullback along `s : B' ⟶ B`. If `H` is a left Kan extension along `δ`, then its
restriction to the cylinder of `δ'` is a left Kan extension along `δ'`. -/
theorem isLeftKanExtensionAlong_cylinderMap_of_isPullback {D : SSet.{u}} [D.Quasicategory]
    (h : IsPullback g δ' δ s) (hδ : IsCocartesianFibration δ)
    {H : LeftExtensionCylinder δ ⟶ D} (hH : IsLeftKanExtensionAlong H) :
    IsLeftKanExtensionAlong (LeftExtensionCylinder.map h.w ≫ H) := by
  have hId : ∀ X : SSet.{u}, IsCocartesianFibration (𝟙 X) := fun X ↦
    (isCocartesianFibration_iff_shared (𝟙 X)).2
      (cocartesianFibrations_of_leftFibrations (𝟙 X) (leftFibrations.id_mem X))
  have hPres : ∀ {X Y : SSet.{u}} (p : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X),
      IsCocartesianEdge p e → IsCocartesianEdge (𝟙 Y) (e ≫ p) := fun p e _ ↦
    (isCocartesianEdge_iff_shared (𝟙 _) (e ≫ p)).2
      (isCocartesianEdge_of_leftFibrations (𝟙 _) (leftFibrations.id_mem _) (e ≫ p))
  have hδ' : IsCocartesianFibration δ' := isCocartesianFibration_of_isPullback h hδ
  have hfib := (LeftExtension.isLeftKan_iff_strictFibers (Category.comp_id δ) hδ (hId B)
    (hPres δ) (LeftExtension.cylinderEquiv.symm ⟨H, rfl⟩)).1 ((isLeftKan_iff_cylinder H).2 hH)
  rw [← isLeftKan_iff_cylinder]
  refine (LeftExtension.isLeftKan_iff_strictFibers (Category.comp_id δ') hδ' (hId B')
    (hPres δ') _).2 fun b' ↦ ?_
  have hb := hfib (s.app (op ⦋0⦌) b')
  change IsLeftKanExtensionAlong _ at hb ⊢
  rw [restrictExtension_toCylinder_cylinderEquiv] at hb ⊢
  have := isIso_fiberComparison h b'
  have hφ := IsLeftKanExtensionAlong.precomp
    (LeftExtensionCylinder.map (fiberComparison_fiberMap h.w b'))
    (SSet.categoricalEquivalences.of_isIso _) (LeftExtensionCylinder.map_projection _) hb
  rwa [← Category.assoc, cylinderComparison_cylinderIn, Category.assoc] at hφ

end BaseChange

/-! ### Uniqueness of left Kan extensions -/

section Uniqueness

open PointwiseKanExtension LeftKanExtension
open FullInclusionKanExtension (terminalSectionSpaceIso)

/-- Two vertices with the same image under a map with the right lifting property against
monomorphisms are isomorphic in the homotopy category. -/
private theorem isIsomorphic_of_rlp_of_app_eq {X Y : SSet.{u}} {m : X ⟶ Y}
    (hm : (monomorphisms SSet.{u}).rlp m) {x y : X _⦋0⦌}
    (hxy : m.app (op ⦋0⦌) x = m.app (op ⦋0⦌) y) :
    IsIsomorphic (HomotopyCategory.mk x) (HomotopyCategory.mk y) := by
  have hinj := (SSet.bijective_hoIsoClasses_of_rlp_monomorphisms hm).1
  have h : (hoFunctor ⋙ isomorphismClasses).map m
        (Quotient.mk (isIsomorphicSetoid _) (HomotopyCategory.mk x)) =
      (hoFunctor ⋙ isomorphismClasses).map m
        (Quotient.mk (isIsomorphicSetoid _) (HomotopyCategory.mk y)) := by
    change Quotient.mk (isIsomorphicSetoid _) (HomotopyCategory.mk (m.app (op ⦋0⦌) x)) =
      Quotient.mk (isIsomorphicSetoid _) (HomotopyCategory.mk (m.app (op ⦋0⦌) y))
    rw [hxy]
  exact Quotient.exact (s := isIsomorphicSetoid _) (hinj h)

private theorem mapHomotopyCategory_obj_mk {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    (SSet.mapHomotopyCategory f).obj (HomotopyCategory.mk x) =
      HomotopyCategory.mk (f.app (op ⦋0⦌) x) :=
  rfl

set_option maxHeartbeats 1000000 in
/-- **Uniqueness of left Kan extensions.** Let `δ : A ⟶ B` be a map of `w`-small simplicial sets
and let `D` be a quasicategory admitting `w`-small colimits. Two left Kan extensions `H₁`, `H₂`
along `δ` of the same diagram on `A` have isomorphic targets in the homotopy category of
`Fun(B, D)`. -/
theorem isIsomorphic_target_of_isLeftKanExtensionAlong {A B D : SSet.{u}}
    [FunctorToTypes.Small.{w} A] [FunctorToTypes.Small.{w} B] [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{w, u} D) {δ : A ⟶ B}
    {H₁ H₂ : LeftExtensionCylinder δ ⟶ D} (h₁ : IsLeftKanExtensionAlong H₁)
    (h₂ : IsLeftKanExtensionAlong H₂)
    (hs : LeftExtensionCylinder.sourceIn δ ≫ H₁ = LeftExtensionCylinder.sourceIn δ ≫ H₂) :
    IsIsomorphic
      (HomotopyCategory.mk (functionSpaceVertexEquiv B D (LeftExtensionCylinder.targetIn δ ≫ H₁)))
      (HomotopyCategory.mk
        (functionSpaceVertexEquiv B D (LeftExtensionCylinder.targetIn δ ≫ H₂))) := by
  obtain ⟨Q, hQ, hsmall, p, k, hi, hkp⟩ := SmallLeftKanAdjoint.exists_small_kanShape.{u, w} δ
  let : Q.Quasicategory := hQ
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hExt := SmallLeftKanAdjoint.hasPointwiseExtensions_of_admitsSmallColimits.{u, w}
    (zeroVertices p) hD
  let P := zeroVertices p
  let f := terminal.from D
  let G := terminal.from Q
  let X := pointwiseExtensions P f G
  let j := (fullSubcategory Q P).ι
  let r := sectionSpaceRestriction j f G
  let eQ := terminalSectionSpaceIso (D := D) G
  let e₀ := terminalSectionSpaceIso (D := D) (j ≫ G)
  let q := e₀.hom ≫ (pre (sourceComparison k hkp)).app D
  have hp := (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  have hq : trivialKanFibrations q :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso e₀.hom)
      (trivial_of_innerAnodyne_pre (innerAnodyne_sourceComparison k hkp hi))
  have hr : trivialKanFibrations (X.ι ≫ r) := by
    change trivialKanFibrations ((pointwiseExtensions P f G).ι ≫
      sectionSpaceRestriction (fullSubcategory Q P).ι f G)
    rw [← pointwiseRestriction_ι]
    exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pointwiseRestriction P f G hp)
      (trivialKanFibrations.of_isIso (commaColimitDiagramsIso P f G hExt).hom)
  have hm : trivialKanFibrations ((X.ι ≫ r) ≫ q) :=
    trivialKanFibrations.comp_mem _ _ hr hq
  have hrlp : (monomorphisms SSet.{u}).rlp ((X.ι ≫ r) ≫ q) := by
    change SSet.modelCategoryQuillen.I.rlp _ at hm
    rwa [SSet.rlp_monomorphisms]
  have hcomp : eQ.hom ≫ (pre k).app D ≫ (pre (LeftExtensionCylinder.sourceIn δ)).app D =
      r ≫ q := by
    change eQ.hom ≫ _ = r ≫ e₀.hom ≫ _
    rw [← NatTrans.comp_app, ← pre_map, ← sourceComparison_ι k hkp, pre_map, NatTrans.comp_app,
      ← Category.assoc, ← FullInclusionKanExtension.terminalSectionSpaceIso_restriction j G,
      Category.assoc]
  let : Mono k := anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ hi)
  have hkcat : SSet.categoricalEquivalences k := hi.categoricalEquivalence
  have heQ : ∀ z, eQ.hom.app (op ⦋0⦌) (eQ.inv.app (op ⦋0⦌) z) = z := fun z ↦
    ConcreteCategory.congr_hom (congr_app eQ.inv_hom_id (op ⦋0⦌)) z
  -- Each left Kan extension gives a vertex of the space of pointwise Kan diagrams on `Q`.
  have hvertex : ∀ {H : LeftExtensionCylinder δ ⟶ D}, IsLeftKanExtensionAlong H →
      ∃ x : X _⦋0⦌,
        ((X.ι ≫ r) ≫ q).app (op ⦋0⦌) x =
          functionSpaceVertexEquiv A D (LeftExtensionCylinder.sourceIn δ ≫ H) ∧
        (X.ι ≫ eQ.hom ≫ (pre k).app D ≫ (pre (LeftExtensionCylinder.targetIn δ)).app D).app
          (op ⦋0⦌) x = functionSpaceVertexEquiv B D (LeftExtensionCylinder.targetIn δ ≫ H) := by
    intro H hH
    obtain ⟨GH, hGk, hGkan⟩ := hH.exists_factorization_diagram p k hkcat hkp
    let y := eQ.inv.app (op ⦋0⦌) (functionSpaceVertexEquiv Q D GH)
    have hy : eQ.hom.app (op ⦋0⦌) y = functionSpaceVertexEquiv Q D GH := heQ _
    have hval : (strictSectionVertexEquiv f G y).val = GH := by
      apply (functionSpaceVertexEquiv Q D).injective
      rw [strictSectionVertex_projection]
      exact hy
    have hmem : y ∈ X.obj (op ⦋0⦌) := by
      rw [mem_pointwiseExtensions_vertex, hval]
      exact (isLeftKanFromZeroFiber_iff_pointwise p GH).1 hGkan
    refine ⟨⟨y, hmem⟩, ?_, ?_⟩
    · rw [Category.assoc, ← hcomp]
      change ((pre (LeftExtensionCylinder.sourceIn δ)).app D).app (op ⦋0⦌)
        (((pre k).app D).app (op ⦋0⦌) (eQ.hom.app (op ⦋0⦌) y)) = _
      rw [hy, functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre, hGk]
    · change ((pre (LeftExtensionCylinder.targetIn δ)).app D).app (op ⦋0⦌)
        (((pre k).app D).app (op ⦋0⦌) (eQ.hom.app (op ⦋0⦌) y)) = _
      rw [hy, functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre, hGk]
  obtain ⟨x₁, hx₁, hy₁⟩ := hvertex h₁
  obtain ⟨x₂, hx₂, hy₂⟩ := hvertex h₂
  have hxy : ((X.ι ≫ r) ≫ q).app (op ⦋0⦌) x₁ = ((X.ι ≫ r) ≫ q).app (op ⦋0⦌) x₂ := by
    rw [hx₁, hx₂, hs]
  obtain ⟨e⟩ := isIsomorphic_of_rlp_of_app_eq hrlp hxy
  have e' := (SSet.mapHomotopyCategory
    (X.ι ≫ eQ.hom ≫ (pre k).app D ≫ (pre (LeftExtensionCylinder.targetIn δ)).app D)).mapIso e
  rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, hy₁, hy₂] at e'
  exact ⟨e'⟩

end Uniqueness

end

end HigherToposTheory
