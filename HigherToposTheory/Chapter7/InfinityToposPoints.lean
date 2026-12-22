module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter7.InfinityToposConnectivity

import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.LocalHomotopyDimensionHypercomplete
import HigherToposTheory.Chapter7.LocallyHomotopyDimension
import all HigherToposTheory.Chapter6.HypercompletionWhitehead
import all HigherToposTheory.Chapter6.InfinityConnectiveLifting
import all HigherToposTheory.Chapter6.DiagonalConnectivity
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
import all HigherToposTheory.Chapter7.SheafLimits

/-!
# Points of an ∞-topos

A point of an ∞-topos `X` is a geometric morphism from the ∞-topos of spaces to `X`, and `X` has
enough points if a morphism of `X` is an equivalence as soon as its inverse images at all points are
equivalences ([HTT Remark 6.5.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=703)). The
word stalk in the book refers to these inverse images.

* `isInfinityTopos_spaces`: the ∞-category of spaces is an ∞-topos.
* `InfinityToposPoint` and `HasEnoughPoints` are the definitions.
* `IsNConnective.isIso_map_inverseImage`: the stalks of an `∞`-connective morphism are equivalences.
* `HasEnoughPoints.hypercompletion_eq_top`: an ∞-topos with enough points is hypercomplete.
* `isNConnective_top_of_forall_map`: a criterion for the opposite direction. Suppose that a family
  of left exact functors `L i` detects effective epimorphisms, in the sense that `f` is an effective
  epimorphism if all `L i f` are `∞`-connective. Then the family detects `∞`-connective morphisms.

The remaining statements of the remark are not treated: Deligne's theorem, which the book only
cites, and the example of a coherent topological space whose sheaves of spaces do not have enough
points.

## Proof

Whitehead's theorem for spaces is the case of the point of HTT Corollary 7.2.1.12, because spaces
are the presheaves on a point. A left exact functor preserves the diagonal of a morphism. So by HTT
Proposition 6.5.1.18 the statements about `∞`-connective morphisms follow from statements about
effective epimorphisms by induction.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The ∞-topos of spaces -/

private theorem adjunction_of_iso {X Y : SSet.{u}} [Y.Quasicategory] (e : X ≅ Y) :
    IsQuasicategoryLeftAdjoint e.hom e.inv := by
  let : InnerFibration e.hom := (isCartesianFibration_of_isIso e.hom).innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration e.hom
  exact isQuasicategoryLeftAdjoint_section_trivial
    (trivialKanFibrations.of_isIso e.inv) e.hom e.hom_inv_id

private theorem leftExact_of_iso {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) [IsIso f] : IsLeftExact f := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map f))

/-- An ∞-category isomorphic to the ∞-category of presheaves of spaces on a small ∞-category is an
∞-topos. -/
theorem isInfinityTopos_of_iso_presheaves {C : SSet.{u}} [C.Quasicategory] {X : SSet.{u + 1}}
    [X.Quasicategory] (i : presheaves C ≅ X) : IsInfinityTopos.{u, u + 1} X := by
  let j : PresheafAmbient.presheaves.{u, u + 1} C ≅ presheaves C := uliftFunctorSelfIso.{u + 1} _
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ X := j ≪≫ i
  refine ⟨C, inferInstance, e.hom, e.inv, adjunction_of_iso e, ?_,
    leftExact_of_iso e.hom, Cardinal.aleph0, ?_⟩
  · exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  · rw [e.hom_inv_id]
    refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K _ _ d
      obtain ⟨c, hc, hCol⟩ := exists_colimitDiagram_functorSpaces (d ≫ j.hom)
      change simplicialRightCone K ⟶ presheaves C at c
      change simplicialRightConeDiagram.app K ≫ c = d ≫ j.hom at hc
      refine ⟨c ≫ j.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso j.inv) c).2 hCol⟩
      rw [← Category.assoc, hc, Category.assoc, j.hom_inv_id, Category.comp_id]
    · intro K _ _ c hc
      exact (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc

private local instance : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0

/-- **The ∞-topos of spaces.** -/
theorem isInfinityTopos_spaces : IsInfinityTopos.{u, u + 1} spaces.{u} :=
  isInfinityTopos_of_iso_presheaves presheaves.pointIso

/-! ### Points -/

/-- **HTT Remark 6.5.4.7.** A point of an ∞-topos `X` is a geometric morphism from the ∞-topos of
spaces to `X`. Its inverse image `X ⟶ 𝒮` is the functor of stalks at the point. -/
abbrev InfinityToposPoint (X : SSet.{u + 1}) : Type (u + 1) :=
  GeometricMorphism.{u, u + 1} spaces.{u} X

/-- **HTT Remark 6.5.4.7.** An ∞-topos `X` has enough points if a morphism `f` of `X` is an
equivalence whenever its inverse image at every point of `X` is an equivalence of spaces. -/
@[expose] def HasEnoughPoints (X : SSet.{u + 1}) : Prop :=
  ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y),
    (∀ p : InfinityToposPoint X, IsIso (homMk (f.map p.inverseImage))) → IsIso (homMk f)

/-! ### Left exact functors and `∞`-connective morphisms -/

section LeftExact

variable {X : SSet.{u}}

private theorem isLimitDiagram_comp_pointSliceMap_of_isLeftExact {Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {L : X ⟶ Y} (hL : IsLeftExact L) (x : X _⦋0⦌) {K : SSet.{u}} (hK : K.Finite)
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)} (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ pointSliceMap L x) :=
  isLimitDiagram_comp_pointSliceMap L x hq fun _ hr ↦
    hL.isLimitDiagram_postcomp (finite_rightCone K) hr

/-- A left exact functor maps the diagonal of a morphism to the diagonal of its image. -/
private theorem isNConnective_map_diagonal {Y : SSet.{u}} (hY : ConnectivityAmbient Y)
    (hXq : X.Quasicategory) {L : X ⟶ Y} (hL : IsLeftExact L) {x x' : X _⦋0⦌} {s : Edge x x'}
    {q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶
      simplicialOvercategory (SSet.const x' : (Δ[0] : SSet.{u}) ⟶ X)}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) twoPoints ⟶
      simplicialOvercategory (SSet.const x' : (Δ[0] : SSet.{u}) ⟶ X)}
    (h : IsConstantConeMorphism (overcategoryVertex s) q κ) (hlim : IsLimitDiagram q) (m : ℕ) :
    IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (s.map L) ↔
      IsEffectiveEpimorphism (s.map L) ∧ IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
        ((h.apexEdge.map (simplicialOvercategoryProjection _)).map L) := by
  let := hY.quasicategory
  let π := simplicialOvercategoryProjection (SSet.const x' : (Δ[0] : SSet.{u}) ⟶ X)
  let Ψ := pointSliceMap L x'
  have : (twoPoints : SSet.{u}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  have h' := h.comp Ψ
  rw [show Ψ.app (op ⦋0⦌) (overcategoryVertex s) = overcategoryVertex (s.map L) from
    pointSliceMap_overcategoryVertex L s] at h'
  refine (hY.isNConnective_succ_iff h' (isLimitDiagram_comp_pointSliceMap_of_isLeftExact hL x'
    inferInstance hlim) m).trans (and_congr_right fun _ ↦
      isNConnective_iff_of_edge_eq ?_ _)
  apply SSet.yonedaEquiv.symm.injective
  refine Eq.symm ((SSet.yonedaEquiv_symm_comp _ L).symm.trans (Eq.trans ?_
    (SSet.yonedaEquiv_symm_comp h'.apexEdge.edge (simplicialOvercategoryProjection _))))
  rw [h'.yonedaEquiv_symm_apexEdge_edge]
  refine (congrArg (· ≫ L) (SSet.yonedaEquiv_symm_comp h.apexEdge.edge π).symm).trans ?_
  rw [h.yonedaEquiv_symm_apexEdge_edge]
  simp only [Category.assoc]
  exact congrArg (fun f ↦ simplicialJoinInl (Δ[1] : SSet.{u}) _ ≫ κ ≫ f)
    (pointSliceMap_projection L x').symm

/-- The diagonal of a morphism of an ∞-category with finite limits, as a morphism of constant
cones. -/
private theorem exists_diagonal (hX : ConnectivityAmbient X) {x x' : X _⦋0⦌} (s : Edge x x') :
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶
        simplicialOvercategory (SSet.const x' : (Δ[0] : SSet.{u}) ⟶ X))
      (κ : simplicialJoin (Δ[1] : SSet.{u}) twoPoints ⟶
        simplicialOvercategory (SSet.const x' : (Δ[0] : SSet.{u}) ⟶ X)),
      IsConstantConeMorphism (overcategoryVertex s) q κ ∧ IsLimitDiagram q := by
  let := hX.quasicategory
  have : (twoPoints : SSet.{u}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  obtain ⟨q, hq, hlim⟩ := hX.exists_isLimitDiagram_overcategory x' twoPoints
    (SSet.const (overcategoryVertex s))
  let : (simplicialOvercategory (SSet.const x' : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
  exact ⟨q, κ, h, hlim⟩

/-- **Families which detect connectivity.** Let `L i : X ⟶ Y i` be left exact functors. Suppose that
every morphism `f` of `X` for which all `L i f` are `∞`-connective is an effective epimorphism. Then
every such morphism is `∞`-connective. -/
theorem isNConnective_top_of_forall_map (hX : ConnectivityAmbient X) {ι : Type*}
    {Y : ι → SSet.{u}} (hY : ∀ i, ConnectivityAmbient (Y i)) {L : ∀ i, X ⟶ Y i}
    (hL : ∀ i, IsLeftExact (L i))
    (H : ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y), (∀ i, IsNConnective ⊤ (f.map (L i))) →
      IsEffectiveEpimorphism f)
    {x y : X _⦋0⦌} {f : Edge x y} (hf : ∀ i, IsNConnective ⊤ (f.map (L i))) :
    IsNConnective ⊤ f := by
  refine isNConnective_top_iff'.2 fun m ↦ ?_
  induction m generalizing x y with
  | zero => exact (isNConnective_zero_iff _).2 (H f hf)
  | succ m ih =>
    obtain ⟨q, κ, h, hlim⟩ := exists_diagonal hX f
    refine (hX.isNConnective_succ_iff h hlim m).2 ⟨H f hf, ih fun i ↦ ?_⟩
    exact isNConnective_top_iff'.2 fun k ↦ ((isNConnective_map_diagonal (hY i) hX.quasicategory
      (hL i) h hlim k).1 (isNConnective_top_iff'.1 (hf i) (k + 1))).2

/-- A left exact functor with a right adjoint preserves `∞`-connective morphisms. -/
private theorem isNConnective_top_map (hX : ConnectivityAmbient X) {Y : SSet.{u}}
    (hY : ConnectivityAmbient Y) {L : X ⟶ Y} {R : Y ⟶ X} (hLR : IsQuasicategoryLeftAdjoint L R)
    (hL : IsLeftExact L) {x y : X _⦋0⦌} {f : Edge x y} (hf : IsNConnective ⊤ f) :
    IsNConnective ⊤ (f.map L) := by
  refine isNConnective_top_iff'.2 fun m ↦ ?_
  induction m generalizing x y with
  | zero => exact (isNConnective_zero_iff _).2 (hLR.isEffectiveEpimorphism_map hL hf.1)
  | succ m ih =>
    obtain ⟨q, κ, h, hlim⟩ := exists_diagonal hX f
    exact (isNConnective_map_diagonal hY hX.quasicategory hL h hlim m).2
      ⟨hLR.isEffectiveEpimorphism_map hL hf.1, ih (hX.isNConnective_top_diagonal hf h hlim)⟩

end LeftExact

/-! ### Whitehead's theorem and stalks -/

/-- The homotopy groups of a final object are trivial. -/
private theorem hasTrivialHomotopyGroup_of_isFinal {C : SSet.{u}} [C.Quasicategory] {t : C _⦋0⦌}
    (ht : IsFinal C t) (k : ℕ) : HasTrivialHomotopyGroup t k := by
  let := quasicategory_simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
  -- The constant cone is the cotensor, and its evaluation is an identity.
  have hfin : IsTruncatedObject (-2) (overcategoryVertex (Edge.id t)) :=
    (isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_overcategoryVertex_id t)
  refine ⟨SSet.const t, SSet.comp_const _ _, isLimitDiagram_of_forall_isFinal _ fun z ↦ ?_,
    t, Edge.id t, ?_, _, hfin, Edge.id _, ?_⟩
  · exact (const_app_vertex t z).symm ▸ ht
  · rw [SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) t,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  · refine (isLocalizationMorphism_iff_isIso_precompose_edge _ _).2
      ⟨hfin.mono (by norm_num), fun z _ ↦ ?_⟩
    have : IsIso (eEdge (Edge.id (overcategoryVertex (Edge.id t)))) :=
      (isIso_eEdge_iff _).2 (by rw [HomotopyCategory.homMk_id]; infer_instance)
    exact isIso_preHom (eEdge (Edge.id (overcategoryVertex (Edge.id t)))) (eVertex _ z)

/-- An equivalence is `∞`-connective. -/
theorem isNConnective_top_of_isIso {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    {f : Edge x y} (hf : IsIso (homMk f)) : IsNConnective ⊤ f := by
  let := quasicategory_simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  have h : IsNConnective ⊤ (Edge.id y) := ⟨isEffectiveEpimorphism_id y, fun k _ ↦
    hasTrivialHomotopyGroup_of_isFinal (isFinal_overcategoryVertex_id y) k⟩
  refine (isNConnective_iff_of_commSq (asIso (homMk f)) (Iso.refl _) ?_ _).2 h
  rw [HomotopyCategory.homMk_id]
  rfl

/-- An `∞`-connective morphism is an equivalence if its image under an isomorphism to the
∞-category of presheaves of spaces on a small ∞-category is one. -/
private theorem isIso_of_isIso_map {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (i : X ≅ Y) {x y : Y _⦋0⦌} {f : Edge x y} (hf : IsIso (homMk (f.map i.inv))) :
    IsIso (homMk f) := by
  have h₂ : IsIso (homMk ((f.map i.inv).map i.hom)) :=
    Functor.map_isIso (mapHomotopyCategory i.hom) (homMk (f.map i.inv))
  exact isIso_homMk_of_edge_eq _ _
    (ConcreteCategory.congr_hom (congr_app i.inv_hom_id (op ⦋1⦌)) f.edge) h₂

/-- **Whitehead's theorem for spaces**: every `∞`-connective morphism of the ∞-topos of spaces is an
equivalence. -/
theorem IsNConnective.isIso_homMk_spaces {x y : spaces.{u} _⦋0⦌} {f : Edge x y}
    (hf : IsNConnective ⊤ f) : IsIso (homMk f) := by
  let : (presheaves (Δ[0] : SSet.{u})).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hP : IsInfinityTopos.{u, u + 1} (presheaves (Δ[0] : SSet.{u})) :=
    isInfinityTopos_of_iso_presheaves (Iso.refl _)
  exact isIso_of_isIso_map presheaves.pointIso.{u} ((isLocallyOfHomotopyDimensionLE_zero_presheaves
    (Δ[0] : SSet.{u})).isIso_homMk_of_isNConnective_top hP (isNConnective_top_map
      isInfinityTopos_spaces.connectivityAmbient hP.connectivityAmbient
        (adjunction_of_iso presheaves.pointIso.{u}.symm) (leftExact_of_iso _) hf))

/-- **HTT Remark 6.5.4.7.** The stalks of an `∞`-connective morphism are `∞`-connective, hence
equivalences by Whitehead's theorem. -/
theorem IsNConnective.isIso_map_inverseImage {X : SSet.{u + 1}} {x y : X _⦋0⦌} {f : Edge x y}
    (hf : IsNConnective ⊤ f) (p : InfinityToposPoint X) :
    IsIso (homMk (f.map p.inverseImage)) :=
  (isNConnective_top_map p.targetTopos.connectivityAmbient p.sourceTopos.connectivityAmbient
    p.adjunction p.leftExact hf).isIso_homMk_spaces

/-- **HTT Remark 6.5.4.7**: an ∞-topos with enough points is hypercomplete. -/
theorem HasEnoughPoints.hypercompletion_eq_top {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : HasEnoughPoints X) : hypercompletion X = ⊤ :=
  hypercompletion_eq_top_iff.2 fun _ hf ↦ hX _ fun p ↦ hf.isIso_map_inverseImage p

end

end HigherToposTheory
