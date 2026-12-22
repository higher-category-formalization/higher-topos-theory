module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.ProductLimits
public import HigherToposTheory.Chapter5.ProductAdjunctions
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.ProductPresheaves
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.Presheaves
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter6.SubterminalPresheaves

/-!
# Products of ∞-topoi

[HTT Proposition 6.3.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=621). The product of a
small family of ∞-topoi `Xᵢ` is an ∞-topos, and the projections `∏ Xⱼ → Xᵢ` are the inverse images
of geometric morphisms `Xᵢ → ∏ Xⱼ`.

HTT deduces the first statement from the characterization 6.1.0.6 (2). Here it is proved from
Definition 6.1.0.4. If `Xᵢ` is an accessible left exact localization of `P(Cᵢ)`, then `∏ Xᵢ` is an
accessible left exact localization of `∏ P(Cᵢ) ≅ P(⊔ Cᵢ)`.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal quasicategory_op)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The quasicategory underlying an ∞-topos. -/
theorem IsInfinityTopos.quasicategory_carrier {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : X.Quasicategory := by
  obtain ⟨_, _, _, _, ⟨M, _, _⟩, _⟩ := hX
  exact M.targetQuasicategory

private theorem IsKappaContinuousOfSize.of_le {C D : SSet.{u + 1}} {F : C ⟶ D}
    {κ τ : Cardinal.{u}} (hF : IsKappaContinuousOfSize F κ) (hτ : τ.IsRegular) (h : κ ≤ τ) :
    IsKappaContinuousOfSize F τ where
  sourceQuasicategory := hF.sourceQuasicategory
  targetQuasicategory := hF.targetQuasicategory
  isRegular := hτ
  exists_colimit hK d := hF.exists_colimit (IsKappaFiltered.of_le hK hF.isRegular h) d
  preserves_colimit hK c hc := hF.preserves_colimit (IsKappaFiltered.of_le hK hF.isRegular h) c hc

private theorem isLeftExact_isIso_aux {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) [IsIso F] : IsLeftExact F := by
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map F))

/-- The presheaves of Definition 6.1.0.4 have finite limits. -/
private theorem admitsFiniteLimits_presheaves (C : SSet.{u}) :
    AdmitsFiniteColimits (PresheafAmbient.presheaves.{u, u + 1} C).op := by
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} _
  have : (printedPresheaves C).Quasicategory := inferInstance
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨c, hc⟩ := presheaves.finiteLimits_functorSpace ((SSet.uliftFunctor.{u + 1, u}).obj C.op)
    (inferInstance : K.Finite) (p ≫ e.hom)
  let q := simplicialOvercategoryVertexEquiv _ c
  have hq : IsLimitDiagram (q.val ≫ e.inv) :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso e.inv)
      _).2 ((isInfinityLimit_iff_isLimitDiagram _ _).1 hc)
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q.val ≫ e.inv, ?_⟩,
    (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
  · rw [← Category.assoc, q.property, Category.assoc, e.hom_inv_id, Category.comp_id]
  · rwa [Equiv.apply_symm_apply]

variable {ι : Type (u + 1)}

/-- `P(⊔ Cᵢ) ≅ ∏ P(Cᵢ)` for the presheaves of Definition 6.1.0.4. -/
private def ambientPresheavesSigmaIso [Small.{u} ι] (C : ι → SSet.{u}) :
    PresheafAmbient.presheaves.{u, u + 1} (smallSigma C) ≅
      ∏ᶜ fun i ↦ PresheafAmbient.presheaves.{u, u + 1} (C i) :=
  uliftFunctorSelfIso.{u + 1} (printedPresheaves (smallSigma C)) ≪≫ presheavesSmallSigmaIso C ≪≫
    Pi.mapIso fun i ↦ (uliftFunctorSelfIso.{u + 1} (printedPresheaves (C i))).symm

/-- A small family of cardinals is bounded by a regular cardinal. -/
private theorem exists_regular_bound [Small.{u} ι] (κ : ι → Cardinal.{u}) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ ∀ i, κ i ≤ τ := by
  refine ⟨Order.succ (max Cardinal.aleph0 (⨆ i, κ i)),
    Cardinal.isRegular_succ (le_max_left _ _), fun i ↦ ?_⟩
  exact (le_ciSup (Cardinal.bddAbove_of_small) i).trans
    ((le_max_right _ _).trans (Order.le_succ _))

set_option backward.isDefEq.respectTransparency false in
/-- The product of functors which preserve small `κ`-filtered colimits preserves them. -/
private theorem isKappaContinuousOfSize_piMap {C D : ι → SSet.{u + 1}} {F : ∀ i, C i ⟶ D i}
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (h : ∀ i, IsKappaContinuousOfSize (F i) κ) :
    IsKappaContinuousOfSize (Limits.Pi.map F) κ where
  sourceQuasicategory := quasicategory_pi_of_factors fun i ↦ (h i).sourceQuasicategory
  targetQuasicategory := quasicategory_pi_of_factors fun i ↦ (h i).targetQuasicategory
  isRegular := hκ
  exists_colimit {K} _ hK d := by
    choose c hc hc' using fun i ↦ (h i).exists_colimit hK (d ≫ Pi.π C i)
    refine ⟨Pi.lift c, ?_, (isColimitDiagram_pi_iff _).2 fun i ↦
      (Pi.lift_comp_π c i).symm ▸ hc' i⟩
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_comp_π, hc]
  preserves_colimit {K} _ hK c hc := by
    refine (isColimitDiagram_pi_iff _).2 fun i ↦ ?_
    rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc]
    exact (h i).preserves_colimit hK _ ((isColimitDiagram_pi_iff c).1 hc i)

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation by an isomorphism preserves continuity. -/
private theorem IsKappaContinuousOfSize.conj_iso {C D : SSet.{u + 1}} [C.Quasicategory]
    [D.Quasicategory] {F : D ⟶ D} {κ : Cardinal.{u}} (h : IsKappaContinuousOfSize F κ) (e : C ≅ D) :
    IsKappaContinuousOfSize (e.hom ≫ F ≫ e.inv) κ where
  sourceQuasicategory := inferInstance
  targetQuasicategory := inferInstance
  isRegular := h.isRegular
  exists_colimit {K} _ hK d := by
    obtain ⟨c, hc, hc'⟩ := h.exists_colimit hK (d ≫ e.hom)
    refine ⟨c ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.inv) _).2 hc'⟩
    rw [← Category.assoc, hc, Category.assoc, e.hom_inv_id, Category.comp_id]
  preserves_colimit {K} _ hK c hc := by
    rw [← Category.assoc e.hom, ← Category.assoc c, ← Category.assoc c]
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.inv) _).2 (h.preserves_colimit hK _
        ((isColimitDiagram_comp_iff_of_categoricalEquivalences
          (categoricalEquivalences.of_isIso e.hom) _).2 hc))

variable {X : ι → SSet.{u + 1}}

/-- **HTT Proposition 6.3.2.1, first statement.** The product of a small family of ∞-topoi is an
∞-topos. For the empty family it is the point. -/
theorem isInfinityTopos_pi [Small.{u} ι] (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i)) :
    IsInfinityTopos.{u, u + 1} (∏ᶜ X) := by
  choose C hC L R hAdj hR hL κ hκ using hX
  let P (i : ι) := PresheafAmbient.presheaves.{u, u + 1} (C i)
  have hP (i : ι) : (P i).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj i; exact M.sourceQuasicategory
  have hX (i : ι) : (X i).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj i; exact M.targetQuasicategory
  have := quasicategory_pi_of_factors hP
  have := quasicategory_pi_of_factors hX
  have hS := quasicategory_smallSigma C hC
  let T : PresheafAmbient.presheaves.{u, u + 1} (smallSigma C) ≅ ∏ᶜ P := ambientPresheavesSigmaIso C
  have hfin (i : ι) : AdmitsFiniteColimits (P i).op := admitsFiniteLimits_presheaves (C i)
  obtain ⟨τ, hτ, hle⟩ := exists_regular_bound κ
  refine ⟨smallSigma C, hS, T.hom ≫ Limits.Pi.map L, Limits.Pi.map R ≫ T.inv, ?_, ?_, ?_, τ, ?_⟩
  · exact (isQuasicategoryLeftAdjoint_piMap hAdj).of_endpointIso T (Iso.refl _) (by simp) (by simp)
  · exact (isFullyFaithful_piMap hX hP hR).comp ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso T.inv)).1
  · refine (isLeftExact_isIso_aux T.hom).comp
      ((isLeftExact_pi_iff hX (admitsFiniteLimits_pi hP hfin) _).2 fun i ↦ ?_)
    rw [Limits.Pi.map_π]
    refine IsKappaLeftExact.comp ?_ (hL i)
    have := (isLeftExact_pi_iff hP (admitsFiniteLimits_pi hP hfin) (𝟙 _)).1
      (isLeftExact_isIso_aux _) i
    rwa [Category.id_comp] at this
  · have h := (isKappaContinuousOfSize_piMap hτ fun i ↦ (hκ i).of_le hτ (hle i)).conj_iso T
    rwa [← Limits.Pi.map_comp_map, Category.assoc, ← Category.assoc] at h

private theorem admitsFiniteLimits {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y) :
    AdmitsFiniteColimits Y.op := by
  have := hY.quasicategory_carrier
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨q, hq, hlim⟩ := hY.connectivityAmbient.exists_isLimitDiagram K p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

/-- The projections from a product of ∞-topoi are left exact. -/
theorem isLeftExact_π (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i)) (i : ι) :
    IsLeftExact (Pi.π X i) := by
  have hQ (j : ι) := (hX j).quasicategory_carrier
  have := quasicategory_pi_of_factors hQ
  have := (isLeftExact_pi_iff hQ (admitsFiniteLimits_pi hQ fun j ↦
    admitsFiniteLimits (hX j)) (𝟙 _)).1
    (isLeftExact_isIso_aux _) i
  rwa [Category.id_comp] at this

/-- **HTT Proposition 6.3.2.1, the projections.** The geometric morphism `Xᵢ → ∏ Xⱼ` whose inverse
image is the projection. Its pushforward sends an object of `Xᵢ` to the family with this object in
place `i` and the chosen final objects `tⱼ` elsewhere. -/
@[expose] def productGeometricMorphism [Small.{u} ι] (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i))
    {t : ∀ j, X j _⦋0⦌} (ht : ∀ j, IsFinal (X j) (t j)) (i : ι) :
    GeometricMorphism.{u, u + 1} (X i) (∏ᶜ X) where
  sourceTopos := hX i
  targetTopos := isInfinityTopos_pi hX
  pushforward := factorInclusion t i
  inverseImage := Pi.π X i
  adjunction := isQuasicategoryLeftAdjoint_π (fun j ↦ (hX j).quasicategory_carrier) ht i
  leftExact := isLeftExact_π hX i

section

variable [Small.{u} ι] (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i))
  {t : ∀ j, X j _⦋0⦌} (ht : ∀ j, IsFinal (X j) (t j)) (i : ι)

@[simp]
theorem productGeometricMorphism_inverseImage :
    (productGeometricMorphism hX ht i).inverseImage = Pi.π X i := rfl

@[simp]
theorem productGeometricMorphism_pushforward :
    (productGeometricMorphism hX ht i).pushforward = factorInclusion t i := rfl

end

/-- **HTT Proposition 6.3.2.1, the step to which the universal property is reduced.** Let `Y` and
all `Xᵢ` be ∞-topoi. A functor
`F : Y ⟶ ∏ Xᵢ` is left exact and preserves small colimits if and only if each of its components
`Y ⟶ Xᵢ` does. Functors `Y ⟶ ∏ Xᵢ` are families of functors `Y ⟶ Xᵢ`, so this says that inverse
images into the product are families of inverse images. It is the assertion to which the proof of
6.3.2.1 reduces the universal property in `LTop`. -/
theorem isLeftExact_and_preservesColimits_pi_iff {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i))
    (F : Y ⟶ ∏ᶜ X) :
    (IsLeftExact F ∧ ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
      (c : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ Y),
        IsColimitDiagram c → IsColimitDiagram (c ≫ F)) ↔
    ∀ i, IsLeftExact (F ≫ Pi.π X i) ∧ ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
      (c : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ Y),
        IsColimitDiagram c → IsColimitDiagram (c ≫ F ≫ Pi.π X i) := by
  have hQ (j : ι) := (hX j).quasicategory_carrier
  have := hY.quasicategory_carrier
  have := quasicategory_pi_of_factors hQ
  rw [forall_and, isLeftExact_pi_iff hQ (admitsFiniteLimits hY)]
  refine and_congr_right fun _ ↦ ⟨fun h i K _ c hc ↦ ?_, fun h K _ c hc ↦ ?_⟩
  · rw [← Category.assoc]
    exact (isColimitDiagram_pi_iff _).1 (h K c hc) i
  · refine (isColimitDiagram_pi_iff _).2 fun i ↦ ?_
    rw [Category.assoc]
    exact h i K c hc

end

end HigherToposTheory
